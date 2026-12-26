module

public import PaqBRC.SquareBatch12B

@[expose] public section

/-!
# 三平方 batch13 C 路（后备）：共同补集无争议特例（子群陪集谱）+ note-207 核对

依据：`fuglede_github_repo/coordination/MUSE.md`（2026-12-20
「只收无争议的共同补集特例」）。暂不证通用
`SquareBatch12B.CommonSpectrumComplement`（FKMS Lemma 3.6，
引文链缺口），不用外部公理，不从各切片分别铺砌推出共同补集。

## 1. 子群陪集谱特例（真证）

固定谱 `S` 是有限三轴群 `ZMod m × ZMod n × ZMod k`
（覆盖 `Red a b c`、`Sq`、`G122` 等一切三轴环境）中子群 `H`
的陪集时，共同补集取 `H` 的消去子群（annihilator）
`annFin H = {d | ∀ h ∈ H, productChar h d = 1}`：

* 真实 Fourier 正交：`Z` 与 `S` 成谱对、`z ≠ z' ∈ Z` 时
  Gram `= χ(s₀, z'-z) · ∑_{h∈H} χ(h, z'-z) = 0`，
  故 `z'-z ∉ annFin H`，即 `Z` 在商 `G / annFin H` 上单射
  （打包单射的实质内容）；
* 基数：双计数字符和得 `|annFin H| · |H| = |G|`
  （`card_annFin_mul_card`），而 `|Z| = |S| = |H|`，
  故打包映射 `Z × annFin H → G` 单射同基数 ⇒ 双射，
  唯一铺砌（`tilesWith_annFin_of_spectral_coset`）。

签名对齐 `CommonSpectrumComplement` 的消费形状
（`commonComplement_coset`：有限族 + 每员与固定谱成真谱对
⇒ 共同补集），且更强：**不需要 `TilesG S` 假设**
（陪集恒铺砌，`tilesG_coset`，商群代表元作补集；
`Z` 侧铺砌甚至不用它）。由此 missing / period 两条短路
在固定谱为陪集时**两个外部输入（小包 v2 + FKMS）同时去掉**
（`tiles_missing_shortcut_coset` / `tiles_period_shortcut_coset`），
原 carry 提回（`insertSet` / `period_fold_tiles`）原样保留。

覆盖登记（只对满足陪集证据的实例替换 FKMS 输入）：
`OddSingletonCanonicalSupply'` / `BinaryCommonComplementSupply'` /
`CommonComplement122` 的**固定岸为陪集**实例、
missing/periodic 普通双岸的固定谱为陪集实例。
一般固定岸（非陪集）不在覆盖内，S6–S8 强纯标记核心、
Core10 本体、两轴 canonical 均不被替代（同 12B §5 登记）。
门槛侧 G6（`BinaryQCommonSupply` 等，v18A/V18D）：固定 mate
是 `deleteAxis B X` / variant，无陪集证据，无直接消费点；
本模块签名可供协调者决定是否接入，门槛线未改。

## 2. note-207 / 规范纯标记接口核对（结论：实际切片证据不足）

核对对象：missing 平移族 `Y.image (sourceMap (shiftOf f))` 与
period 真小层族（12B §2/§3 实际切片）、note-207 纸稿、
库内 canonical/纯标记模块。判定：

* 库内纯标记只有第三轴版 `PrefixRankNorm.pureMarks`
  （`G m n r B` 的 `r` 轴，`PrefixRankNorm.lean:43`）与
  CRTBox 三轴 `ReverseDirection.pureLevels`（反向线）；
  **没有定理**给出 missing 平移族或 period 层族的同一纯标记表，
  也没有定理给出这些切片的 T1/T2。`FiniteT1` 是反向线
  定义（铺砌 ⇒ T1 本体 `T1NecessaryThreshold` 未证）；
  旧 `FiniteT2` 含全零阶不可满足、已 deprecated，
  修正版 `FiniteT2'` 在 `ReverseT2.lean:112`，同样无切片实例。
* 规范数字补集引擎在库内是 Support 形：
  `SupportTiling.tiling_of_support` 要 `Support X Y`
  （`X` 差集被 `Y` 纯零点覆盖）+ 基数预算，补集由 `Y`
  的纯标记表决定；实际切片未供给 `Support (切片) (固定谱)`
  或反向 Support，谱对 + 同谱本身不给 Support。
* `oddSupply'_of_canonicalFamily`（SquareBatch3C）已把
  note-207 本体收缩为两件未证输入：
  `ActiveRecursion.CanonicalFamilySupply`（未证供给，
  `ActiveRecursion.lean:831`）+ 纯标记互反性 `φ`
  （mate 纯标记由固定岸决定）。这两件正是「同一纯标记表」
  证据的缺口本体，不是可绕过的接口问题。

最小阻塞（精确）：要以明确数字补集保留 carry 接入
missing/period 切片，须先证下列任一（均未在库内）：
(a) 每切片 `Support (切片) S`（或 `Support S (切片)` +
互反标记表）+ 预算，此时 `tiling_of_support` 的补集只依赖
固定谱标记表、自动共同，carry 提回原样；
(b) `CanonicalFamilySupply t (q^2) (r^2) 1 N₀` 全尺寸 +
互反性 `φ`（即 note-207 本体两件）；
(c) 切片族同一三轴纯标记表 + 每切片 T1/T2'（修正版）
+ 标记表 ⇒ 数字补集铺砌的桥（库内无此桥）。
在此之前不以纯标记路线替换任何分支的 FKMS 输入，
不一般消除 S6–S8/G6。陪集特例（§1）为后备替换：
Uyar Theorem C 路由（SquareBatch13B）覆盖范围外、
固定谱恰为陪集时仍可用。

含 2 非空真调用：`example_coset_singleton_352`
（`Red 3 5 2`，`H = ⊥`，单点陪集谱、两元 mate 族）与
`example_coset_univ_352`（`H = ⊤`，全群谱、正交和真验）。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch13C

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch3C
open PaqBRC.SquareBatch4C
open PaqBRC.SquareBatch4D
open PaqBRC.SquareBatch10B
open PaqBRC.SquareBatch11B
open PaqBRC.SquareBatch12B

variable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]

/-- 三轴环境（`Red a b c` 即 `Grp (a^2) (b^2) c`）。 -/
abbrev Grp (m n k : ℕ) := ZMod m × ZMod n × ZMod k

/-! ## 1. productChar 的双线性与 Gram 化简 -/

theorem productChar_add_right (x y z : Grp m n k) :
    productChar x (y + z) = productChar x y * productChar x z := by
  simp only [productChar, Prod.fst_add, Prod.snd_add, mul_add,
    AddChar.map_add_eq_mul]
  ring

theorem productChar_add_left (x y z : Grp m n k) :
    productChar (x + y) z = productChar x z * productChar y z := by
  simp only [productChar, Prod.fst_add, Prod.snd_add, add_mul,
    AddChar.map_add_eq_mul]
  ring

theorem productChar_zero_right (x : Grp m n k) :
    productChar x 0 = 1 := by
  simp [productChar]

theorem productChar_ne_zero (x y : Grp m n k) :
    productChar x y ≠ 0 := by
  intro h
  have := productChar_norm x y
  rw [h] at this
  simp at this

/-- Gram 化简：`∑_{s∈S} star(χ s z)·χ s z' = ∑_{s∈S} χ s (z'-z)`。 -/
theorem gram_eq_sum_char (S : Finset (Grp m n k)) (z z' : Grp m n k) :
    Selector.gram productChar S z z' =
      ∑ s ∈ S, productChar s (z' - z) := by
  unfold Selector.gram
  apply Finset.sum_congr rfl
  intro s _
  have hsplit : productChar s z' =
      productChar s z * productChar s (z' - z) := by
    rw [← productChar_add_right]
    congr 1
    rw [add_sub_cancel]
  rw [hsplit, ← mul_assoc,
    ReflectTrue.star_mul_self_of_norm_eq_one (productChar_norm s z),
    one_mul]

/-! ## 2. 消去子群（annihilator）与字符和二分 -/

/-- `H` 的消去子群（有限集形）：与 `H` 中每元配对为 1 的频率。 -/
noncomputable def annFin (H : AddSubgroup (Grp m n k)) :
    Finset (Grp m n k) := by
  classical
  exact Finset.univ.filter (fun d => ∀ h ∈ H, productChar h d = 1)

theorem mem_annFin {H : AddSubgroup (Grp m n k)} {d : Grp m n k} :
    d ∈ annFin H ↔ ∀ h ∈ H, productChar h d = 1 := by
  classical
  simp [annFin]

theorem annFin_sub_mem {H : AddSubgroup (Grp m n k)}
    {c c' : Grp m n k} (hc : c ∈ annFin H) (hc' : c' ∈ annFin H) :
    c' - c ∈ annFin H := by
  rw [mem_annFin] at hc hc' ⊢
  intro h hh
  have hneg : productChar h (-c) = 1 := by
    have h1 : productChar h c * productChar h (-c) = 1 := by
      rw [← productChar_add_right, add_neg_cancel,
        productChar_zero_right]
    rw [hc h hh, one_mul] at h1
    exact h1
  rw [sub_eq_add_neg, productChar_add_right, hc' h hh, hneg, mul_one]

/-- 子群字符和二分：`∑_{h∈H} χ(h,d)` 在 `d ∈ annFin H` 时为
`|H|`，否则为 0（平移不变性，真实 Fourier 正交）。 -/
theorem sum_subgroup_char (H : AddSubgroup (Grp m n k))
    [Fintype H] (d : Grp m n k) :
    (∑ h : H, productChar h.val d) =
      if d ∈ annFin H then (Nat.card H : ℂ) else 0 := by
  classical
  by_cases hd : d ∈ annFin H
  · rw [if_pos hd]
    rw [mem_annFin] at hd
    rw [Finset.sum_congr rfl (fun h _ => hd h.val h.property)]
    simp [Nat.card_eq_fintype_card]
  · rw [if_neg hd]
    rw [mem_annFin] at hd
    push_neg at hd
    obtain ⟨h₀, hh₀, hne⟩ := hd
    set a : H := ⟨h₀, hh₀⟩ with ha
    set Ssum : ℂ := ∑ h : H, productChar h.val d with hS
    have hshift : productChar h₀ d * Ssum = Ssum := by
      rw [hS, Finset.mul_sum]
      have hreindex : (∑ h : H, productChar h₀ d * productChar h.val d)
          = ∑ h : H, productChar (a + h).val d := by
        apply Finset.sum_congr rfl
        intro h _
        rw [← productChar_add_left]
        rfl
      rw [hreindex]
      exact Equiv.sum_comp (Equiv.addLeft a)
        (fun h : H => productChar h.val d)
    have hzero : (productChar h₀ d - 1) * Ssum = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    rcases mul_eq_zero.mp hzero with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) hne
    · exact h1

/-- 非退化：`h ≠ 0` 时存在频率使 `χ(h,d) ≠ 1`（逐坐标取单位向量，
`stdAddChar` 单射）。 -/
theorem exists_char_ne_one {h : Grp m n k} (hh : h ≠ 0) :
    ∃ d : Grp m n k, productChar h d ≠ 1 := by
  by_cases h1 : h.1 ≠ 0
  · refine ⟨(1, 0, 0), ?_⟩
    have hval : productChar h (1, 0, 0) = ZMod.stdAddChar h.1 := by
      simp [productChar]
    rw [hval]
    intro he
    apply h1
    have := ZMod.injective_stdAddChar (a₁ := h.1) (a₂ := 0)
    apply this
    rw [he]
    simp
  · by_cases h2 : h.2.1 ≠ 0
    · refine ⟨(0, 1, 0), ?_⟩
      have hval : productChar h (0, 1, 0) = ZMod.stdAddChar h.2.1 := by
        simp [productChar]
      rw [hval]
      intro he
      apply h2
      have := ZMod.injective_stdAddChar (a₁ := h.2.1) (a₂ := 0)
      apply this
      rw [he]
      simp
    · have h3 : h.2.2 ≠ 0 := by
        intro h3
        apply hh
        ext <;> simp [not_not.mp h1, not_not.mp h2, h3]
      refine ⟨(0, 0, 1), ?_⟩
      have hval : productChar h (0, 0, 1) = ZMod.stdAddChar h.2.2 := by
        simp [productChar]
      rw [hval]
      intro he
      apply h3
      have := ZMod.injective_stdAddChar (a₁ := h.2.2) (a₂ := 0)
      apply this
      rw [he]
      simp

/-- 全群字符和二分：`∑_{d} χ(h,d)` 在 `h = 0` 时为 `|G|`，否则 0。 -/
theorem sum_univ_char (h : Grp m n k) :
    (∑ d : Grp m n k, productChar h d) =
      if h = 0 then (Nat.card (Grp m n k) : ℂ) else 0 := by
  classical
  by_cases hh : h = 0
  · rw [if_pos hh, hh]
    rw [Finset.sum_congr rfl (g := fun _ : Grp m n k => (1 : ℂ))
      (fun d _ => by simp [productChar])]
    simp [Nat.card_eq_fintype_card]
  · rw [if_neg hh]
    obtain ⟨d₀, hne⟩ := exists_char_ne_one hh
    set Ssum : ℂ := ∑ d : Grp m n k, productChar h d with hS
    have hshift : productChar h d₀ * Ssum = Ssum := by
      rw [hS, Finset.mul_sum]
      have hreindex : (∑ d : Grp m n k,
            productChar h d₀ * productChar h d)
          = ∑ d : Grp m n k, productChar h (d₀ + d) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [productChar_add_right]
      rw [hreindex]
      exact Equiv.sum_comp (Equiv.addLeft d₀)
        (fun d : Grp m n k => productChar h d)
    have hzero : (productChar h d₀ - 1) * Ssum = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    rcases mul_eq_zero.mp hzero with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) hne
    · exact h1

/-- **基数恒等式**：`|annFin H| · |H| = |G|`（字符和双计数）。 -/
theorem card_annFin_mul_card (H : AddSubgroup (Grp m n k)) :
    (annFin H).card * Nat.card H = Nat.card (Grp m n k) := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  have hdouble : ((annFin H).card * Nat.card H : ℂ) =
      (Nat.card (Grp m n k) : ℂ) := by
    have step1 : (∑ d : Grp m n k, ∑ h : H, productChar h.val d)
        = ((annFin H).card * Nat.card H : ℂ) := by
      rw [Finset.sum_congr rfl
        (fun d _ => sum_subgroup_char H d)]
      rw [← Finset.sum_filter]
      simp [annFin, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have step2 : (∑ d : Grp m n k, ∑ h : H, productChar h.val d)
        = (Nat.card (Grp m n k) : ℂ) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl
        (fun h _ => sum_univ_char h.val)]
      rw [Finset.sum_eq_single (0 : H)]
      · simp
      · intro h _ hh
        rw [if_neg]
        intro hv
        apply hh
        exact Subtype.ext hv
      · simp
    rw [← step1, step2]
  exact_mod_cast hdouble

/-! ## 3. 打包单射 + 基数 ⇒ 唯一铺砌；陪集基数与陪集铺砌 -/

/-- 有限群打包引理：加法映射单射且基数乘积等于全群基数，
则唯一表示铺砌。 -/
theorem tilesWith_of_injective_card {G : Type*} [AddCommGroup G]
    [Finite G] {X : Finset G} {T : Set G}
    (hinj : Function.Injective
      (fun a : X × T => a.1.val + a.2.val))
    (hcard : X.card * Nat.card T = Nat.card G) :
    TilesWith X T := by
  have hcard' : Nat.card G ≤ Nat.card (X × T) := by
    have hXcard : Nat.card X = X.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [Nat.card_prod, hXcard, hcard]
  have hbij := hinj.bijective_of_nat_card_le hcard'
  intro z
  obtain ⟨a, ha⟩ := hbij.2 z
  exact ⟨a, ha, fun b hb => hbij.1 (hb.trans ha.symm)⟩

/-- 陪集的基数等于子群基数。`hS` 是陪集的成员刻画：
`x ∈ S ↔ x - s₀ ∈ H`。 -/
theorem card_coset {H : AddSubgroup (Grp m n k)} {s₀ : Grp m n k}
    {S : Finset (Grp m n k)}
    (hS : ∀ x, x ∈ S ↔ x - s₀ ∈ H) :
    S.card = Nat.card H := by
  have e : ↥S ≃ ↥H :=
    { toFun := fun x => ⟨x.val - s₀, (hS x.val).mp x.property⟩,
      invFun := fun h => ⟨s₀ + h.val, by
        rw [hS]
        simpa using h.property⟩,
      left_inv := fun x => Subtype.ext (by
        show s₀ + (x.val - s₀) = x.val
        rw [add_comm, sub_add_cancel]),
      right_inv := fun h => Subtype.ext (by
        show s₀ + h.val - s₀ = h.val
        rw [add_sub_cancel_left]) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

/-- **陪集恒铺砌**：补集取商群 `G ⧸ H` 的代表元截面。
故 `CommonSpectrumComplement` 消费形状中的 `TilesG S`
假设在陪集特例下自动满足（甚至不需要）。 -/
theorem tilesG_coset {H : AddSubgroup (Grp m n k)} {s₀ : Grp m n k}
    {S : Finset (Grp m n k)}
    (hS : ∀ x, x ∈ S ↔ x - s₀ ∈ H) :
    TilesG S := by
  classical
  obtain ⟨σ, hσ⟩ :=
    (QuotientAddGroup.mk'_surjective H).hasRightInverse
  refine ⟨Set.range σ, ?_⟩
  apply tilesWith_of_injective_card
  · rintro ⟨⟨s, hs⟩, ⟨t, q, rfl⟩⟩ ⟨⟨s', hs'⟩, ⟨t', q', rfl⟩⟩ he
    have hmk : QuotientAddGroup.mk' H s =
        QuotientAddGroup.mk' H s₀ := by
      have h0 : QuotientAddGroup.mk' H (s - s₀) = 0 := by
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact (hS s).mp hs
      rwa [map_sub, sub_eq_zero] at h0
    have hmk' : QuotientAddGroup.mk' H s' =
        QuotientAddGroup.mk' H s₀ := by
      have h0 : QuotientAddGroup.mk' H (s' - s₀) = 0 := by
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact (hS s').mp hs'
      rwa [map_sub, sub_eq_zero] at h0
    have hq : q = q' := by
      have hσ' : ∀ q, QuotientAddGroup.mk' H (σ q) = q := hσ
      have happ := congrArg (QuotientAddGroup.mk' H) he
      simp only [map_add, hσ'] at happ
      rw [hmk, hmk'] at happ
      exact add_left_cancel happ
    subst hq
    have hs_eq : s = s' := add_right_cancel he
    subst hs_eq
    rfl
  · have hrange : Nat.card (Set.range σ) =
        Nat.card (Grp m n k ⧸ H) :=
      (Nat.card_congr
        (Equiv.ofInjective σ hσ.injective)).symm
    rw [card_coset hS, hrange, mul_comm]
    exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      H).symm

/-! ## 4. 主定理：陪集谱的共同补集 = 消去子群 -/

/-- **陪集谱共同补集（主定理）**：固定谱 `S` 是子群 `H` 的陪集，
则每个与 `S` 成真谱对的 `Z` 都以同一补集 `annFin H` 唯一铺砌。
证明：正交 ⇒ `Z` 中两元之差不在 `annFin H`（商上单射/打包），
基数 `|Z| = |S| = |H|` 与 `|annFin H| · |H| = |G|` ⇒ 满射。
不需要 `TilesG S`、不需要小包/FKMS 外部输入。 -/
theorem tilesWith_annFin_of_spectral_coset
    {H : AddSubgroup (Grp m n k)} {s₀ : Grp m n k}
    {S Z : Finset (Grp m n k)}
    (hS : ∀ x, x ∈ S ↔ x - s₀ ∈ H)
    (hs : IsSpectralPair S Z) :
    TilesWith Z ↑(annFin H) := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  apply tilesWith_of_injective_card
  · -- 打包单射：z + c = z' + c' ⇒ z = z'（否则差在 annFin 中，
    -- 与 Gram 正交矛盾），再消去得 c = c'。
    rintro ⟨⟨z, hz⟩, ⟨c, hc⟩⟩ ⟨⟨z', hz'⟩, ⟨c', hc'⟩⟩ he
    have hdiff : z' - z ∈ annFin H := by
      have h1 : z' - z = c - c' := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm c z]
        exact he.symm
      rw [h1]
      exact annFin_sub_mem hc' hc
    have hz_eq : z = z' := by
      by_contra hne
      have horth := hs.orthogonal z hz z' hz' hne
      rw [gram_eq_sum_char] at horth
      -- 和式按陪集重标：∑_{s∈S} χ(s, z'-z)
      --   = χ(s₀, z'-z) · ∑_{h∈H} χ(h, z'-z)
      have hsum : (∑ s ∈ S, productChar s (z' - z)) =
          productChar s₀ (z' - z) *
            ∑ h : H, productChar h.val (z' - z) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_coe_sort S
          (fun s => productChar s (z' - z))]
        let e : ↥S ≃ ↥H :=
          { toFun := fun x => ⟨x.val - s₀, (hS x.val).mp x.property⟩,
            invFun := fun h => ⟨s₀ + h.val, by
              rw [hS]
              simpa using h.property⟩,
            left_inv := fun x => Subtype.ext (by
              show s₀ + (x.val - s₀) = x.val
              rw [add_comm, sub_add_cancel]),
            right_inv := fun h => Subtype.ext (by
              show s₀ + h.val - s₀ = h.val
              rw [add_sub_cancel_left]) }
        rw [← Equiv.sum_comp e.symm
          (fun s : S => productChar s.val (z' - z))]
        apply Finset.sum_congr rfl
        intro h _
        show productChar (s₀ + h.val) (z' - z) =
          productChar s₀ (z' - z) * productChar h.val (z' - z)
        rw [productChar_add_left]
      rw [hsum, sum_subgroup_char, if_pos hdiff] at horth
      have hcardH : (Nat.card H : ℂ) ≠ 0 := by
        have : 0 < Nat.card H := Nat.card_pos
        exact_mod_cast this.ne'
      exact (mul_ne_zero (productChar_ne_zero s₀ (z' - z))
        hcardH) horth
    subst hz_eq
    have hc_eq : c = c' := add_left_cancel he
    subst hc_eq
    rfl
  · have hZcard : Z.card = Nat.card H := by
      rw [← hs.card_eq]
      exact card_coset hS
    have hAnn : Nat.card (↑(annFin H) : Set (Grp m n k)) =
        (annFin H).card := by
      simp [Nat.card_eq_fintype_card]
    rw [hZcard, hAnn, mul_comm]
    exact card_annFin_mul_card H

/-- **对齐 `CommonSpectrumComplement` 消费形状的陪集版**：
有限族每员与固定陪集谱 `S` 成真谱对 ⇒ 一个共同补集
（`annFin H`）铺砌全族。比原接口更强：无 `TilesG S` 假设。 -/
theorem commonComplement_coset {ι : Type} [Fintype ι]
    {H : AddSubgroup (Grp m n k)} {s₀ : Grp m n k}
    {S : Finset (Grp m n k)} (Z : ι → Finset (Grp m n k))
    (hS : ∀ x, x ∈ S ↔ x - s₀ ∈ H)
    (hs : ∀ i, IsSpectralPair S (Z i)) :
    ∃ C' : Set (Grp m n k), ∀ i, TilesWith (Z i) C' :=
  ⟨↑(annFin H), fun i =>
    tilesWith_annFin_of_spectral_coset hS (hs i)⟩

/-- 同上，带原接口的 `TilesG S` 假设（消费点逐字对齐用；
该假设实际冗余，陪集恒铺砌见 `tilesG_coset`）。 -/
theorem commonComplement_coset_of_tiles {ι : Type} [Fintype ι]
    {H : AddSubgroup (Grp m n k)} {s₀ : Grp m n k}
    {S : Finset (Grp m n k)} (Z : ι → Finset (Grp m n k))
    (hS : ∀ x, x ∈ S ↔ x - s₀ ∈ H)
    (hs : ∀ i, IsSpectralPair S (Z i)) (_hT : TilesG S) :
    ∃ C' : Set (Grp m n k), ∀ i, TilesWith (Z i) C' :=
  commonComplement_coset Z hS hs

/-- 全体伙伴版（`OddSingletonCanonicalSupply'` /
`BinaryCommonComplementSupply'` 的固定岸为陪集实例）：
同一补集 `annFin H` 服务一切与 `S` 成谱对的伙伴。 -/
theorem exists_common_complement_coset
    {H : AddSubgroup (Grp m n k)} {s₀ : Grp m n k}
    {S : Finset (Grp m n k)}
    (hS : ∀ x, x ∈ S ↔ x - s₀ ∈ H) :
    ∃ C' : Set (Grp m n k),
      ∀ Y' : Finset (Grp m n k), IsSpectralPair S Y' →
        TilesWith Y' C' :=
  ⟨↑(annFin H), fun Y' hs =>
    tilesWith_annFin_of_spectral_coset hS hs⟩

/-! ## 5. 短路覆盖：固定谱为陪集时去掉小包 v2 + FKMS 两外部输入 -/

variable {p q r t : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero t]

/-- **被动删位短路（陪集版，无外部输入）**：与 12B
`tiles_missing_shortcut` 同结论同 carry 提回，但固定谱
`X.image dataMap` 为 `Red q r t` 中子群陪集时，
小包 v2（固定谱铺砌）与 FKMS（共同补集）同时由陪集特例替代。
任意素数 `t` 含 2。 -/
theorem tiles_missing_shortcut_coset
    (ht : t.Prime) (hq : q.Prime) (hr : r.Prime)
    (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, low y ≠ b)
    {H : AddSubgroup (Red q r t)} {s₀ : Red q r t}
    (hS : ∀ x, x ∈ X.image dataMap ↔ x - s₀ ∈ H) :
    TilesG X ∧ TilesG Y := by
  classical
  have red := square_missing_reduction ht hq hr htq htr hs miss
  have hfixed : TilesG (X.image dataMap) := tilesG_coset hS
  have hCall : ∀ s : ℕ → ZMod t,
      TilesWith (Y.image (sourceMap s)) ↑(annFin H) :=
    fun s => tilesWith_annFin_of_spectral_coset hS
      (red.spectral s)
  exact ⟨⟨dataMap ⁻¹' Classical.choose hfixed,
      tilesWith_data_preimage red.data_inj
        (Classical.choose_spec hfixed)⟩,
    ⟨insertSet ↑(annFin H),
      tilesWith_source_insert red.source_inj hCall⟩⟩

/-- **主动折叠短路（陪集版，无外部输入）**：与 12B
`tiles_period_shortcut` 同结论同提回，但固定谱
`(X.image quotP).image rot122` 为 `Red q r p` 中子群陪集时，
小包 v2 与 FKMS 同时由陪集特例替代。任意素数 `p` 含 2。 -/
theorem tiles_period_shortcut_coset
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : PeriodP X)
    {H : AddSubgroup (Red q r p)} {s₀ : Red q r p}
    (hS : ∀ x, x ∈ (X.image quotP).image rot122 ↔ x - s₀ ∈ H) :
    TilesG X ∧ TilesG Y := by
  classical
  obtain ⟨hfam, _hslice_ne, _hX'⟩ :=
    period_same_spectrum_family hp hs hX hper
  have hfixed : TilesG ((X.image quotP).image rot122) :=
    tilesG_coset hS
  have hcommon : SquareBatch2A.CommonResetComplement Y
      (unrot122 '' ↑(annFin H)) := by
    intro s hslt
    rw [shiftedReset_zero_eq_resetP]
    have h : TilesWith
        (((lowSliceP Y s).image resetP).image rot122)
        ↑(annFin H) :=
      tilesWith_annFin_of_spectral_coset hS
        (spectralPair_image_rot122 (hfam ⟨s, hslt⟩))
    have hiff := (tilesWith_image_bij
      (unrot122 (p := p) (q := q) (r := r))
      (rot122 (p := p) (q := q) (r := r))
      unrot122_add rot122_unrot122 unrot122_rot122
      (Y := ((lowSliceP Y s).image resetP).image rot122)
      (C := ↑(annFin H))).mpr h
    rwa [image_unrot122_image_rot122] at hiff
  obtain ⟨D', hD'⟩ := hfixed
  have hD : TilesWith (X.image quotP) (unrot122 '' D') := by
    have hiff := (tilesWith_image_bij
      (unrot122 (p := p) (q := q) (r := r))
      (rot122 (p := p) (q := q) (r := r))
      unrot122_add rot122_unrot122 unrot122_rot122
      (Y := (X.image quotP).image rot122) (C := D')).mpr hD'
    rwa [image_unrot122_image_rot122] at hiff
  exact SquareBatch2A.period_fold_tiles hp hper hD hcommon

/-! ## 6. 含 2 非空真调用例 -/

/-- 例一（`Red 3 5 2`，`H = ⊥`）：单点陪集谱 `{(0,0,1)}`
（非空、含二元轴），两元 mate 族共同补集经主定理真给出；
谱对逐项真验（单点对单点，正交空真但基数/成员真实）。 -/
theorem example_coset_singleton_352 :
    ∃ C' : Set (Red 3 5 2),
      ∀ i : Fin 2, TilesWith
        (![{(1, 2, 1)}, {(2, 3, 0)}] i : Finset (Red 3 5 2)) C' := by
  apply commonComplement_coset
    (H := (⊥ : AddSubgroup (Red 3 5 2))) (s₀ := (0, 0, 1))
    (S := {(0, 0, 1)})
  · intro x
    simp [sub_eq_zero]
  · intro i
    fin_cases i <;> constructor
    · simp
    · intro y hy z hz hne
      simp at hy hz
      exact absurd (hy.trans hz.symm) hne
    · simp
    · intro y hy z hz hne
      simp at hy hz
      exact absurd (hy.trans hz.symm) hne

/-- 例二（`Red 3 5 2`，`H = ⊤`）：全群陪集谱、正交和由
全群字符和二分真验（非平凡 Gram），共同补集经主定理真给出。 -/
theorem example_coset_univ_352 :
    ∃ C' : Set (Red 3 5 2),
      ∀ i : Fin 2, TilesWith (Finset.univ : Finset (Red 3 5 2)) C' := by
  apply commonComplement_coset
    (H := (⊤ : AddSubgroup (Red 3 5 2))) (s₀ := 0)
    (S := Finset.univ)
  · intro x
    simp
  · intro i
    constructor
    · rfl
    · intro y _ z _ hne
      rw [gram_eq_sum_char]
      have hsum := sum_univ_char (m := 3 ^ 2) (n := 5 ^ 2) (k := 2)
        (z - y)
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hne))] at hsum
      rw [← hsum]
      exact Finset.sum_congr rfl (fun s _ => by
        simp [productChar, mul_comm])

/-! ## 验收：签名与公理 -/

#check @annFin
#check @sum_subgroup_char
#check @card_annFin_mul_card
#check @tilesG_coset
#check @tilesWith_annFin_of_spectral_coset
#check @commonComplement_coset
#check @commonComplement_coset_of_tiles
#check @exists_common_complement_coset
#check @tiles_missing_shortcut_coset
#check @tiles_period_shortcut_coset
#check @example_coset_singleton_352
#check @example_coset_univ_352

#print axioms card_annFin_mul_card
#print axioms tilesG_coset
#print axioms tilesWith_annFin_of_spectral_coset
#print axioms commonComplement_coset
#print axioms exists_common_complement_coset
#print axioms tiles_missing_shortcut_coset
#print axioms tiles_period_shortcut_coset
#print axioms example_coset_singleton_352
#print axioms example_coset_univ_352

end PaqBRC.SquareBatch13C
