module

public import PaqBRC.SquareBatch4D
public import PaqBRC.TwoPrimeV7
public import PaqBRC.SupportNoSize

@[expose] public section

/-!
# 三平方支线第五批 B 路：207 canonical / missing 本体收缩

纸稿：`note-207.md` §B（两素数 reflection：逐对铺砌不够，共同
补集来自纯标记表决定的数字补集）、`note-202.md`（r-once 结构，
奇剩余本体的背景）。分支图第四批节优先序第 3 项
`TwoPrimeCanonicalSupply22`，其次 `OddRemainingSupply'` /
`BinaryRemainingSupply'`（`SquareBatch4D` 登记签名）。门槛线不动，
已有文件不改。

## 本文件真证（无 sorry / 占位 / 改命题 / 加假设绕过）

1. **数字补集显式化（207 §B reflection 机制）**：`CRTBox.Support X Y`
   （`X` 的每个比较有一个纯分量阶被 `Y` 的纯零点标记）⇒ `X` 被
   只依赖 `Y` 纯标记表的数字补集 `digitComplement Y` 铺砌
   （`tilesWith_digitComplement_of_support`）。这是逐对铺砌
   （Song–Wang 端点形）推不出、而共同补集真正需要的东西：
   补集由固定岸 `Y` 的 marks 决定，与伙伴 `X` 无关。
2. **两素数 canonical 收缩**：`TwoPrimeCanonicalSupply22` 由
   `TwoPrimeCanonicalCore22` 供给，其中 core 只剩
   Song–Wang 核心情形（整除核心 + `N ≤ q²r` + `N ≤ r²q` +
   两轴纯表皆不满）。其余情形无条件经 support + 数字补集闭合：
   大点数（`N > q²r` 或 `N > r²q`，一轴纯表全满）、一轴纯表
   全满、奇旁观者（`q` 奇 `q ∤ N` 或 `r` 奇 `r ∤ N`，整轴删除
   后一轴纯标记经同 H 比较给出）。core 本体再由
   `SupportCore22`（核心情形的 support，即 Song–Wang support
   缺口在 (2,2) 核心情形的一方向）供给；support 是充分条件，
   不声称必要——canonical core 本身是原供给的限制（必要面）。
3. **奇 / 二元剩余收缩**：`OddRemainingSupply'` 由
   `OddRemainingCore'` 供给（多排除固定岸 r/t 两轴纯表全满与
   双大点数 `N > q²rt ∧ N > q²r²`，此二情形经 support +
   数字补集无条件给出共同补集）；`BinaryRemainingSupply'` 由
   `BinaryRemainingCore'` 供给（多排除双大点数与双岸纯表全满）。
   注意：三轴 support 本身可能强于 207 canonical 本体
   （note-202 结构路线不经数字补集），故此处只用 support 闭合
   子情形，core 签名仍是原结论的限制，不冒充 support 等价。

含 2 真调用例：canonical `(q,r)=(2,5)`、奇 `(2,5,3)`、
二元 `(3,5)` 大点数。下一站：`SupportCore22` 本体
（Song–Wang 核心 support / 混合零覆盖）、`OddRemainingCore'`
（note-202 结构 + 207 §C/D carry）、`BinaryRemainingCore'`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch5B

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch3C
open PaqBRC.SquareBatch4D
open PaqBRC.TwoPrimeV7
open PaqBRC.PrefixRankNorm

variable {q r t s : ℕ} [NeZero q] [NeZero r] [NeZero t] [NeZero s]

/-! ## 1. 数字补集：support ⇒ 只依赖固定岸 marks 的共同补集 -/

/-- **数字补集**（207 §B）：`Y` 的纯标记位置上数字为 0 的集合。
只依赖 `Y` 的纯标记表。 -/
def digitComplement {p q r A B C : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (Y : Finset (CRTBox.Crt p q r A B C)) :
    Set (CRTBox.Crt p q r A B C) :=
  {x | SupportTiling.readDigits (CRTBox.axes p q r) (CRTBox.axes A B C)
    (SupportTiling.marks (CRTBox.axes p q r) (CRTBox.axes A B C)
      (CRTBox.boxImage Y)) (CRTBox.equiv p q r A B C x) = 0}

/-- **support ⇒ 数字补集铺砌**：`Support X Y` + 非空 + 等势 ⇒
`digitComplement Y` 铺砌 `X`。补集只依赖固定岸 `Y`，故同一补集
服务一切满足 support 的伙伴——这正是逐对铺砌缺失的共同性。
证明是 `CRTBox.tiles_of_support` 的显式补集版（点数形状由
`cardinality_of_support` 自动给出）。 -/
theorem tilesWith_digitComplement_of_support {p q r A B C : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (CRTBox.Crt p q r A B C)}
    (hX : X.Nonempty) (hcard : X.card = Y.card)
    (hs : CRTBox.Support X Y) :
    TilesWith X (digitComplement Y) := by
  classical
  have hprime : ∀ i, Nat.Prime (CRTBox.axes p q r i) := by
    intro i
    fin_cases i
    · simpa [CRTBox.axes] using hp
    · simpa [CRTBox.axes] using hq
    · simpa [CRTBox.axes] using hr
  have hinj := BranchCover.axes_injective_of_ne hpq hpr hqr
  let E := CRTBox.equiv p q r A B C
  let S := SupportTiling.marks (CRTBox.axes p q r) (CRTBox.axes A B C)
    (CRTBox.boxImage Y)
  let e := fun i => (S i).card
  have hX' : (CRTBox.boxImage X).Nonempty := by
    obtain ⟨x, hx⟩ := hX
    exact ⟨CRTBox.equiv p q r A B C x,
      Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have hn : X.card = ∏ i, (CRTBox.axes p q r i) ^ e i := by
    have hd := SupportTiling.cardinality_of_support
      (CRTBox.axes p q r) (CRTBox.axes A B C) hprime hinj
      hX' (by simpa using hcard) hs
    simpa [e, S] using hd
  have ht := SupportTiling.tiling_of_support_auto
    (CRTBox.axes p q r) (CRTBox.axes A B C)
    (CRTBox.boxImage Y) (CRTBox.boxImage X) hprime hinj hs e
    (by simpa using hn) (by simpa using hcard)
  let XE : X ≃ ↑(CRTBox.boxImage X) :=
    { toFun := fun x => ⟨E x, Finset.mem_map.mpr ⟨x, x.property, rfl⟩⟩
      invFun := fun x => ⟨E.symm x, by
        obtain ⟨u, hu, he⟩ := Finset.mem_map.mp x.property
        change E u = x.val at he
        rw [← he, E.symm_apply_apply]
        exact hu⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (E.apply_symm_apply x.val) }
  let TE : (digitComplement Y) ≃
      SupportTiling.Complement (CRTBox.axes p q r)
        (CRTBox.axes A B C) S :=
    { toFun := fun x => ⟨E x, x.property⟩
      invFun := fun x => ⟨E.symm x, by
        change SupportTiling.readDigits (CRTBox.axes p q r)
            (CRTBox.axes A B C) S (E (E.symm x)) = 0
        rw [E.apply_symm_apply]
        exact x.property⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (E.apply_symm_apply x.val) }
  let W := XE.prodCongr TE
  intro z
  obtain ⟨a, ha, hua⟩ := ht (E z)
  have hW (w : X × (digitComplement Y)) :
      (W w).1.val + (W w).2.val = E (w.1.val + w.2.val) :=
    (E.map_add _ _).symm
  refine ⟨W.symm a, E.injective ?_, fun w hw => W.injective ?_⟩
  · rw [← hW, W.apply_symm_apply, ha]
  · rw [W.apply_symm_apply]
    apply hua
    rw [hW, hw]

/-! ## 2. 两轴 (2,2)：纯零点、数字补集、support 子情形 -/

/-- 两轴嵌入哑第三轴（指数 0）。 -/
def embed22 (s : ℕ) (x : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    CRTBox.Crt q r s 2 2 0 :=
  (x.1, x.2, 0)

theorem embed22_injective : Function.Injective (embed22 (q := q) (r := r) s) := by
  intro a b h
  injection h with h1 h2
  injection h2 with h2 _
  exact Prod.ext h1 h2

/-- `q` 轴纯零点（层级 `k`）。 -/
def PureZeroQ22 (X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) (k : ℕ) :
    Prop :=
  (∑ x ∈ X₀, ZMod.stdAddChar ((x.1.val : ZMod (q ^ k)))) = 0

/-- `r` 轴纯零点（层级 `k`）。 -/
def PureZeroR22 (X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) (k : ℕ) :
    Prop :=
  (∑ x ∈ X₀, ZMod.stdAddChar ((x.2.val : ZMod (r ^ k)))) = 0

/-- `q` 轴纯表全满（层级 1、2 皆纯零点）。 -/
def FullTableQ22 (X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 2 → PureZeroQ22 X₀ k

/-- `r` 轴纯表全满。 -/
def FullTableR22 (X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 2 → PureZeroR22 X₀ k

theorem pureZero_embed22_axis_zero
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {k : ℕ} :
    CRTBox.PureZero (X₀.image (embed22 s)) 0 k ↔ PureZeroQ22 X₀ k := by
  rw [CRTBox.pureZero_iff, PureZeroQ22,
    Finset.sum_image embed22_injective.injOn]
  exact Iff.rfl

theorem pureZero_embed22_axis_one
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {k : ℕ} :
    CRTBox.PureZero (X₀.image (embed22 s)) 1 k ↔ PureZeroR22 X₀ k := by
  rw [CRTBox.pureZero_iff, PureZeroR22,
    Finset.sum_image embed22_injective.injOn]
  exact Iff.rfl

/-- 两轴数字补集：哑轴嵌入后数字补集的原像，只依赖固定岸 `X₀`
（及哑素数 `s` 的选取，不依赖伙伴）。 -/
def digitComplement22 (s : ℕ) [NeZero s]
    (X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) :
    Set (ZMod (q ^ 2) × ZMod (r ^ 2)) :=
  embed22 s ⁻¹' digitComplement (X₀.image (embed22 s))

/-- **support ⇒ 两轴共同补集**：伙伴 `Y₀` 满足
`Support₂ s Y₀ X₀` 时，`digitComplement22 s X₀` 铺砌 `Y₀`。 -/
theorem tilesWith_digitComplement22_of_support₂
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hsup : BranchCover.Support₂ s Y₀ X₀) :
    TilesWith Y₀ (digitComplement22 s X₀) := by
  classical
  have hY₀ : Y₀.Nonempty := by
    rw [← Finset.card_pos, ← hpair.card_eq]
    exact Finset.card_pos.mpr hX₀
  have hcard : (Y₀.image (embed22 s)).card
      = (X₀.image (embed22 s)).card := by
    rw [Finset.card_image_of_injective _ embed22_injective,
      Finset.card_image_of_injective _ embed22_injective,
      ← hpair.card_eq]
  refine tilesWith_preimage (embed22 s) (fun a b => ?_)
    (fun a b => ?_) embed22_injective.injOn ?_
  · exact Prod.ext rfl (Prod.ext rfl (add_zero _).symm)
  · exact Prod.ext rfl (Prod.ext rfl (by
      show (0 : ZMod (s ^ 0)) = 0 - 0
      exact (sub_self 0).symm))
  · exact tilesWith_digitComplement_of_support hq hr hs hqr hqs hrs
      (hY₀.image _) hcard hsup

/-! ### support 子情形：纯表全满 / 大点数 / 奇旁观者 -/

theorem support₂_of_fullTableR22
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) (hfull : FullTableR22 X₀) :
    BranchCover.Support₂ s Y₀ X₀ := by
  have hs_embed : IsSpectralPair (Y₀.image (embed22 s))
      (X₀.image (embed22 s)) :=
    (TwoPrimeV7.spectralPair_embed_zero₂ hpair).symm
  refine TwoPrimeV7.support_of_fullAxisOne_axisTwo hq hr hs hs_embed
    (fun k hk1 hk2 => pureZero_embed22_axis_one.mpr (hfull k hk1 hk2))
    (fun k hk1 hk0 => by omega)

theorem support₂_of_fullTableQ22
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) (hfull : FullTableQ22 X₀) :
    BranchCover.Support₂ s Y₀ X₀ := by
  classical
  rw [BranchCover.Support₂, CRTBox.support_iff]
  intro y hy z hz hne
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
  have hne₀ : y₀ ≠ z₀ := fun h => hne (by rw [h])
  by_cases hqeq : y₀.1 = z₀.1
  · -- q 坐标相同、r 坐标不同：同 H 比较给出 r 纯标记
    have hreq : y₀.2 ≠ z₀.2 := by
      intro h
      exact hne₀ (Prod.ext hqeq h)
    obtain ⟨k, hk1, hk2, hkord⟩ :=
      TwoPrimeV7.exists_order_pow_of_ne hr hreq
    refine ⟨1, k, hk1, by simpa [CRTBox.axes] using hk2, ?_, ?_⟩
    · show addOrderOf (y₀.2 - z₀.2) = r ^ k
      exact hkord
    · rw [TwoPrimeV7.pureZero_axis_one_iff]
      have hs_embed : IsSpectralPair (Y₀.image (embed22 s))
          (X₀.image (embed22 s)) :=
        (TwoPrimeV7.spectralPair_embed_zero₂ hpair).symm
      have hs_swap := FiberSaturation.spectralPair_swap23 hs_embed
      refine pureMark_of_same_H hr hs_swap
        (Finset.mem_image.mpr ⟨embed22 s y₀,
          Finset.mem_image.mpr ⟨y₀, hy₀, rfl⟩, rfl⟩)
        (Finset.mem_image.mpr ⟨embed22 s z₀,
          Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩, rfl⟩)
        ?_ ?_ ?_ hk1 hk2 ?_
      · intro h
        apply hne₀
        have h1 : y₀.1 = z₀.1 := hqeq
        have h2 : y₀.2 = z₀.2 :=
          congrArg (fun w : CRTBox.Crt q s r 2 0 2 => w.2.2) h
        exact Prod.ext h1 h2
      · show y₀.1 = z₀.1
        exact hqeq
      · rfl
      · show addOrderOf (y₀.2 - z₀.2) = r ^ k
        exact hkord
  · obtain ⟨k, hk1, hk2, hkord⟩ :=
      TwoPrimeV7.exists_order_pow_of_ne hq hqeq
    refine ⟨0, k, hk1, by simpa [CRTBox.axes] using hk2, ?_, ?_⟩
    · show addOrderOf (y₀.1 - z₀.1) = q ^ k
      exact hkord
    · exact pureZero_embed22_axis_zero.mpr (hfull k hk1 hk2)

/-- 大点数 `N > q²r` ⇒ `r` 纯表全满（`fullAxisOne_of_card_gt`）。 -/
theorem fullTableR22_of_card_gt
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) (hN : q ^ 2 * r < X₀.card) :
    FullTableR22 X₀ := by
  have hs_embed : IsSpectralPair (Y₀.image (embed22 s))
      (X₀.image (embed22 s)) :=
    (TwoPrimeV7.spectralPair_embed_zero₂ hpair).symm
  have hfull := TwoPrimeV7.fullAxisOne_of_card_gt hr (by norm_num)
    hs_embed (by
      rw [Finset.card_image_of_injective _ embed22_injective,
        ← hpair.card_eq]
      simpa using hN)
  intro k hk1 hk2
  exact pureZero_embed22_axis_one.mp (hfull k hk1 hk2)

/-- 大点数 `N > r²q` ⇒ `q` 纯表全满（交换两轴后同上）。 -/
theorem fullTableQ22_of_card_gt
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) (hN : r ^ 2 * q < X₀.card) :
    FullTableQ22 X₀ := by
  classical
  have hpair_swap := TwoPrime.spectralPair₂_swap hpair
  have hs_embed : IsSpectralPair
      ((Y₀.image (TwoPrime.swap₂ q r 2 2)).image (embed22 s))
      ((X₀.image (TwoPrime.swap₂ q r 2 2)).image (embed22 s)) :=
    (TwoPrimeV7.spectralPair_embed_zero₂ hpair_swap).symm
  have hfull := TwoPrimeV7.fullAxisOne_of_card_gt hq (by norm_num)
    hs_embed (by
      rw [Finset.card_image_of_injective _ embed22_injective,
        Finset.card_image_of_injective _
          (TwoPrime.swap₂ q r 2 2).injective, ← hpair.card_eq]
      simpa using hN)
  intro k hk1 hk2
  have h := pureZero_embed22_axis_one.mp (hfull k hk1 hk2)
  -- h : PureZeroR22 (X₀.image swap) k，即 q 轴纯零点
  rw [PureZeroR22, Finset.sum_image
    (TwoPrime.swap₂ q r 2 2).injective.injOn] at h
  exact h

theorem support₂_of_card_gt_r
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) (hN : q ^ 2 * r < X₀.card) :
    BranchCover.Support₂ s Y₀ X₀ :=
  support₂_of_fullTableR22 hq hr hs hpair
    (fullTableR22_of_card_gt hq hr hs hpair hN)

theorem support₂_of_card_gt_q
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) (hN : r ^ 2 * q < X₀.card) :
    BranchCover.Support₂ s Y₀ X₀ :=
  support₂_of_fullTableQ22 hq hr hs hpair
    (fullTableQ22_of_card_gt hq hr hs hpair hN)

/-- **奇旁观者纯标记**：`a` 奇素数、`a ∤ N` 时，伙伴比较的
`b` 分量阶 `b^k` 给出固定岸的 `b` 轴纯零点。整轴删除 `a`
（`spectator_delete_third`）后投影谱对在 `b` 轴一维化，
同 H 比较经 `pureMark_of_same_H` 给出纯标记。 -/
theorem pureZero_snd_of_spectator {a b : ℕ} [NeZero a] [NeZero b]
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (ha2 : a ≠ 2)
    {X Y : Finset (ZMod (a ^ 2) × ZMod (b ^ 2))}
    (hs : BranchCover.IsSpectralPair₂ X Y) (hN : ¬ a ∣ X.card)
    {y z : ZMod (a ^ 2) × ZMod (b ^ 2)} (hy : y ∈ Y) (hz : z ∈ Y)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hkord : addOrderOf (y.2 - z.2) = b ^ k) :
    (∑ x ∈ X, ZMod.stdAddChar ((x.2.val : ZMod (b ^ k)))) = 0 := by
  classical
  -- 嵌入 Crt b b a 2 0 2：(x.2, 0, x.1)
  set f : ZMod (a ^ 2) × ZMod (b ^ 2) → CRTBox.Crt b b a 2 0 2 :=
    fun x => (x.2, 0, x.1) with hf
  have hf_inj : Function.Injective f := by
    intro u v h
    injection h with h1 h2
    injection h2 with _ h3
    exact Prod.ext h3 h1
  have hs_f : IsSpectralPair (X.image f) (Y.image f) := by
    refine hs.image f f hf_inj.injOn hf_inj.injOn (fun u _ v _ => ?_)
    simp only [hf, productChar, CRTBridge.productChar₂, mul_zero,
      AddChar.map_zero_eq_one, mul_one]
    ring
  have hcop : Nat.Coprime a (b ^ 2 * b ^ 0) := by
    simpa using ((Nat.coprime_primes ha hb).mpr hab).pow_right 2
  have hN' : ¬ a ∣ (X.image f).card := by
    rw [Finset.card_image_of_injective _ hf_inj]
    exact hN
  obtain ⟨hs_proj, -, -, hinjX, hinjY⟩ :=
    FiberSaturation.spectator_delete_third (p := b) (q := b) (r := a)
      (a := 2) (b := 0) ha ha2 hcop 2 hs_f hN'
  -- 投影像 = (x.2, 0, 0) 形；snd 投影在两岸单射
  have himg : ∀ Z : Finset (ZMod (a ^ 2) × ZMod (b ^ 2)),
      (Z.image f).image FiberSaturation.projThird
        = Z.image (fun x => ((x.2, 0, 0) : CRTBox.Crt b b a 2 0 0)) := by
    intro Z
    rw [Finset.image_image]
    rfl
  rw [himg X, himg Y] at hs_proj
  have hinjX_snd : Set.InjOn
      (fun x : ZMod (a ^ 2) × ZMod (b ^ 2) => x.2)
      (↑X : Set (ZMod (a ^ 2) × ZMod (b ^ 2))) := by
    intro u hu v hv huv
    apply hf_inj
    apply hinjX (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
    show FiberSaturation.projThird (f u)
        = FiberSaturation.projThird (f v)
    show (u.2, 0, 0) = (v.2, 0, 0)
    exact Prod.ext huv (Prod.ext rfl rfl)
  -- 轮换投影对到第三轴：(0,0,x.2)
  have hs_rot := FiberSaturation.spectralPair_rotate hs_proj
  have himg_rot : ∀ Z : Finset (ZMod (a ^ 2) × ZMod (b ^ 2)),
      (Z.image (fun x => ((x.2, 0, 0) :
          CRTBox.Crt b b a 2 0 0))).image
          (FiberSaturation.axisRotate b b a 2 0 0)
        = Z.image (fun x => ((0, 0, x.2) :
            CRTBox.Crt b a b 0 0 2)) := by
    intro Z
    rw [Finset.image_image]
    rfl
  rw [himg_rot X, himg_rot Y] at hs_rot
  have hne_snd : y.2 ≠ z.2 := by
    intro h
    rw [h, sub_self] at hkord
    have : addOrderOf (0 : ZMod (b ^ 2)) = 1 := addOrderOf_zero
    rw [this] at hkord
    have hb1 : b ^ k ≥ b := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ k := Nat.pow_le_pow_right hb.pos hk1
    have hb2 := hb.two_le
    omega
  have hmark : PureMark
      (X.image (fun x => ((0, 0, x.2) : CRTBox.Crt b a b 0 0 2))) k :=
    pureMark_of_same_H hb hs_rot.symm
      (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
      (by
        intro h
        apply hne_snd
        exact congrArg (fun w : CRTBox.Crt b a b 0 0 2 => w.2.2) h)
      rfl rfl hk1 hk2 hkord
  rw [PureMark, Finset.sum_image] at hmark
  · exact hmark
  · intro u hu v hv huv
    apply hinjX_snd hu hv
    exact congrArg (fun w : CRTBox.Crt b a b 0 0 2 => w.2.2) huv

/-- 奇旁观者（`q` 轴删除）⇒ support。 -/
theorem support₂_of_spectator_fst
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqr : q ≠ r) (hq2 : q ≠ 2)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) (hN : ¬ q ∣ X₀.card) :
    BranchCover.Support₂ s Y₀ X₀ := by
  classical
  rw [BranchCover.Support₂, CRTBox.support_iff]
  intro y hy z hz hne
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
  have hne₀ : y₀ ≠ z₀ := fun h => hne (by rw [h])
  by_cases hreq : y₀.2 = z₀.2
  · have hqne : y₀.1 ≠ z₀.1 := by
      intro h
      exact hne₀ (Prod.ext h hreq)
    obtain ⟨k, hk1, hk2, hkord⟩ :=
      TwoPrimeV7.exists_order_pow_of_ne hq hqne
    refine ⟨0, k, hk1, by simpa [CRTBox.axes] using hk2, ?_, ?_⟩
    · show addOrderOf (y₀.1 - z₀.1) = q ^ k
      exact hkord
    · rw [TwoPrimeV7.pureZero_axis_zero_iff]
      have hs_embed : IsSpectralPair (Y₀.image (embed22 s))
          (X₀.image (embed22 s)) :=
        (TwoPrimeV7.spectralPair_embed_zero₂ hpair).symm
      have hs_rot := FiberSaturation.spectralPair_rotate hs_embed
      refine pureMark_of_same_H hq hs_rot
        (Finset.mem_image.mpr ⟨embed22 s y₀,
          Finset.mem_image.mpr ⟨y₀, hy₀, rfl⟩, rfl⟩)
        (Finset.mem_image.mpr ⟨embed22 s z₀,
          Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩, rfl⟩)
        ?_ ?_ ?_ hk1 hk2 ?_
      · intro h
        apply hne₀
        have h2 : y₀.2 = z₀.2 := hreq
        have h1 : y₀.1 = z₀.1 :=
          congrArg (fun w : CRTBox.Crt r s q 2 0 2 => w.2.2) h
        exact Prod.ext h1 h2
      · show y₀.2 = z₀.2
        exact hreq
      · rfl
      · show addOrderOf (y₀.1 - z₀.1) = q ^ k
        exact hkord
  · obtain ⟨k, hk1, hk2, hkord⟩ :=
      TwoPrimeV7.exists_order_pow_of_ne hr hreq
    refine ⟨1, k, hk1, by simpa [CRTBox.axes] using hk2, ?_, ?_⟩
    · show addOrderOf (y₀.2 - z₀.2) = r ^ k
      exact hkord
    · exact pureZero_embed22_axis_one.mpr
        (pureZero_snd_of_spectator hq hr hqr hq2 hpair hN hy₀ hz₀
          hk1 hk2 hkord)

/-- 奇旁观者（`r` 轴删除）⇒ support（镜像）。 -/
theorem support₂_of_spectator_snd
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqr : q ≠ r) (hr2 : r ≠ 2)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) (hN : ¬ r ∣ X₀.card) :
    BranchCover.Support₂ s Y₀ X₀ := by
  classical
  rw [BranchCover.Support₂, CRTBox.support_iff]
  intro y hy z hz hne
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
  have hne₀ : y₀ ≠ z₀ := fun h => hne (by rw [h])
  by_cases hqeq : y₀.1 = z₀.1
  · have hrne : y₀.2 ≠ z₀.2 := by
      intro h
      exact hne₀ (Prod.ext hqeq h)
    obtain ⟨k, hk1, hk2, hkord⟩ :=
      TwoPrimeV7.exists_order_pow_of_ne hr hrne
    refine ⟨1, k, hk1, by simpa [CRTBox.axes] using hk2, ?_, ?_⟩
    · show addOrderOf (y₀.2 - z₀.2) = r ^ k
      exact hkord
    · rw [TwoPrimeV7.pureZero_axis_one_iff]
      have hs_embed : IsSpectralPair (Y₀.image (embed22 s))
          (X₀.image (embed22 s)) :=
        (TwoPrimeV7.spectralPair_embed_zero₂ hpair).symm
      have hs_swap := FiberSaturation.spectralPair_swap23 hs_embed
      refine pureMark_of_same_H hr hs_swap
        (Finset.mem_image.mpr ⟨embed22 s y₀,
          Finset.mem_image.mpr ⟨y₀, hy₀, rfl⟩, rfl⟩)
        (Finset.mem_image.mpr ⟨embed22 s z₀,
          Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩, rfl⟩)
        ?_ ?_ ?_ hk1 hk2 ?_
      · intro h
        apply hne₀
        have h2 : y₀.2 = z₀.2 :=
          congrArg (fun w : CRTBox.Crt q s r 2 0 2 => w.2.2) h
        exact Prod.ext hqeq h2
      · show y₀.1 = z₀.1
        exact hqeq
      · rfl
      · show addOrderOf (y₀.2 - z₀.2) = r ^ k
        exact hkord
  · obtain ⟨k, hk1, hk2, hkord⟩ :=
      TwoPrimeV7.exists_order_pow_of_ne hq hqeq
    refine ⟨0, k, hk1, by simpa [CRTBox.axes] using hk2, ?_, ?_⟩
    · show addOrderOf (y₀.1 - z₀.1) = q ^ k
      exact hkord
    · -- q 纯零点：交换两轴后用奇旁观者纯标记
      apply pureZero_embed22_axis_zero.mpr
      have h := pureZero_snd_of_spectator hr hq (Ne.symm hqr) hr2
        (TwoPrime.spectralPair₂_swap hpair)
        (by
          rw [Finset.card_image_of_injective _
            (TwoPrime.swap₂ q r 2 2).injective]
          exact hN)
        (Finset.mem_image.mpr ⟨y₀, hy₀, rfl⟩)
        (Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩) hk1 hk2 hkord
      rw [Finset.sum_image
        (TwoPrime.swap₂ q r 2 2).injective.injOn] at h
      exact h

/-! ## 3. 两素数 canonical：收缩到核心情形

核心情形 = Song–Wang 核心整除条件 + 两大点数下界皆失败 +
两轴纯表皆不满。其余情形（大点数 / 纯表全满 / 奇旁观者）
已在 §2 无条件经 support + 数字补集闭合，且判定只依赖固定岸
`X₀`，故共同补集的选取不依赖伙伴。 -/

/-- **两素数 canonical 核心供给（未证）**：原供给
`TwoPrimeCanonicalSupply22` 限制到核心情形。 -/
def TwoPrimeCanonicalCore22 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)), X₀.Nonempty →
      ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
        (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
      X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
      ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
      ∃ C₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2)),
        ∀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
          IsSpectralPair₂₂ X₀ Y₀ → TilesWith Y₀ C₀

/-- 核心供给是原供给的限制（必要面：收缩不多不少地保留核心）。 -/
theorem twoPrimeCanonicalCore22_of_canonical
    (hcanon : TwoPrimeCanonicalSupply22 q r) :
    TwoPrimeCanonicalCore22 q r :=
  fun hq hr hqr X₀ hX₀ _ _ _ _ _ => hcanon hq hr hqr X₀ hX₀

/-- **canonical 收缩**：核心供给 ⇒ 完整
`TwoPrimeCanonicalSupply22`。非核心固定岸的共同补集取数字补集，
一切伙伴经 §2 的 support 子情形被它铺砌。 -/
theorem twoPrimeCanonicalSupply22_of_core
    (hcore : TwoPrimeCanonicalCore22 q r) :
    TwoPrimeCanonicalSupply22 q r := by
  classical
  intro hq hr hqr X₀ hX₀
  by_cases hdiv : (q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
      (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)
  · by_cases hle1 : X₀.card ≤ q ^ 2 * r
    · by_cases hle2 : X₀.card ≤ r ^ 2 * q
      · by_cases hfullQ : FullTableQ22 X₀
        · -- q 纯表全满：数字补集
          obtain ⟨s, hsge, hsprime⟩ :=
            Nat.exists_infinite_primes (q + r + 1)
          haveI : NeZero s := ⟨hsprime.ne_zero⟩
          refine ⟨digitComplement22 s X₀, fun Y₀ hpair => ?_⟩
          exact tilesWith_digitComplement22_of_support₂ hq hr hsprime
            hqr (by omega) (by omega) hX₀ hpair
            (support₂_of_fullTableQ22 hq hr hsprime hpair hfullQ)
        · by_cases hfullR : FullTableR22 X₀
          · obtain ⟨s, hsge, hsprime⟩ :=
              Nat.exists_infinite_primes (q + r + 1)
            haveI : NeZero s := ⟨hsprime.ne_zero⟩
            refine ⟨digitComplement22 s X₀, fun Y₀ hpair => ?_⟩
            exact tilesWith_digitComplement22_of_support₂ hq hr
              hsprime hqr (by omega) (by omega) hX₀ hpair
              (support₂_of_fullTableR22 hq hr hsprime hpair hfullR)
          · exact hcore hq hr hqr X₀ hX₀ hdiv hle1 hle2 hfullQ hfullR
      · -- 大点数 N > r²q
        obtain ⟨s, hsge, hsprime⟩ :=
          Nat.exists_infinite_primes (q + r + 1)
        haveI : NeZero s := ⟨hsprime.ne_zero⟩
        refine ⟨digitComplement22 s X₀, fun Y₀ hpair => ?_⟩
        exact tilesWith_digitComplement22_of_support₂ hq hr hsprime
          hqr (by omega) (by omega) hX₀ hpair
          (support₂_of_card_gt_q hq hr hsprime hpair
            (Nat.lt_of_not_le hle2))
    · -- 大点数 N > q²r
      obtain ⟨s, hsge, hsprime⟩ :=
        Nat.exists_infinite_primes (q + r + 1)
      haveI : NeZero s := ⟨hsprime.ne_zero⟩
      refine ⟨digitComplement22 s X₀, fun Y₀ hpair => ?_⟩
      exact tilesWith_digitComplement22_of_support₂ hq hr hsprime
        hqr (by omega) (by omega) hX₀ hpair
        (support₂_of_card_gt_r hq hr hsprime hpair
          (Nat.lt_of_not_le hle1))
  · -- 非核心整除 ⇒ 奇旁观者存在
    obtain ⟨s, hsge, hsprime⟩ :=
      Nat.exists_infinite_primes (q + r + 1)
    haveI : NeZero s := ⟨hsprime.ne_zero⟩
    refine ⟨digitComplement22 s X₀, fun Y₀ hpair => ?_⟩
    by_cases hspec_q : q ≠ 2 ∧ ¬ q ∣ X₀.card
    · exact tilesWith_digitComplement22_of_support₂ hq hr hsprime
        hqr (by omega) (by omega) hX₀ hpair
        (support₂_of_spectator_fst hq hr hsprime hqr hspec_q.1 hpair
          hspec_q.2)
    · have hspec_r : r ≠ 2 ∧ ¬ r ∣ X₀.card := by
        by_contra hcon
        apply hdiv
        by_cases hq2 : q = 2
        · have hr2 : r ≠ 2 := fun h => hqr (by rw [hq2, h])
          have hrN : r ∣ X₀.card := by
            by_contra hnr
            exact hcon ⟨hr2, hnr⟩
          exact Or.inr (Or.inl ⟨hq2, hrN⟩)
        · by_cases hr2 : r = 2
          · have hqN : q ∣ X₀.card := by
              by_contra hnq
              exact hspec_q ⟨hq2, hnq⟩
            exact Or.inr (Or.inr ⟨hr2, hqN⟩)
          · have hqN : q ∣ X₀.card := by
              by_contra hnq
              exact hspec_q ⟨hq2, hnq⟩
            have hrN : r ∣ X₀.card := by
              by_contra hnr
              exact hcon ⟨hr2, hnr⟩
            exact Or.inl ⟨hq2, hr2, hqN, hrN⟩
      exact tilesWith_digitComplement22_of_support₂ hq hr hsprime
        hqr (by omega) (by omega) hX₀ hpair
        (support₂_of_spectator_snd hq hr hsprime hqr hspec_r.1 hpair
          hspec_r.2)

/-- **核心 support 供给（未证，充分条件）**：核心情形下伙伴满足
support（Song–Wang support 缺口在 (2,2) 核心情形的一方向；
207 §B 的混合零覆盖内容）。 -/
def SupportCore22 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        BranchCover.Support₂ s Y₀ X₀

/-- 核心 support ⇒ 核心 canonical（数字补集只依赖固定岸）。 -/
theorem twoPrimeCanonicalCore22_of_supportCore
    (hsup : SupportCore22 q r) :
    TwoPrimeCanonicalCore22 q r := by
  classical
  intro hq hr hqr X₀ hX₀ hdiv hle1 hle2 _ _
  obtain ⟨s, hsge, hsprime⟩ := Nat.exists_infinite_primes (q + r + 1)
  haveI : NeZero s := ⟨hsprime.ne_zero⟩
  refine ⟨digitComplement22 s X₀, fun Y₀ hpair => ?_⟩
  exact tilesWith_digitComplement22_of_support₂ hq hr hsprime hqr
    (by omega) (by omega) hX₀ hpair
    (hsup hq hr hqr s hsprime (by omega) (by omega) X₀ Y₀ hX₀ hpair
      hdiv hle1 hle2)

/-- 核心 support ⇒ 完整 canonical 供给。 -/
theorem twoPrimeCanonicalSupply22_of_supportCore
    (hsup : SupportCore22 q r) :
    TwoPrimeCanonicalSupply22 q r :=
  twoPrimeCanonicalSupply22_of_core
    (twoPrimeCanonicalCore22_of_supportCore hsup)

/-! ## 4. 奇 / 二元剩余：纯表全满与双大点数子情形收缩

`Red q r t` 经 `redToG` 即 `Crt q r t 2 2 1`。固定岸
r/t 两轴纯表全满（`FullAxisOne/Two`）时 support 成立
（`support_of_fullAxisOne_axisTwo`：r/t 差由全满表分离，
q 差由同 H 比较分离），数字补集给出共同补集。双大点数
`N > q²rt ∧ N > q²r²` 迫使两轴纯表全满。 -/

/-- `Red` 数字补集：只依赖固定岸 `X'` 的纯标记表。 -/
def digitComplementRed (X' : Finset (Red q r t)) : Set (Red q r t) :=
  redToG ⁻¹' digitComplement (X'.image redToG)

/-- 固定岸 r/t 两轴纯表全满。 -/
def FullTablesRed (X' : Finset (Red q r t)) : Prop :=
  TwoPrimeV7.FullAxisOne (X'.image redToG) ∧
    TwoPrimeV7.FullAxisTwo (X'.image redToG)

/-- support（`redToG` 像）⇒ `Red` 数字补集铺砌伙伴。 -/
theorem tilesWith_digitComplementRed_of_support
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    {X' Y' : Finset (Red q r t)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y')
    (hsup : CRTBox.Support (Y'.image redToG) (X'.image redToG)) :
    TilesWith Y' (digitComplementRed X') := by
  classical
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  have hcard : (Y'.image redToG).card = (X'.image redToG).card := by
    rw [Finset.card_image_of_injective _ redToG.injective,
      Finset.card_image_of_injective _ redToG.injective, ← hs.card_eq]
  refine tilesWith_preimage redToG (fun a b => redToG.map_add a b)
    (fun a b => redToG.map_sub a b) redToG.injective.injOn ?_
  exact tilesWith_digitComplement_of_support hq hr ht hqr hqt hrt
    (hY'.image _) hcard hsup

/-- 固定岸纯表全满 ⇒ support ⇒ 数字补集铺砌一切伙伴。 -/
theorem tilesWith_digitComplementRed_of_fullTables
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    {X' Y' : Finset (Red q r t)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y') (hfull : FullTablesRed X') :
    TilesWith Y' (digitComplementRed X') := by
  refine tilesWith_digitComplementRed_of_support hq hr ht hqr hqt hrt
    hX' hs ?_
  exact TwoPrimeV7.support_of_fullAxisOne_axisTwo hq hr ht
    (spectralPair_image_redToG hs).symm hfull.1 hfull.2

/-- 双大点数 ⇒ 固定岸纯表全满。 -/
theorem fullTablesRed_of_card_gt
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    {X' Y' : Finset (Red q r t)} (hs : IsSpectralPair X' Y')
    (hN1 : q ^ 2 * r * t < X'.card) (hN2 : q ^ 2 * r ^ 2 < X'.card) :
    FullTablesRed X' := by
  have hs_img : IsSpectralPair (Y'.image redToG) (X'.image redToG) :=
    (spectralPair_image_redToG hs).symm
  have hcardY : (Y'.image redToG).card = X'.card := by
    rw [Finset.card_image_of_injective _ redToG.injective, ← hs.card_eq]
  constructor
  · refine TwoPrimeV7.fullAxisOne_of_card_gt hr (by norm_num) hs_img ?_
    rw [hcardY]
    have : q ^ 2 * t ^ 1 * r ^ (2 - 1) = q ^ 2 * r * t := by ring
    rw [this]
    exact hN1
  · refine TwoPrimeV7.fullAxisTwo_of_card_gt ht (by norm_num) hs_img ?_
    rw [hcardY]
    have : q ^ 2 * r ^ 2 * t ^ (1 - 1) = q ^ 2 * r ^ 2 := by simp
    rw [this]
    exact hN2

/-- **奇剩余核心供给（未证）**：`OddRemainingSupply'` 多排除
固定岸纯表全满与双大点数。 -/
def OddRemainingCore' (q r t : ℕ) [NeZero q] [NeZero r] [NeZero t] :
    Prop :=
  q.Prime → r.Prime → t.Prime → t ≠ 2 → q ≠ r → t ≠ q → t ≠ r →
    ∀ X' : Finset (Red q r t), X'.Nonempty →
      t ∣ X'.card → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r t) →
      ¬ FullTablesRed X' →
      ¬ (q ^ 2 * r * t < X'.card ∧ q ^ 2 * r ^ 2 < X'.card) →
      ∃ C' : Set (Red q r t),
        ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
          TilesWith Y' C'

/-- 奇剩余收缩：核心供给 ⇒ `OddRemainingSupply'`。 -/
theorem oddRemainingSupply'_of_core
    (hcore : OddRemainingCore' q r t) :
    OddRemainingSupply' q r t := by
  classical
  intro hq hr ht ht2 hqr htq htr X' hX' htN hsat hfull_card
  by_cases hfull : FullTablesRed X'
  · refine ⟨digitComplementRed X', fun Y' hs => ?_⟩
    exact tilesWith_digitComplementRed_of_fullTables hq hr ht hqr
      (Ne.symm htq) (Ne.symm htr) hX' hs hfull
  · by_cases hlarge : q ^ 2 * r * t < X'.card ∧
        q ^ 2 * r ^ 2 < X'.card
    · refine ⟨digitComplementRed X', fun Y' hs => ?_⟩
      exact tilesWith_digitComplementRed_of_fullTables hq hr ht hqr
        (Ne.symm htq) (Ne.symm htr) hX' hs
        (fullTablesRed_of_card_gt hq hr ht hs hlarge.1 hlarge.2)
    · exact hcore hq hr ht ht2 hqr htq htr X' hX' htN hsat
        hfull_card hfull hlarge

/-- 奇核心是奇剩余的限制（必要面）。 -/
theorem oddRemainingCore'_of_oddRemaining
    (hrem : OddRemainingSupply' q r t) :
    OddRemainingCore' q r t :=
  fun hq hr ht ht2 hqr htq htr X' hX' htN hsat hfull_card _ _ =>
    hrem hq hr ht ht2 hqr htq htr X' hX' htN hsat hfull_card

/-- **二元剩余核心供给（未证）**：`BinaryRemainingSupply'` 多排除
双大点数与双岸纯表全满。 -/
def BinaryRemainingCore' (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    ∀ X' Y' : Finset (Red q r 2), X'.Nonempty →
      IsSpectralPair X' Y' →
      X'.card ≠ 1 → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r 2) →
      ¬ (q ^ 2 * r * 2 < X'.card ∧ q ^ 2 * r ^ 2 < X'.card) →
      ¬ (FullTablesRed X' ∧ FullTablesRed Y') →
      TilesG X' ∧ TilesG Y'

/-- 二元剩余收缩：核心供给 ⇒ `BinaryRemainingSupply'`。
双大点数时两岸纯表皆全满，数字补集双向铺砌；
双岸纯表全满同理。 -/
theorem binaryRemainingSupply'_of_core
    (hcore : BinaryRemainingCore' q r) :
    BinaryRemainingSupply' q r := by
  classical
  intro hq hr hq2 hr2 hqr X' Y' hX' hs h1 hsat hfull_card
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  by_cases hlarge : q ^ 2 * r * 2 < X'.card ∧
      q ^ 2 * r ^ 2 < X'.card
  · have hfullX : FullTablesRed X' :=
      fullTablesRed_of_card_gt hq hr Nat.prime_two hs hlarge.1 hlarge.2
    have hcardY : Y'.card = X'.card := hs.card_eq.symm
    have hfullY : FullTablesRed Y' :=
      fullTablesRed_of_card_gt hq hr Nat.prime_two hs.symm
        (hcardY ▸ hlarge.1) (hcardY ▸ hlarge.2)
    exact ⟨⟨digitComplementRed Y',
        tilesWith_digitComplementRed_of_fullTables hq hr
          Nat.prime_two hqr hq2 hr2 hY' hs.symm
          hfullY⟩,
      ⟨digitComplementRed X',
        tilesWith_digitComplementRed_of_fullTables hq hr
          Nat.prime_two hqr hq2 hr2 hX' hs
          hfullX⟩⟩
  · by_cases hfull : FullTablesRed X' ∧ FullTablesRed Y'
    · exact ⟨⟨digitComplementRed Y',
          tilesWith_digitComplementRed_of_fullTables hq hr
            Nat.prime_two hqr hq2 hr2 hY' hs.symm
            hfull.2⟩,
        ⟨digitComplementRed X',
          tilesWith_digitComplementRed_of_fullTables hq hr
            Nat.prime_two hqr hq2 hr2 hX' hs
            hfull.1⟩⟩
    · exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hsat hfull_card
        hlarge hfull

/-- 二元核心是二元剩余的限制（必要面）。 -/
theorem binaryRemainingCore'_of_binaryRemaining
    (hrem : BinaryRemainingSupply' q r) :
    BinaryRemainingCore' q r :=
  fun hq hr hq2 hr2 hqr X' Y' hX' hs h1 hsat hfull_card _ _ =>
    hrem hq hr hq2 hr2 hqr X' Y' hX' hs h1 hsat hfull_card

/-! ## 5. 含 2 真调用例 -/

/-- 例一（canonical 含 2，`(q,r)=(2,5)`）：核心收缩与
support 核心入口真调用；大点数 `N > 100` 时共同补集无条件。 -/
theorem example_canonical_25 :
    (TwoPrimeCanonicalCore22 2 5 → TwoPrimeCanonicalSupply22 2 5) ∧
    (SupportCore22 2 5 → TwoPrimeCanonicalSupply22 2 5) ∧
    (∀ X₀ Y₀ : Finset (ZMod (2 ^ 2) × ZMod (5 ^ 2)),
      X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ → 100 < X₀.card →
      TilesWith Y₀ (digitComplement22 3 X₀)) :=
  ⟨twoPrimeCanonicalSupply22_of_core,
    twoPrimeCanonicalSupply22_of_supportCore,
    fun X₀ Y₀ hX₀ hpair hN =>
      tilesWith_digitComplement22_of_support₂ (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hX₀ hpair
        (support₂_of_card_gt_r (by decide) (by decide) (by decide)
          hpair (by omega))⟩

/-- 例二（奇含 2，`(q,r,t)=(2,5,3)`）：奇剩余收缩真调用。 -/
theorem example_odd_253 :
    OddRemainingCore' 2 5 3 → OddRemainingSupply' 2 5 3 :=
  oddRemainingSupply'_of_core

/-- 例三（二元，`(q,r)=(3,5)`）：二元剩余收缩真调用；
双大点数 `N > 450` 时双岸铺砌无条件（经数字补集）。 -/
theorem example_binary_35 :
    (BinaryRemainingCore' 3 5 → BinaryRemainingSupply' 3 5) ∧
    (∀ X' Y' : Finset (Red 3 5 2), X'.Nonempty →
      IsSpectralPair X' Y' → 450 < X'.card →
      TilesG X' ∧ TilesG Y') := by
  refine ⟨binaryRemainingSupply'_of_core, fun X' Y' hX' hs hN => ?_⟩
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  have hlarge1 : 3 ^ 2 * 5 * 2 < X'.card := by omega
  have hlarge2 : 3 ^ 2 * 5 ^ 2 < X'.card := by omega
  have hfullX : FullTablesRed X' :=
    fullTablesRed_of_card_gt (by decide) (by decide) Nat.prime_two hs
      hlarge1 hlarge2
  have hcardY : Y'.card = X'.card := hs.card_eq.symm
  have hfullY : FullTablesRed Y' :=
    fullTablesRed_of_card_gt (by decide) (by decide) Nat.prime_two
      hs.symm (hcardY ▸ hlarge1) (hcardY ▸ hlarge2)
  exact ⟨⟨digitComplementRed Y',
      tilesWith_digitComplementRed_of_fullTables (by decide)
        (by decide) Nat.prime_two (by decide) (by decide) (by decide)
        hY' hs.symm hfullY⟩,
    ⟨digitComplementRed X',
      tilesWith_digitComplementRed_of_fullTables (by decide)
        (by decide) Nat.prime_two (by decide) (by decide) (by decide)
        hX' hs hfullX⟩⟩

/-! ## 验收：签名与公理 -/

#check @digitComplement
#check @tilesWith_digitComplement_of_support
#check @digitComplement22
#check @tilesWith_digitComplement22_of_support₂
#check @support₂_of_fullTableQ22
#check @support₂_of_fullTableR22
#check @support₂_of_card_gt_q
#check @support₂_of_card_gt_r
#check @pureZero_snd_of_spectator
#check @support₂_of_spectator_fst
#check @support₂_of_spectator_snd
#check @TwoPrimeCanonicalCore22
#check @twoPrimeCanonicalSupply22_of_core
#check @SupportCore22
#check @twoPrimeCanonicalSupply22_of_supportCore
#check @digitComplementRed
#check @FullTablesRed
#check @tilesWith_digitComplementRed_of_fullTables
#check @fullTablesRed_of_card_gt
#check @OddRemainingCore'
#check @oddRemainingSupply'_of_core
#check @BinaryRemainingCore'
#check @binaryRemainingSupply'_of_core
#check @example_canonical_25
#check @example_odd_253
#check @example_binary_35

#print axioms tilesWith_digitComplement_of_support
#print axioms tilesWith_digitComplement22_of_support₂
#print axioms support₂_of_fullTableQ22
#print axioms support₂_of_spectator_fst
#print axioms support₂_of_spectator_snd
#print axioms pureZero_snd_of_spectator
#print axioms twoPrimeCanonicalSupply22_of_core
#print axioms twoPrimeCanonicalSupply22_of_supportCore
#print axioms tilesWith_digitComplementRed_of_fullTables
#print axioms fullTablesRed_of_card_gt
#print axioms oddRemainingSupply'_of_core
#print axioms binaryRemainingSupply'_of_core
#print axioms example_canonical_25
#print axioms example_odd_253
#print axioms example_binary_35

end PaqBRC.SquareBatch5B
