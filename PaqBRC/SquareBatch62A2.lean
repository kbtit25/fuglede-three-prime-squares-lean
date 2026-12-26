module

public import PaqBRC.SquareBatch61A2
public import PaqBRC.SquareBatch61A1
public import PaqBRC.SquareBatch55A

@[expose] public section

/-!
# 三平方 batch62 项 62A2：Bell 10.13/10.14 aperiodic scope、
# aperiodic `3p/6p`、binary `qr/2qr`（genuine aperiodic nonempty partners）

派单：batch62（`89ce6ff`）A2，基线 batch61 `31288aa`。
`hmark` blanket 已证假（61A2 子群岸反例），本文件只做
genuine aperiodic + 非空真实伙伴支，不引入 unqualified
marking 输入；剩余输入逐项登记在各组装定理的假设里，
不新造 supply Prop、不改原签名。

## 本文件真证内容

1. **抽象周期子群切片回提**（§1）：三轴群中固定岸 `S`
   在子群 `H` 下不变、横截商岸 `D`（`|S| = |H|·|D|`）
   有全族共补集 ⇒ `S` 有全族共补集。伙伴按消去子群
   `annSubgroup62 H` 的商切片，每片与 `D` 成真谱对
   （Gram 因子 `|H|` + 正交计数），补集取
   `C₀ ∩ annSubgroup62 H`。周期元形
   `exists_common_of_period_elem62`（`H = zmultiples t`）。
   这统一了 61A2 的二/三阶坐标切片，并使商岸留在
   同一环境（不再需要 `embedShore` 商环境证书输入）。
2. **Odd23 `3p/6p` 周期支核销**（§2）：`(0,3,0)` 周期
   `3p` 岸商岸基数 `p`、`6p` 岸商岸基数 `2p`，皆非残余
   基数（55A）⇒ 共补集无条件。`3p` 剩余恰
   `¬(0,3,0)` 周期且非全纤维；`6p` 剩余恰
   `¬(0,3,0)` 周期且非全纤维（全纤维经 §1 切片 +
   六点组装，商岸证书输入消去）。
3. **六点 aperiodic 本体收缩**（§3）：`p ≠ 5`、两岸
   primitive、真谱对 ⇒ 固定岸周期（61A1
   `bell_10_11_red23_61`，平移归一化后真消费）。故
   aperiodic 六点岸有真实伙伴时，标记输入只需在
   `p = 5 ∨ 固定岸非 primitive ∨ 伙伴非 primitive`
   时供给——primitive aperiodic 支无伙伴、空真核销，
   不再把标记假设在一切 aperiodic 岸上。
4. **BinaryClose `qr/2qr` 周期支核销**（§4）：周期元
   `(q,0,0)/(0,r,0)/(q,r,0)`（`qr` 与 `2qr`）、
   `(q,0,1)/(0,r,1)/(q,r,1)`（`2qr`）的商岸基数
   `r/q/1/2` 等非残余 ⇒ 共补集无条件；`2qr` 的
   `(0,0,1)` 周期经 §1 切片化归 `qr` 本体（商岸留在
   `Red q r 2`）。剩余恰无上述周期（genuine aperiodic）
   的 `qr/2qr` 本体，以显式输入登记。

顶层双向仍条件，不标过 Lean；不恢复已证假
`CertificateSupplyOdd23/BinaryClose`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch62A2

open Finset
open PaqBRC.SquareMissing

/-! ## §1 抽象周期子群切片回提 -/

section PeriodSubgroup

variable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]

/-- 消去子群（子群形）：与 `H` 中每元配对为 1 的频率。
13C `annFin H` 的子群版。 -/
def annSubgroup62 (H : AddSubgroup (ZMod m × ZMod n × ZMod k)) :
    AddSubgroup (ZMod m × ZMod n × ZMod k) where
  carrier := {d | ∀ h ∈ H, productChar h d = 1}
  add_mem' := by
    intro a b ha hb h hh
    rw [SquareBatch13C.productChar_add_right, ha h hh, hb h hh,
      mul_one]
  zero_mem' := by
    intro h _
    exact SquareBatch13C.productChar_zero_right h
  neg_mem' := by
    intro a ha h hh
    have hprod : productChar h a * productChar h (-a) = 1 := by
      rw [← SquareBatch13C.productChar_add_right, add_neg_cancel,
        SquareBatch13C.productChar_zero_right]
    rw [ha h hh, one_mul] at hprod
    exact hprod

theorem mem_annSubgroup62 {H : AddSubgroup (ZMod m × ZMod n × ZMod k)}
    {d : ZMod m × ZMod n × ZMod k} :
    d ∈ annSubgroup62 H ↔ ∀ h ∈ H, productChar h d = 1 :=
  Iff.rfl

/-- `|annSubgroup62 H| = |annFin H|`（13C 基数恒等式的子群形）。 -/
theorem card_annSubgroup62 (H : AddSubgroup (ZMod m × ZMod n × ZMod k)) :
    Nat.card (annSubgroup62 H) = (SquareBatch13C.annFin H).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext d
  simp [SquareBatch13C.mem_annFin, mem_annSubgroup62]

/-- **横截商岸存在 + 基数 + Gram 因子**：`S` 在 `H` 下不变
⇒ 存在横截 `D ⊆ S`（每 `H`-陪集恰一元），
`|S| = |H|·|D|`，且频率差消去 `H` 时
`gram S = |H| · gram D`。 -/
theorem exists_transversal62
    {H : AddSubgroup (ZMod m × ZMod n × ZMod k)}
    {S : Finset (ZMod m × ZMod n × ZMod k)}
    (hper : ∀ x ∈ S, ∀ h ∈ H, x + h ∈ S) :
    ∃ D ⊆ S, (∀ x ∈ S, ∃! d ∈ D, x - d ∈ H) ∧
      S.card = Nat.card H * D.card ∧
      ∀ y z : ZMod m × ZMod n × ZMod k,
        (∀ h ∈ H, productChar h (z - y) = 1) →
        Selector.gram productChar S y z =
          (Nat.card H : ℂ) * Selector.gram productChar D y z := by
  classical
  set π := QuotientAddGroup.mk' H with hπdef
  set T : Finset ((ZMod m × ZMod n × ZMod k) ⧸ H) := S.image π with hTdef
  have hchoose : ∀ q : T, ∃ x, x ∈ S ∧ π x = q.val := by
    intro q
    obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp q.property
    exact ⟨x, hx, hxq⟩
  choose σ hσS hσπ using hchoose
  set D : Finset (ZMod m × ZMod n × ZMod k) :=
    Finset.univ.image (fun q : T => σ q) with hDdef
  have hσinj : Function.Injective σ := by
    intro q q' hqq
    apply Subtype.ext
    rw [← hσπ q, ← hσπ q', hqq]
  have hDsub : D ⊆ S := by
    intro d hd
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hd
    exact hσS q
  have htrans : ∀ x ∈ S, ∃! d ∈ D, x - d ∈ H := by
    intro x hx
    set q : T := ⟨π x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩ with hqdef
    refine ⟨σ q, ⟨Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩,
      ?_⟩, ?_⟩
    · have hπeq : π (x - σ q) = 0 := by
        rw [map_sub, hσπ q]
        exact sub_self _
      exact (QuotientAddGroup.eq_zero_iff _).mp hπeq
    · intro d' hd'
      obtain ⟨hd'D, hd'H⟩ := hd'
      obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hd'D
      have hπeq : π (σ q') = π x := by
        have h0 : π (x - σ q') = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr hd'H
        rw [map_sub, sub_eq_zero] at h0
        exact h0.symm
      have hq' : q' = q := by
        apply Subtype.ext
        rw [← hσπ q']
        exact hπeq
      rw [hq']
  -- 块分解 S = ⊔_{d∈D} (d + H)
  set block : (ZMod m × ZMod n × ZMod k) →
      Finset (ZMod m × ZMod n × ZMod k) :=
    fun d => Finset.univ.image (fun h : H => d + h.val) with hblockdef
  have hblock_card : ∀ d, (block d).card = Nat.card H := by
    intro d
    rw [hblockdef]
    simp only []
    rw [Finset.card_image_of_injective _
      (fun a b hab => Subtype.ext (add_left_cancel hab)),
      Finset.card_univ, Nat.card_eq_fintype_card]
  have hblock_sub : ∀ d ∈ D, block d ⊆ S := by
    intro d hd x hx
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hx
    exact hper d (hDsub hd) h.val h.property
  have hSeq : S = D.biUnion block := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · intro hx
      obtain ⟨d, ⟨hd, hdH⟩, -⟩ := htrans x hx
      refine ⟨d, hd, ?_⟩
      rw [hblockdef]
      simp only []
      exact Finset.mem_image.mpr
        ⟨⟨x - d, hdH⟩, Finset.mem_univ _, by
          show d + (x - d) = x
          rw [add_sub_cancel]⟩
    · rintro ⟨d, hd, hx⟩
      exact hblock_sub d hd hx
  have hdisj : ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' →
      Disjoint (block d) (block d') := by
    intro d hd d' hd' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨h, -, hxh⟩ := Finset.mem_image.mp hx
    obtain ⟨h', -, hxh'⟩ := Finset.mem_image.mp hx'
    have hxS : x ∈ S := hblock_sub d hd hx
    obtain ⟨d₀, -, huniq⟩ := htrans x hxS
    have hd_eq : d = d₀ := by
      apply huniq d ⟨hd, ?_⟩
      rw [← hxh]
      show d + h.val - d ∈ H
      rw [add_sub_cancel_left]
      exact h.property
    have hd'_eq : d' = d₀ := by
      apply huniq d' ⟨hd', ?_⟩
      rw [← hxh']
      show d' + h'.val - d' ∈ H
      rw [add_sub_cancel_left]
      exact h'.property
    exact hne (hd_eq.trans hd'_eq.symm)
  have hcard : S.card = Nat.card H * D.card := by
    rw [hSeq, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl (fun d _ => hblock_card d),
      Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨D, hDsub, htrans, hcard, ?_⟩
  intro y z hann
  rw [SquareBatch13C.gram_eq_sum_char,
    SquareBatch13C.gram_eq_sum_char, hSeq,
    Finset.sum_biUnion hdisj]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [hblockdef]
  simp only []
  rw [Finset.sum_image
    (fun a _ b _ hab => Subtype.ext (add_left_cancel hab))]
  rw [Finset.sum_congr rfl (g := fun _ : H => productChar d (z - y))
    (fun h _ => by
      rw [SquareBatch13C.productChar_add_left,
        hann h.val h.property, mul_one])]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

/-- **周期子群切片回提（共同补集形）**：`S` 在 `H` 下不变，
一切横截商岸 `D`（`|S| = |H|·|D|`）有全族共补集
⇒ `S` 有全族共补集。伙伴按 `G ⧸ annSubgroup62 H` 切片，
每片与 `D` 成真谱对；同一补集 `C₀ ∩ annSubgroup62 H`
铺砌一切伙伴。 -/
theorem exists_common_of_period_subgroup62
    {H : AddSubgroup (ZMod m × ZMod n × ZMod k)}
    {S : Finset (ZMod m × ZMod n × ZMod k)} (hSne : S.Nonempty)
    (hper : ∀ x ∈ S, ∀ h ∈ H, x + h ∈ S)
    (hcommonD : ∀ D ⊆ S, S.card = Nat.card H * D.card →
      D.Nonempty →
      ∃ C₀ : Set (ZMod m × ZMod n × ZMod k),
        ∀ Z : Finset (ZMod m × ZMod n × ZMod k),
          IsSpectralPair D Z → TilesWith Z C₀) :
    ∃ C : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair S Y → TilesWith Y C := by
  classical
  obtain ⟨D, hDsub, htrans, hcard, hgram⟩ :=
    exists_transversal62 hper
  have hDne : D.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    obtain ⟨d, ⟨hd, -⟩, -⟩ := htrans x hx
    exact ⟨d, hd⟩
  obtain ⟨C₀, hC₀⟩ := hcommonD D hDsub hcard hDne
  set A := annSubgroup62 H with hAdef
  set key := QuotientAddGroup.mk' A with hkeydef
  -- 切片数 = |H|（13C 消去子群基数恒等式）
  have hcard_quot : Fintype.card ((ZMod m × ZMod n × ZMod k) ⧸ A) =
      Nat.card H := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup A
    have h2 := SquareBatch13C.card_annFin_mul_card H
    rw [← card_annSubgroup62] at h2
    have hApos : 0 < Nat.card A := Nat.card_pos
    have heq : Nat.card ((ZMod m × ZMod n × ZMod k) ⧸ A) *
        Nat.card A = Nat.card H * Nat.card A := by
      rw [← h1, ← h2, mul_comm]
    have := Nat.mul_right_cancel hApos heq
    rw [Nat.card_eq_fintype_card] at this
    exact this
  refine ⟨{c | c ∈ C₀ ∧ c ∈ A}, fun Y hs => ?_⟩
  set slice : ((ZMod m × ZMod n × ZMod k) ⧸ A) →
      Finset (ZMod m × ZMod n × ZMod k) :=
    fun i => Y.filter (fun y => key y = i) with hslicedef
  have horth_slice : ∀ i, ∀ y ∈ slice i, ∀ z ∈ slice i, y ≠ z →
      Selector.gram productChar D y z = 0 := by
    intro i y hy z hz hyz
    simp only [hslicedef, Finset.mem_filter] at hy hz
    have hann : ∀ h ∈ H, productChar h (z - y) = 1 := by
      have hmem : z - y ∈ A := by
        apply (QuotientAddGroup.eq_zero_iff _).mp
        show key (z - y) = 0
        rw [map_sub, hy.2, hz.2, sub_self]
      exact mem_annSubgroup62.mp hmem
    have h0 := hs.orthogonal y hy.1 z hz.1 hyz
    rw [hgram y z hann] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exfalso
      have hpos : (0 : ℝ) < Nat.card H := by
        exact_mod_cast Nat.card_pos (α := H)
      exact absurd h (by exact_mod_cast hpos.ne')
    · exact h
  have hle_slice : ∀ i, (slice i).card ≤ D.card := by
    intro i
    have hle := SquareBatch45B.card_le_of_orthogonal45
      (fun (a : slice i) (j : D) => productChar j.1 a.1)
      (by
        intro a a' haa'
        have hne : a.1 ≠ a'.1 := fun e => haa' (Subtype.ext e)
        have hg := horth_slice i a.1 a.2 a'.1 a'.2 hne
        unfold Selector.gram at hg
        rw [← hg]
        exact Finset.sum_coe_sort D
          (fun x => star (productChar x a.1) * productChar x a'.1))
      (by
        intro a
        have hsum : (∑ j : D,
              star (productChar j.1 a.1) * productChar j.1 a.1) =
            (D.card : ℂ) := by
          rw [Finset.sum_coe_sort D
              (fun x => star (productChar x a.1) *
                productChar x a.1),
            Finset.sum_congr rfl (fun j _ =>
              star_mul_self_of_norm_one (productChar_norm j a.1)),
            Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum]
        exact_mod_cast (Finset.card_pos.mpr hDne).ne')
    rwa [Fintype.card_coe, Fintype.card_coe] at hle
  have hsum_slice : (∑ i, (slice i).card) =
      Fintype.card ((ZMod m × ZMod n × ZMod k) ⧸ A) * D.card := by
    have h1 : (∑ i, (slice i).card) = Y.card := by
      exact (Finset.card_eq_sum_card_fiberwise
        (s := Y) (t := Finset.univ) (f := key)
        (fun y _ => Finset.mem_univ _)).symm
    rw [h1, ← hs.card_eq, hcard, hcard_quot]
  have hcard_slice_eq : ∀ i, (slice i).card = D.card := by
    intro i
    by_contra hne
    have hlt : (slice i).card < D.card :=
      lt_of_le_of_ne (hle_slice i) hne
    have hsum_lt : (∑ i', (slice i').card) <
        ∑ _i', D.card :=
      Finset.sum_lt_sum (fun i' _ => hle_slice i')
        ⟨i, Finset.mem_univ i, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      hsum_slice] at hsum_lt
    exact lt_irrefl _ hsum_lt
  have hspectral_slice : ∀ i, IsSpectralPair D (slice i) :=
    fun i => ⟨(hcard_slice_eq i).symm,
      fun y hy z hz hyz => horth_slice i y hy z hz hyz⟩
  intro x
  obtain ⟨⟨⟨y, hy⟩, ⟨c₀, hc₀⟩⟩, hsum, huniq⟩ :=
    hC₀ (slice (key x)) (hspectral_slice (key x)) x
  simp only [hslicedef, Finset.mem_filter] at hy
  have hc₀A : c₀ ∈ A := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    show key c₀ = 0
    have h1 : key (y + c₀) = key x := by rw [hsum]
    rw [map_add, hy.2] at h1
    exact add_left_cancel (by rw [h1, add_zero])
  refine ⟨(⟨y, hy.1⟩, ⟨c₀, ⟨hc₀, hc₀A⟩⟩), hsum, ?_⟩
  rintro ⟨⟨y₂, hy₂⟩, ⟨c, ⟨hcC₀, hcA⟩⟩⟩ hsum₂
  have hkey_y₂ : key y₂ = key x := by
    have h1 : key (y₂ + c) = key x := by rw [hsum₂]
    rw [map_add] at h1
    have hc0 : key c = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hcA
    rw [hc0, add_zero] at h1
    exact h1
  have hy₂slice : y₂ ∈ slice (key x) :=
    Finset.mem_filter.mpr ⟨hy₂, hkey_y₂⟩
  have huniq' := huniq (⟨y₂, hy₂slice⟩, ⟨c, hcC₀⟩) hsum₂
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact congrArg (fun a => a.1.val) huniq'
  · exact congrArg (fun a => a.2.val) huniq'

/-- 不变子群：`{h | ∀ x ∈ S, x + h ∈ S}`（有限集平移单射⇒满射
给负元）。 -/
def invSubgroup62 (S : Finset (ZMod m × ZMod n × ZMod k)) :
    AddSubgroup (ZMod m × ZMod n × ZMod k) where
  carrier := {h | ∀ x ∈ S, x + h ∈ S}
  add_mem' := by
    intro a b ha hb x hx
    have he : x + (a + b) = (x + a) + b := by rw [add_assoc]
    rw [he]
    exact hb _ (ha x hx)
  zero_mem' := by
    intro x hx
    simpa using hx
  neg_mem' := by
    intro a ha x hx
    have hsub : S.image (· + a) ⊆ S := by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
      exact ha s hs
    have hcard : (S.image (· + a)).card = S.card :=
      Finset.card_image_of_injective _
        (fun u v huv => add_right_cancel huv)
    have heq : S.image (· + a) = S :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : x ∈ S.image (· + a) := heq.symm ▸ hx
    obtain ⟨s, hs, hsx⟩ := Finset.mem_image.mp hmem
    have he : x + -a = s := by
      rw [← hsx]
      simp [add_assoc]
    rw [he]
    exact hs

/-- **周期元切片回提**：`S` 在 `t` 平移下不变
（`∀ x, x ∈ S ↔ x + t ∈ S`），一切基数
`|S| / addOrderOf t` 的横截商岸有全族共补集
⇒ `S` 有全族共补集。 -/
theorem exists_common_of_period_elem62
    {S : Finset (ZMod m × ZMod n × ZMod k)} (hSne : S.Nonempty)
    {t : ZMod m × ZMod n × ZMod k}
    (hper : ∀ x, x ∈ S ↔ x + t ∈ S)
    (hcommonD : ∀ D ⊆ S, S.card = addOrderOf t * D.card →
      D.Nonempty →
      ∃ C₀ : Set (ZMod m × ZMod n × ZMod k),
        ∀ Z : Finset (ZMod m × ZMod n × ZMod k),
          IsSpectralPair D Z → TilesWith Z C₀) :
    ∃ C : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair S Y → TilesWith Y C := by
  classical
  have htHinv : t ∈ invSubgroup62 S := fun x hx => (hper x).mp hx
  have hle : AddSubgroup.zmultiples t ≤ invSubgroup62 S :=
    AddSubgroup.zmultiples_le.mpr htHinv
  apply exists_common_of_period_subgroup62 hSne
    (H := AddSubgroup.zmultiples t)
  · intro x hx h hh
    exact hle hh x hx
  · intro D hDsub hcard hDne
    rw [Nat.card_zmultiples] at hcard
    exact hcommonD D hDsub hcard hDne

end PeriodSubgroup


/-! ## §2 Odd23 `3p/6p`：`(0,3,0)` 周期支核销 -/

section Odd23Period

variable {p : ℕ} [NeZero p]

/-- `(0,3,0) ∈ Red 2 3 p` 的加法阶为 3。 -/
theorem addOrderOf_030_62 : addOrderOf ((0, 3, 0) : Red 2 3 p) = 3 := by
  have hdvd : addOrderOf ((0, 3, 0) : Red 2 3 p) ∣ 3 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,
      show (3 : ℕ) • ((0, 3, 0) : Red 2 3 p) =
        (0, 3, 0) + (0, 3, 0) + (0, 3, 0) by module]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (0 : ZMod (2 ^ 2)) + 0 + 0 = 0
      decide
    · show (3 : ZMod (3 ^ 2)) + 3 + 3 = 0
      decide
    · simp
  rcases (Nat.dvd_prime (by norm_num)).mp hdvd with h | h
  · exfalso
    rw [AddMonoid.addOrderOf_eq_one_iff] at h
    have h2 := congrArg (fun x : Red 2 3 p => x.2.1) h
    exact absurd h2 (by show ¬ (3 : ZMod (3 ^ 2)) = 0; decide)
  · exact h

/-- `(0,0,1) ∈ Red 2 3 p`（`p` 素）的加法阶为 `p`。 -/
theorem addOrderOf_001_62 (hp : p.Prime) :
    addOrderOf ((0, 0, 1) : Red 2 3 p) = p := by
  have hdvd : addOrderOf ((0, 0, 1) : Red 2 3 p) ∣ p := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [nsmul_eq_mul]
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · exfalso
    rw [AddMonoid.addOrderOf_eq_one_iff] at h
    have h3 := congrArg (fun x : Red 2 3 p => x.2.2) h
    simp only [Prod.snd_zero] at h3
    have hval : (1 : ZMod p).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt hp.one_lt]
    rw [h3] at hval
    simp at hval
  · exact h

/-- **`3p/6p` 的 `(0,3,0)` 周期支无条件核销**：商岸基数
`p`（`3p` 时）/ `2p`（`6p` 时）皆非残余基数
`{6, 3p, 6p}`，55A 非残余共补集经 §1 切片回提。
剩余 `3p/6p` 本体恰无 `(0,3,0)` 周期（genuine aperiodic
一侧）且非全纤维，见 §5 组装。 -/
theorem exists_common_period030_3p6p62 (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) {S : Finset (Red 2 3 p)} (hSne : S.Nonempty)
    (hcard : S.card = 3 * p ∨ S.card = 6 * p)
    (hper : ∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  apply exists_common_of_period_elem62 hSne hper
  intro D _ hDcard hDne
  rw [addOrderOf_030_62] at hDcard
  apply SquareBatch55A.exists_common_odd23_of_card_not_residual55
    hp hp2 hp3 hDne
  have hppos : 0 < p := hp.pos
  rcases hcard with h | h <;> rw [h] at hDcard
  · have hDp : D.card = p :=
      (Nat.mul_left_cancel (by norm_num : 0 < 3) hDcard).symm
    refine ⟨?_, ?_, ?_⟩ <;> rw [hDp]
    · intro heq
      rw [heq] at hp
      exact (by decide : ¬ Nat.Prime 6) hp
    · omega
    · omega
  · have hD2p : D.card = 2 * p := by
      have h3 : 3 * (2 * p) = 3 * D.card := by
        rw [← hDcard]; ring
      exact (Nat.mul_left_cancel (by norm_num : 0 < 3) h3).symm
    refine ⟨?_, ?_, ?_⟩ <;> rw [hD2p]
    · omega
    · omega
    · omega

end Odd23Period

/-! ## §3 六点 aperiodic 本体收缩（primitive 支空真核销） -/

section SixAperiodic

variable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]

/-- 谱对固定岸平移不变。 -/
theorem spectralPair_image_add_left62
    {X Y : Finset (ZMod m × ZMod n × ZMod k)}
    (hs : IsSpectralPair X Y) (t : ZMod m × ZMod n × ZMod k) :
    IsSpectralPair (X.image (· + t)) Y := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _
      (fun u v huv => add_right_cancel huv)]
    exact hs.card_eq
  · intro y hy z hz hyz
    unfold Selector.gram
    rw [Finset.sum_image
      (fun u _ v _ huv => add_right_cancel huv)]
    have hfactor : ∀ x : ZMod m × ZMod n × ZMod k,
        star (productChar (x + t) y) * productChar (x + t) z
          = (star (productChar t y) * productChar t z)
            * (star (productChar x y) * productChar x z) := by
      intro x
      rw [SquareBatch13C.productChar_add_left,
        SquareBatch13C.productChar_add_left, star_mul]
      ring
    rw [Finset.sum_congr rfl (fun x _ => hfactor x),
      ← Finset.mul_sum]
    have h0 := hs.orthogonal y hy z hz hyz
    unfold Selector.gram at h0
    rw [h0, mul_zero]

/-- 谱对伙伴岸平移不变。 -/
theorem spectralPair_image_add_right62
    {X Y : Finset (ZMod m × ZMod n × ZMod k)}
    (hs : IsSpectralPair X Y) (t : ZMod m × ZMod n × ZMod k) :
    IsSpectralPair X (Y.image (· + t)) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _
      (fun u v huv => add_right_cancel huv)]
    exact hs.card_eq
  · intro y hy z hz hyz
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz
    have hyz0 : y0 ≠ z0 := fun h => hyz (by rw [h])
    have h0 := hs.orthogonal y0 hy0 z0 hz0 hyz0
    unfold Selector.gram at h0 ⊢
    rw [← h0]
    apply Finset.sum_congr rfl
    intro x _
    rw [SquareBatch13C.productChar_add_right,
      SquareBatch13C.productChar_add_right, star_mul]
    have hnorm : star (productChar x t) * productChar x t = 1 :=
      star_mul_self_of_norm_one (productChar_norm x t)
    calc star (productChar x t) * star (productChar x y0)
          * (productChar x z0 * productChar x t)
        = (star (productChar x t) * productChar x t)
          * (star (productChar x y0) * productChar x z0) := by ring
    _ = star (productChar x y0) * productChar x z0 := by
          rw [hnorm, one_mul]

/-- primitive 平移不变（差集不变）。 -/
theorem primitive_image_add62
    {S : Finset (ZMod m × ZMod n × ZMod k)}
    (a : ZMod m × ZMod n × ZMod k) :
    SquareBatch55C.IsPrimitive55 (S.image (· + a)) ↔
      SquareBatch55C.IsPrimitive55 S := by
  have hdiff : {d | ∃ x ∈ S.image (· + a),
        ∃ y ∈ S.image (· + a), x - y = d} =
      {d | ∃ x ∈ S, ∃ y ∈ S, x - y = d} := by
    ext d
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x0, hx0, y0, hy0, by abel⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨x + a, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        y + a, Finset.mem_image.mpr ⟨y, hy, rfl⟩, by abel⟩
  unfold SquareBatch55C.IsPrimitive55
  rw [hdiff]

/-- 周期平移不变。 -/
theorem period_image_add62
    {S : Finset (ZMod m × ZMod n × ZMod k)}
    (a t : ZMod m × ZMod n × ZMod k) :
    (∀ x, x ∈ S.image (· + a) ↔ x + t ∈ S.image (· + a)) ↔
      (∀ x, x ∈ S ↔ x + t ∈ S) := by
  have hmem : ∀ x : ZMod m × ZMod n × ZMod k,
      x ∈ S.image (· + a) ↔ x - a ∈ S := by
    intro x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      rwa [add_sub_cancel_right]
    · intro hx
      exact Finset.mem_image.mpr ⟨x - a, hx, sub_add_cancel x a⟩
  constructor
  · intro h x
    have h1 := h (x + a)
    rw [hmem, hmem] at h1
    have he1 : x + a - a = x := add_sub_cancel_right x a
    have he2 : x + a + t - a = x + t := by abel
    rw [he1, he2] at h1
    exact h1
  · intro h x
    rw [hmem, hmem]
    have he : x + t - a = (x - a) + t := by abel
    rw [he]
    exact h (x - a)

end SixAperiodic

section SixRed

variable {p : ℕ} [NeZero p]

/-- **aperiodic 六点岸有真实伙伴 ⇒ 非 primitive 或 `p = 5`**
（Bell 10.11/10.13 aperiodic scope 的精确收缩）：
`p ≠ 5` 且两岸 primitive 时 61A1
`bell_10_11_red23_61`（平移归一化 `0 ∈ S ∩ Y` 后真消费）
迫使固定岸有 `(2,0,0)` 或 `(0,3,0)` 周期，与 aperiodic
矛盾。故 genuine aperiodic 非空伙伴支的标记输入只需在
`p = 5 ∨ 固定岸非 primitive ∨ 伙伴非 primitive` 时供给；
primitive aperiodic 支无伙伴。不假设标记成立。 -/
theorem aperiodic_six_nonprimitive_or_p5_62 (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S Y : Finset (Red 2 3 p)} (hS : S.card = 6)
    (hper2 : ¬ ∀ x, x ∈ S ↔ x + (2, 0, 0) ∈ S)
    (hper3 : ¬ ∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S)
    (hs : IsSpectralPair S Y) :
    p = 5 ∨ ¬ SquareBatch55C.IsPrimitive55 S ∨
      ¬ SquareBatch55C.IsPrimitive55 Y := by
  classical
  by_cases hp5 : p = 5
  · exact Or.inl hp5
  by_cases hSprim : SquareBatch55C.IsPrimitive55 S
  · by_cases hYprim : SquareBatch55C.IsPrimitive55 Y
    · exfalso
      have hYcard : Y.card = 6 := by
        rw [← hs.card_eq, hS]
      have hSne : S.Nonempty := by
        rw [← Finset.card_pos, hS]; norm_num
      have hYne : Y.Nonempty := by
        rw [← Finset.card_pos, hYcard]; norm_num
      obtain ⟨s0, hs0⟩ := hSne
      obtain ⟨y0, hy0⟩ := hYne
      set S' := S.image (· + (-s0)) with hS'def
      set Y' := Y.image (· + (-y0)) with hY'def
      have hspec' : IsSpectralPair S' Y' :=
        spectralPair_image_add_right62
          (spectralPair_image_add_left62 hs (-s0)) (-y0)
      have hScard' : S'.card = 6 := by
        rw [hS'def, Finset.card_image_of_injective _
          (fun u v huv => add_right_cancel huv), hS]
      have hYcard' : Y'.card = 6 := by
        rw [hY'def, Finset.card_image_of_injective _
          (fun u v huv => add_right_cancel huv), hYcard]
      have h0S' : (0 : Red 2 3 p) ∈ S' := by
        rw [hS'def]
        exact Finset.mem_image.mpr ⟨s0, hs0, add_neg_cancel s0⟩
      have h0Y' : (0 : Red 2 3 p) ∈ Y' := by
        rw [hY'def]
        exact Finset.mem_image.mpr ⟨y0, hy0, add_neg_cancel y0⟩
      have hSprim' : SquareBatch55C.IsPrimitive55 S' :=
        (primitive_image_add62 (-s0)).mpr hSprim
      have hYprim' : SquareBatch55C.IsPrimitive55 Y' :=
        (primitive_image_add62 (-y0)).mpr hYprim
      obtain ⟨hperS, -⟩ := SquareBatch61A1.bell_10_11_red23_61
        hp hp2 hp3 hp5 hScard' hYcard' h0S' h0Y' hSprim' hYprim'
        hspec'
      rcases hperS with h | h
      · exact hper2 ((period_image_add62 (-s0) (2, 0, 0)).mp h)
      · exact hper3 ((period_image_add62 (-s0) (0, 3, 0)).mp h)
    · exact Or.inr (Or.inr hYprim)
  · exact Or.inr (Or.inl hSprim)

/-- **六点岸共补集组装（62A2 弱化输入形）**：周期支与
空伙伴支由 61A2 核销；标记输入只在 genuine 剩余情形
`p = 5 ∨ 固定岸非 primitive ∨ 伙伴非 primitive` 时需要
（primitive aperiodic 支由上定理空真）。相对 61A2
`exists_common_odd23_card_six61` 的 aperiodic 标记输入
严格弱化，不引入 unqualified marking。 -/
theorem exists_common_odd23_card_six62 (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) {S : Finset (Red 2 3 p)} (hS : S.card = 6)
    (hmark : ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
      (p = 5 ∨ ¬ SquareBatch55C.IsPrimitive55 S ∨
        ¬ SquareBatch55C.IsPrimitive55 Y) →
      (∀ d : Red 2 3 p,
        d.1 ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) →
        d.2.1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
        SquareBatch53C.fourierSum53 S d ≠ 0) ∧
      (∀ d : Red 2 3 p, d.1 = 0 →
        d.2.1 ∈ ({1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
        SquareBatch53C.fourierSum53 S d ≠ 0)) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  apply SquareBatch61A2.exists_common_odd23_card_six61
    hp hp2 hp3 hS
  intro hper2 hper3 ⟨Y, hs⟩
  exact hmark Y hs
    (aperiodic_six_nonprimitive_or_p5_62 hp hp2 hp3 hS
      hper2 hper3 hs)

end SixRed


section Fibre6p

variable {p : ℕ} [NeZero p]

/-- **全纤维 `6p` 支经六点组装核销**（商岸证书输入消去）：
`S = fibreShore S₀`、`|S₀| = 6` 时 `S` 在 `(0,0,1)` 下
不变，§1 切片商岸 `D ⊆ Red 2 3 p` 基数 6，其共补集由
六点组装供给（标记输入 `hmark6` 只在非 primitive/`p=5`
时需要，见 §3）。不再需要 `embedShore S₀` 打包证书。 -/
theorem exists_common_fibre6p62 (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3)
    (hmark6 : ∀ D : Finset (Red 2 3 p), D.card = 6 →
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair D Y →
        (p = 5 ∨ ¬ SquareBatch55C.IsPrimitive55 D ∨
          ¬ SquareBatch55C.IsPrimitive55 Y) →
        (∀ d : Red 2 3 p,
          d.1 ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) →
          d.2.1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
          SquareBatch53C.fourierSum53 D d ≠ 0) ∧
        (∀ d : Red 2 3 p, d.1 = 0 →
          d.2.1 ∈ ({1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
          SquareBatch53C.fourierSum53 D d ≠ 0))
    {S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))}
    (hS₀ : S₀.card = 6) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p),
        IsSpectralPair (SquareBatch59A2.fibreShore S₀) Y →
          TilesWith Y C := by
  classical
  have hSne : (SquareBatch59A2.fibreShore S₀ :
      Finset (Red 2 3 p)).Nonempty := by
    rw [← Finset.card_pos, SquareBatch59A2.card_fibreShore, hS₀]
    exact Nat.mul_pos (by norm_num) (NeZero.pos p)
  have hper : ∀ x : Red 2 3 p,
      x ∈ SquareBatch59A2.fibreShore S₀ ↔
        x + (0, 0, 1) ∈ SquareBatch59A2.fibreShore S₀ := by
    intro x
    simp [SquareBatch59A2.fibreShore]
  apply exists_common_of_period_elem62 hSne hper
  intro D _ hDcard _
  rw [addOrderOf_001_62 hp,
    SquareBatch59A2.card_fibreShore, hS₀] at hDcard
  have hD6 : D.card = 6 := by
    have h1 : p * 6 = p * D.card := by
      rw [← hDcard]; ring
    exact (Nat.mul_left_cancel hp.pos h1).symm
  exact exists_common_odd23_card_six62 hp hp2 hp3 hD6
    (hmark6 D hD6)

end Fibre6p


/-! ## §4 BinaryClose `qr/2qr`：周期支核销 -/

section BinaryPeriod

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- 加法阶识别：`n • t = 0` 且一切湮灭倍数被 `n` 整除。 -/
theorem addOrderOf_eq62 {G : Type*} [AddGroup G] {t : G} {n : ℕ}
    (h0 : n • t = 0) (hdvd : ∀ m : ℕ, m • t = 0 → n ∣ m) :
    addOrderOf t = n :=
  Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0)
    (hdvd _ (addOrderOf_nsmul_eq_zero t))

/-- 第一坐标为 `q ∈ ZMod (q^2)` 时 `m • t = 0 ⇒ q ∣ m`。 -/
theorem dvd_fst_of_nsmul_eq_zero62 (hq : q.Prime) {m : ℕ}
    {t : Red q r 2} (ht : t.1 = (q : ZMod (q ^ 2)))
    (h : m • t = 0) : q ∣ m := by
  have h1 : ((m * q : ℕ) : ZMod (q ^ 2)) = 0 := by
    have hc := congrArg Prod.fst h
    simp only [Prod.fst_zero] at hc
    rw [← hc]
    simp [nsmul_eq_mul, ht, mul_comm]
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h2 : q * q ∣ m * q := by rwa [pow_two] at h1
  exact (Nat.mul_dvd_mul_iff_right hq.pos).mp h2

/-- 第二坐标为 `r ∈ ZMod (r^2)` 时 `m • t = 0 ⇒ r ∣ m`。 -/
theorem dvd_snd_of_nsmul_eq_zero62 (hr : r.Prime) {m : ℕ}
    {t : Red q r 2} (ht : t.2.1 = (r : ZMod (r ^ 2)))
    (h : m • t = 0) : r ∣ m := by
  have h1 : ((m * r : ℕ) : ZMod (r ^ 2)) = 0 := by
    have hc : (m • t).2.1 = 0 :=
      congrArg (fun x : Red q r 2 => x.2.1) h
    rw [← hc]
    simp [nsmul_eq_mul, ht, mul_comm]
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h2 : r * r ∣ m * r := by rwa [pow_two] at h1
  exact (Nat.mul_dvd_mul_iff_right hr.pos).mp h2

/-- 第三坐标为 `1 ∈ ZMod 2` 时 `m • t = 0 ⇒ 2 ∣ m`。 -/
theorem dvd_third_of_nsmul_eq_zero62 {m : ℕ}
    {t : Red q r 2} (ht : t.2.2 = 1)
    (h : m • t = 0) : 2 ∣ m := by
  have h1 : ((m : ℕ) : ZMod 2) = 0 := by
    have hc : (m • t).2.2 = 0 :=
      congrArg (fun x : Red q r 2 => x.2.2) h
    rw [← hc]
    simp [nsmul_eq_mul, ht]
  exact (ZMod.natCast_eq_zero_iff _ _).mp h1

/-- 坐标湮灭：`n • t = 0` 的逐坐标判据（`q^2 ∣ n * t₁` 型
在实例中以整除供给）。 -/
theorem nsmul_eq_zero_of_dvd62 {t : Red q r 2} {n : ℕ}
    (h1 : ((n : ZMod (q ^ 2)) * t.1) = 0)
    (h2 : ((n : ZMod (r ^ 2)) * t.2.1) = 0)
    (h3 : ((n : ZMod 2) * t.2.2) = 0) :
    n • t = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [nsmul_eq_mul, h1, h2, h3]

theorem addOrderOf_q00_62 (hq : q.Prime) :
    addOrderOf ((q, 0, 0) : Red q r 2) = q := by
  apply addOrderOf_eq62
  · apply nsmul_eq_zero_of_dvd62
    · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨1, by ring⟩
    · simp
    · simp
  · intro m hm
    exact dvd_fst_of_nsmul_eq_zero62 hq rfl hm

theorem addOrderOf_0r0_62 (hr : r.Prime) :
    addOrderOf ((0, r, 0) : Red q r 2) = r := by
  apply addOrderOf_eq62
  · apply nsmul_eq_zero_of_dvd62
    · simp
    · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨1, by ring⟩
    · simp
  · intro m hm
    exact dvd_snd_of_nsmul_eq_zero62 hr rfl hm

theorem addOrderOf_qr0_62 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) :
    addOrderOf ((q, r, 0) : Red q r 2) = q * r := by
  have hcop : Nat.Coprime q r :=
    (Nat.coprime_primes hq hr).mpr hqr
  apply addOrderOf_eq62
  · apply nsmul_eq_zero_of_dvd62
    · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨r, by ring⟩
    · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨q, by ring⟩
    · simp
  · intro m hm
    exact hcop.mul_dvd_of_dvd_of_dvd
      (dvd_fst_of_nsmul_eq_zero62 hq rfl hm)
      (dvd_snd_of_nsmul_eq_zero62 hr rfl hm)

theorem addOrderOf_q01_62 (hq : q.Prime) (hq2 : q ≠ 2) :
    addOrderOf ((q, 0, 1) : Red q r 2) = 2 * q := by
  have hcop : Nat.Coprime 2 q :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  apply addOrderOf_eq62
  · apply nsmul_eq_zero_of_dvd62
    · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨2, by ring⟩
    · simp
    · simp [show ((2 * q : ℕ) : ZMod 2) = 0 by
        rw [ZMod.natCast_eq_zero_iff]; exact ⟨q, by ring⟩]
  · intro m hm
    exact hcop.mul_dvd_of_dvd_of_dvd
      (dvd_third_of_nsmul_eq_zero62 rfl hm)
      (dvd_fst_of_nsmul_eq_zero62 hq rfl hm)

theorem addOrderOf_0r1_62 (hr : r.Prime) (hr2 : r ≠ 2) :
    addOrderOf ((0, r, 1) : Red q r 2) = 2 * r := by
  have hcop : Nat.Coprime 2 r :=
    (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
  apply addOrderOf_eq62
  · apply nsmul_eq_zero_of_dvd62
    · simp
    · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨2, by ring⟩
    · simp [show ((2 * r : ℕ) : ZMod 2) = 0 by
        rw [ZMod.natCast_eq_zero_iff]; exact ⟨r, by ring⟩]
  · intro m hm
    exact hcop.mul_dvd_of_dvd_of_dvd
      (dvd_third_of_nsmul_eq_zero62 rfl hm)
      (dvd_snd_of_nsmul_eq_zero62 hr rfl hm)

theorem addOrderOf_qr1_62 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r) :
    addOrderOf ((q, r, 1) : Red q r 2) = 2 * q * r := by
  have hcop2q : Nat.Coprime 2 q :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have hcopqr : Nat.Coprime q r :=
    (Nat.coprime_primes hq hr).mpr hqr
  have hcop : Nat.Coprime (2 * q) r :=
    Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2),
        hcopqr⟩
  apply addOrderOf_eq62
  · apply nsmul_eq_zero_of_dvd62
    · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨2 * r, by ring⟩
    · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨2 * q, by ring⟩
    · simp [show ((2 * q * r : ℕ) : ZMod 2) = 0 by
        rw [ZMod.natCast_eq_zero_iff]; exact ⟨q * r, by ring⟩]
  · intro m hm
    have h2q : 2 * q ∣ m :=
      hcop2q.mul_dvd_of_dvd_of_dvd
        (dvd_third_of_nsmul_eq_zero62 rfl hm)
        (dvd_fst_of_nsmul_eq_zero62 hq rfl hm)
    have hgoal : (2 * q) * r ∣ m :=
      hcop.mul_dvd_of_dvd_of_dvd h2q
        (dvd_snd_of_nsmul_eq_zero62 hr rfl hm)
    exact hgoal

theorem addOrderOf_001_binary62 :
    addOrderOf ((0, 0, 1) : Red q r 2) = 2 := by
  apply addOrderOf_eq62
  · apply nsmul_eq_zero_of_dvd62
    · simp
    · simp
    · show ((2 : ℕ) : ZMod 2) * 1 = 0
      decide
  · intro m hm
    exact dvd_third_of_nsmul_eq_zero62 rfl hm

/-- **BinaryClose 周期支通用核销**：周期元 `t` 的商岸基数
非残余（`≠ qr, 2qr`）⇒ 共补集无条件（54C 非残余 +
§1 切片回提）。 -/
theorem exists_common_binary_period62 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {S : Finset (Red q r 2)} (hSne : S.Nonempty)
    {t : Red q r 2} (hper : ∀ x, x ∈ S ↔ x + t ∈ S)
    (hD : ∀ e : ℕ, S.card = addOrderOf t * e →
      e ≠ q * r ∧ e ≠ 2 * q * r) :
    ∃ C : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith Y C := by
  apply exists_common_of_period_elem62 hSne hper
  intro D _ hDcard hDne
  exact SquareBatch54C.exists_common_binaryClose_of_card_not_residual'
    hq hr hq2 hr2 hqr hDne (hD D.card hDcard)

/-- 商岸基数算术：`S.card = ord * e`、`S.card ∈ {qr, 2qr}`、
`ord ∈ {q, r, qr}` ⇒ `e` 非残余。 -/
theorem binary_quot_card_ne62 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    {ord e : ℕ} (hord : ord = q ∨ ord = r ∨ ord = q * r)
    {Scard : ℕ} (hS : Scard = q * r ∨ Scard = 2 * q * r)
    (hcard : Scard = ord * e) :
    e ≠ q * r ∧ e ≠ 2 * q * r := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le; omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le; omega
  rcases hord with hord | hord | hord <;>
    rcases hS with hS | hS <;> rw [hS, hord] at hcard
  · have he : e = r :=
      (Nat.mul_left_cancel hq.pos hcard).symm
    rw [he]
    constructor <;> intro heq <;> nlinarith
  · have he : e = 2 * r := by
      have h1 : q * (2 * r) = q * e := by
        rw [← hcard]; ring
      exact (Nat.mul_left_cancel hq.pos h1).symm
    rw [he]
    constructor <;> intro heq <;> nlinarith
  · have he : e = q := by
      have h1 : r * q = r * e := by
        rw [← hcard]; ring
      exact (Nat.mul_left_cancel hr.pos h1).symm
    rw [he]
    constructor <;> intro heq <;> nlinarith
  · have he : e = 2 * q := by
      have h1 : r * (2 * q) = r * e := by
        rw [← hcard]; ring
      exact (Nat.mul_left_cancel hr.pos h1).symm
    rw [he]
    constructor <;> intro heq <;> nlinarith
  · have he : e = 1 := by
      have h1 : (q * r) * 1 = (q * r) * e := by
        rw [← hcard]; ring
      exact (Nat.mul_left_cancel (Nat.mul_pos hq.pos hr.pos) h1).symm
    rw [he]
    constructor <;> intro heq <;> nlinarith
  · have he : e = 2 := by
      have h1 : (q * r) * 2 = (q * r) * e := by
        rw [← hcard]; ring
      exact (Nat.mul_left_cancel (Nat.mul_pos hq.pos hr.pos) h1).symm
    rw [he]
    constructor <;> intro heq <;> nlinarith

/-- 商岸基数算术（`2qr` 混合周期）：`ord ∈ {2q, 2r, 2qr}`、
`S.card = 2qr` ⇒ `e ∈ {r, q, 1}` 非残余。 -/
theorem binary_quot_card_ne62' (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    {ord e : ℕ} (hord : ord = 2 * q ∨ ord = 2 * r ∨ ord = 2 * q * r)
    (hcard : 2 * q * r = ord * e) :
    e ≠ q * r ∧ e ≠ 2 * q * r := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le; omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le; omega
  rcases hord with hord | hord | hord <;> rw [hord] at hcard
  · have he : e = r := by
      have h1 : (2 * q) * r = (2 * q) * e := by
        linear_combination hcard
      exact (Nat.mul_left_cancel (Nat.mul_pos (show 0 < 2 by norm_num) hq.pos) h1).symm
    rw [he]
    constructor <;> intro heq <;> nlinarith
  · have he : e = q := by
      have h1 : (2 * r) * q = (2 * r) * e := by
        linear_combination hcard
      exact (Nat.mul_left_cancel (Nat.mul_pos (show 0 < 2 by norm_num) hr.pos) h1).symm
    rw [he]
    constructor <;> intro heq <;> nlinarith
  · have he : e = 1 := by
      have h1 : (2 * q * r) * 1 = (2 * q * r) * e := by
        linear_combination hcard
      exact (Nat.mul_left_cancel
        (Nat.mul_pos (Nat.mul_pos (show 0 < 2 by norm_num) hq.pos) hr.pos) h1).symm
    rw [he]
    constructor <;> intro heq <;> nlinarith

end BinaryPeriod


/-! ## §5 组装（剩余恰 genuine aperiodic 本体） -/

section Assembly

variable {p : ℕ} [NeZero p]

/-- **Odd23 组装（62A2 弱化输入形）**：相对 61A2
`exists_common_odd23_of_aperiodic_inputs61`，
* 六点标记输入只在 `p = 5 ∨ 非 primitive` 时需要（§3）；
* `3p` 输入只剩无 `(0,3,0)` 周期且非全纤维
  （周期支 §2、全纤维支 59A2 核销）；
* `6p` 输入只剩无 `(0,3,0)` 周期且非全纤维
  （周期支 §2、全纤维支 §2 切片+六点核销，
  商岸证书输入消去）。
剩余恰 genuine aperiodic `3p/6p` 本体与非 primitive/`p=5`
六点标记本体。 -/
theorem exists_common_odd23_62 (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) {S : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (hmark6 : ∀ D : Finset (Red 2 3 p), D.card = 6 →
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair D Y →
        (p = 5 ∨ ¬ SquareBatch55C.IsPrimitive55 D ∨
          ¬ SquareBatch55C.IsPrimitive55 Y) →
        (∀ d : Red 2 3 p,
          d.1 ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) →
          d.2.1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
          SquareBatch53C.fourierSum53 D d ≠ 0) ∧
        (∀ d : Red 2 3 p, d.1 = 0 →
          d.2.1 ∈ ({1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
          SquareBatch53C.fourierSum53 D d ≠ 0))
    (h3p : S.card = 3 * p →
      (¬ ∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S) →
      (∀ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S ≠ SquareBatch59A2.fibreShore S₀) →
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          TilesWith Y C)
    (h6p : S.card = 6 * p →
      (¬ ∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S) →
      (∀ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S ≠ SquareBatch59A2.fibreShore S₀) →
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          TilesWith Y C) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  classical
  by_cases hcard6 : S.card = 6
  · exact exists_common_odd23_card_six62 hp hp2 hp3 hcard6
      (hmark6 S hcard6)
  by_cases hcard3p : S.card = 3 * p
  · by_cases hfibre : ∃ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S = SquareBatch59A2.fibreShore S₀
    · obtain ⟨S₀, rfl⟩ := hfibre
      have hS₀ : S₀.card = 3 := by
        have h := hcard3p
        rw [SquareBatch59A2.card_fibreShore] at h
        have h' : p * S₀.card = p * 3 := by linear_combination h
        exact Nat.mul_left_cancel hp.pos h'
      exact (SquareBatch59A2.exists_common_odd23_periodic_3p59
        hS₀).2
    · by_cases hper3 : ∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S
      · exact exists_common_period030_3p6p62 hp hp2 hp3 hS
          (Or.inl hcard3p) hper3
      · push_neg at hfibre
        exact h3p hcard3p hper3 hfibre
  by_cases hcard6p : S.card = 6 * p
  · by_cases hfibre : ∃ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S = SquareBatch59A2.fibreShore S₀
    · obtain ⟨S₀, rfl⟩ := hfibre
      have hS₀ : S₀.card = 6 := by
        have h := hcard6p
        rw [SquareBatch59A2.card_fibreShore] at h
        have h' : p * S₀.card = p * 6 := by linear_combination h
        exact Nat.mul_left_cancel hp.pos h'
      exact exists_common_fibre6p62 hp hp2 hp3 hmark6 hS₀
    · by_cases hper3 : ∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S
      · exact exists_common_period030_3p6p62 hp hp2 hp3 hS
          (Or.inr hcard6p) hper3
      · push_neg at hfibre
        exact h6p hcard6p hper3 hfibre
  · exact SquareBatch55A.exists_common_odd23_of_card_not_residual55
      hp hp2 hp3 hS ⟨hcard6, hcard3p, hcard6p⟩

end Assembly

section BinaryAssembly

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **BinaryClose 组装（62A2 弱化输入形）**：相对 60A2
`exists_common_binaryClose_of_inputs60`，
* `qr` 输入只剩无 `(q,0,0)/(0,r,0)/(q,r,0)` 周期
  （周期支 §4 核销；`(0,0,1)` 周期基数奇自动排除）；
* `2qr` 输入只剩无 `(q,0,0)/(0,r,0)/(q,r,0)/(q,0,1)/
  (0,r,1)/(q,r,1)/(0,0,1)` 周期（前六 §4 核销，
  `(0,0,1)` 经 §1 切片化归 `qr` 本体，商岸留在
  `Red q r 2`，不再需要 `embedShore` 商输入）。
剩余恰 genuine aperiodic `qr/2qr` 本体。 -/
theorem exists_common_binaryClose_62 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {S : Finset (Red q r 2)} (hS : S.Nonempty)
    (hqr_in : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      (¬ ∀ x, x ∈ S ↔ x + ((q, 0, 0) : Red q r 2) ∈ S) →
      (¬ ∀ x, x ∈ S ↔ x + ((0, r, 0) : Red q r 2) ∈ S) →
      (¬ ∀ x, x ∈ S ↔ x + ((q, r, 0) : Red q r 2) ∈ S) →
      ∃ C : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          TilesWith Y C)
    (h2qr_in : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      (¬ ∀ x, x ∈ S ↔ x + ((q, 0, 0) : Red q r 2) ∈ S) →
      (¬ ∀ x, x ∈ S ↔ x + ((0, r, 0) : Red q r 2) ∈ S) →
      (¬ ∀ x, x ∈ S ↔ x + ((q, r, 0) : Red q r 2) ∈ S) →
      (¬ ∀ x, x ∈ S ↔ x + ((q, 0, 1) : Red q r 2) ∈ S) →
      (¬ ∀ x, x ∈ S ↔ x + ((0, r, 1) : Red q r 2) ∈ S) →
      (¬ ∀ x, x ∈ S ↔ x + ((q, r, 1) : Red q r 2) ∈ S) →
      (¬ ∀ x, x ∈ S ↔ x + ((0, 0, 1) : Red q r 2) ∈ S) →
      ∃ C : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          TilesWith Y C) :
    ∃ C : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith Y C := by
  classical
  -- qr 本体（含周期分流）
  have hqr_case : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ C : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          TilesWith Y C := by
    intro S hSne hScard
    by_cases h1 : ∀ x, x ∈ S ↔ x + ((q, 0, 0) : Red q r 2) ∈ S
    · apply exists_common_binary_period62 hq hr hq2 hr2 hqr
        hSne h1
      intro e he
      rw [addOrderOf_q00_62 hq] at he
      exact binary_quot_card_ne62 hq hr hq2 hr2 (Or.inl rfl)
        (Or.inl hScard) he
    by_cases h2 : ∀ x, x ∈ S ↔ x + ((0, r, 0) : Red q r 2) ∈ S
    · apply exists_common_binary_period62 hq hr hq2 hr2 hqr
        hSne h2
      intro e he
      rw [addOrderOf_0r0_62 hr] at he
      exact binary_quot_card_ne62 hq hr hq2 hr2
        (Or.inr (Or.inl rfl)) (Or.inl hScard) he
    by_cases h3 : ∀ x, x ∈ S ↔ x + ((q, r, 0) : Red q r 2) ∈ S
    · apply exists_common_binary_period62 hq hr hq2 hr2 hqr
        hSne h3
      intro e he
      rw [addOrderOf_qr0_62 hq hr hqr] at he
      exact binary_quot_card_ne62 hq hr hq2 hr2
        (Or.inr (Or.inr rfl)) (Or.inl hScard) he
    · exact hqr_in S hSne hScard h1 h2 h3
  by_cases hcardqr : S.card = q * r
  · exact hqr_case S hS hcardqr
  by_cases hcard2qr : S.card = 2 * q * r
  · by_cases h1 : ∀ x, x ∈ S ↔ x + ((q, 0, 0) : Red q r 2) ∈ S
    · apply exists_common_binary_period62 hq hr hq2 hr2 hqr
        hS h1
      intro e he
      rw [addOrderOf_q00_62 hq] at he
      exact binary_quot_card_ne62 hq hr hq2 hr2 (Or.inl rfl)
        (Or.inr hcard2qr) he
    by_cases h2 : ∀ x, x ∈ S ↔ x + ((0, r, 0) : Red q r 2) ∈ S
    · apply exists_common_binary_period62 hq hr hq2 hr2 hqr
        hS h2
      intro e he
      rw [addOrderOf_0r0_62 hr] at he
      exact binary_quot_card_ne62 hq hr hq2 hr2
        (Or.inr (Or.inl rfl)) (Or.inr hcard2qr)
        he
    by_cases h3 : ∀ x, x ∈ S ↔ x + ((q, r, 0) : Red q r 2) ∈ S
    · apply exists_common_binary_period62 hq hr hq2 hr2 hqr
        hS h3
      intro e he
      rw [addOrderOf_qr0_62 hq hr hqr] at he
      exact binary_quot_card_ne62 hq hr hq2 hr2
        (Or.inr (Or.inr rfl)) (Or.inr hcard2qr)
        he
    by_cases h4 : ∀ x, x ∈ S ↔ x + ((q, 0, 1) : Red q r 2) ∈ S
    · apply exists_common_binary_period62 hq hr hq2 hr2 hqr
        hS h4
      intro e he
      rw [addOrderOf_q01_62 hq hq2] at he
      exact binary_quot_card_ne62' hq hr hq2 hr2 (Or.inl rfl)
        (hcard2qr.symm.trans he)
    by_cases h5 : ∀ x, x ∈ S ↔ x + ((0, r, 1) : Red q r 2) ∈ S
    · apply exists_common_binary_period62 hq hr hq2 hr2 hqr
        hS h5
      intro e he
      rw [addOrderOf_0r1_62 hr hr2] at he
      exact binary_quot_card_ne62' hq hr hq2 hr2
        (Or.inr (Or.inl rfl)) (hcard2qr.symm.trans he)
    by_cases h6 : ∀ x, x ∈ S ↔ x + ((q, r, 1) : Red q r 2) ∈ S
    · apply exists_common_binary_period62 hq hr hq2 hr2 hqr
        hS h6
      intro e he
      rw [addOrderOf_qr1_62 hq hr hq2 hr2 hqr] at he
      exact binary_quot_card_ne62' hq hr hq2 hr2
        (Or.inr (Or.inr rfl)) (hcard2qr.symm.trans he)
    by_cases h7 : ∀ x, x ∈ S ↔ x + ((0, 0, 1) : Red q r 2) ∈ S
    · -- (0,0,1) 周期切片化归 qr 本体（商岸 D 基数 qr）
      apply exists_common_of_period_elem62 hS h7
      intro D _ hDcard hDne
      rw [addOrderOf_001_binary62] at hDcard
      have hDqr : D.card = q * r := by
        have h1' : 2 * (q * r) = 2 * D.card := by
          rw [← hDcard, hcard2qr]; ring
        exact (Nat.mul_left_cancel (by norm_num) h1').symm
      exact hqr_case D hDne hDqr
    · exact h2qr_in S hS hcard2qr h1 h2 h3 h4 h5 h6 h7
  · exact SquareBatch54C.exists_common_binaryClose_of_card_not_residual'
      hq hr hq2 hr2 hqr hS ⟨hcardqr, hcard2qr⟩

end BinaryAssembly

/-! ## §6 真例（真调用，非空真） -/

/-- 例一：`6p` 的 `(0,3,0)` 周期岸
`{0,1} ×ˢ {0,3,6} ×ˢ univ ⊆ Red 2 3 5`（基数 30）
共补集无条件（§2 真调用）。 -/
theorem example62_period030_6p :
    ∃ C : Set (Red 2 3 5),
      ∀ Y : Finset (Red 2 3 5),
        IsSpectralPair
          (({0, 1} : Finset (ZMod (2 ^ 2))) ×ˢ
            ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ
            (Finset.univ : Finset (ZMod 5))) Y →
          TilesWith Y C := by
  apply exists_common_period030_3p6p62 (by norm_num) (by norm_num)
    (by norm_num)
  · exact ⟨(0, 0, 0), by decide⟩
  · right
    rw [Finset.card_product, Finset.card_product]
    decide
  · intro x
    simp only [Finset.mem_product, Finset.mem_univ]
    have hdec : ∀ a : ZMod (3 ^ 2),
        a ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ↔
          a + 3 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by decide
    constructor
    · intro h
      refine ⟨by simpa using h.1, ?_, trivial⟩
      show x.2.1 + 3 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2)))
      exact (hdec x.2.1).mp h.2.1
    · intro h
      refine ⟨by simpa using h.1, ?_, trivial⟩
      apply (hdec x.2.1).mpr
      show x.2.1 + 3 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2)))
      exact h.2.1

/-- 例二：binary `qr` 的 `(q,0,0)` 周期岸
`{0,3,6} ×ˢ {0,1,2,3,4} ×ˢ {0} ⊆ Red 3 5 2`（基数 15）
共补集无条件（§4+§5 真调用，`hqr_in` 空真因周期支承担）。 -/
theorem example62_binary_period_q :
    ∃ C : Set (Red 3 5 2),
      ∀ Y : Finset (Red 3 5 2),
        IsSpectralPair
          (({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ
            ({0, 1, 2, 3, 4} : Finset (ZMod (5 ^ 2))) ×ˢ
            ({0} : Finset (ZMod 2))) Y →
          TilesWith Y C := by
  apply exists_common_binary_period62 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (t := (((3 : ℕ) : ZMod (3 ^ 2)), 0, 0))
  · exact ⟨(0, 0, 0), by decide⟩
  · intro x
    simp only [Finset.mem_product, Finset.mem_singleton]
    have hdec : ∀ a : ZMod (3 ^ 2),
        a ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ↔
          a + 3 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by decide
    constructor
    · intro h
      refine ⟨?_, by simpa using h.2⟩
      have h1 := (hdec x.1).mp h.1
      convert h1 using 2
    · intro h
      refine ⟨?_, by simpa using h.2⟩
      apply (hdec x.1).mpr
      have h1 := h.1
      convert h1 using 2
  · intro e he
    rw [addOrderOf_q00_62 (by norm_num : Nat.Prime 3)] at he
    have hcard : (({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ
        ({0, 1, 2, 3, 4} : Finset (ZMod (5 ^ 2))) ×ˢ
        ({0} : Finset (ZMod 2))).card = 3 * 5 := by
      rw [Finset.card_product, Finset.card_product]
      decide
    exact binary_quot_card_ne62 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl hcard)
      he

/-- 例三：数字六点岸 `partnerH61 7` aperiodic、有真实伙伴
`shoreH61 7`、且非 primitive（第三坐标差恒 0）——§3
收缩的 genuine 非 primitive 支真实例，`p = 7 ≠ 5`。 -/
theorem example62_digit_aperiodic_nonprim :
    (¬ ∀ x, x ∈ SquareBatch61A2.partnerH61 7 ↔
        x + (2, 0, 0) ∈ SquareBatch61A2.partnerH61 7) ∧
    (¬ ∀ x, x ∈ SquareBatch61A2.partnerH61 7 ↔
        x + (0, 3, 0) ∈ SquareBatch61A2.partnerH61 7) ∧
    IsSpectralPair (SquareBatch61A2.partnerH61 7)
      (SquareBatch61A2.shoreH61 7) ∧
    ¬ SquareBatch55C.IsPrimitive55
      (SquareBatch61A2.partnerH61 7) := by
  refine ⟨?_, ?_, SquareBatch61A2.spectral_shoreH61.symm, ?_⟩
  · intro hper
    have h0 : (0 : Red 2 3 7) ∈ SquareBatch61A2.partnerH61 7 := by
      unfold SquareBatch61A2.partnerH61
      decide
    have h1 := (hper 0).mp h0
    unfold SquareBatch61A2.partnerH61 at h1
    rw [Finset.mem_product] at h1
    exact absurd h1.1 (by decide)
  · intro hper
    have h0 : (0 : Red 2 3 7) ∈ SquareBatch61A2.partnerH61 7 := by
      unfold SquareBatch61A2.partnerH61
      decide
    have h1 := (hper 0).mp h0
    unfold SquareBatch61A2.partnerH61 at h1
    rw [Finset.mem_product, Finset.mem_product] at h1
    exact absurd h1.2.1 (by decide)
  · intro hprim
    have hmem : ((0, 0, 1) : Red 2 3 7) ∈
        AddSubgroup.closure
          {d | ∃ x ∈ SquareBatch61A2.partnerH61 7,
            ∃ y ∈ SquareBatch61A2.partnerH61 7, x - y = d} := by
      rw [hprim]
      exact AddSubgroup.mem_top _
    have hthird : ∀ d ∈ AddSubgroup.closure
          {d | ∃ x ∈ SquareBatch61A2.partnerH61 7,
            ∃ y ∈ SquareBatch61A2.partnerH61 7, x - y = d},
        d.2.2 = 0 := by
      intro d hd
      induction hd using AddSubgroup.closure_induction with
      | mem d hd =>
        obtain ⟨x, hx, y, hy, rfl⟩ := hd
        unfold SquareBatch61A2.partnerH61 at hx hy
        rw [Finset.mem_product, Finset.mem_product] at hx hy
        have hx3 : x.2.2 = 0 := Finset.mem_singleton.mp hx.2.2
        have hy3 : y.2.2 = 0 := Finset.mem_singleton.mp hy.2.2
        show x.2.2 - y.2.2 = 0
        rw [hx3, hy3, sub_self]
      | zero => rfl
      | add d₁ d₂ _ _ ih₁ ih₂ =>
        show d₁.2.2 + d₂.2.2 = 0
        rw [ih₁, ih₂, add_zero]
      | neg d _ ih =>
        show -d.2.2 = 0
        rw [ih, neg_zero]
    have h1 := hthird _ hmem
    exact absurd h1 (by decide)

/-! ## 验收登记

* 已真证：抽象周期子群/周期元切片回提（横截商岸 +
  消去子群切片 + Gram 因子）；Odd23 `(0,3,0)` 周期
  `3p/6p` 核销、全纤维 `6p` 商岸证书输入消去；
  aperiodic 六点有伙伴 ⇒ `p=5 ∨ 非 primitive`（61A1
  真消费）与六点组装标记输入弱化；BinaryClose
  `(q,0,0)/(0,r,0)/(q,r,0)/(q,0,1)/(0,r,1)/(q,r,1)`
  周期 `qr/2qr` 核销、`(0,0,1)` 化归 `qr`；
  Odd23/BinaryClose 组装输入弱化；三真例。
* 未证（残余，精确）：非 primitive/`p=5` 六点标记本体
  （Bell 10.13/10.14 genuine aperiodic 支，`p=5` 与
  62A1 的 pattern transport 相邻）；无 `(0,3,0)` 周期
  且非全纤维的 `3p/6p` 本体（`6p` 含 `(2,0,0)` 单周期
  支）；无 §4 七类周期的 binary `qr/2qr` 本体。
  顶层双向仍条件，不标过 Lean。
-/

#check @annSubgroup62
#check @card_annSubgroup62
#check @exists_transversal62
#check @exists_common_of_period_subgroup62
#check @exists_common_of_period_elem62
#check @addOrderOf_030_62
#check @addOrderOf_001_62
#check @exists_common_period030_3p6p62
#check @spectralPair_image_add_left62
#check @spectralPair_image_add_right62
#check @primitive_image_add62
#check @period_image_add62
#check @aperiodic_six_nonprimitive_or_p5_62
#check @exists_common_odd23_card_six62
#check @exists_common_fibre6p62
#check @addOrderOf_q00_62
#check @addOrderOf_0r0_62
#check @addOrderOf_qr0_62
#check @addOrderOf_q01_62
#check @addOrderOf_0r1_62
#check @addOrderOf_qr1_62
#check @addOrderOf_001_binary62
#check @exists_common_binary_period62
#check @exists_common_odd23_62
#check @exists_common_binaryClose_62
#check @example62_period030_6p
#check @example62_binary_period_q
#check @example62_digit_aperiodic_nonprim
#print axioms exists_transversal62
#print axioms exists_common_of_period_subgroup62
#print axioms exists_common_of_period_elem62
#print axioms exists_common_period030_3p6p62
#print axioms aperiodic_six_nonprimitive_or_p5_62
#print axioms exists_common_odd23_card_six62
#print axioms exists_common_fibre6p62
#print axioms exists_common_binary_period62
#print axioms exists_common_odd23_62
#print axioms exists_common_binaryClose_62
#print axioms example62_period030_6p
#print axioms example62_binary_period_q
#print axioms example62_digit_aperiodic_nonprim

end PaqBRC.SquareBatch62A2
