module

public import PaqBRC.SquareBatch64B1
public import PaqBRC.SquareBatch65B1
public import PaqBRC.SquareBatch70A1
public import PaqBRC.SquareBatch71A1
public import PaqBRC.SquareBatch72B4
public import PaqBRC.SquareBatch68B1

@[expose] public section

/-!
# 三平方 batch75 项 A5：horOdd 前半
# （投影 CM + 标记 + exactly-one-mismatch 排除）

派单 batch75 A5，纸稿
`coordination/papers/square-odd-common-OR-reflected-profiles.md`
§1–§2。`q r` 奇不同素数，`S Y ⊂ Red q r 2 =
C_{q²}×C_{r²}×C₂` 真谱对、`|S| = q*r`。

## 本文件真证

* §1 **双岸 actual CM + 标记钉死**：64B1
  `tilesG_of_mate`（13A smallpack endpoint 真消费）
  给双岸铺砌，搬到 `Crt q r 2 2 2 1` 后 65A1
  `cm65_of_tiles` 给双岸 CM；T1 + 基数 `q*r` 钉死
  每岸 `sel₀ = {e_q}`、`sel₁ = {e_r}`（`e ∈ {1,2}`）、
  `sel₂ = ∅`（无 binary mark）。
* §2 **横向投影 ordinary two-primary CM**：65B1
  `binary_odd_injOn65` 给两岸投影单射、投影像基数
  `q*r`；投影 pure mark 与 actual 岸相同（PureZero
  和式经投影单射逐项相等），混合零由 actual T2'
  经 Fourier 桥给出，72B4 `cm65_of_profile72` 组装
  `CM65 ((projH ·).image embedH70)`，selected list
  精确为同一 `{e_q} / {e_r}`。
* §3 **exactly-one-mismatch 不可能**（纸稿 §2）：
  抽象坐标核 `mismatch_core75`：固定 full selected
  第二轴 tag、第一轴 selected tag 跑遍 `a ≥ 3` 个值，
  binary tag 鸽巢同值；CM OR（`self_cover65` +
  固定 tag 排除第二轴 selected 首差）迫使第一轴
  差阶恰 `a^(3-e_a)`；binary 同 tag 正交迫使投影
  `Y` 在该频率 Fourier 零；第一轴阶层级 unmarked
  （mismatch）、第二轴阶层级 unmarked（reflected +
  固定 tag 排除 `b^(3-e_b)`），纯案经 cyclotomic
  桥、混合案经 70A1 `no_both_unmarked70` 本体矛盾。
  两朝向实例化（坐标互换 + 投影 swap 的 CM/sel/
  Fourier 桥）排除恰一轴 mismatch。
* §4 **结论签名**：每 mate 标记二分
  `(f_q = 3-e_q ∧ f_r = 3-e_r) ∨ (f_q = e_q ∧
  f_r = e_r)`，及 `S` 标记跨一切 mate 固定的
  common 版（无 mate 时 `S` 标记结论以存在 mate
  为前提条件化，`∀ Y` 部分空真）。both-mismatch
  （`f = e`）排除留 A6 线；本文件不要求未解
  switch supply、不证 horOdd 原签名本体。

## 定义对照

`Red/sliceH/projH/TilesG/TilesWith` 沿
SquareMissing/64B1；`CM65/sel65/digitAt65/
self_cover65/selTuple65_bijective/
cyclotomic_dvd_sum_pow_val65` 沿 65A1；
`binary_odd_injOn65` 沿 65B1；`MixedZero70/
no_both_unmarked70` 沿 70A1；`exists_addOrderOf_eq_pow71`
沿 71A1；`embedH70/fourierH70` 沿 70B1；
`cm65_of_profile72/fourier_embedH70` 沿 72B4；
`foilS68/foilY68` 沿 68B1。本文件新定义仅
`equiv75`（`Red q r 2 ≃+ Crt q r 2 2 2 1` 第三坐标
`2^1 = 2` 识别，同 61A1 `redCrtEquiv61` 形）；
无新 supply Prop，抽象核的输入皆为定理签名中的
显式假设并在主定理真供给。顶层三平方正向仍
conditional，不标双向全过。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch75A5

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.ReverseT1
open PaqBRC.ReverseT2
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch65B1
open PaqBRC.SquareBatch68B1
open PaqBRC.SquareBatch70A1
open PaqBRC.SquareBatch70B1
open PaqBRC.SquareBatch71A1
open PaqBRC.SquareBatch72B4

variable {q r : ℕ} [NeZero q] [NeZero r]

/-! ## §0 `Red q r 2 ≃+ Crt q r 2 2 2 1` 搬运 -/

/-- `Red q r 2 ≃+ Crt q r 2 2 2 1`（第三坐标
`2^1 = 2` 识别，同 61A1 `redCrtEquiv61` 形）。 -/
def equiv75 : Red q r 2 ≃+ CRTBox.Crt q r 2 2 2 1 where
  toFun x := (x.1, x.2.1,
    ZMod.ringEquivCongr (pow_one 2).symm x.2.2)
  invFun x := (x.1, x.2.1,
    ZMod.ringEquivCongr (pow_one 2) x.2.2)
  left_inv x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply ZMod.val_injective
    simp
  right_inv x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply ZMod.val_injective
    simp
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp [map_add]

theorem equiv75_fst (x : Red q r 2) :
    (equiv75 x).1 = x.1 := rfl

theorem equiv75_snd_fst (x : Red q r 2) :
    (equiv75 x).2.1 = x.2.1 := rfl

/-- 铺砌沿加法等价搬运（`TilesG` 形，同 74A1
`tilesG_image_addEquiv74`）。 -/
theorem tilesG_image_addEquiv75 {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq H]
    (e : G ≃+ H) {S : Finset G} (hS : TilesG S) :
    TilesG (S.image e) := by
  obtain ⟨T, hT⟩ := hS
  refine ⟨e '' T, fun z => ?_⟩
  obtain ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, hsum, huniq⟩ := hT (e.symm z)
  refine ⟨(⟨e s, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩,
    ⟨e t, ⟨t, ht, rfl⟩⟩), ?_, ?_⟩
  · show e s + e t = z
    rw [← map_add, hsum, AddEquiv.apply_symm_apply]
  · rintro ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩ hsum'
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨t₀, ht₀, rfl⟩ := ht'
    have hsum₀ : s₀ + t₀ = e.symm z := by
      apply e.injective
      rw [map_add, AddEquiv.apply_symm_apply]
      exact hsum'
    have hpair := huniq (⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩) hsum₀
    have hs_eq : s₀ = s :=
      congrArg (fun a : S × T => a.1.val) hpair
    have ht_eq : t₀ = t :=
      congrArg (fun a : S × T => a.2.val) hpair
    exact Prod.ext (Subtype.ext (congrArg e hs_eq))
      (Subtype.ext (congrArg e ht_eq))

/-- **岸铺砌 ⇒ actual CM**（搬到 `Crt q r 2 2 2 1`
后 65A1 `cm65_of_tiles` 真消费）。 -/
theorem cm_image_equiv75 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {S : Finset (Red q r 2)} (hS : TilesG S) :
    CM65 (S.image equiv75) :=
  cm65_of_tiles hq hr (by norm_num) hqr hq2 hr2
    (tilesG_image_addEquiv75 equiv75 hS)

/-! ## §1 双岸 actual CM + 标记钉死 -/

/-- T1 计数算术核：`s*t = s^a * t^b * 2^c`（`s t`
不同奇素数、`a ≤ 2`）⇒ `a = 1`。 -/
theorem count_eq_one75 {s t a b c : ℕ} (hs : s.Prime)
    (ht : t.Prime) (hst : s ≠ t) (hs2 : s ≠ 2)
    (ha : a ≤ 2) (h : s * t = s ^ a * t ^ b * 2 ^ c) :
    a = 1 := by
  interval_cases a
  · -- a = 0：s ∣ t^b * 2^c
    simp only [pow_zero, one_mul] at h
    have hdvd : s ∣ t ^ b * 2 ^ c := h ▸ Dvd.intro t rfl
    rcases (hs.dvd_mul.mp hdvd) with hd | hd
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hs ht).mp
        (hs.dvd_of_dvd_pow hd)) hst
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hs
        (by norm_num)).mp (hs.dvd_of_dvd_pow hd)) hs2
  · rfl
  · -- a = 2：消去 s 得 s ∣ t
    have h' : t = s * (t ^ b * 2 ^ c) := by
      apply Nat.mul_left_cancel hs.pos
      linear_combination h
    exact absurd ((Nat.prime_dvd_prime_iff_eq hs ht).mp
      ⟨t ^ b * 2 ^ c, h'⟩) hst

/-- **标记钉死**：actual CM 岸基数 `q*r` ⇒
`sel₀ = {e_q}`、`sel₁ = {e_r}`（`e ∈ {1,2}`）、
`sel₂ = ∅`（无 binary mark）。T1 + 计数算术。 -/
theorem exists_marks75 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {S : Finset (Red q r 2)}
    (hCM : CM65 (S.image equiv75)) (hcard : S.card = q * r) :
    ∃ eq er : ℕ, (eq = 1 ∨ eq = 2) ∧ (er = 1 ∨ er = 2)
      ∧ sel65 (S.image equiv75) 0 = {eq}
      ∧ sel65 (S.image equiv75) 1 = {er}
      ∧ sel65 (S.image equiv75) 2 = ∅ := by
  classical
  set X := S.image equiv75 with hXdef
  have hT1 := card_eq_of_finiteT1_65 hCM.1
  rw [hXdef, Finset.card_image_of_injective _
    equiv75.injective, hcard, ← hXdef] at hT1
  have hb0 : (sel65 X 0).card ≤ 2 := by
    have h := sel65_card_le X 0
    simpa [CRTBox.axes] using h
  have hb1 : (sel65 X 1).card ≤ 2 := by
    have h := sel65_card_le X 1
    simpa [CRTBox.axes] using h
  have hb2 : (sel65 X 2).card ≤ 1 := by
    have h := sel65_card_le X 2
    simpa [CRTBox.axes] using h
  have hc0 : (sel65 X 0).card = 1 :=
    count_eq_one75 hq hr hqr hq2 hb0 hT1
  have hc1 : (sel65 X 1).card = 1 := by
    apply count_eq_one75 (a := (sel65 X 1).card)
      (b := (sel65 X 0).card) (c := (sel65 X 2).card)
      hr hq (Ne.symm hqr) hr2 hb1
    linear_combination hT1
  have hc2 : (sel65 X 2).card = 0 := by
    by_contra hne
    have hc2' : (sel65 X 2).card = 1 := by omega
    rw [hc0, hc1, hc2'] at hT1
    simp only [pow_one] at hT1
    have hdvd : 2 ∣ q * r := hT1 ▸ ⟨q * r, by ring⟩
    rcases (Nat.prime_two.dvd_mul.mp hdvd) with hd | hd
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq
        Nat.prime_two hq).mp hd).symm
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq
        Nat.prime_two hr).mp hd).symm
  obtain ⟨eq, heq⟩ := Finset.card_eq_one.mp hc0
  obtain ⟨er, her⟩ := Finset.card_eq_one.mp hc1
  have hbound : ∀ (i : Fin 3) (e : ℕ),
      sel65 X i = {e} → i = 0 ∨ i = 1 → e = 1 ∨ e = 2 := by
    intro i e hsel hi
    have hmem : e ∈ sel65 X i := by
      rw [hsel]; exact Finset.mem_singleton_self e
    have hb := sel65_bounds X i e hmem
    rcases hi with rfl | rfl <;> simp [CRTBox.axes] at hb <;>
      omega
  exact ⟨eq, er, hbound 0 eq heq (Or.inl rfl),
    hbound 1 er her (Or.inr rfl), heq, her,
    Finset.card_eq_zero.mp hc2⟩

/-! ## §2 横向投影 ordinary two-primary CM -/

/-- 投影 pure mark（q 轴）= actual 岸 pure mark：
PureZero 和式经投影单射逐项相等。 -/
theorem sel_projH_fst75 {S : Finset (Red q r 2)}
    (hinj : Set.InjOn (fun y : Red q r 2 => (y.1, y.2.1))
      (↑S : Set (Red q r 2))) :
    sel65 ((projH S).image embedH70) 0
      = sel65 (S.image equiv75) 0 := by
  classical
  ext k
  simp only [mem_sel65]
  constructor
  · rintro ⟨hk1, hk2, hk⟩
    refine ⟨hk1, by simpa [CRTBox.axes] using hk2, ?_⟩
    rw [CRTBox.pureZero_iff] at hk ⊢
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)] at hk
    rw [Finset.sum_image
      (fun x _ y _ h => equiv75.injective h)]
    rw [projH, Finset.sum_image
      (fun x hx y hy h => hinj hx hy h)] at hk
    exact hk
  · rintro ⟨hk1, hk2, hk⟩
    refine ⟨hk1, by simpa [CRTBox.axes] using hk2, ?_⟩
    rw [CRTBox.pureZero_iff] at hk ⊢
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)]
    rw [Finset.sum_image
      (fun x _ y _ h => equiv75.injective h)] at hk
    rw [projH, Finset.sum_image
      (fun x hx y hy h => hinj hx hy h)]
    exact hk

/-- 投影 pure mark（r 轴）= actual 岸 pure mark。 -/
theorem sel_projH_snd75 {S : Finset (Red q r 2)}
    (hinj : Set.InjOn (fun y : Red q r 2 => (y.1, y.2.1))
      (↑S : Set (Red q r 2))) :
    sel65 ((projH S).image embedH70) 1
      = sel65 (S.image equiv75) 1 := by
  classical
  ext k
  simp only [mem_sel65]
  constructor
  · rintro ⟨hk1, hk2, hk⟩
    refine ⟨hk1, by simpa [CRTBox.axes] using hk2, ?_⟩
    rw [CRTBox.pureZero_iff] at hk ⊢
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)] at hk
    rw [Finset.sum_image
      (fun x _ y _ h => equiv75.injective h)]
    rw [projH, Finset.sum_image
      (fun x hx y hy h => hinj hx hy h)] at hk
    exact hk
  · rintro ⟨hk1, hk2, hk⟩
    refine ⟨hk1, by simpa [CRTBox.axes] using hk2, ?_⟩
    rw [CRTBox.pureZero_iff] at hk ⊢
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)]
    rw [Finset.sum_image
      (fun x _ y _ h => equiv75.injective h)] at hk
    rw [projH, Finset.sum_image
      (fun x hx y hy h => hinj hx hy h)]
    exact hk

/-- **Fourier 桥**：投影 two-primary Fourier =
actual 岸在 binary 频率分量为零处的 Fourier
（投影单射下逐项相等）。 -/
theorem fourierH70_projH75 {S : Finset (Red q r 2)}
    (hinj : Set.InjOn (fun y : Red q r 2 => (y.1, y.2.1))
      (↑S : Set (Red q r 2)))
    (ξ : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    fourierH70 (projH S) ξ
      = fourier (S.image equiv75) (ξ.1, ξ.2, 0) := by
  classical
  unfold fourierH70 ReverseDirection.fourier
  rw [projH, Finset.sum_image
    (fun x hx y hy h => hinj hx hy h),
    Finset.sum_image
      (fun x _ y _ h => equiv75.injective h)]
  apply Finset.sum_congr rfl
  intro y _
  simp only [CRTBridge.productChar₂, productChar,
    equiv75_fst, equiv75_snd_fst, mul_zero,
    AddChar.map_zero_eq_one, mul_one]

/-- **投影 ordinary two-primary CM**：actual CM +
标记 + 投影单射 ⇒ 投影 CM、selected list 同一
`{e_q} / {e_r}`、基数 `q*r`（72B4
`cm65_of_profile72` 组装，混合零走 actual T2'）。 -/
theorem cm_projH75 (hq : q.Prime) (hr : r.Prime)
    {S : Finset (Red q r 2)}
    (hCM : CM65 (S.image equiv75)) (hcard : S.card = q * r)
    (hinj : Set.InjOn (fun y : Red q r 2 => (y.1, y.2.1))
      (↑S : Set (Red q r 2)))
    {eq er : ℕ} (heq : eq = 1 ∨ eq = 2)
    (her : er = 1 ∨ er = 2)
    (hsel0 : sel65 (S.image equiv75) 0 = {eq})
    (hsel1 : sel65 (S.image equiv75) 1 = {er}) :
    CM65 ((projH S).image embedH70)
      ∧ sel65 ((projH S).image embedH70) 0 = {eq}
      ∧ sel65 ((projH S).image embedH70) 1 = {er}
      ∧ (projH S).card = q * r := by
  classical
  have hsel0' : sel65 ((projH S).image embedH70) 0
      = {eq} := by rw [sel_projH_fst75 hinj, hsel0]
  have hsel1' : sel65 ((projH S).image embedH70) 1
      = {er} := by rw [sel_projH_snd75 hinj, hsel1]
  have hcardproj : (projH S).card = q * r := by
    rw [projH, Finset.card_image_of_injOn hinj, hcard]
  have hpure0 : CRTBox.PureZero (S.image equiv75) 0 eq := by
    have hmem : eq ∈ sel65 (S.image equiv75) 0 := by
      rw [hsel0]; exact Finset.mem_singleton_self eq
    exact (mem_sel65.mp hmem).2.2
  have hpure1 : CRTBox.PureZero (S.image equiv75) 1 er := by
    have hmem : er ∈ sel65 (S.image equiv75) 1 := by
      rw [hsel1]; exact Finset.mem_singleton_self er
    exact (mem_sel65.mp hmem).2.2
  refine ⟨cm65_of_profile72 hq hr heq her hcardproj
    hsel0' hsel1' ?_, hsel0', hsel1', hcardproj⟩
  intro ξ hξ1 hξ2
  rw [fourierH70_projH75 hinj]
  exact hCM.2 eq er 0 (by omega) (by omega)
    (Nat.zero_le 1) (Or.inr hpure0) (Or.inr hpure1)
    (Or.inl rfl) (by omega) (ξ.1, ξ.2, 0) hξ1 hξ2
    (by simp)

/-! ## §3 exactly-one-mismatch 排除（纸稿 §2） -/

/-- **exactly-one-mismatch 抽象坐标核**（纸稿 §2）：
第一轴 mismatch（`fa ≠ 3-ea`）、第二轴 reflected
（`fb = 3-eb`）不可能。固定第二轴 full selected
tag `0`、第一轴 selected tag 跑遍 `Fin a`（`a ≥ 3`）
的点族，binary tag 鸽巢同值；`hcover`（CM OR
迫使第一轴差阶恰 `a^(3-ea)`，主定理真供给）+
同 tag 正交 Fourier 零（`hfourier`，主定理真供给）
给出投影岸在第一轴 unmarked 层级、第二轴
unmarked（reflected + 固定 tag 排除 `b^(3-eb)`）
层级的 Fourier 零，纯案 cyclotomic 桥、混合案
70A1 `no_both_unmarked70` 本体矛盾。 -/
theorem mismatch_core75 {a b : ℕ} [NeZero a] [NeZero b]
    (ha : a.Prime) (hb : b.Prime) (ha2 : a ≠ 2)
    (hb2 : b ≠ 2) (hab : a ≠ b)
    {ι : Type*} {S : Finset ι}
    {c1 : ι → ZMod (a ^ 2)} {c2 : ι → ZMod (b ^ 2)}
    {tag : ι → ZMod 2}
    {ea eb fa fb : ℕ} (hea : ea = 1 ∨ ea = 2)
    (heb : eb = 1 ∨ eb = 2) (hfa : fa = 1 ∨ fa = 2)
    (hfb : fb = 1 ∨ fb = 2)
    (hpoints : ∀ i : Fin a, ∃ s ∈ S,
      digitAt65 ea (c1 s) = i.val
        ∧ digitAt65 eb (c2 s) = 0)
    (hcover : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' →
      digitAt65 eb (c2 s) = digitAt65 eb (c2 s') →
      addOrderOf (c1 s' - c1 s) = a ^ (3 - ea))
    {Yp : Finset (ZMod (a ^ 2) × ZMod (b ^ 2))}
    (hCMY : CM65 (Yp.image (embedH70 (q := a) (r := b))))
    (hselY0 : sel65 (Yp.image (embedH70 (q := a) (r := b)))
      0 = {fa})
    (hselY1 : sel65 (Yp.image (embedH70 (q := a) (r := b)))
      1 = {fb})
    (hfourier : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' →
      tag s' = tag s →
      fourier (Yp.image (embedH70 (q := a) (r := b)))
        (c1 s' - c1 s, c2 s' - c2 s, 0) = 0)
    (hmis : fa ≠ 3 - ea) (hrefl : fb = 3 - eb) : False := by
  classical
  choose pt hpt using hpoints
  have ha3 : 3 ≤ a := by
    have h := ha.two_le
    omega
  obtain ⟨i, i', hii, htag⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (f := fun i : Fin a => tag (pt i)) (by
        simp [Fintype.card_fin, ZMod.card]
        omega)
  set s := pt i with hsdef
  set s' := pt i' with hs'def
  obtain ⟨hsS, hs1, hs2⟩ := hpt i
  obtain ⟨hs'S, hs'1, hs'2⟩ := hpt i'
  have hsne : s ≠ s' := by
    intro h
    apply hii
    apply Fin.ext
    have h' : pt i = pt i' := h
    rw [← hs1, ← hs'1, h']
  have hord1 : addOrderOf (c1 s' - c1 s) = a ^ (3 - ea) :=
    hcover s hsS s' hs'S hsne (by rw [hs2, hs'2])
  have hfour : fourier
      (Yp.image (embedH70 (q := a) (r := b)))
      (c1 s' - c1 s, c2 s' - c2 s, 0) = 0 :=
    hfourier s hsS s' hs'S hsne htag.symm
  obtain ⟨k, hk2, hkord⟩ :=
    exists_addOrderOf_eq_pow71 hb (c2 s' - c2 s)
  have hkfb : k ≠ fb := by
    intro hk
    subst hk
    rw [hrefl] at hkord
    have hdigit := digitAt65_ne_of_order hb
      (show 1 ≤ eb ∧ eb ≤ 2 by omega) hkord
    rw [hs2, hs'2] at hdigit
    exact hdigit rfl
  by_cases hk0 : k = 0
  · -- 纯第一轴 unmarked 零：cyclotomic 桥
    subst hk0
    have hc2 : c2 s' - c2 s = 0 := by
      apply AddMonoid.addOrderOf_eq_one_iff.mp
      simpa using hkord
    rw [hc2] at hfour
    have hsum : ∑ z ∈ Yp.image (embedH70 (q := a) (r := b)),
        ZMod.stdAddChar (z.1 * (c1 s' - c1 s)) = 0 := by
      rw [← hfour]
      unfold ReverseDirection.fourier
      apply Finset.sum_congr rfl
      intro z _
      simp [productChar]
    have hdvd := cyclotomic_dvd_sum_pow_val65 ha
      (v := 3 - ea) (by omega) hord1 hsum
    have hpure : CRTBox.PureZero
        (Yp.image (embedH70 (q := a) (r := b))) 0
        (3 - ea) := by
      apply (cyclotomic_dvd_axisMask_iff_pureZero
        (X := Yp.image (embedH70 (q := a) (r := b)))
        (i := 0) (k := 3 - ea) (by omega)).mp
      exact hdvd
    have hmem : 3 - ea ∈ sel65
        (Yp.image (embedH70 (q := a) (r := b))) 0 :=
      mem_sel65.mpr ⟨by omega, by
        simp [CRTBox.axes]; omega, hpure⟩
    rw [hselY0] at hmem
    exact (Ne.symm hmis) (Finset.mem_singleton.mp hmem)
  · -- 混合 both-unmarked 零：70A1 本体
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    exact no_both_unmarked70 ha hb (by norm_num) hab ha2
      hb2 hCMY (i := 3 - ea) (j := k) (by omega) (by omega)
      hk1 hk2
      (by rw [hselY0]; simp [Ne.symm hmis])
      (by rw [hselY1]; simp [hkfb])
      ⟨(c1 s' - c1 s, c2 s' - c2 s, 0), hord1, hkord,
        hfour⟩

/-- 投影 swap 的 sel（第一轴 = 原第二轴）。 -/
theorem sel_swap_projH_fst75
    {Yp : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} :
    sel65 ((Yp.image Prod.swap).image
        (embedH70 (q := r) (r := q))) 0
      = sel65 (Yp.image (embedH70 (q := q) (r := r))) 1 := by
  classical
  ext k
  simp only [mem_sel65]
  constructor
  · rintro ⟨hk1, hk2, hk⟩
    refine ⟨hk1, by simpa [CRTBox.axes] using hk2, ?_⟩
    rw [CRTBox.pureZero_iff] at hk ⊢
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)] at hk
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)]
    rw [Finset.sum_image (fun x _ y _ h =>
      Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))]
      at hk
    rw [← hk]
    apply Finset.sum_congr rfl
    intro x _
    rfl
  · rintro ⟨hk1, hk2, hk⟩
    refine ⟨hk1, by simpa [CRTBox.axes] using hk2, ?_⟩
    rw [CRTBox.pureZero_iff] at hk ⊢
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)] at hk
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)]
    rw [Finset.sum_image (fun x _ y _ h =>
      Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))]
    rw [← hk]
    apply Finset.sum_congr rfl
    intro x _
    rfl

/-- 投影 swap 的 sel（第二轴 = 原第一轴）。 -/
theorem sel_swap_projH_snd75
    {Yp : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} :
    sel65 ((Yp.image Prod.swap).image
        (embedH70 (q := r) (r := q))) 1
      = sel65 (Yp.image (embedH70 (q := q) (r := r))) 0 := by
  classical
  ext k
  simp only [mem_sel65]
  constructor
  · rintro ⟨hk1, hk2, hk⟩
    refine ⟨hk1, by simpa [CRTBox.axes] using hk2, ?_⟩
    rw [CRTBox.pureZero_iff] at hk ⊢
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)] at hk
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)]
    rw [Finset.sum_image (fun x _ y _ h =>
      Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))]
      at hk
    rw [← hk]
    apply Finset.sum_congr rfl
    intro x _
    rfl
  · rintro ⟨hk1, hk2, hk⟩
    refine ⟨hk1, by simpa [CRTBox.axes] using hk2, ?_⟩
    rw [CRTBox.pureZero_iff] at hk ⊢
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)] at hk
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)]
    rw [Finset.sum_image (fun x _ y _ h =>
      Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))]
    rw [← hk]
    apply Finset.sum_congr rfl
    intro x _
    rfl

/-- 投影 swap 的 two-primary Fourier。 -/
theorem fourierH70_swap75
    {Yp : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (ξ : ZMod (r ^ 2) × ZMod (q ^ 2)) :
    fourierH70 (Yp.image Prod.swap) ξ
      = fourierH70 Yp (ξ.2, ξ.1) := by
  classical
  unfold fourierH70
  rw [Finset.sum_image (fun x _ y _ h =>
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))]
  apply Finset.sum_congr rfl
  intro x _
  simp only [CRTBridge.productChar₂, Prod.swap]
  ring

/-- 投影 swap 的嵌入 Fourier。 -/
theorem fourier_swap_projH75
    {Yp : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (ξ : ZMod (r ^ 2) × ZMod (q ^ 2)) :
    fourier ((Yp.image Prod.swap).image
        (embedH70 (q := r) (r := q))) (ξ.1, ξ.2, 0)
      = fourier (Yp.image (embedH70 (q := q) (r := r)))
        (ξ.2, ξ.1, 0) := by
  classical
  unfold ReverseDirection.fourier
  rw [Finset.sum_image
    (fun x _ y _ h => embedH70_injective h),
    Finset.sum_image (fun x _ y _ h =>
      Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
    Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [productChar, embedH70, Prod.swap, mul_zero,
    AddChar.map_zero_eq_one, mul_one]
  ring

/-- **投影 swap 的 ordinary two-primary CM**：
selected list 互换、基数 `r*q`（72B4 组装核 +
原投影 T2' 混合零经 swap Fourier 桥）。 -/
theorem cm_swap_projH75 (hq : q.Prime) (hr : r.Prime)
    {Yp : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (Yp.image (embedH70 (q := q) (r := r))))
    (hcard : Yp.card = q * r)
    {fq fr : ℕ} (hfq : fq = 1 ∨ fq = 2)
    (hfr : fr = 1 ∨ fr = 2)
    (hsel0 : sel65 (Yp.image (embedH70 (q := q) (r := r)))
      0 = {fq})
    (hsel1 : sel65 (Yp.image (embedH70 (q := q) (r := r)))
      1 = {fr}) :
    CM65 ((Yp.image Prod.swap).image
        (embedH70 (q := r) (r := q)))
      ∧ sel65 ((Yp.image Prod.swap).image
          (embedH70 (q := r) (r := q))) 0 = {fr}
      ∧ sel65 ((Yp.image Prod.swap).image
          (embedH70 (q := r) (r := q))) 1 = {fq}
      ∧ (Yp.image Prod.swap).card = r * q := by
  classical
  have hsel0' : sel65 ((Yp.image Prod.swap).image
      (embedH70 (q := r) (r := q))) 0 = {fr} := by
    rw [sel_swap_projH_fst75, hsel1]
  have hsel1' : sel65 ((Yp.image Prod.swap).image
      (embedH70 (q := r) (r := q))) 1 = {fq} := by
    rw [sel_swap_projH_snd75, hsel0]
  have hcard' : (Yp.image Prod.swap).card = r * q := by
    rw [Finset.card_image_of_injective _
      (fun x y h => Prod.ext (congrArg Prod.snd h)
        (congrArg Prod.fst h)), hcard, mul_comm]
  have hpure0 : CRTBox.PureZero
      (Yp.image (embedH70 (q := q) (r := r))) 0 fq := by
    have hmem : fq ∈ sel65
        (Yp.image (embedH70 (q := q) (r := r))) 0 := by
      rw [hsel0]; exact Finset.mem_singleton_self fq
    exact (mem_sel65.mp hmem).2.2
  have hpure1 : CRTBox.PureZero
      (Yp.image (embedH70 (q := q) (r := r))) 1 fr := by
    have hmem : fr ∈ sel65
        (Yp.image (embedH70 (q := q) (r := r))) 1 := by
      rw [hsel1]; exact Finset.mem_singleton_self fr
    exact (mem_sel65.mp hmem).2.2
  refine ⟨cm65_of_profile72 hr hq hfr hfq hcard'
    hsel0' hsel1' ?_, hsel0', hsel1', hcard'⟩
  intro ξ hξ1 hξ2
  rw [fourierH70_swap75]
  exact (fourier_embedH70 Yp (ξ.2, ξ.1, 0)).symm.trans
    (hCM.2 fq fr 0 (by omega) (by omega)
    (Nat.zero_le 0) (Or.inr hpure0) (Or.inr hpure1)
    (Or.inl rfl) (by omega) (ξ.2, ξ.1, 0) hξ2 hξ1
    (by simp))

/-! ## §4 selected tag 全实现 + CM OR 首差 + 同 tag 正交 -/

/-- **selected tag 全实现**：actual CM 岸每对字面
selected tag `(i, j)` 恰有一点实现（65A1
`selTuple65_bijective` 满射半边；binary 轴无
selected 位）。 -/
theorem exists_tag_point75 (hq : q.Prime) (hr : r.Prime)
    {S : Finset (Red q r 2)}
    (hCM : CM65 (S.image equiv75)) {eq er : ℕ}
    (hsel0 : sel65 (S.image equiv75) 0 = {eq})
    (hsel1 : sel65 (S.image equiv75) 1 = {er})
    (hsel2 : sel65 (S.image equiv75) 2 = ∅)
    (i : Fin q) (j : Fin r) :
    ∃ s ∈ S, digitAt65 eq s.1 = i.val
      ∧ digitAt65 er s.2.1 = j.val := by
  classical
  have hbij := selTuple65_bijective hq hr (by norm_num) hCM
  obtain ⟨⟨x, hx⟩, htx⟩ := hbij.surjective
    (fun _ => i, fun _ => j,
      fun γ => (Finset.notMem_empty γ.val
        (hsel2 ▸ γ.property)).elim)
  obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨s, hsS, ?_, ?_⟩
  · have h1 := congrFun (congrArg Prod.fst htx)
      ⟨eq, by rw [hsel0]; exact Finset.mem_singleton_self eq⟩
    have h2 := congrArg Fin.val h1
    simpa [selTuple65, equiv75_fst] using h2
  · have h1 := congrFun (congrArg (fun t => t.2.1) htx)
      ⟨er, by rw [hsel1]; exact Finset.mem_singleton_self er⟩
    have h2 := congrArg Fin.val h1
    simpa [selTuple65, equiv75_snd_fst] using h2

/-- **CM OR 首差（q 朝向）**：两不同点 r selected
tag 相同 ⇒ q 差阶恰 `q^(3-e_q)`（`self_cover65`
三选一中 r 选被固定 tag 排除、binary 选为空）。 -/
theorem cover_fst75 (hq : q.Prime) (hr : r.Prime)
    {S : Finset (Red q r 2)}
    (hCM : CM65 (S.image equiv75)) {eq er : ℕ}
    (heq : eq = 1 ∨ eq = 2) (her : er = 1 ∨ er = 2)
    (hsel0 : sel65 (S.image equiv75) 0 = {eq})
    (hsel1 : sel65 (S.image equiv75) 1 = {er})
    (hsel2 : sel65 (S.image equiv75) 2 = ∅)
    {s s' : Red q r 2} (hs : s ∈ S) (hs' : s' ∈ S)
    (hne : s ≠ s')
    (hdigit : digitAt65 er s.2.1
      = digitAt65 er s'.2.1) :
    addOrderOf (s'.1 - s.1) = q ^ (3 - eq) := by
  rcases self_cover65 hq hr (by norm_num) hCM
      (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
      (Finset.mem_image.mpr ⟨s', hs', rfl⟩)
      (fun h => hne (equiv75.injective h)) with
    ⟨α, hα, hord⟩ | ⟨β, hβ, hord⟩ | ⟨γ, hγ, -⟩
  · rw [hsel0] at hα
    rw [Finset.mem_singleton.mp hα] at hord
    exact hord
  · rw [hsel1] at hβ
    rw [Finset.mem_singleton.mp hβ] at hord
    have hdigit' := digitAt65_ne_of_order hr
      (show 1 ≤ er ∧ er ≤ 2 by omega) hord
    exact absurd hdigit hdigit'
  · rw [hsel2] at hγ
    exact absurd hγ (Finset.notMem_empty γ)

/-- **CM OR 首差（r 朝向）**：两不同点 q selected
tag 相同 ⇒ r 差阶恰 `r^(3-e_r)`。 -/
theorem cover_snd75 (hq : q.Prime) (hr : r.Prime)
    {S : Finset (Red q r 2)}
    (hCM : CM65 (S.image equiv75)) {eq er : ℕ}
    (heq : eq = 1 ∨ eq = 2) (her : er = 1 ∨ er = 2)
    (hsel0 : sel65 (S.image equiv75) 0 = {eq})
    (hsel1 : sel65 (S.image equiv75) 1 = {er})
    (hsel2 : sel65 (S.image equiv75) 2 = ∅)
    {s s' : Red q r 2} (hs : s ∈ S) (hs' : s' ∈ S)
    (hne : s ≠ s')
    (hdigit : digitAt65 eq s.1 = digitAt65 eq s'.1) :
    addOrderOf (s'.2.1 - s.2.1) = r ^ (3 - er) := by
  rcases self_cover65 hq hr (by norm_num) hCM
      (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
      (Finset.mem_image.mpr ⟨s', hs', rfl⟩)
      (fun h => hne (equiv75.injective h)) with
    ⟨α, hα, hord⟩ | ⟨β, hβ, hord⟩ | ⟨γ, hγ, -⟩
  · rw [hsel0] at hα
    rw [Finset.mem_singleton.mp hα] at hord
    have hdigit' := digitAt65_ne_of_order hq
      (show 1 ≤ eq ∧ eq ≤ 2 by omega) hord
    exact absurd hdigit hdigit'
  · rw [hsel1] at hβ
    rw [Finset.mem_singleton.mp hβ] at hord
    exact hord
  · rw [hsel2] at hγ
    exact absurd hγ (Finset.notMem_empty γ)

/-- **同 binary tag 正交 ⇒ 投影 Fourier 零**：
`S` 两不同点 binary tag 相同 ⇒ 投影 `Y` 在横向
差频率 Fourier 消失（真谱正交 + 投影单射逐项桥；
不假设 switch/投影谱性）。 -/
theorem fourier_projH_of_same_tag75
    {S Y : Finset (Red q r 2)} (hs : IsSpectralPair S Y)
    (hinjY : Set.InjOn (fun y : Red q r 2 => (y.1, y.2.1))
      (↑Y : Set (Red q r 2)))
    {s s' : Red q r 2} (hsS : s ∈ S) (hs'S : s' ∈ S)
    (hne : s ≠ s') (htag : s'.2.2 = s.2.2) :
    fourier ((projH Y).image embedH70)
      (s'.1 - s.1, s'.2.1 - s.2.1, 0) = 0 := by
  classical
  have hfour : fourier Y (s' - s) = 0 :=
    (isSpectralPair_iff_fourier.mp hs.symm).2 s hsS s' hs'S
      hne
  rw [← hfour]
  unfold ReverseDirection.fourier
  rw [Finset.sum_image
    (fun x _ y _ h => embedH70_injective h), projH,
    Finset.sum_image (fun x hx y hy h => hinjY hx hy h)]
  apply Finset.sum_congr rfl
  intro y _
  simp [productChar, embedH70, htag]

/-! ## §5 主结论：标记二分（reflected 或 both-mismatch） -/

/-- **horOdd 前半主定理（per-mate）**：`q r` 奇不同
素数、`S Y` 真谱对、`|S| = q*r` ⇒ 双岸 actual CM
标记 `e_q e_r / f_q f_r ∈ {1,2}`（无 binary mark）、
双岸投影 ordinary two-primary CM 且 selected list
精确同一、投影单射/基数 `q*r`，且标记二分
`(f_q = 3-e_q ∧ f_r = 3-e_r) ∨ (f_q = e_q ∧
f_r = e_r)`——exactly-one-mismatch 不可能
（纸稿 §1–§2）；both-mismatch 排除留 A6 线。 -/
theorem horOdd_profile75 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {S Y : Finset (Red q r 2)} (hS : S.Nonempty)
    (hcard : S.card = q * r) (hs : IsSpectralPair S Y) :
    ∃ eq er fq fr : ℕ,
      (eq = 1 ∨ eq = 2) ∧ (er = 1 ∨ er = 2)
      ∧ (fq = 1 ∨ fq = 2) ∧ (fr = 1 ∨ fr = 2)
      ∧ CM65 (S.image equiv75)
      ∧ sel65 (S.image equiv75) 0 = {eq}
      ∧ sel65 (S.image equiv75) 1 = {er}
      ∧ sel65 (S.image equiv75) 2 = ∅
      ∧ CM65 (Y.image equiv75)
      ∧ sel65 (Y.image equiv75) 0 = {fq}
      ∧ sel65 (Y.image equiv75) 1 = {fr}
      ∧ sel65 (Y.image equiv75) 2 = ∅
      ∧ CM65 ((projH S).image embedH70)
      ∧ sel65 ((projH S).image embedH70) 0 = {eq}
      ∧ sel65 ((projH S).image embedH70) 1 = {er}
      ∧ (projH S).card = q * r
      ∧ CM65 ((projH Y).image embedH70)
      ∧ sel65 ((projH Y).image embedH70) 0 = {fq}
      ∧ sel65 ((projH Y).image embedH70) 1 = {fr}
      ∧ (projH Y).card = q * r
      ∧ Set.InjOn (fun y : Red q r 2 => (y.1, y.2.1))
          (↑S : Set (Red q r 2))
      ∧ Set.InjOn (fun y : Red q r 2 => (y.1, y.2.1))
          (↑Y : Set (Red q r 2))
      ∧ ((fq = 3 - eq ∧ fr = 3 - er)
          ∨ (fq = eq ∧ fr = er)) := by
  classical
  obtain ⟨htilesS, htilesY⟩ := tilesG_of_mate hq hr
    (by norm_num) hqr (Ne.symm hq2) (Ne.symm hr2) hS hs
  have hCMS : CM65 (S.image equiv75) :=
    cm_image_equiv75 hq hr hq2 hr2 hqr htilesS
  have hCMY : CM65 (Y.image equiv75) :=
    cm_image_equiv75 hq hr hq2 hr2 hqr htilesY
  have hcardY : Y.card = q * r := by
    rw [← hs.card_eq]; exact hcard
  obtain ⟨eq, er, heq, her, hselS0, hselS1, hselS2⟩ :=
    exists_marks75 hq hr hq2 hr2 hqr hCMS hcard
  obtain ⟨fq, fr, hfq, hfr, hselY0, hselY1, hselY2⟩ :=
    exists_marks75 hq hr hq2 hr2 hqr hCMY hcardY
  obtain ⟨hinjY, hinjS, -, -⟩ :=
    binary_odd_injOn65 hq hr hq2 hr2 hs hcard
  obtain ⟨hCMprojS, hselprojS0, hselprojS1, hcardprojS⟩ :=
    cm_projH75 hq hr hCMS hcard hinjS heq her hselS0 hselS1
  obtain ⟨hCMprojY, hselprojY0, hselprojY1, hcardprojY⟩ :=
    cm_projH75 hq hr hCMY hcardY hinjY hfq hfr hselY0 hselY1
  have hdich : (fq = 3 - eq ∧ fr = 3 - er)
      ∨ (fq = eq ∧ fr = er) := by
    by_cases hfq' : fq = 3 - eq <;>
      by_cases hfr' : fr = 3 - er
    · exact Or.inl ⟨hfq', hfr'⟩
    · -- q reflected、r mismatch：坐标互换核
      exfalso
      obtain ⟨hCMswap, hselswap0, hselswap1, -⟩ :=
        cm_swap_projH75 hq hr hCMprojY hcardprojY hfq hfr
          hselprojY0 hselprojY1
      exact mismatch_core75 (a := r) (b := q) hr hq hr2 hq2
        (Ne.symm hqr) her heq hfr hfq
        (fun i => by
          obtain ⟨s, hsS, h1, h2⟩ := exists_tag_point75
            hq hr hCMS hselS0 hselS1 hselS2
            ⟨0, hq.pos⟩ i
          exact ⟨s, hsS, h2, h1⟩)
        (fun s hsS s' hs'S hne hdigit =>
          cover_snd75 hq hr hCMS heq her hselS0 hselS1
            hselS2 hsS hs'S hne hdigit)
        hCMswap hselswap0 hselswap1
        (fun s hsS s' hs'S hne htag =>
          (fourier_swap_projH75 (Yp := projH Y)
            (s'.2.1 - s.2.1, s'.1 - s.1)).trans
            (fourier_projH_of_same_tag75 hs hinjY
              hsS hs'S hne htag))
        hfr' hfq'
    · -- q mismatch、r reflected：直核
      exfalso
      exact mismatch_core75 (a := q) (b := r) hq hr hq2 hr2
        hqr heq her hfq hfr
        (fun i => exists_tag_point75 hq hr hCMS hselS0
          hselS1 hselS2 i ⟨0, hr.pos⟩)
        (fun s hsS s' hs'S hne hdigit =>
          cover_fst75 hq hr hCMS heq her hselS0 hselS1
            hselS2 hsS hs'S hne hdigit)
        hCMprojY hselprojY0 hselprojY1
        (fun s hsS s' hs'S hne htag =>
          fourier_projH_of_same_tag75 hs hinjY hsS hs'S
            hne htag)
        hfq' hfr'
    · -- both mismatch：f = e
      refine Or.inr ⟨?_, ?_⟩ <;>
        rcases heq with rfl | rfl <;>
        rcases her with rfl | rfl <;>
        rcases hfq with rfl | rfl <;>
        rcases hfr with rfl | rfl <;> omega
  exact ⟨eq, er, fq, fr, heq, her, hfq, hfr, hCMS,
    hselS0, hselS1, hselS2, hCMY, hselY0, hselY1,
    hselY2, hCMprojS, hselprojS0, hselprojS1,
    hcardprojS, hCMprojY, hselprojY0, hselprojY1,
    hcardprojY, hinjS, hinjY, hdich⟩

/-- **horOdd 前半 common 版**：`S` 标记 `e_q e_r`
跨一切 mate 固定（无 mate 时 `S` 侧结论以存在
mate 为前提条件化、`∀ Y` 部分空真）；每 mate
标记二分 reflected / both-mismatch，投影 CM/
selected list/基数/单射精确。供协调组装与 A6
线消费。 -/
theorem horOdd_common_profile75 (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r) {S : Finset (Red q r 2)}
    (hS : S.Nonempty) (hcard : S.card = q * r) :
    ∃ eq er : ℕ, (eq = 1 ∨ eq = 2) ∧ (er = 1 ∨ er = 2)
      ∧ ((∃ Y : Finset (Red q r 2), IsSpectralPair S Y)
        → CM65 (S.image equiv75)
          ∧ sel65 (S.image equiv75) 0 = {eq}
          ∧ sel65 (S.image equiv75) 1 = {er}
          ∧ sel65 (S.image equiv75) 2 = ∅
          ∧ CM65 ((projH S).image embedH70)
          ∧ sel65 ((projH S).image embedH70) 0 = {eq}
          ∧ sel65 ((projH S).image embedH70) 1 = {er}
          ∧ (projH S).card = q * r
          ∧ Set.InjOn (fun y : Red q r 2 => (y.1, y.2.1))
              (↑S : Set (Red q r 2)))
      ∧ ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∃ fq fr : ℕ, (fq = 1 ∨ fq = 2)
          ∧ (fr = 1 ∨ fr = 2)
          ∧ CM65 (Y.image equiv75)
          ∧ sel65 (Y.image equiv75) 0 = {fq}
          ∧ sel65 (Y.image equiv75) 1 = {fr}
          ∧ sel65 (Y.image equiv75) 2 = ∅
          ∧ CM65 ((projH Y).image embedH70)
          ∧ sel65 ((projH Y).image embedH70) 0 = {fq}
          ∧ sel65 ((projH Y).image embedH70) 1 = {fr}
          ∧ (projH Y).card = q * r
          ∧ Set.InjOn (fun y : Red q r 2 => (y.1, y.2.1))
              (↑Y : Set (Red q r 2))
          ∧ ((fq = 3 - eq ∧ fr = 3 - er)
              ∨ (fq = eq ∧ fr = er)) := by
  classical
  by_cases hmate : ∃ Y : Finset (Red q r 2),
      IsSpectralPair S Y
  · obtain ⟨Y0, hY0⟩ := hmate
    obtain ⟨eq, er, fq0, fr0, heq, her, -, -, hCMS,
      hselS0, hselS1, hselS2, -, -, -, -, hCMprojS,
      hselprojS0, hselprojS1, hcardprojS, -, -, -, -,
      hinjS, -, -⟩ :=
      horOdd_profile75 hq hr hq2 hr2 hqr hS hcard hY0
    refine ⟨eq, er, heq, her,
      fun _ => ⟨hCMS, hselS0, hselS1, hselS2, hCMprojS,
        hselprojS0, hselprojS1, hcardprojS, hinjS⟩,
      fun Y hY => ?_⟩
    obtain ⟨eq', er', fq, fr, -, -, hfq, hfr, -,
      hselS0', hselS1', -, hCMY, hselY0, hselY1,
      hselY2, -, -, -, -, hCMprojY, hselprojY0,
      hselprojY1, hcardprojY, -, hinjY, hdich⟩ :=
      horOdd_profile75 hq hr hq2 hr2 hqr hS hcard hY
    have heq' : eq' = eq :=
      Finset.singleton_inj.mp (hselS0'.symm.trans hselS0)
    have her' : er' = er :=
      Finset.singleton_inj.mp (hselS1'.symm.trans hselS1)
    subst heq'
    subst her'
    exact ⟨fq, fr, hfq, hfr, hCMY, hselY0, hselY1,
      hselY2, hCMprojY, hselprojY0, hselprojY1,
      hcardprojY, hinjY, hdich⟩
  · exact ⟨1, 1, Or.inl rfl, Or.inl rfl,
      fun h => absurd h hmate,
      fun Y hY => absurd ⟨Y, hY⟩ hmate⟩

/-! ## §6 回归真例与验收 -/

/-- **回归真例（q=3, r=5）**：foil 真谱对上主定理
真调用：标记二分、投影 CM/基数、common 版皆真
供给（非 decide 绕过）。 -/
theorem example75 :
    (∃ eq er fq fr : ℕ,
      (eq = 1 ∨ eq = 2) ∧ (er = 1 ∨ er = 2)
      ∧ (fq = 1 ∨ fq = 2) ∧ (fr = 1 ∨ fr = 2)
      ∧ CM65 ((projH (foilY68 3 5)).image embedH70)
      ∧ (projH (foilY68 3 5)).card = 3 * 5
      ∧ ((fq = 3 - eq ∧ fr = 3 - er)
          ∨ (fq = eq ∧ fr = er)))
    ∧ ∃ eq er : ℕ, (eq = 1 ∨ eq = 2)
      ∧ (er = 1 ∨ er = 2)
      ∧ ∀ Y : Finset (Red 3 5 2),
        IsSpectralPair (foilS68 3 5) Y →
        ∃ fq fr : ℕ, (fq = 1 ∨ fq = 2)
          ∧ (fr = 1 ∨ fr = 2)
          ∧ ((fq = 3 - eq ∧ fr = 3 - er)
              ∨ (fq = eq ∧ fr = er)) := by
  have hs : IsSpectralPair (foilS68 3 5) (foilY68 3 5) :=
    foil68_spectral (by norm_num) (by norm_num)
  have hcard : (foilS68 3 5).card = 3 * 5 := foilS68_card
  obtain ⟨eq, er, fq, fr, heq, her, hfq, hfr, -, -, -,
    -, -, -, -, -, -, -, -, -, hCMprojY, -, -,
    hcardprojY, -, -, hdich⟩ :=
    horOdd_profile75 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      foilS68_nonempty hcard hs
  obtain ⟨eq', er', heq', her', -, hcommon⟩ :=
    horOdd_common_profile75 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      foilS68_nonempty hcard
  refine ⟨⟨eq, er, fq, fr, heq, her, hfq, hfr, hCMprojY,
    hcardprojY, hdich⟩, eq', er', heq', her',
    fun Y hY => ?_⟩
  obtain ⟨fq', fr', hfq', hfr', -, -, -, -, -, -, -,
    -, -, hdich'⟩ := hcommon Y hY
  exact ⟨fq', fr', hfq', hfr', hdich'⟩

#check @equiv75
#check @cm_image_equiv75
#check @count_eq_one75
#check @exists_marks75
#check @sel_projH_fst75
#check @sel_projH_snd75
#check @fourierH70_projH75
#check @cm_projH75
#check @mismatch_core75
#check @sel_swap_projH_fst75
#check @sel_swap_projH_snd75
#check @fourierH70_swap75
#check @fourier_swap_projH75
#check @cm_swap_projH75
#check @exists_tag_point75
#check @cover_fst75
#check @cover_snd75
#check @fourier_projH_of_same_tag75
#check @horOdd_profile75
#check @horOdd_common_profile75
#check @example75

#print axioms cm_image_equiv75
#print axioms exists_marks75
#print axioms cm_projH75
#print axioms mismatch_core75
#print axioms cm_swap_projH75
#print axioms exists_tag_point75
#print axioms cover_fst75
#print axioms cover_snd75
#print axioms fourier_projH_of_same_tag75
#print axioms horOdd_profile75
#print axioms horOdd_common_profile75
#print axioms example75

/-! ## 残余登记

* both-mismatch（`f_q = e_q ∧ f_r = e_r`）排除
  不在本文件（A6 线，纸稿 §3–§5）；本文件结论
  恰为二分 reflected ∨ both-mismatch，未证
  horOdd 原签名本体、未标双向全过。
* 未要求/未证 switch supply；投影谱性未声称
  （投影只是 ordinary two-primary CM）。
* 无 mate 时 `S` 标记不存在（smallpack 需 mate），
  common 版以存在 mate 条件化 `S` 侧结论。
-/

end PaqBRC.SquareBatch75A5
