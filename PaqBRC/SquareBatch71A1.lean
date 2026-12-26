module

public import PaqBRC.SquareBatch70A1
public import PaqBRC.SquareBatch70B1

@[expose] public section

/-!
# 三平方 batch71 项 A1：discharge hNoBoth + same-mate common reflected CM

派单 batch71 A1（最高优先）。70A1 `no_both_unmarked70` /
`mate_diff_not_both_unmarked70` 已真证（两素数任意指数、
第三轴指数 0）；70B1 `exists_common_compD70` 以显式假设
`hNoBoth` 引用之。本文件：

* §1 一般指数 mate-cover 无条件真证：CM 源 `X ⊆
  Crt p q r a b 0` 的一切真谱 mate `B` 满足
  `MateCover65 X B`（两分量阶皆非零用 70A1 mate 差阶
  consumer；恰一非零用纯单轴差 marked
  `mateCover65_pure`；皆零与两点不同矛盾）。随之
  `TilesWith B ↑(dBox65 X)` 与 OR（和唯一性）对一切
  mate 共用同一 canonical complement `dBox65 X`。
* §2 dummy 素数转移：square 嵌入 `embedH70` 第三轴
  dummy 素数是字面 `2`，`q = 2` 或 `r = 2` 时 70A1
  签名的三素数两两不同不成立。故证 `embedS71 s`
  （任意 dummy `s`、指数 0）下 `sel65` 两轴、`CM65`、
  谱对皆与 dummy 无关，再选 `s ≠ q, r` 的素数实例化
  §1，真正 discharge `exists_common_compD70` 的
  `hNoBoth`，得无该假设的 `exists_common_compD71`，
  并实例化 square `qr` 基数形。
* §3 same-mate common reflected CM：`B ⊕ dBox65 X`
  铺砌 ⇒ `CM65 B`（`cm65_of_tiles`）；`dBox65` 的
  Fourier 在 reflected selected 阶元组（可 inactive）
  非零（65A1 `axisFourier65_eq_zero_iff`：自由 digit
  块零点恰在自身反射阶），铺砌卷积迫使 `B` 在一切
  此类纯/混合频率消失；纯零给 reflected selected
  ⊆ `sel65 B`，点数（T1 两岸 + 互素）给逐轴基数恰等，
  故 `sel65 B` 逐轴恰为 `sel65 X` 的反射像——一切
  mate 共用同一 reflected profile 与同一 canonical
  complement，不假设三素数 CM（第三轴指数恒 0）。

## 定义对照

`CM65/sel65/unsel65/dBox65/MateCover65/axisBox65/
axisFourier65` 沿 65A1 原义；`fourier/productChar/
IsSpectralPair` 沿 ReverseDirection 原义；`TilesWith`
沿 SquareMissing；`OR68/compD68/embedH70/
exists_common_compD70` 沿 70B1/68B1 原义；
`mate_diff_not_both_unmarked70` 沿 70A1 原义。本文件
新定义仅 `embedS71`（dummy 参数化嵌入，§2 证其
dummy 无关性，非 supply 打包）；无新 supply Prop。
顶层三平方正向仍 conditional，不标双向全过。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch71A1

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.ReverseT1
open PaqBRC.ReverseT2
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1
open PaqBRC.SquareBatch70A1
open PaqBRC.SquareBatch70B1

variable {p q r a b : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 一般指数 mate-cover 无条件 + common complement -/

/-- 素数幂群元的阶是素数幂、指数不超轴指数。 -/
theorem exists_addOrderOf_eq_pow71 {s e : ℕ} (hs : s.Prime)
    (z : ZMod (s ^ e)) : ∃ i ≤ e, addOrderOf z = s ^ i := by
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  have hdvd : addOrderOf z ∣ s ^ e := by
    have h : addOrderOf z ∣ Fintype.card (ZMod (s ^ e)) :=
      addOrderOf_dvd_card
    rwa [ZMod.card] at h
  exact (Nat.dvd_prime_pow hs).mp hdvd

/-- 第三轴指数 0 ⇒ `sel65 X 2 = ∅`（任意 dummy）。 -/
theorem sel65_third_empty71
    (X : Finset (CRTBox.Crt p q r a b 0)) :
    sel65 X 2 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro α hα
  have hb := sel65_bounds X 2 α hα
  simp [CRTBox.axes] at hb
  omega

/-- **一般指数 mate-cover 无条件**（70A1 本体消费）：
CM 源 `X`（两素数任意指数 `a b`、第三轴指数 0）的一切
真谱 mate `B` 两不同点之差至少一轴阶 marked。
两阶皆非零：若皆 unmarked 与
`mate_diff_not_both_unmarked70` 矛盾；恰一非零：纯单轴
差，`mateCover65_pure`（真谱消失 + sel 定义）；皆零：
两点相等矛盾。无 aligned chart、无旧假 hsel。 -/
theorem mateCover71 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X B : Finset (CRTBox.Crt p q r a b 0)}
    (hCM : CM65 X) (hspec : IsSpectralPair X B) :
    MateCover65 X B := by
  intro x hx x' hx' hne
  obtain ⟨i, hia, hiord⟩ := exists_addOrderOf_eq_pow71 hp
    (x'.1 - x.1)
  obtain ⟨j, hjb, hjord⟩ := exists_addOrderOf_eq_pow71 hq
    (x'.2.1 - x.2.1)
  haveI : Subsingleton (ZMod (r ^ 0)) :=
    inferInstanceAs (Subsingleton (ZMod 1))
  have hthird : x'.2.2 = x.2.2 :=
    Subsingleton.elim _ _
  by_cases hi0 : i = 0
  · by_cases hj0 : j = 0
    · exfalso
      apply hne
      subst hi0; subst hj0
      simp only [pow_zero] at hiord hjord
      have e1 : x'.1 = x.1 := sub_eq_zero.mp
        (AddMonoid.addOrderOf_eq_one_iff.mp hiord)
      have e2 : x'.2.1 = x.2.1 := sub_eq_zero.mp
        (AddMonoid.addOrderOf_eq_one_iff.mp hjord)
      exact Prod.ext e1.symm (Prod.ext e2.symm hthird.symm)
    · -- 纯 q 轴差
      have e1 : x'.1 = x.1 := by
        subst hi0
        simp only [pow_zero] at hiord
        exact sub_eq_zero.mp
          (AddMonoid.addOrderOf_eq_one_iff.mp hiord)
      rcases mateCover65_pure hp hq hr hspec hx hx' hne
          (Or.inr (Or.inl ⟨e1, hthird⟩)) with
        h | h | ⟨γ, hγ, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rw [sel65_third_empty71] at hγ
        exact absurd hγ (Finset.notMem_empty γ)
  · by_cases hj0 : j = 0
    · -- 纯 p 轴差
      have e2 : x'.2.1 = x.2.1 := by
        subst hj0
        simp only [pow_zero] at hjord
        exact sub_eq_zero.mp
          (AddMonoid.addOrderOf_eq_one_iff.mp hjord)
      rcases mateCover65_pure hp hq hr hspec hx hx' hne
          (Or.inl ⟨e2, hthird⟩) with
        h | h | ⟨γ, hγ, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rw [sel65_third_empty71] at hγ
        exact absurd hγ (Finset.notMem_empty γ)
    · -- 两阶皆非零
      by_cases hiS : i ∈ sel65 X 0
      · exact Or.inl ⟨i, hiS, hiord⟩
      · by_cases hjS : j ∈ sel65 X 1
        · exact Or.inr (Or.inl ⟨j, hjS, hjord⟩)
        · exfalso
          exact mate_diff_not_both_unmarked70 hp hq hr hpq
            hpr hqr hCM hspec hx hx' hne
            (Nat.pos_of_ne_zero hi0) hia
            (Nat.pos_of_ne_zero hj0) hjb hiS hjS
            ⟨hiord, hjord⟩

/-- **一般指数 common complement + OR**：一切真谱 mate
共用同一 `dBox65 X`（由 actual selected orders 决定），
`TilesWith` 且和表示唯一（OR 形）。 -/
theorem mate_common_complement71 (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X B : Finset (CRTBox.Crt p q r a b 0)}
    (hCM : CM65 X) (hspec : IsSpectralPair X B) :
    MateCover65 X B ∧ TilesWith B ↑(dBox65 X) ∧
      ∀ x ∈ B, ∀ x' ∈ B, ∀ d ∈ dBox65 X, ∀ d' ∈ dBox65 X,
        x + d = x' + d' → x = x' ∧ d = d' := by
  have hcover := mateCover71 hp hq hr hpq hpr hqr hCM hspec
  have htiles : TilesWith B ↑(dBox65 X) :=
    tilesWith_dBox65_mate_of_cover hp hq hr hCM hspec hcover
  refine ⟨hcover, htiles, ?_⟩
  intro x hx x' hx' d hd d' hd' hsum
  obtain ⟨a, -, huniq⟩ := htiles (x + d)
  have h1 : ((⟨x, hx⟩ : B), (⟨d, hd⟩ : ↑(dBox65 X))) = a :=
    huniq _ rfl
  have h2 : ((⟨x', hx'⟩ : B), (⟨d', hd'⟩ : ↑(dBox65 X))) = a :=
    huniq _ hsum.symm
  have heq := h1.trans h2.symm
  exact ⟨congrArg (fun a : B × ↑(dBox65 X) => a.1.val) heq,
    congrArg (fun a : B × ↑(dBox65 X) => a.2.val) heq⟩


/-! ## §2 dummy 素数转移与 discharge `hNoBoth`

`embedH70` 的 dummy 素数是字面 `2`；`q = 2` 时 70A1
签名的两两不同不成立。下证一切 dummy（指数 0）下
`sel65` 两轴、`CM65`、谱对皆相同，再选新素数。 -/

/-- dummy 参数化嵌入：两轴点嵌入 `Crt p q s a b 0`。 -/
def embedS71 (s : ℕ) (x : ZMod (p ^ a) × ZMod (q ^ b)) :
    CRTBox.Crt p q s a b 0 :=
  (x.1, x.2, 0)

theorem embedS71_injective (s : ℕ) :
    Function.Injective (embedS71 (p := p) (q := q)
      (a := a) (b := b) s) := by
  intro x y h
  have h1 : x.1 = y.1 :=
    congrArg (fun z : CRTBox.Crt p q s a b 0 => z.1) h
  have h2 : x.2 = y.2 := congrArg (fun z => z.2.1) h
  exact Prod.ext h1 h2

theorem productChar_embedS71 (s : ℕ)
    (x y : ZMod (p ^ a) × ZMod (q ^ b)) :
    productChar (embedS71 s x) (embedS71 s y) =
      CRTBridge.productChar₂ x y := by
  haveI : NeZero (s ^ 0) := ⟨by simp⟩
  simp only [embedS71, productChar, CRTBridge.productChar₂,
    zero_mul, AddChar.map_zero_eq_one, mul_one]

/-- 两轴谱对 = dummy 嵌入三轴谱对（任意 dummy）。 -/
theorem spectralPair_embedS71 (s : ℕ)
    {A B : Finset (ZMod (p ^ 2) × ZMod (q ^ 2))} :
    IsSpectralPair (A.image (embedS71 (a := 2) (b := 2) s))
        (B.image (embedS71 (a := 2) (b := 2) s)) ↔
      SquareBatch4D.IsSpectralPair₂₂ A B := by
  classical
  have hgram : ∀ (X : Finset (ZMod (p ^ 2) × ZMod (q ^ 2)))
      (u v : ZMod (p ^ 2) × ZMod (q ^ 2)),
      Selector.gram productChar
          (X.image (embedS71 (a := 2) (b := 2) s))
          (embedS71 (a := 2) (b := 2) s u)
          (embedS71 (a := 2) (b := 2) s v) =
        Selector.gram CRTBridge.productChar₂ X u v := by
    intro X u v
    unfold Selector.gram
    rw [Finset.sum_image
      (fun x _ y _ h => embedS71_injective (a := 2) (b := 2) s h)]
    apply Finset.sum_congr rfl
    intro x _
    rw [productChar_embedS71, productChar_embedS71]
  constructor
  · intro hs
    refine ⟨?_, fun u hu v hv huv => ?_⟩
    · have h := hs.card_eq
      rwa [Finset.card_image_of_injective _
          (embedS71_injective (a := 2) (b := 2) s),
        Finset.card_image_of_injective _
          (embedS71_injective (a := 2) (b := 2) s)] at h
    · rw [← hgram]
      exact hs.orthogonal _ (Finset.mem_image.mpr
        ⟨u, hu, rfl⟩) _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
        (fun h => huv (embedS71_injective (a := 2) (b := 2) s h))
  · intro hs
    refine ⟨?_, fun u hu v hv huv => ?_⟩
    · rw [Finset.card_image_of_injective _
          (embedS71_injective (a := 2) (b := 2) s),
        Finset.card_image_of_injective _
          (embedS71_injective (a := 2) (b := 2) s)]
      exact hs.card_eq
    · obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
      rw [hgram]
      exact hs.orthogonal u₀ hu₀ v₀ hv₀
        (fun h => huv (by rw [h]))

section DummyTransfer

variable {s t : ℕ} [NeZero s] [NeZero t]
  {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}

/-- 轴投影 mask 与 dummy 无关（两轴）。 -/
theorem axisMask_embedS71_fst :
    axisMask (A.image (embedS71 s)) 0 =
      axisMask (A.image (embedS71 t)) 0 := by
  classical
  unfold axisMask
  rw [Finset.sum_image
      (fun x _ y _ h => embedS71_injective s h),
    Finset.sum_image
      (fun x _ y _ h => embedS71_injective t h)]
  apply Finset.sum_congr rfl
  intro x _
  rfl

theorem axisMask_embedS71_snd :
    axisMask (A.image (embedS71 s)) 1 =
      axisMask (A.image (embedS71 t)) 1 := by
  classical
  unfold axisMask
  rw [Finset.sum_image
      (fun x _ y _ h => embedS71_injective s h),
    Finset.sum_image
      (fun x _ y _ h => embedS71_injective t h)]
  apply Finset.sum_congr rfl
  intro x _
  rfl

/-- 纯零点与 dummy 无关（分圆整除轴 mask 桥，`k ≥ 1`）。 -/
theorem pureZero_embedS71_fst {k : ℕ} (hk : 1 ≤ k) :
    CRTBox.PureZero (A.image (embedS71 s)) 0 k ↔
      CRTBox.PureZero (A.image (embedS71 t)) 0 k := by
  classical
  rw [CRTBox.pureZero_iff, CRTBox.pureZero_iff,
    Finset.sum_image
      (fun x _ y _ h => embedS71_injective s h),
    Finset.sum_image
      (fun x _ y _ h => embedS71_injective t h)]
  refine Iff.of_eq ?_
  congr 1

theorem pureZero_embedS71_snd {k : ℕ} (hk : 1 ≤ k) :
    CRTBox.PureZero (A.image (embedS71 s)) 1 k ↔
      CRTBox.PureZero (A.image (embedS71 t)) 1 k := by
  classical
  rw [CRTBox.pureZero_iff, CRTBox.pureZero_iff,
    Finset.sum_image
      (fun x _ y _ h => embedS71_injective s h),
    Finset.sum_image
      (fun x _ y _ h => embedS71_injective t h)]
  refine Iff.of_eq ?_
  congr 1

/-- `sel65` 两轴与 dummy 无关。 -/
theorem sel_embedS71_fst :
    sel65 (A.image (embedS71 s)) 0 =
      sel65 (A.image (embedS71 t)) 0 := by
  ext k
  simp only [mem_sel65]
  constructor
  · rintro ⟨hk1, hka, hk⟩
    exact ⟨hk1, hka, (pureZero_embedS71_fst hk1).mp hk⟩
  · rintro ⟨hk1, hka, hk⟩
    exact ⟨hk1, hka, (pureZero_embedS71_fst hk1).mpr hk⟩

theorem sel_embedS71_snd :
    sel65 (A.image (embedS71 s)) 1 =
      sel65 (A.image (embedS71 t)) 1 := by
  ext k
  simp only [mem_sel65]
  constructor
  · rintro ⟨hk1, hka, hk⟩
    exact ⟨hk1, hka, (pureZero_embedS71_snd hk1).mp hk⟩
  · rintro ⟨hk1, hka, hk⟩
    exact ⟨hk1, hka, (pureZero_embedS71_snd hk1).mpr hk⟩

/-- dummy 嵌入的 Fourier 只看两轴频率分量。 -/
theorem fourier_embedS71 (y : CRTBox.Crt p q s a b 0) :
    fourier (A.image (embedS71 s)) y =
      ∑ x ∈ A, ZMod.stdAddChar (x.1 * y.1) *
        ZMod.stdAddChar (x.2 * y.2.1) := by
  classical
  unfold ReverseDirection.fourier
  rw [Finset.sum_image
    (fun x _ y' _ h => embedS71_injective s h)]
  apply Finset.sum_congr rfl
  intro x _
  haveI : NeZero (s ^ 0) := ⟨by simp⟩
  simp only [embedS71, productChar, zero_mul,
    AddChar.map_zero_eq_one, mul_one]

/-- `CM65` 与 dummy 无关：T1 由 sel 两轴相同 + 第三轴
无 mark；T2' 由纯零点相同 + Fourier 只看两轴。 -/
theorem cm_embedS71 :
    CM65 (A.image (embedS71 s)) ↔
      CM65 (A.image (embedS71 t)) := by
  classical
  have hdir : ∀ {u v : ℕ} [NeZero u] [NeZero v],
      CM65 (A.image (embedS71 u)) →
      CM65 (A.image (embedS71 v)) := by
    intro u v _ _ hCM
    constructor
    · -- FiniteT1
      have hcard := card_eq_of_finiteT1_65 hCM.1
      rw [Finset.card_image_of_injective _
        (embedS71_injective u)] at hcard
      have hsel0 : sel65 (A.image (embedS71 v)) 0 =
          sel65 (A.image (embedS71 u)) 0 := sel_embedS71_fst
      have hsel1 : sel65 (A.image (embedS71 v)) 1 =
          sel65 (A.image (embedS71 u)) 1 := sel_embedS71_snd
      have hsel2u : sel65 (A.image (embedS71 u)) 2 = ∅ :=
        sel65_third_empty71 _
      have hsel2v : sel65 (A.image (embedS71 v)) 2 = ∅ :=
        sel65_third_empty71 _
      unfold FiniteT1
      rw [Finset.card_image_of_injective _
          (embedS71_injective v), Fin.prod_univ_three]
      simp only [CRTBox.axes, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      show A.card = p ^ (pureLevels (A.image (embedS71 v)) 0).card
        * q ^ (pureLevels (A.image (embedS71 v)) 1).card
        * v ^ (pureLevels (A.image (embedS71 v)) 2).card
      rw [show pureLevels (A.image (embedS71 v)) 0 =
            sel65 (A.image (embedS71 v)) 0 from rfl,
        show pureLevels (A.image (embedS71 v)) 1 =
            sel65 (A.image (embedS71 v)) 1 from rfl,
        show pureLevels (A.image (embedS71 v)) 2 =
            sel65 (A.image (embedS71 v)) 2 from rfl,
        hsel0, hsel1, hsel2v]
      simp only [Finset.card_empty, pow_zero, mul_one]
      rw [hsel2u] at hcard
      simpa using hcard
    · -- FiniteT2'
      intro α β γ hα hβ hγ hαp hβp hγp hpos y hy1 hy2 hy3
      have hγ0 : γ = 0 := by omega
      subst hγ0
      have hαp' : α = 0 ∨
          CRTBox.PureZero (A.image (embedS71 u)) 0 α := by
        by_cases hα0 : α = 0
        · exact Or.inl hα0
        · rcases hαp with h | h
          · exact absurd h hα0
          · exact Or.inr ((pureZero_embedS71_fst
              (Nat.pos_of_ne_zero hα0)).mpr h)
      have hβp' : β = 0 ∨
          CRTBox.PureZero (A.image (embedS71 u)) 1 β := by
        by_cases hβ0 : β = 0
        · exact Or.inl hβ0
        · rcases hβp with h | h
          · exact absurd h hβ0
          · exact Or.inr ((pureZero_embedS71_snd
              (Nat.pos_of_ne_zero hβ0)).mpr h)
      have hfourier := hCM.2 α β 0 hα hβ (Nat.zero_le 0)
        hαp' hβp' (Or.inl rfl) hpos (y.1, y.2.1, 0) hy1 hy2
        (by rw [pow_zero]; exact addOrderOf_zero)
      rw [fourier_embedS71] at hfourier ⊢
      exact hfourier
  exact ⟨hdir, hdir⟩

end DummyTransfer

/-- **`hNoBoth` 真 discharge**：square CM 源
（`|A| = q * r`）的一切真谱 mate 共用同一
`compD68 εq εr`，无 `hNoBoth` 假设。选 dummy 素数
`s ∉ {q, r}`（避开 `q = 2` 时字面 dummy `2` 的重合），
§1 一般 mate-cover + §2 dummy 转移供给
`exists_common_compD70` 的 `hNoBoth`。 -/
theorem exists_common_compD71 {q r : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (A.image embedH70)) (hcard : A.card = q * r) :
    ∃ εq εr : Bool,
      ∀ B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        SquareBatch4D.IsSpectralPair₂₂ A B →
        OR68 B (compD68 (q := q) (r := r) εq εr) ∧
          TilesWith B ↑(compD68 (q := q) (r := r) εq εr) := by
  classical
  apply exists_common_compD70 hq hr hqr hCM hcard
  intro B hsB x hx x' hx' hne
  obtain ⟨s, hsge, hsprime⟩ :=
    Nat.exists_infinite_primes (max q r + 1)
  haveI : NeZero s := ⟨hsprime.ne_zero⟩
  have hsq : q ≠ s := by
    have h1 : q ≤ max q r := le_max_left q r
    omega
  have hsr : r ≠ s := by
    have h1 : r ≤ max q r := le_max_right q r
    omega
  have hCMs : CM65 (A.image
      (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) :=
    (cm_embedS71 (s := s) (t := 2)).mpr hCM
  have hspecs : IsSpectralPair
      (A.image (embedS71 (p := q) (q := r) (a := 2) (b := 2) s))
      (B.image (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) :=
    (spectralPair_embedS71 s).mpr hsB
  have hcover := mateCover71 hq hr hsprime hqr hsq hsr
    hCMs hspecs
  rcases hcover _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      _ (Finset.mem_image.mpr ⟨x', hx', rfl⟩)
      (fun h => hne (embedS71_injective s h)) with
    ⟨α, hα, hord⟩ | ⟨β, hβ, hord⟩ | ⟨γ, hγ, -⟩
  · refine Or.inl ⟨α, ?_, hord⟩
    have hsel : sel65 (A.image
          (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) 0 =
        sel65 (A.image embedH70) 0 :=
      sel_embedS71_fst (s := s) (t := 2)
    rw [hsel] at hα
    exact hα
  · refine Or.inr ⟨β, ?_, hord⟩
    have hsel : sel65 (A.image
          (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) 1 =
        sel65 (A.image embedH70) 1 :=
      sel_embedS71_snd (s := s) (t := 2)
    rw [hsel] at hβ
    exact hβ
  · have hsel2 : sel65 (A.image
        (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) 2 =
        ∅ := sel65_third_empty71 _
    rw [hsel2] at hγ
    exact absurd hγ (Finset.notMem_empty γ)


/-! ## §3 same-mate common reflected CM -/

/-- `dBox65` 的 Fourier 按轴分解（同 `lambda65` 形，
参数集为 unselected）。 -/
theorem fourier_dBox65_eq_prod71 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (X : Finset (CRTBox.Crt p q r a b 0))
    (d : CRTBox.Crt p q r a b 0) :
    fourier (dBox65 X) d
      = axisFourier65 p a (unsel65 X 0) d.1
        * axisFourier65 q b (unsel65 X 1) d.2.1
        * axisFourier65 r 0 (unsel65 X 2) d.2.2 := by
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  haveI : NeZero (r ^ 0) := ⟨by simp⟩
  unfold ReverseDirection.fourier dBox65 axisFourier65
  calc (∑ z ∈ axisBox65 p a (unsel65 X 0) ×ˢ
          (axisBox65 q b (unsel65 X 1) ×ˢ
            axisBox65 r 0 (unsel65 X 2)),
        productChar z d)
      = ∑ x ∈ axisBox65 p a (unsel65 X 0),
          ∑ y ∈ axisBox65 q b (unsel65 X 1),
            ∑ z ∈ axisBox65 r 0 (unsel65 X 2),
              productChar (x, y, z) d := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_product]
    _ = ∑ x ∈ axisBox65 p a (unsel65 X 0),
          ∑ y ∈ axisBox65 q b (unsel65 X 1),
            ∑ z ∈ axisBox65 r 0 (unsel65 X 2),
              ZMod.stdAddChar (x * d.1) *
                ZMod.stdAddChar (y * d.2.1) *
                ZMod.stdAddChar (z * d.2.2) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro z _
        simp only [productChar]
    _ = (∑ x ∈ axisBox65 p a (unsel65 X 0),
          ZMod.stdAddChar (x * d.1))
        * (∑ y ∈ axisBox65 q b (unsel65 X 1),
            ZMod.stdAddChar (y * d.2.1))
        * (∑ z ∈ axisBox65 r 0 (unsel65 X 2),
            ZMod.stdAddChar (z * d.2.2)) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.sum_mul]

/-- 自由 digit 块 Fourier 在 reflected selected 阶非零：
零点恰在自由位自身反射阶（65A1
`axisFourier65_eq_zero_iff`），selected 阶不在自由集。 -/
theorem axisFourier65_ne_zero_reflected71 {s e : ℕ}
    [NeZero (s ^ e)] (hs : s.Prime) {L : Finset ℕ}
    (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e)
    {α : ℕ} (hα : α ∈ L) {w : ZMod (s ^ e)}
    (hord : addOrderOf w = s ^ (e + 1 - α)) :
    axisFourier65 s e (Finset.Icc 1 e \ L) w ≠ 0 := by
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  have hLc : ∀ β ∈ Finset.Icc 1 e \ L, 1 ≤ β ∧ β ≤ e := by
    intro β hβ
    exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hβ).1
  intro hzero
  obtain ⟨β, hβ, hordβ⟩ :=
    (axisFourier65_eq_zero_iff hs hLc w).mp hzero
  have hβα : β = α := by
    have heq : s ^ (e + 1 - β) = s ^ (e + 1 - α) := by
      rw [← hordβ, hord]
    have h1 := Nat.pow_right_injective hs.two_le heq
    have hβe := (hLc β hβ).2
    have hαe := (hL α hα).2
    omega
  exact (Finset.mem_sdiff.mp hβ).2 (hβα ▸ hα)

/-- **铺砌卷积**：`B ⊕ D` 铺砌、频率非零且
`fourier D ξ ≠ 0` ⇒ `fourier B ξ = 0`。 -/
theorem fourier_eq_zero_of_tilesWith71
    {B D : Finset (CRTBox.Crt p q r a b 0)}
    (htiles : TilesWith B ↑D)
    {ξ : CRTBox.Crt p q r a b 0} (hξ : ξ ≠ 0)
    (hD : fourier D ξ ≠ 0) : fourier B ξ = 0 := by
  classical
  have hbij := ReflectDigit.bijective_sum_of_tiles htiles
  have hfact : fourier B ξ * fourier D ξ = 0 := by
    have hsum : (∑ z, productChar z ξ)
        = fourier B ξ * fourier D ξ := by
      calc (∑ z, productChar z ξ)
          = ∑ a : B × ↑D, productChar (a.1.val + a.2.val) ξ :=
            (Equiv.sum_comp (Equiv.ofBijective _ hbij)
              (fun z => productChar z ξ)).symm
        _ = ∑ x : B, ∑ t : ↑D,
              productChar x.val ξ * productChar t.val ξ := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun t _ =>
                productChar_add_left x.val t.val ξ
        _ = fourier B ξ * fourier D ξ := by
            rw [ReverseDirection.fourier, ReverseDirection.fourier,
              Finset.sum_mul_sum,
              ← Finset.sum_coe_sort B
                (fun x => ∑ t ∈ D,
                  productChar x ξ * productChar t ξ)]
            apply Finset.sum_congr rfl
            intro x _
            rw [← Finset.sum_coe_sort D
              (fun t => productChar x.val ξ *
                productChar t ξ)]
    rw [← hsum]
    exact sum_univ_productChar_eq_zero hξ
  exact (mul_eq_zero.mp hfact).resolve_right hD

/-- 纯频率消失 ⇒ `PureZero`（p 轴；分圆整除轴 mask，
同 65A1 `mateCover65_pure` 的 haxis 步）。 -/
theorem pureZero_fst_of_fourier71 (hp : p.Prime)
    {B : Finset (CRTBox.Crt p q r a b 0)} {v : ℕ}
    (hv : 1 ≤ v) {w : ZMod (p ^ a)}
    (hord : addOrderOf w = p ^ v)
    (hsum : ∑ y ∈ B, ZMod.stdAddChar (y.1 * w) = 0) :
    CRTBox.PureZero B 0 v := by
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hdvd := cyclotomic_dvd_sum_pow_val65 hp hv hord hsum
  have hmask : Polynomial.cyclotomic
        ((CRTBox.axes p q r 0) ^ v) ℤ ∣ axisMask B 0 := by
    have heq : axisMask B 0
        = ∑ y ∈ B, (Polynomial.X : Polynomial ℤ) ^ (y.1.val) := by
      rw [axisMask]
      apply Finset.sum_congr rfl
      intro y _
      rfl
    rw [show CRTBox.axes p q r 0 = p from rfl, heq]
    exact hdvd
  exact (cyclotomic_dvd_axisMask_iff_pureZero hv).mp hmask

theorem pureZero_snd_of_fourier71 (hq : q.Prime)
    {B : Finset (CRTBox.Crt p q r a b 0)} {v : ℕ}
    (hv : 1 ≤ v) {w : ZMod (q ^ b)}
    (hord : addOrderOf w = q ^ v)
    (hsum : ∑ y ∈ B, ZMod.stdAddChar (y.2.1 * w) = 0) :
    CRTBox.PureZero B 1 v := by
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  have hdvd := cyclotomic_dvd_sum_pow_val65 hq hv hord hsum
  have hmask : Polynomial.cyclotomic
        ((CRTBox.axes p q r 1) ^ v) ℤ ∣ axisMask B 1 := by
    have heq : axisMask B 1
        = ∑ y ∈ B,
            (Polynomial.X : Polynomial ℤ) ^ (y.2.1.val) := by
      rw [axisMask]
      apply Finset.sum_congr rfl
      intro y _
      rfl
    rw [show CRTBox.axes p q r 1 = q from rfl, heq]
    exact hdvd
  exact (cyclotomic_dvd_axisMask_iff_pureZero hv).mp hmask

/-- 阶恰 `s^(e+1-α)` 的标准频率元 `s^(α-1)`
（`1 ≤ α ≤ e`）。 -/
theorem addOrderOf_pow_cast71 {s e α : ℕ} (hs : s.Prime)
    (hα : 1 ≤ α ∧ α ≤ e) :
    addOrderOf (((s ^ (α - 1) : ℕ)) : ZMod (s ^ e))
      = s ^ (e + 1 - α) := by
  have h1 : addOrderOf (((s ^ (α - 1) : ℕ)) : ZMod (s ^ e))
      = s ^ e / (s ^ e).gcd (s ^ (α - 1)) :=
    ZMod.addOrderOf_coe _ (pow_ne_zero e hs.ne_zero)
  have hgcd : (s ^ e).gcd (s ^ (α - 1)) = s ^ (α - 1) :=
    Nat.gcd_eq_right (pow_dvd_pow s (by omega))
  rw [h1, hgcd, Nat.pow_div (by omega) hs.pos]
  congr 1
  omega


/-- **same-mate common reflected CM**（一般指数）：
CM 源 `X` 的一切真谱 mate `B` 共用同一 canonical
complement `dBox65 X`（`TilesWith`）、自身是 CM，且
`sel65 B` 逐轴恰为 `sel65 X` 的反射像
`α ↦ e + 1 - α`；`B` 在一切 reflected selected
（可 inactive）纯/混合频率消失。不假设三素数 CM。 -/
theorem mate_reflected_cm71 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X B : Finset (CRTBox.Crt p q r a b 0)}
    (hCM : CM65 X) (hspec : IsSpectralPair X B) :
    MateCover65 X B ∧ TilesWith B ↑(dBox65 X) ∧ CM65 B ∧
      sel65 B 0 = (sel65 X 0).image (fun α => a + 1 - α) ∧
      sel65 B 1 = (sel65 X 1).image (fun β => b + 1 - β) ∧
      sel65 B 2 = ∅ ∧
      ∀ ξ : CRTBox.Crt p q r a b 0, ξ ≠ 0 →
        (addOrderOf ξ.1 = 1 ∨
          ∃ α ∈ sel65 X 0, addOrderOf ξ.1 = p ^ (a + 1 - α)) →
        (addOrderOf ξ.2.1 = 1 ∨
          ∃ β ∈ sel65 X 1,
            addOrderOf ξ.2.1 = q ^ (b + 1 - β)) →
        fourier B ξ = 0 := by
  classical
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  haveI : NeZero (r ^ 0) := ⟨by simp⟩
  obtain ⟨hcover, htiles, -⟩ :=
    mate_common_complement71 hp hq hr hpq hpr hqr hCM hspec
  have hCMB : CM65 B :=
    cm65_of_tiles hp hq hr hpq hpr hqr ⟨↑(dBox65 X), htiles⟩
  have h0 : ∀ α ∈ sel65 X 0, 1 ≤ α ∧ α ≤ a := by
    intro α hα
    have h := sel65_bounds X 0 α hα
    simpa [CRTBox.axes] using h
  have h1 : ∀ β ∈ sel65 X 1, 1 ≤ β ∧ β ≤ b := by
    intro β hβ
    have h := sel65_bounds X 1 β hβ
    simpa [CRTBox.axes] using h
  have hu0 : ∀ α ∈ unsel65 X 0, 1 ≤ α ∧ α ≤ a := by
    intro α hα
    have hmem := Finset.mem_sdiff.mp hα
    have h := Finset.mem_Icc.mp hmem.1
    simpa [CRTBox.axes] using h
  have hu1 : ∀ β ∈ unsel65 X 1, 1 ≤ β ∧ β ≤ b := by
    intro β hβ
    have hmem := Finset.mem_sdiff.mp hβ
    have h := Finset.mem_Icc.mp hmem.1
    simpa [CRTBox.axes] using h
  have hu2 : ∀ γ ∈ unsel65 X 2, 1 ≤ γ ∧ γ ≤ 0 := by
    intro γ hγ
    have hmem := Finset.mem_sdiff.mp hγ
    have h := Finset.mem_Icc.mp hmem.1
    simpa [CRTBox.axes] using h
  -- reflected selected 元组处 dBox Fourier 非零 ⇒ B 消失
  have hmixed : ∀ ξ : CRTBox.Crt p q r a b 0, ξ ≠ 0 →
      (addOrderOf ξ.1 = 1 ∨
        ∃ α ∈ sel65 X 0, addOrderOf ξ.1 = p ^ (a + 1 - α)) →
      (addOrderOf ξ.2.1 = 1 ∨
        ∃ β ∈ sel65 X 1,
          addOrderOf ξ.2.1 = q ^ (b + 1 - β)) →
      fourier B ξ = 0 := by
    intro ξ hξ hξ0 hξ1
    apply fourier_eq_zero_of_tilesWith71 htiles hξ
    rw [fourier_dBox65_eq_prod71 hp hq hr]
    have hf0 : axisFourier65 p a (unsel65 X 0) ξ.1 ≠ 0 := by
      rcases hξ0 with h | ⟨α, hα, hord⟩
      · have hξ1' : ξ.1 = 0 :=
          AddMonoid.addOrderOf_eq_one_iff.mp h
        rw [hξ1', axisFourier65_zero hp hu0]
        exact_mod_cast pow_ne_zero _ hp.ne_zero
      · have hunsel : unsel65 X 0 =
            Finset.Icc 1 a \ sel65 X 0 := rfl
        rw [hunsel]
        exact axisFourier65_ne_zero_reflected71 hp h0 hα hord
    have hf1 : axisFourier65 q b (unsel65 X 1) ξ.2.1 ≠ 0 := by
      rcases hξ1 with h | ⟨β, hβ, hord⟩
      · have hξ2' : ξ.2.1 = 0 :=
          AddMonoid.addOrderOf_eq_one_iff.mp h
        rw [hξ2', axisFourier65_zero hq hu1]
        exact_mod_cast pow_ne_zero _ hq.ne_zero
      · have hunsel : unsel65 X 1 =
            Finset.Icc 1 b \ sel65 X 1 := rfl
        rw [hunsel]
        exact axisFourier65_ne_zero_reflected71 hq h1 hβ hord
    have hf2 : axisFourier65 r 0 (unsel65 X 2) ξ.2.2 ≠ 0 := by
      haveI : Subsingleton (ZMod (r ^ 0)) :=
        inferInstanceAs (Subsingleton (ZMod 1))
      have hξ3 : ξ.2.2 = 0 := Subsingleton.elim _ _
      rw [hξ3, axisFourier65_zero hr hu2]
      exact_mod_cast pow_ne_zero _ hr.ne_zero
    exact mul_ne_zero (mul_ne_zero hf0 hf1) hf2
  -- reflected selected ⊆ sel65 B（纯零）
  have hsub0 : (sel65 X 0).image (fun α => a + 1 - α)
      ⊆ sel65 B 0 := by
    intro γ hγ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hγ
    have hαb := h0 α hα
    refine mem_sel65.mpr ⟨by omega, by
      simpa [CRTBox.axes] using (by omega : a + 1 - α ≤ a), ?_⟩
    set w : ZMod (p ^ a) := ((p ^ (α - 1) : ℕ) : ZMod (p ^ a))
      with hw
    have hord : addOrderOf w = p ^ (a + 1 - α) :=
      addOrderOf_pow_cast71 hp hαb
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, addOrderOf_zero] at hord
      have : 1 < p ^ (a + 1 - α) :=
        Nat.one_lt_pow (by omega) hp.one_lt
      omega
    have hfourier := hmixed (w, 0, 0)
      (fun h => hw0 (congrArg Prod.fst h))
      (Or.inr ⟨α, hα, hord⟩) (Or.inl (by simp))
    apply pureZero_fst_of_fourier71 hp (by omega) hord
    rw [← hfourier]
    unfold ReverseDirection.fourier
    apply Finset.sum_congr rfl
    intro y _
    haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
    simp only [productChar, mul_zero, AddChar.map_zero_eq_one,
      mul_one]
  have hsub1 : (sel65 X 1).image (fun β => b + 1 - β)
      ⊆ sel65 B 1 := by
    intro γ hγ
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
    have hβb := h1 β hβ
    refine mem_sel65.mpr ⟨by omega, by
      simpa [CRTBox.axes] using (by omega : b + 1 - β ≤ b), ?_⟩
    set w : ZMod (q ^ b) := ((q ^ (β - 1) : ℕ) : ZMod (q ^ b))
      with hw
    have hord : addOrderOf w = q ^ (b + 1 - β) :=
      addOrderOf_pow_cast71 hq hβb
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, addOrderOf_zero] at hord
      have : 1 < q ^ (b + 1 - β) :=
        Nat.one_lt_pow (by omega) hq.one_lt
      omega
    have hfourier := hmixed (0, w, 0)
      (fun h => hw0 (congrArg (fun z => z.2.1) h))
      (Or.inl (by simp)) (Or.inr ⟨β, hβ, hord⟩)
    apply pureZero_snd_of_fourier71 hq (by omega) hord
    rw [← hfourier]
    unfold ReverseDirection.fourier
    apply Finset.sum_congr rfl
    intro y _
    simp only [productChar, mul_zero, AddChar.map_zero_eq_one,
      one_mul, mul_one]
  -- 点数：逐轴基数恰等
  have hselX2 : sel65 X 2 = ∅ := sel65_third_empty71 X
  have hselB2 : sel65 B 2 = ∅ := sel65_third_empty71 B
  have hcardX : B.card = p ^ (sel65 X 0).card
      * q ^ (sel65 X 1).card := by
    have h := card_mate65 hCM hspec
    rw [hselX2] at h
    simpa using h
  have hcardB : B.card = p ^ (sel65 B 0).card
      * q ^ (sel65 B 1).card := by
    have h := card_eq_of_finiteT1_65 hCMB.1
    rw [hselB2] at h
    simpa using h
  have himg0 : ((sel65 X 0).image (fun α => a + 1 - α)).card
      = (sel65 X 0).card := by
    apply Finset.card_image_of_injOn
    intro α hα α' hα' h
    simp only at h
    have hαb := h0 α hα
    have hα'b := h0 α' hα'
    omega
  have himg1 : ((sel65 X 1).image (fun β => b + 1 - β)).card
      = (sel65 X 1).card := by
    apply Finset.card_image_of_injOn
    intro β hβ β' hβ' h
    simp only at h
    have hβb := h1 β hβ
    have hβ'b := h1 β' hβ'
    omega
  have hle0 : (sel65 B 0).card ≤ (sel65 X 0).card := by
    have hdvd : p ^ (sel65 B 0).card
        ∣ p ^ (sel65 X 0).card * q ^ (sel65 X 1).card := by
      rw [← hcardX, hcardB]
      exact ⟨q ^ (sel65 B 1).card, by ring⟩
    have hcop : Nat.Coprime (p ^ (sel65 B 0).card)
        (q ^ (sel65 X 1).card) :=
      ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
    have hdvd' : p ^ (sel65 B 0).card
        ∣ p ^ (sel65 X 0).card :=
      hcop.dvd_of_dvd_mul_right hdvd
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd'
  have hle1 : (sel65 B 1).card ≤ (sel65 X 1).card := by
    have hdvd : q ^ (sel65 B 1).card
        ∣ p ^ (sel65 X 0).card * q ^ (sel65 X 1).card := by
      rw [← hcardX, hcardB]
      exact ⟨p ^ (sel65 B 0).card, by ring⟩
    have hcop : Nat.Coprime (q ^ (sel65 B 1).card)
        (p ^ (sel65 X 0).card) :=
      ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq)).pow _ _
    have hdvd' : q ^ (sel65 B 1).card
        ∣ q ^ (sel65 X 1).card := by
      exact hcop.dvd_of_dvd_mul_left hdvd
    exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hdvd'
  have heq0 : sel65 B 0
      = (sel65 X 0).image (fun α => a + 1 - α) :=
    (Finset.eq_of_subset_of_card_le hsub0
      (by rw [himg0]; exact hle0)).symm
  have heq1 : sel65 B 1
      = (sel65 X 1).image (fun β => b + 1 - β) :=
    (Finset.eq_of_subset_of_card_le hsub1
      (by rw [himg1]; exact hle1)).symm
  exact ⟨hcover, htiles, hCMB, heq0, heq1, hselB2, hmixed⟩


/-- **square `qr` 实例**：square CM 源（`|A| = q * r`）
的一切真谱 mate `B` 共用同一 `compD68 εq εr`
（无 `hNoBoth`）、`B` 自身 CM（嵌入形）且 selected
list 恰为源的反射像 `α ↦ 3 - α`。 -/
theorem mate_reflected_cm_square71 {q r : ℕ}
    [NeZero q] [NeZero r] (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (A.image embedH70)) (hcard : A.card = q * r)
    (hsB : SquareBatch4D.IsSpectralPair₂₂ A B) :
    (∃ εq εr : Bool, OR68 B (compD68 (q := q) (r := r) εq εr)
      ∧ TilesWith B ↑(compD68 (q := q) (r := r) εq εr)) ∧
      CM65 (B.image embedH70) ∧
      sel65 (B.image embedH70) 0 =
        (sel65 (A.image embedH70) 0).image (fun α => 3 - α) ∧
      sel65 (B.image embedH70) 1 =
        (sel65 (A.image embedH70) 1).image (fun β => 3 - β) ∧
      B.card = q * r := by
  classical
  obtain ⟨εq, εr, hε⟩ :=
    exists_common_compD71 hq hr hqr hCM hcard
  obtain ⟨s, hsge, hsprime⟩ :=
    Nat.exists_infinite_primes (max q r + 1)
  haveI : NeZero s := ⟨hsprime.ne_zero⟩
  have hsq : q ≠ s := by
    have h1 : q ≤ max q r := le_max_left q r
    omega
  have hsr : r ≠ s := by
    have h1 : r ≤ max q r := le_max_right q r
    omega
  have hCMs : CM65 (A.image
      (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) :=
    (cm_embedS71 (s := s) (t := 2)).mpr hCM
  have hspecs : IsSpectralPair
      (A.image (embedS71 (p := q) (q := r) (a := 2) (b := 2) s))
      (B.image (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) :=
    (spectralPair_embedS71 s).mpr hsB
  obtain ⟨-, -, hCMB, hselB0, hselB1, -, -⟩ :=
    mate_reflected_cm71 hq hr hsprime hqr hsq hsr hCMs hspecs
  refine ⟨⟨εq, εr, hε B hsB⟩, ?_, ?_, ?_, ?_⟩
  · exact (cm_embedS71 (s := 2) (t := s)).mpr hCMB
  · calc sel65 (B.image embedH70) 0
        = sel65 (B.image
            (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) 0 :=
          sel_embedS71_fst (s := 2) (t := s)
      _ = (sel65 (A.image
            (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) 0).image
            (fun α => 2 + 1 - α) := hselB0
      _ = (sel65 (A.image embedH70) 0).image
            (fun α => 3 - α) := by
          rw [sel_embedS71_fst (s := s) (t := 2)]
          rfl
  · calc sel65 (B.image embedH70) 1
        = sel65 (B.image
            (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) 1 :=
          sel_embedS71_snd (s := 2) (t := s)
      _ = (sel65 (A.image
            (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) 1).image
            (fun β => 2 + 1 - β) := hselB1
      _ = (sel65 (A.image embedH70) 1).image
            (fun β => 3 - β) := by
          rw [sel_embedS71_snd (s := s) (t := 2)]
          rfl
  · rw [← hsB.card_eq, hcard]

/-! ## §4 回归例与验收 -/

/-- 真调用例：70A1 `example70` 的 CM 源 `D`
（`Crt 2 3 5 2 2 0`、非空）与真谱 mate `lambda65 D`
真调用 `mateCover71` / `mate_common_complement71` /
`mate_reflected_cm71`：mate-cover、共用 `dBox65 D`
铺砌、mate 自身 CM、selected list 恰反射。非 decide
绕过。 -/
theorem example71 :
    ∃ D : Finset (CRTBox.Crt 2 3 5 2 2 0),
      CM65 D ∧ D.Nonempty ∧ MateCover65 D (lambda65 D) ∧
        TilesWith (lambda65 D) ↑(dBox65 D) ∧
        CM65 (lambda65 D) ∧
        sel65 (lambda65 D) 0 =
          (sel65 D 0).image (fun α => 2 + 1 - α) ∧
        sel65 (lambda65 D) 1 =
          (sel65 D 1).image (fun β => 2 + 1 - β) := by
  obtain ⟨D, hCMD, hDne, -, -⟩ := example70
  have hspec : IsSpectralPair D (lambda65 D) :=
    isSpectralPair_lambda65 (by norm_num) (by norm_num)
      (by norm_num) hCMD
  obtain ⟨hcover, htiles, hCMB, hsel0, hsel1, -, -⟩ :=
    mate_reflected_cm71 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hCMD hspec
  exact ⟨D, hCMD, hDne, hcover, htiles, hCMB, hsel0, hsel1⟩

#check @mateCover71
#check @mate_common_complement71
#check @cm_embedS71
#check @exists_common_compD71
#check @mate_reflected_cm71
#check @mate_reflected_cm_square71
#check @example71

#print axioms mateCover71
#print axioms mate_common_complement71
#print axioms cm_embedS71
#print axioms exists_common_compD71
#print axioms mate_reflected_cm71
#print axioms mate_reflected_cm_square71
#print axioms example71

/-!
## 残余（精确登记）

* 本线 A1 派单项已闭：`hNoBoth` 真 discharge
  （`exists_common_compD71` 无该假设）、square `qr`
  实例、一般指数 OR/common complement、same-mate
  common reflected CM（`mate_reflected_cm71` /
  square 形）。第三轴指数恒 0（两素数本体），不扩
  三素数 no-both（为假）。
* 顶层三平方正向仍 conditional（h45/h23/h32/
  hquota/horOdd 等归 A2/B1 等线）；本文件不标双向
  全过。`note222_forward70` 的 `h45` 附加假设范围
  未在此改动（审计修正保留原签名）。
-/

end PaqBRC.SquareBatch71A1
