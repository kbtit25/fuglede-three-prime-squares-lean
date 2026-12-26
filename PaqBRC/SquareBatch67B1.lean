module

public import PaqBRC.SquareBatch66B1

@[expose] public section

/-!
# 三平方 batch67 项 B1：note222 残余真推进（canonical selected chart）

派单 batch67 B 节。基线 `SquareBatch66B1.note222_forward66`
残余 `h23/h32`（odd23 common fold `3p/6p`）、`hquota`
（binary `2qr`）、`hA1even/hA1odd`（localized
cover/common complement）。

本文件推进（forward 仍 conditional，不标顶层闭合）：

* §1 foil：全局单射 chart（66B1 `chart66`/`digitChart66`）
  在含非零元的 `D` 下平移不变**不可能**——66B1 §7 的
  digit-chart-free 假设在 `|D|=qr>1`、`X` 非空时为空真，
  本文件明示撤下、不计数。actual selected chart 必须是
  多对一投影（selected tuple），不是 full chart。
* §2 canonical selected chart：低位投影
  `selLow67 : ZMod (q^2) × ZMod (r^2) → ZMod q × ZMod r`
  （`ZMod.castHom`，同态）+ canonical common complement
  `canonD67 = {(q·a, r·b)}`（`selLow67` 的核，`|·|=qr`）。
  不变性 `selLow67 (x+d) = selLow67 x`（`d ∈ canonD67`）
  无条件真证；`canonD67` 是唯一满足该不变性且基数 `qr`
  的补集（canonical 性）。genuine difference cover：
  `canonD67` 差集分离 ⟺ `selLow67` 在 `X` 单射
  （transversal），且差集分离 + 基数 ⇒ 铺砌。
* §3 `hquota` 严格弱化：只需 mate 岸 `Y` 两片 `≤ qr`
  （删 `S` 岸两条），甚至单片等式即可；弱化版消费者真证。
* §4 `hA1even/hA1odd` canonical 化：不再假设存在
  `D, φ` 及不变性——`D := canonD67`、`φ := selLow67`
  由本文件供给，只剩可核查的 transversal 条件
  （`selLow67` 在每片/投影单射）。残余 exact 签名见文末。
* §5 `h23/h32` 严格弱化：fold 只需对 `TilesG S` 的 `S`
  假设（`FKMSOdd23` 的实际消费形；其余基数 63B1
  无条件），直证 `FKMSOdd23`，不经 `FoldInput64` 全称形。
* §6 CM mate cover 弱化：纯单轴差 ⇒ `MateCover65`
  （65A1 已证）⇒ 同一 canonical `dBox65 X` 铺砌；
  消费者只吃 `MateCover65` 本身（严格弱于纯差）。
* §7 组装 `note222_forward67`：弱化五接口 ⇒
  `FKMSOdd23` ∧ binary 共补集 ∧ CM canonical 共补集
  ∧ canonical chart 铺砌判据。接口本体未证者具名文末，
  不标无条件/双向。未假设 broad no-both-unmarked /
  general foreign-p mod full rank；未重复 six-point/219。

定义对照：`TilesWith/sliceH/projH/Red` 沿 64B1/65B1 原义
未改；`selLow67/canonD67` 为本文件新定义（selected
低位投影与其核），不替换任何原定义。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch67B1

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65B1
open PaqBRC.SquareBatch66B1

/-! ## §1 foil：full injective chart 不变不可能 -/

/-- **full-chart foil**：`φ` 全局单射、`X` 非空、`D` 含
非零元 ⇒ `φ` 不可能在 `X` 上对 `D` 平移不变。
故 66B1 `tilesWith_of_digitChartFree66` /
`tilesWith_of_chartFree66` 的 `hfree` 在 `|D| = qr > 1`
时为空真假设，不计数；actual selected chart 必须多对一。 -/
theorem not_invariant_of_injective67 {G α : Type*}
    [AddCommGroup G] {X D : Finset G} (φ : G → α)
    (hinj : Function.Injective φ)
    (hX : X.Nonempty) {d : G} (hd : d ∈ D) (hd0 : d ≠ 0) :
    ¬ ∀ x ∈ X, ∀ d' ∈ D, φ (x + d') = φ x := by
  intro hfree
  obtain ⟨x, hx⟩ := hX
  have h : x + d = x := hinj (hfree x hx d hd)
  exact hd0 (by simpa using h)

/-- **66B1 digit chart 假设空真（具名撤下）**：
`q r` 素数、`X.card = q*r`、`D.card = q*r` 时
`digitChart66` 的 `hfree` 不可能成立。 -/
theorem digitChartFree_impossible67 {q r : ℕ}
    [NeZero q] [NeZero r] (hq : q.Prime) (hr : r.Prime)
    {X D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX : X.card = q * r) (hD : D.card = q * r) :
    ¬ ∀ x ∈ X, ∀ d ∈ D,
      digitChart66 hq.pos hr.pos (x + d)
        = digitChart66 hq.pos hr.pos x := by
  have hqr : 1 < q * r := by
    have h1 : 2 ≤ q := hq.two_le
    have h2 : 2 ≤ r := hr.two_le
    nlinarith
  have hXne : X.Nonempty := by
    rw [← Finset.card_pos, hX]; positivity
  -- D 含非零元：否则 D ⊆ {0}，基数 ≤ 1
  have hex : ∃ d ∈ D, d ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : D ⊆ {0} := by
      intro d hd
      simp [hcon d hd]
    have := Finset.card_le_card hsub
    simp at this
    omega
  obtain ⟨d, hd, hd0⟩ := hex
  exact not_invariant_of_injective67 _
    (digitChart66_injective hq.pos hr.pos) hXne hd hd0

/-! ## §2 canonical selected chart 与 canonical complement -/

section Canon67

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **actual selected chart（低位投影）**：
`ZMod (q^2) × ZMod (r^2) → ZMod q × ZMod r`，
每轴取 selected 低位 digit（`castHom` 同态，多对一）。
与 66A1 retained marks 的 selected tuple 同形：
只保留 selected 位、其余位自由。 -/
def selLow67 :
    ZMod (q ^ 2) × ZMod (r ^ 2) → ZMod q × ZMod r :=
  fun x =>
    (ZMod.castHom (by exact ⟨q, by ring⟩) (ZMod q) x.1,
      ZMod.castHom (by exact ⟨r, by ring⟩) (ZMod r) x.2)

theorem selLow67_add (x y : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    selLow67 (x + y) = selLow67 x + selLow67 y := by
  simp [selLow67]

theorem selLow67_zero :
    selLow67 (0 : ZMod (q ^ 2) × ZMod (r ^ 2)) = 0 := by
  simp [selLow67]

theorem selLow67_sub (x y : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    selLow67 (x - y) = selLow67 x - selLow67 y := by
  simp [selLow67, map_sub]

/-- **canonical common complement**：
`canonD67 = {(q·a, r·b) : a ∈ Fin q, b ∈ Fin r}`，
即 `selLow67` 的核。 -/
def canonD67 : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)) :=
  (Finset.univ : Finset (Fin q × Fin r)).image
    fun a => (((q * a.1.val : ℕ) : ZMod (q ^ 2)),
      ((r * a.2.val : ℕ) : ZMod (r ^ 2)))

theorem selLow67_canonD67 {d : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (hd : d ∈ canonD67 (q := q) (r := r)) :
    selLow67 d = 0 := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hd
  simp [selLow67]

/-- **selected chart 不变性（真证，非假设）**：
`d ∈ canonD67` ⇒ `selLow67 (x + d) = selLow67 x`。 -/
theorem selLow67_add_canonD67
    (x : ZMod (q ^ 2) × ZMod (r ^ 2))
    {d : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (hd : d ∈ canonD67 (q := q) (r := r)) :
    selLow67 (x + d) = selLow67 x := by
  rw [selLow67_add, selLow67_canonD67 hd, add_zero]

theorem canonD67_card :
    (canonD67 (q := q) (r := r)).card = q * r := by
  have hq : 0 < q := NeZero.pos q
  have hr : 0 < r := NeZero.pos r
  unfold canonD67
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    have h1 : ((q * a.1.val : ℕ) : ZMod (q ^ 2)) =
        ((q * b.1.val : ℕ) : ZMod (q ^ 2)) :=
      congrArg Prod.fst hab
    have h2 : ((r * a.2.val : ℕ) : ZMod (r ^ 2)) =
        ((r * b.2.val : ℕ) : ZMod (r ^ 2)) :=
      congrArg Prod.snd hab
    have e1 : q * a.1.val = q * b.1.val := by
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
      apply Nat.ModEq.eq_of_lt_of_lt hmod
      · have := a.1.isLt; nlinarith
      · have := b.1.isLt; nlinarith
    have e2 : r * a.2.val = r * b.2.val := by
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
      apply Nat.ModEq.eq_of_lt_of_lt hmod
      · have := a.2.isLt; nlinarith
      · have := b.2.isLt; nlinarith
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left hq e1))
      (Fin.ext (Nat.eq_of_mul_eq_mul_left hr e2))

/-- **核刻画**：`d ∈ canonD67 ⟺ selLow67 d = 0`。 -/
theorem mem_canonD67_iff
    {d : ZMod (q ^ 2) × ZMod (r ^ 2)} :
    d ∈ canonD67 (q := q) (r := r) ↔ selLow67 d = 0 := by
  constructor
  · exact selLow67_canonD67
  · intro h
    have hq : 0 < q := NeZero.pos q
    have hr : 0 < r := NeZero.pos r
    have h1 : ZMod.castHom (by exact ⟨q, by ring⟩ : q ∣ q ^ 2)
        (ZMod q) d.1 = 0 := congrArg Prod.fst h
    have h2 : ZMod.castHom (by exact ⟨r, by ring⟩ : r ∣ r ^ 2)
        (ZMod r) d.2 = 0 := congrArg Prod.snd h
    rw [CRTBridge.castHom_apply_val] at h1 h2
    have hdvd1 : q ∣ d.1.val :=
      (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hdvd2 : r ∣ d.2.val :=
      (ZMod.natCast_eq_zero_iff _ _).mp h2
    obtain ⟨a, ha⟩ := hdvd1
    obtain ⟨b, hb⟩ := hdvd2
    have ha_lt : a < q := by
      have hv := ZMod.val_lt d.1
      rw [ha] at hv
      by_contra hcon
      push Not at hcon
      have : q * q ≤ q * a := Nat.mul_le_mul_left q hcon
      nlinarith
    have hb_lt : b < r := by
      have hv := ZMod.val_lt d.2
      rw [hb] at hv
      by_contra hcon
      push Not at hcon
      have : r * r ≤ r * b := Nat.mul_le_mul_left r hcon
      nlinarith
    refine Finset.mem_image.mpr
      ⟨(⟨a, ha_lt⟩, ⟨b, hb_lt⟩), Finset.mem_univ _, ?_⟩
    apply Prod.ext <;> simp [← ha, ← hb]

/-- **canonical 性**：基数 `qr` 且每元在 `selLow67` 核中
的 `D` 恰为 `canonD67`——canonical common complement
唯一，不是任选。 -/
theorem eq_canonD67_of_card_of_forall_selLow67_eq_zero
    {D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : D.card = q * r)
    (hker : ∀ d ∈ D, selLow67 d = 0) :
    D = canonD67 (q := q) (r := r) := by
  apply Finset.eq_of_subset_of_card_le
  · intro d hd
    exact mem_canonD67_iff.mpr (hker d hd)
  · rw [canonD67_card, hcard]

/-- **genuine difference cover ⟺ transversal**：
`canonD67` 与 `X` 差集分离（和映射单射）当且仅当
selected chart `selLow67` 在 `X` 单射。 -/
theorem diffSep_canonD67_iff_injOn67
    {X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} :
    (∀ x ∈ X, ∀ x' ∈ X, ∀ d ∈ canonD67 (q := q) (r := r),
      ∀ d' ∈ canonD67 (q := q) (r := r),
      x + d = x' + d' → x = x' ∧ d = d') ↔
      Set.InjOn (selLow67 (q := q) (r := r)) (↑X : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) := by
  constructor
  · intro hsep x hx x' hx' hsel
    -- x' - x ∈ ker = canonD67，且 x + (x' - x) = x' + 0
    have hdiff : x' - x ∈ canonD67 (q := q) (r := r) := by
      rw [mem_canonD67_iff, selLow67_sub, hsel, sub_self]
    have h0 : (0 : ZMod (q ^ 2) × ZMod (r ^ 2)) ∈
        canonD67 (q := q) (r := r) :=
      mem_canonD67_iff.mpr selLow67_zero
    have h := hsep x hx x' hx' (x' - x) hdiff 0 h0 (by simp)
    exact h.1
  · intro hinj x hx x' hx' d hd d' hd' h
    have hsel : selLow67 x = selLow67 x' := by
      have := congrArg selLow67 h
      rwa [selLow67_add, selLow67_add,
        selLow67_canonD67 hd, selLow67_canonD67 hd',
        add_zero, add_zero] at this
    have hxx : x = x' := hinj hx hx' hsel
    exact ⟨hxx, add_left_cancel (hxx ▸ h)⟩

/-- **canonical 铺砌判据**：`|X| = qr` + `selLow67`
在 `X` 单射（transversal）⇒ `canonD67` 铺砌 `X`。
`D, φ` 与不变性均由本文件供给，不再是假设。 -/
theorem tilesWith_canonD67_of_injOn67
    {X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX : X.card = q * r)
    (hinj : Set.InjOn (selLow67 (q := q) (r := r)) (↑X : Set (ZMod (q ^ 2) × ZMod (r ^ 2)))) :
    TilesWith X ↑(canonD67 (q := q) (r := r)) := by
  refine tilesWith_of_selectedCover66 selLow67 ?_ hinj ?_
  · rw [hX, canonD67_card, Fintype.card_prod, ZMod.card,
      ZMod.card]
    ring
  · intro x _ d hd
    exact selLow67_add_canonD67 x hd

end Canon67

/-! ## §3 hquota 严格弱化（只 mate 岸 / 单片） -/

section Quota67

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **quota 弱化**：只 mate 岸 `Y` 两片 `≤ qr`
（66B1 `hquota` 还要求 `S` 岸两片）⇒ `Y` 每片 `= qr`。
经切片基数和真证，不用 balance 接口。 -/
theorem slice_card_eq_qr_of_quotaY67
    {S Y : Finset (Red q r 2)} (hs : IsSpectralPair S Y)
    (hcard : S.card = 2 * q * r)
    (hquotaY : ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r) :
    ∀ j : ZMod 2, (sliceH Y j).card = q * r := by
  have hsum := sum_sliceH_card (a := q) (b := r) (t := 2) Y
  rw [sum_zmod_two65] at hsum
  have hYcard : Y.card = q * r + q * r := by
    rw [← hs.card_eq, hcard]; ring
  intro j
  have hj : j = 0 ∨ j = 1 := by
    have h : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
    exact h j
  have h0 := hquotaY 0
  have h1 := hquotaY 1
  rcases hj with rfl | rfl <;> omega

/-- **quota 单片形**：单片 `(sliceH Y 0).card = qr`
⇒ 两片皆 `qr`（比四条不等式更少义务）。 -/
theorem slice_card_eq_qr_of_one67
    {S Y : Finset (Red q r 2)} (hs : IsSpectralPair S Y)
    (hcard : S.card = 2 * q * r)
    (hone : (sliceH Y 0).card = q * r) :
    ∀ j : ZMod 2, (sliceH Y j).card = q * r := by
  have hsum := sum_sliceH_card (a := q) (b := r) (t := 2) Y
  rw [sum_zmod_two65] at hsum
  have hYcard : Y.card = q * r + q * r := by
    rw [← hs.card_eq, hcard]; ring
  intro j
  have hj : j = 0 ∨ j = 1 := by
    have h : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
    exact h j
  rcases hj with rfl | rfl
  · exact hone
  · omega

end Quota67

/-! ## §4 hA1even/hA1odd canonical 化 -/

section Binary67

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **even canonical 消费者**：`hquota` 弱化为 mate 岸
两片 `≤ qr`，`hA1even` 化为 transversal 条件
（`selLow67` 在每片单射）；`D := canonD67` 本文件供给
⇒ `BinaryEvenInput64 q r` 原签名。 -/
theorem binaryEvenInput64_of_quotaY_transversal67
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r)
    (htrans : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2,
          Set.InjOn (selLow67 (q := q) (r := r))
            (↑(sliceH Y j) :
              Set (ZMod (q ^ 2) × ZMod (r ^ 2)))) :
    BinaryEvenInput64 q r := by
  intro S hS hcard
  refine ⟨↑(canonD67 (q := q) (r := r)), fun Y hY j => ?_⟩
  exact tilesWith_canonD67_of_injOn67
    (slice_card_eq_qr_of_quotaY67 hY hcard
      (hquota S hS hcard Y hY) j)
    (htrans S hS hcard Y hY j)

/-- **odd canonical 消费者**：`hA1odd` 化为投影
transversal 条件；`D := canonD67` 本文件供给
⇒ `BinaryOddInput64 q r` 原签名（投影单射半边
65B1 已无条件）。 -/
theorem binaryOddInput64_of_transversal67 (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (htrans : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        Set.InjOn (selLow67 (q := q) (r := r))
          (↑(projH Y) :
            Set (ZMod (q ^ 2) × ZMod (r ^ 2)))) :
    BinaryOddInput64 q r := by
  apply binaryOddInput_of_tiles65 hq hr hq2 hr2
  intro S hS hcard
  refine ⟨↑(canonD67 (q := q) (r := r)), fun Y hY => ?_⟩
  exact tilesWith_canonD67_of_injOn67
    (binary_odd_injOn65 hq hr hq2 hr2 hY hcard).2.2.1
    (htrans S hS hcard Y hY)

end Binary67

/-! ## §5 h23/h32 严格弱化：fold 只需 TilesG 的 S -/

/-- `TilesG S ⇒ S.Nonempty`（铺砌的 `0` 分解给出元）。 -/
theorem nonempty_of_tilesG67 {G : Type*} [AddCommGroup G]
    {S : Finset G} (h : TilesG S) : S.Nonempty := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨⟨a, -⟩, -, -⟩ := hT 0
  exact ⟨a.val, a.property⟩

/-- **fold TilesG 弱化版 ⇒ `FKMSOdd23`**：`h23/h32`
只对 `TilesG S`（FKMS 实际消费形）且基数 `3p/6p` 的
`S` 假设，比 66B1 全称 fold 接口严格弱；其余基数经
63B1 `exists_common_odd23/32_of_card_ne_residual`
无条件核销，`3p/6p` 经 63B1 canonical supply +
切片回提。`A₀.Nonempty` 由 mate 切片导出。 -/
theorem fkmsOdd23_of_fold_tilesG67
    (h23 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red 2 3 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
            ∀ j : ZMod p,
              SquareBatch4D.IsSpectralPair₂₂ A₀
                (sliceH Y j))
    (h32 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red 3 2 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)),
          ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
            ∀ j : ZMod p,
              SquareBatch4D.IsSpectralPair₂₂ A₀
                (sliceH Y j)) :
    SquareBatch52A.FKMSOdd23 := by
  intro p _ hp hp2 hp3
  constructor
  · intro ι _ S Z hZ hTiles
    by_cases hcard : S.card = 3 * p ∨ S.card = 6 * p
    · obtain ⟨A₀, hspec⟩ := h23 p hp hp2 hp3 S hTiles hcard
      by_cases hι : Nonempty ι
      · obtain ⟨i₀⟩ := hι
        -- A₀ 非空：mate Z i₀ 非空 ⇒ 某切片非空
        have hSne := nonempty_of_tilesG67 hTiles
        have hYne : (Z i₀).Nonempty := by
          rw [← Finset.card_pos, ← (hZ i₀).card_eq,
            Finset.card_pos]
          exact hSne
        obtain ⟨y, hy⟩ := hYne
        have hslice : (sliceH (Z i₀) y.2.2).Nonempty := by
          refine ⟨(y.1, y.2.1), ?_⟩
          unfold sliceH
          exact Finset.mem_image.mpr ⟨y,
            Finset.mem_filter.mpr ⟨hy, rfl⟩, rfl⟩
        have hA₀ : A₀.Nonempty :=
          Finset.card_pos.mp
            ((hspec (Z i₀) (hZ i₀) y.2.2).card_eq ▸
              Finset.card_pos.mpr hslice)
        obtain ⟨D, hD⟩ :=
          SquareBatch63B1.twoPrimeCanonicalSupply22_23
            (by norm_num) (by norm_num) (by norm_num) A₀ hA₀
        exact ⟨{z | z.2.2 = 0 ∧ (z.1, z.2.1) ∈ D},
          fun i => tilesWith_of_slice_tiles
            (fun j => hD (sliceH (Z i) j)
              (hspec (Z i) (hZ i) j))⟩
      · exact ⟨∅, fun i => absurd ⟨i⟩ hι⟩
    · push Not at hcard
      obtain ⟨C, hC⟩ :=
        SquareBatch63B1.exists_common_odd23_of_card_ne_residual
          hp hp2 hp3 (nonempty_of_tilesG67 hTiles) hcard
      exact ⟨C, fun i => hC (Z i) (hZ i)⟩
  · intro ι _ S Z hZ hTiles
    by_cases hcard : S.card = 3 * p ∨ S.card = 6 * p
    · obtain ⟨A₀, hspec⟩ := h32 p hp hp2 hp3 S hTiles hcard
      by_cases hι : Nonempty ι
      · obtain ⟨i₀⟩ := hι
        have hSne := nonempty_of_tilesG67 hTiles
        have hYne : (Z i₀).Nonempty := by
          rw [← Finset.card_pos, ← (hZ i₀).card_eq,
            Finset.card_pos]
          exact hSne
        obtain ⟨y, hy⟩ := hYne
        have hslice : (sliceH (Z i₀) y.2.2).Nonempty := by
          refine ⟨(y.1, y.2.1), ?_⟩
          unfold sliceH
          exact Finset.mem_image.mpr ⟨y,
            Finset.mem_filter.mpr ⟨hy, rfl⟩, rfl⟩
        have hA₀ : A₀.Nonempty :=
          Finset.card_pos.mp
            ((hspec (Z i₀) (hZ i₀) y.2.2).card_eq ▸
              Finset.card_pos.mpr hslice)
        obtain ⟨D, hD⟩ :=
          SquareBatch63B1.twoPrimeCanonicalSupply22_32
            (by norm_num) (by norm_num) (by norm_num) A₀ hA₀
        exact ⟨{z | z.2.2 = 0 ∧ (z.1, z.2.1) ∈ D},
          fun i => tilesWith_of_slice_tiles
            (fun j => hD (sliceH (Z i) j)
              (hspec (Z i) (hZ i) j))⟩
      · exact ⟨∅, fun i => absurd ⟨i⟩ hι⟩
    · push Not at hcard
      obtain ⟨C, hC⟩ :=
        SquareBatch63B1.exists_common_odd32_of_card_ne_residual
          hp hp2 hp3 (nonempty_of_tilesG67 hTiles) hcard
      exact ⟨C, fun i => hC (Z i) (hZ i)⟩

/-! ## §6 CM mate cover 弱化（canonical dBox65） -/

/-- **CM canonical 共补集（cover 形）**：消费者只吃
`MateCover65 X B` 本身（严格弱于 66B1 纯单轴差条件，
纯差⇒cover 为 65A1 `mateCover65_pure`），同一
canonical `dBox65 X` 铺砌一切此类 mate `B`。
混合 conductor cover 本体仍是残余（文末 exact 签名）。 -/
theorem tilesWith_dBox65_of_mateCover67 {p q r a b c : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X B : Finset (CRTBox.Crt p q r a b c)}
    (hCM : SquareBatch65A1.CM65 X)
    (hspec : IsSpectralPair X B)
    (hcover : SquareBatch65A1.MateCover65 X B) :
    TilesWith B ↑(SquareBatch65A1.dBox65 X) :=
  SquareBatch65A1.tilesWith_dBox65_mate_of_cover hp hq hr
    hCM hspec hcover

/-! ## §7 组装 note222_forward67（弱化五接口） -/

section Assemble67

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **note222 正向组装（batch67 弱化版，条件形）**：
`h23/h32` 只需 `TilesG S`、`hquota` 只需 mate 岸、
`hA1even/hA1odd` 化为 canonical transversal 条件
⇒ `FKMSOdd23` ∧ binary 共补集 ∧ CM canonical
共补集（cover 形）∧ canonical chart 铺砌判据。
接口本体未证者具名文末，不标无条件/双向。 -/
theorem note222_forward67 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (h23 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red 2 3 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
            ∀ j : ZMod p,
              SquareBatch4D.IsSpectralPair₂₂ A₀
                (sliceH Y j))
    (h32 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red 3 2 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)),
          ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
            ∀ j : ZMod p,
              SquareBatch4D.IsSpectralPair₂₂ A₀
                (sliceH Y j))
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r)
    (htransEven : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2,
          Set.InjOn (selLow67 (q := q) (r := r))
            (↑(sliceH Y j) :
              Set (ZMod (q ^ 2) × ZMod (r ^ 2))))
    (htransOdd : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        Set.InjOn (selLow67 (q := q) (r := r))
          (↑(projH Y) :
            Set (ZMod (q ^ 2) × ZMod (r ^ 2)))) :
    SquareBatch52A.FKMSOdd23 ∧
      (∀ S : Finset (Red q r 2), S.Nonempty →
        ∃ C : Set (Red q r 2),
          ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
            TilesWith Y C) ∧
      (∀ (X B : Finset (CRTBox.Crt q r 2 2 2 1)),
        SquareBatch65A1.CM65 X → IsSpectralPair X B →
        SquareBatch65A1.MateCover65 X B →
        TilesWith B ↑(SquareBatch65A1.dBox65 X)) ∧
      ∀ {X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))},
        X.card = q * r →
        Set.InjOn (selLow67 (q := q) (r := r))
          (↑X : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) →
        TilesWith X ↑(canonD67 (q := q) (r := r)) := by
  refine ⟨fkmsOdd23_of_fold_tilesG67 h23 h32,
    fun S hS => ?_, fun X B hCM hspec hcover => ?_,
    fun hX hinj => tilesWith_canonD67_of_injOn67 hX hinj⟩
  · exact exists_common_binaryClose_of_inputs hq hr hq2
      hr2 hqr hS
      (binaryOddInput64_of_transversal67 hq hr hq2 hr2
        htransOdd)
      (binaryEvenInput64_of_quotaY_transversal67 hquota
        htransEven)
  · haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
    exact tilesWith_dBox65_of_mateCover67 hq hr
      (by norm_num) hCM hspec hcover

end Assemble67

/-! ## 回归真调用 -/

/-- 回归：canonical chart 判据真调用（q=3,r=5 形）。 -/
example {X : Finset (ZMod (3 ^ 2) × ZMod (5 ^ 2))}
    (hX : X.card = 15)
    (hinj : Set.InjOn (selLow67 (q := 3) (r := 5))
      (↑X : Set (ZMod (3 ^ 2) × ZMod (5 ^ 2)))) :
    TilesWith X ↑(canonD67 (q := 3) (r := 5)) :=
  tilesWith_canonD67_of_injOn67 hX hinj

/-- 回归：quota 弱化真调用。 -/
example {S Y : Finset (Red 3 5 2)} (hs : IsSpectralPair S Y)
    (hcard : S.card = 30)
    (hqY : ∀ j : ZMod 2, (sliceH Y j).card ≤ 15) :
    ∀ j : ZMod 2, (sliceH Y j).card = 15 :=
  slice_card_eq_qr_of_quotaY67 hs hcard hqY

/-- 回归：foil 真调用（digit chart 假设不可满足）。 -/
example {X D : Finset (ZMod (3 ^ 2) × ZMod (5 ^ 2))}
    (hX : X.card = 15) (hD : D.card = 15) :
    ¬ ∀ x ∈ X, ∀ d ∈ D,
      digitChart66 (by norm_num) (by norm_num) (x + d)
        = digitChart66 (by norm_num) (by norm_num) x :=
  digitChartFree_impossible67 (by norm_num) (by norm_num)
    hX hD

#check @not_invariant_of_injective67
#check @digitChartFree_impossible67
#check @selLow67_add_canonD67
#print axioms not_invariant_of_injective67
#print axioms digitChartFree_impossible67
#print axioms selLow67_add_canonD67
#check @canonD67_card
#check @mem_canonD67_iff
#check @eq_canonD67_of_card_of_forall_selLow67_eq_zero
#check @diffSep_canonD67_iff_injOn67
#check @tilesWith_canonD67_of_injOn67
#print axioms canonD67_card
#print axioms mem_canonD67_iff
#print axioms eq_canonD67_of_card_of_forall_selLow67_eq_zero
#print axioms diffSep_canonD67_iff_injOn67
#print axioms tilesWith_canonD67_of_injOn67
#check @slice_card_eq_qr_of_quotaY67
#check @slice_card_eq_qr_of_one67
#check @binaryEvenInput64_of_quotaY_transversal67
#check @binaryOddInput64_of_transversal67
#print axioms slice_card_eq_qr_of_quotaY67
#print axioms slice_card_eq_qr_of_one67
#print axioms binaryEvenInput64_of_quotaY_transversal67
#print axioms binaryOddInput64_of_transversal67
#check @fkmsOdd23_of_fold_tilesG67
#check @tilesWith_dBox65_of_mateCover67
#check @note222_forward67
#print axioms fkmsOdd23_of_fold_tilesG67
#print axioms tilesWith_dBox65_of_mateCover67
#print axioms note222_forward67

/-!
## 残余 exact 签名（最小卡点，未证，不加假设绕过）

forward 仍 conditional。`note222_forward67` 五接口本体：

1. `h23/h32`（已弱化到 `TilesG S`）：`p ∉ {2,3}` 素数、
   `S : Red 2 3 p`（镜像 `3 2`）、`TilesG S`、
   `|S| ∈ {3p, 6p}` ⇒ ∃ `A₀ ⊆ C₄×C₉`，一切 mate `Y`
   每片 `sliceH Y j` 与 `A₀` 两轴谱。纸面缺口：odd
   singleton common fold 本体（A2 singleton fold +
   A1 CM 切片同 marks）；本文件只弱化消费形。
2. `hquota`（已弱化到 mate 岸）：`|S| = 2qr` 的 mate
   `Y` 两片各 `≤ qr`。纸面缺口：binary quota 本体
   （weighted no-both / chart quota 来源）。
3. `htransEven/htransOdd`（canonical 化后）：mate 切片/
   投影是 `selLow67` transversal（低位 selected tuple
   两两不同）。纸面缺口：actual selected chart 上
   retained marks 给出该单射；若纸面 selected tuple
   不是低位投影，需换 chart 并重证核=canonical 补集，
   不能用 full injective chart（§1 foil）。
4. CM 混合差 `MateCover65 X B` 本体（no-both-unmarked
   的混合 conductor 部分）；纯差情形已无条件。
-/


end PaqBRC.SquareBatch67B1
