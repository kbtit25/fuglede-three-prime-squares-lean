module

public import PaqBRC.SquareBatch65B1
public import PaqBRC.SquareBatch65A1
public import PaqBRC.SquareBatch65A2
public import PaqBRC.SquareBatch66A1
public import PaqBRC.SquareBatch66A2

@[expose] public section

/-!
# 三平方 batch66 项 B1：消费 A1/A2 已证产出、弱化三未供给输入接口

派单 batch66 B1。66A1 真接入 retained marks 三轴等式；
66A2 收尾修复后 Modal exit 0，§7 真接入其 digit chart
（`digitEquiv66` 双射 ⇒ chart 单射 ⇒ chart-free 铺砌判据），
val chart 形保留。
本文件消费 65A1/65A2/66A1/66A2 已证产出并把 65B1 三个
未供给输入的接口假设**严格弱化**（不是改名）：

* §1 selected-cover 铺砌判据局部化：`φ` 任意 codomain
  （A1 selected tuple 形）、free 只需在 `X` 上成立
  （65B1 要求处处 free 且 codomain = 群本身）。
* §2 A2 quota ⇒ balance：65A2 `balance_both_sides65`
  真消费——两岸四片各 `≤ qr`（chart quota 形）⇒ 每片
  `= qr`，替代 65B1 的 balance 等式假设。
* §3 fold 接口去 `A₀.Nonempty`：由 mate 非空切片 +
  谱对基数等式导出（65B1 接口含 Nonempty）。
* §4 A1 纯差 mate 共补集：65A1 `mateCover65_pure` +
  `tilesWith_dBox65_mate_of_cover` 真消费——CM 岸的
  mate 若两两差皆纯单轴，同一 `dBox65 X` 铺砌之。
  混合差 cover 仍是具名缺口（66A1 retained marks /
  no-both-unmarked），不冒充。
* §5 组装：弱化接口 ⇒ `BinaryEvenInput64` /
  `BinaryOddInput64`（原签名精确）/ `FKMSOdd23`，
  最终 `note222_forward66` 三合取真使用 §1–§4 全部桥。

正向顶层仍条件：残余 = fold 本体（A2 singleton fold +
A1 CM 切片同 marks）、even localized cover 本体、
odd localized profile 本体、quota 本体、混合差 cover。
不标双向过 Lean。STOP Bell/Uyar（未用）。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch66B1

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65B1

/-! ## §1 selected-cover 判据局部化（任意 codomain） -/

/-- **局部化 selected cover 铺砌判据**：`φ` 在 `X` 单射、
只在 `X` 上对 `D` 平移不变、基数乘积 = 群阶 ⇒ 铺砌。
严格弱于 65B1 `tilesWith_of_selectedCover65`（free 处处
+ codomain = 群）；A1 retained marks 只需在实际切片/
投影像上 free。 -/
theorem tilesWith_of_selectedCover66 {G α : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X D : Finset G} (φ : G → α)
    (hcard : X.card * D.card = Fintype.card G)
    (hinj : Set.InjOn φ (↑X : Set G))
    (hfree : ∀ x ∈ X, ∀ d ∈ D, φ (x + d) = φ x) :
    TilesWith X ↑D := by
  refine SquareBatch64A1.tilesWith_of_diffSep64 hcard ?_
  intro x hx x' hx' d hd d' hd' h
  have hφ : φ x = φ x' := by
    rw [← hfree x hx d hd, ← hfree x' hx' d' hd', h]
  have hxx : x = x' := hinj hx hx' hφ
  exact ⟨hxx, add_left_cancel (hxx ▸ h)⟩

example : TilesWith ({0, 1, 2} : Finset (ZMod 6))
    ↑({0, 3} : Finset (ZMod 6)) :=
  tilesWith_of_selectedCover66 (fun x : ZMod 6 => x.val % 3)
    (by decide) (by decide) (by decide)

/-! ## §2 A2 quota ⇒ balance（65A2 真消费） -/

section Quota66

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **quota balance**：谱对两岸四片各 `≤ qr`（A2 chart
quota 形）⇒ 每片 `= qr`。经 65A2
`balance_both_sides65`（`p=2, B=qr`）真消费；替代
65B1 的 balance 等式假设 `hbal`。 -/
theorem slice_card_eq_qr_of_quota66
    {S Y : Finset (Red q r 2)} (hs : IsSpectralPair S Y)
    (hcard : S.card = 2 * q * r)
    (hquotaS : ∀ j : ZMod 2, (sliceH S j).card ≤ q * r)
    (hquotaY : ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r) :
    (∀ j : ZMod 2, (sliceH S j).card = q * r) ∧
      ∀ j : ZMod 2, (sliceH Y j).card = q * r := by
  have hsumS := sum_sliceH_card (a := q) (b := r) (t := 2) S
  have hsumY := sum_sliceH_card (a := q) (b := r) (t := 2) Y
  rw [sum_zmod_two65] at hsumS hsumY
  have hYcard : Y.card = 2 * q * r := by
    rw [← hs.card_eq]; exact hcard
  -- Fin 2 指标化后套 65A2 balance_both_sides65
  have hbal := SquareBatch65A2.balance_both_sides65
    (p := 2) (B := q * r)
    (m := fun l : Fin 2 => (sliceH S (l.val : ZMod 2)).card)
    (m' := fun l : Fin 2 => (sliceH Y (l.val : ZMod 2)).card)
    (fun l => hquotaS _) (fun l => hquotaY _)
    (by
      have hfin : ∀ f : ZMod 2 → ℕ,
          (∑ l : Fin 2, f (l.val : ZMod 2)) = f 0 + f 1 := by
        intro f
        rw [Fin.sum_univ_two]
        norm_num
      rw [hfin (fun j => (sliceH S j).card),
        hfin (fun j => (sliceH Y j).card),
        hsumS, hsumY, hcard, hYcard]
      ring)
  constructor <;> intro j
  · have hj : j = 0 ∨ j = 1 := by
      have h : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
      exact h j
    rcases hj with rfl | rfl
    · simpa using hbal.1 0
    · simpa using hbal.1 1
  · have hj : j = 0 ∨ j = 1 := by
      have h : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
      exact h j
    rcases hj with rfl | rfl
    · simpa using hbal.2 0
    · simpa using hbal.2 1

end Quota66

/-! ## §3 fold 接口去 `A₀.Nonempty` -/

/-- **fold 输入弱化形 ⇒ `FoldInput64`**：接口不再含
`A₀.Nonempty`——有 mate 时 mate 非空故某切片非空，
谱对基数等式给 `A₀` 非空；无 mate 时空真。
`FoldInput64` 原签名精确不变。 -/
theorem foldInput64_of_weak66 {a b : ℕ} [NeZero a] [NeZero b]
    (h : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red a b p), S.Nonempty →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        (∃ Y : Finset (Red a b p), IsSpectralPair S Y) →
        ∃ A₀ : Finset (ZMod (a ^ 2) × ZMod (b ^ 2)),
          ∀ Y : Finset (Red a b p), IsSpectralPair S Y →
            ∀ j : ZMod p,
              SquareBatch4D.IsSpectralPair₂₂ A₀
                (sliceH Y j)) :
    FoldInput64 a b := by
  intro p _ hp hp2 hp3 S hS hcard
  by_cases hmate : ∃ Y, IsSpectralPair S Y
  · obtain ⟨Y₀, hY₀⟩ := hmate
    obtain ⟨A₀, hspec⟩ := h p hp hp2 hp3 S hS hcard ⟨Y₀, hY₀⟩
    refine ⟨A₀, ?_, hspec⟩
    -- Y₀ 非空（基数 = S 基数 > 0）⇒ 某切片非空
    have hYcard : Y₀.card = S.card := hY₀.card_eq.symm
    have hYne : Y₀.Nonempty := by
      rw [← Finset.card_pos, hYcard, Finset.card_pos]
      exact hS
    obtain ⟨y, hy⟩ := hYne
    have hslice : (sliceH Y₀ y.2.2).Nonempty := by
      refine ⟨(y.1, y.2.1), ?_⟩
      unfold sliceH
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
        ⟨hy, rfl⟩, rfl⟩
    have hcardeq := (hspec Y₀ hY₀ y.2.2).card_eq
    exact Finset.card_pos.mp
      (hcardeq ▸ Finset.card_pos.mpr hslice)
  · exact ⟨{0}, by simp,
      fun Y hY => absurd ⟨Y, hY⟩ hmate⟩

/-- **弱化 fold 接口 ⇒ `FKMSOdd23`**（§3 + 64B1 真消费；
条件形，不标无条件）。 -/
theorem fkmsOdd23_of_weak66
    (h23 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red 2 3 p), S.Nonempty →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        (∃ Y : Finset (Red 2 3 p), IsSpectralPair S Y) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
            ∀ j : ZMod p,
              SquareBatch4D.IsSpectralPair₂₂ A₀
                (sliceH Y j))
    (h32 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red 3 2 p), S.Nonempty →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        (∃ Y : Finset (Red 3 2 p), IsSpectralPair S Y) →
        ∃ A₀ : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)),
          ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
            ∀ j : ZMod p,
              SquareBatch4D.IsSpectralPair₂₂ A₀
                (sliceH Y j)) :
    SquareBatch52A.FKMSOdd23 :=
  fkmsOdd23_of_fold (foldInput64_of_weak66 h23)
    (foldInput64_of_weak66 h32)

/-! ## §4 A1 纯差 mate 共补集（65A1 真消费） -/

/-- **纯差 mate 共补集**：CM 岸 `X` 的谱 mate `B` 若
两两差皆纯单轴（其余两轴坐标相等），则同一
`dBox65 X` 铺砌 `B`。经 65A1 `mateCover65_pure`
逐对生成 mate-cover，再 `tilesWith_dBox65_mate_of_cover`
真消费。混合差 cover 不在此列（具名缺口）。 -/
theorem tilesWith_dBox65_of_pure66 {p q r a b c : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X B : Finset (CRTBox.Crt p q r a b c)}
    (hCM : SquareBatch65A1.CM65 X)
    (hspec : IsSpectralPair X B)
    (hpure : ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
      (x'.2.1 = x.2.1 ∧ x'.2.2 = x.2.2)
        ∨ (x'.1 = x.1 ∧ x'.2.2 = x.2.2)
        ∨ (x'.1 = x.1 ∧ x'.2.1 = x.2.1)) :
    TilesWith B ↑(SquareBatch65A1.dBox65 X) :=
  SquareBatch65A1.tilesWith_dBox65_mate_of_cover hp hq hr
    hCM hspec
    (fun x hx x' hx' hne =>
      SquareBatch65A1.mateCover65_pure hp hq hr hspec hx hx' hne
        (hpure x hx x' hx' hne))

/-! ## §6 66A1 retained marks + 66A2 real chart 真接入 -/

/-- **retained slice 包（66A1 真消费）**：CM `X` 的
selected 切片被 `dHatSlice65` 铺砌（65A1），且补集
三轴纯标记恰为 `(Icc \\ sel) ∪ F`（66A1 三等式）。 -/
theorem slice_retained66 {p q r a b c : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X : Finset (CRTBox.Crt p q r a b c)}
    (hCM : SquareBatch65A1.CM65 X)
    {F0 F1 F2 : Finset ℕ}
    (hF0 : F0 ⊆ SquareBatch65A1.sel65 X 0)
    (hF1 : F1 ⊆ SquareBatch65A1.sel65 X 1)
    (hF2 : F2 ⊆ SquareBatch65A1.sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    TilesWith (SquareBatch65A1.slice65 X F0 F1 F2 t0 t1 t2)
        ↑(SquareBatch65A1.dHatSlice65 X F0 F1 F2) ∧
      SquareBatch65A1.sel65
          (SquareBatch65A1.dHatSlice65 X F0 F1 F2) 0
        = (Finset.Icc 1 a \ SquareBatch65A1.sel65 X 0) ∪ F0 ∧
      SquareBatch65A1.sel65
          (SquareBatch65A1.dHatSlice65 X F0 F1 F2) 1
        = (Finset.Icc 1 b \ SquareBatch65A1.sel65 X 1) ∪ F1 ∧
      SquareBatch65A1.sel65
          (SquareBatch65A1.dHatSlice65 X F0 F1 F2) 2
        = (Finset.Icc 1 c \ SquareBatch65A1.sel65 X 2) ∪ F2 :=
  ⟨SquareBatch65A1.slice65_tilesWith hp hq hr hCM hF0 hF1
      hF2 t0 t1 t2,
    SquareBatch66A1.sel65_dHatSlice65_zero66 hp hF0,
    SquareBatch66A1.sel65_dHatSlice65_one66 hq hF1,
    SquareBatch66A1.sel65_dHatSlice65_two66 hr hF2⟩

section Chart66

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **val chart φ**：横向 `H` 的 val 坐标图表
（66A2 digit chart 未编过前的自证形；单射由
`ZMod.val_injective`）。 -/
noncomputable def chart66 :
    ZMod (q ^ 2) × ZMod (r ^ 2) → ℕ × ℕ :=
  fun x => (x.1.val, x.2.val)

theorem chart66_injective :
    Function.Injective (chart66 (q := q) (r := r)) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (ZMod.val_injective _ h1)
    (ZMod.val_injective _ h2)

/-- **chart-free 铺砌判据**：`X.card = qr`、`D.card = qr`、
chart φ 在 `X` 上对 `D` 平移不变 ⇒ 铺砌（单射由 val chart 无条件供给，
§1 真使用）。 -/
theorem tilesWith_of_chartFree66 (hq : q.Prime) (hr : r.Prime)
    {X D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX : X.card = q * r) (hD : D.card = q * r)
    (hfree : ∀ x ∈ X, ∀ d ∈ D,
      chart66 (x + d) = chart66 x) :
    TilesWith X ↑D := by
  apply tilesWith_of_selectedCover66 (chart66)
    _ _ hfree
  · rw [hX, hD, Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  · exact (chart66_injective).injOn

end Chart66

/-! ## §5 组装：弱化接口 ⇒ 原 receiver / note222 前向 -/

section Assemble66

variable {q r : ℕ} [NeZero q] [NeZero r] {α : Type*}

/-- **even 组装（弱化接口）**：A2 quota（两岸四片
`≤ qr`）+ A1 局部化 cover（`φ : H → α` 只在实际
切片上 free/单射）⇒ `BinaryEvenInput64 q r` 原签名。
§1+§2 真使用。 -/
theorem binaryEvenInput64_of_quota_cover66
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        (∀ j : ZMod 2, (sliceH S j).card ≤ q * r) ∧
          ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r)
    (hA1 : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ (D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
        (φ : ZMod (q ^ 2) × ZMod (r ^ 2) → α),
        D.card = q * r ∧
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          ∀ j : ZMod 2,
            Set.InjOn φ (↑(sliceH Y j) :
              Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧
            ∀ x ∈ sliceH Y j, ∀ d ∈ D, φ (x + d) = φ x) :
    BinaryEvenInput64 q r := by
  intro S hS hcard
  obtain ⟨D, φ, hDcard, hcover⟩ := hA1 S hS hcard
  refine ⟨↑D, fun Y hY j => ?_⟩
  obtain ⟨hqS, hqY⟩ := hquota S hS hcard Y hY
  have hslicecard :=
    (slice_card_eq_qr_of_quota66 hY hcard hqS hqY).2 j
  have hprod : (sliceH Y j).card * D.card =
      Fintype.card (ZMod (q ^ 2) × ZMod (r ^ 2)) := by
    rw [hslicecard, hDcard, Fintype.card_prod, ZMod.card,
      ZMod.card]
    ring
  exact tilesWith_of_selectedCover66 φ hprod
    (hcover Y hY j).1 (hcover Y hY j).2

/-- **odd 组装（弱化接口）**：A1 局部化 profile
（`φ` 只在投影像上 free/单射）+ 65B1 投影单射真证
⇒ `BinaryOddInput64 q r` 原签名。§1 真使用。 -/
theorem binaryOddInput64_of_cover66 (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hA1 : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ (D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
        (φ : ZMod (q ^ 2) × ZMod (r ^ 2) → α),
        D.card = q * r ∧
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          Set.InjOn φ (↑(projH Y) :
            Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧
          ∀ x ∈ projH Y, ∀ d ∈ D, φ (x + d) = φ x) :
    BinaryOddInput64 q r := by
  apply binaryOddInput_of_tiles65 hq hr hq2 hr2
  intro S hS hcard
  obtain ⟨D, φ, hDcard, hcover⟩ := hA1 S hS hcard
  refine ⟨↑D, fun Y hY => ?_⟩
  have hprojcard : (projH Y).card = q * r :=
    (binary_odd_injOn65 hq hr hq2 hr2 hY hcard).2.2.1
  have hprod : (projH Y).card * D.card =
      Fintype.card (ZMod (q ^ 2) × ZMod (r ^ 2)) := by
    rw [hprojcard, hDcard, Fintype.card_prod, ZMod.card,
      ZMod.card]
    ring
  exact tilesWith_of_selectedCover66 φ hprod
    (hcover Y hY).1 (hcover Y hY).2

/-- **note222 正向组装（条件形）**：弱化三接口
（fold 去 Nonempty、quota、局部化 cover/profile）
⇒ `FKMSOdd23` ∧ binary 任意非空 `S` 共补集 ∧
`Crt q r 2 2 2 1` CM 纯差 mate 共补集。
§1–§4 桥全部真使用；接口本体未证者具名于文件头，
不标无条件/双向。 -/
theorem note222_forward66 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (h23 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red 2 3 p), S.Nonempty →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        (∃ Y : Finset (Red 2 3 p), IsSpectralPair S Y) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
            ∀ j : ZMod p,
              SquareBatch4D.IsSpectralPair₂₂ A₀
                (sliceH Y j))
    (h32 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red 3 2 p), S.Nonempty →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        (∃ Y : Finset (Red 3 2 p), IsSpectralPair S Y) →
        ∃ A₀ : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)),
          ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
            ∀ j : ZMod p,
              SquareBatch4D.IsSpectralPair₂₂ A₀
                (sliceH Y j))
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        (∀ j : ZMod 2, (sliceH S j).card ≤ q * r) ∧
          ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r)
    (hA1even : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ (D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
        (φ : ZMod (q ^ 2) × ZMod (r ^ 2) → α),
        D.card = q * r ∧
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          ∀ j : ZMod 2,
            Set.InjOn φ (↑(sliceH Y j) :
              Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧
            ∀ x ∈ sliceH Y j, ∀ d ∈ D, φ (x + d) = φ x)
    (hA1odd : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ (D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
        (φ : ZMod (q ^ 2) × ZMod (r ^ 2) → α),
        D.card = q * r ∧
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          Set.InjOn φ (↑(projH Y) :
            Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧
          ∀ x ∈ projH Y, ∀ d ∈ D, φ (x + d) = φ x) :
    SquareBatch52A.FKMSOdd23 ∧
      (∀ S : Finset (Red q r 2), S.Nonempty →
        ∃ C : Set (Red q r 2),
          ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
            TilesWith Y C) ∧
      (∀ (X B : Finset (CRTBox.Crt q r 2 2 2 1)),
        SquareBatch65A1.CM65 X → IsSpectralPair X B →
        (∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
          (x'.2.1 = x.2.1 ∧ x'.2.2 = x.2.2)
            ∨ (x'.1 = x.1 ∧ x'.2.2 = x.2.2)
            ∨ (x'.1 = x.1 ∧ x'.2.1 = x.2.1)) →
        TilesWith B ↑(SquareBatch65A1.dBox65 X)) ∧
      (∀ (X : Finset (CRTBox.Crt q r 2 2 2 1)),
        SquareBatch65A1.CM65 X →
        ∀ {F0 F1 F2 : Finset ℕ},
          F0 ⊆ SquareBatch65A1.sel65 X 0 →
          F1 ⊆ SquareBatch65A1.sel65 X 1 →
          F2 ⊆ SquareBatch65A1.sel65 X 2 →
          ∀ (t0 : F0 → Fin q) (t1 : F1 → Fin r)
            (t2 : F2 → Fin 2),
            TilesWith
                (SquareBatch65A1.slice65 X F0 F1 F2 t0 t1 t2)
                ↑(SquareBatch65A1.dHatSlice65 X F0 F1 F2) ∧
              SquareBatch65A1.sel65
                  (SquareBatch65A1.dHatSlice65 X F0 F1 F2) 0
                = (Finset.Icc 1 2
                    \ SquareBatch65A1.sel65 X 0) ∪ F0 ∧
              SquareBatch65A1.sel65
                  (SquareBatch65A1.dHatSlice65 X F0 F1 F2) 1
                = (Finset.Icc 1 2
                    \ SquareBatch65A1.sel65 X 1) ∪ F1 ∧
              SquareBatch65A1.sel65
                  (SquareBatch65A1.dHatSlice65 X F0 F1 F2) 2
                = (Finset.Icc 1 1
                    \ SquareBatch65A1.sel65 X 2) ∪ F2) ∧
      ∀ {X D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))},
        X.card = q * r → D.card = q * r →
        (∀ x ∈ X, ∀ d ∈ D,
          chart66 (x + d)
            = chart66 x) →
        TilesWith X ↑D := by
  refine ⟨fkmsOdd23_of_weak66 h23 h32, fun S hS => ?_,
    fun X B hCM hspec hpure => ?_,
    fun X hCM {F0 F1 F2} hF0 hF1 hF2 t0 t1 t2 => ?_,
    fun hX hD hfree => tilesWith_of_chartFree66 hq hr
      hX hD hfree⟩
  · exact exists_common_binaryClose_of_inputs hq hr hq2
      hr2 hqr hS
      (binaryOddInput64_of_cover66 hq hr hq2 hr2 hA1odd)
      (binaryEvenInput64_of_quota_cover66 hquota hA1even)
  · haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
    exact tilesWith_dBox65_of_pure66 hq hr (by norm_num)
      hCM hspec hpure
  · haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
    exact slice_retained66 hq hr (by norm_num) hCM hF0 hF1
      hF2 t0 t1 t2

end Assemble66

/-- 回归例：quota balance 真调用（`q=3,r=5` 形）。 -/
example {S Y : Finset (Red 3 5 2)} (hs : IsSpectralPair S Y)
    (hcard : S.card = 30)
    (hqS : ∀ j : ZMod 2, (sliceH S j).card ≤ 15)
    (hqY : ∀ j : ZMod 2, (sliceH Y j).card ≤ 15) :
    ∀ j : ZMod 2, (sliceH Y j).card = 15 :=
  (slice_card_eq_qr_of_quota66 hs hcard hqS hqY).2

#check @tilesWith_of_selectedCover66
#check @slice_card_eq_qr_of_quota66
#check @foldInput64_of_weak66
#check @fkmsOdd23_of_weak66
#print axioms tilesWith_of_selectedCover66
#print axioms slice_card_eq_qr_of_quota66
#print axioms foldInput64_of_weak66
#print axioms fkmsOdd23_of_weak66
#check @tilesWith_dBox65_of_pure66
#check @binaryEvenInput64_of_quota_cover66
#check @binaryOddInput64_of_cover66
#check @note222_forward66
#print axioms tilesWith_dBox65_of_pure66
#print axioms binaryEvenInput64_of_quota_cover66
#print axioms binaryOddInput64_of_cover66
#print axioms note222_forward66
#check @slice_retained66
#check @chart66_injective
#check @tilesWith_of_chartFree66
#print axioms slice_retained66
#print axioms chart66_injective
#print axioms tilesWith_of_chartFree66

/-! ## §7 66A2 real digit chart 真接入 -/

section DigitChart66

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **66A2 digit chart**：`H = ZMod (q^2) × ZMod (r^2)`
经 `ZMod.finEquiv` + 66A2 `digitEquiv66` 的 digit
坐标图表（真 chart，非 val 坐标）。 -/
noncomputable def digitChart66 (hq : 0 < q) (hr : 0 < r) :
    ZMod (q ^ 2) × ZMod (r ^ 2) →
      (Fin 2 → Fin q) × (Fin 2 → Fin r) :=
  fun x =>
    ((SquareBatch66A2.digitEquiv66 hq).symm
        ((ZMod.finEquiv (q ^ 2)).symm x.1),
      (SquareBatch66A2.digitEquiv66 hr).symm
        ((ZMod.finEquiv (r ^ 2)).symm x.2))

theorem digitChart66_injective (hq : 0 < q) (hr : 0 < r) :
    Function.Injective (digitChart66 hq hr) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply Prod.ext
  · exact (ZMod.finEquiv (q ^ 2)).symm.injective
      ((SquareBatch66A2.digitEquiv66 hq).symm.injective h1)
  · exact (ZMod.finEquiv (r ^ 2)).symm.injective
      ((SquareBatch66A2.digitEquiv66 hr).symm.injective h2)

/-- **digit-chart-free 铺砌判据（66A2 真消费）**：
`X.card = qr`、`D.card = qr`、66A2 digit chart 在
`X` 上对 `D` 平移不变 ⇒ 铺砌。 -/
theorem tilesWith_of_digitChartFree66 (hq : q.Prime)
    (hr : r.Prime)
    {X D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX : X.card = q * r) (hD : D.card = q * r)
    (hfree : ∀ x ∈ X, ∀ d ∈ D,
      digitChart66 hq.pos hr.pos (x + d)
        = digitChart66 hq.pos hr.pos x) :
    TilesWith X ↑D := by
  apply tilesWith_of_selectedCover66
    (digitChart66 hq.pos hr.pos) _ _ hfree
  · rw [hX, hD, Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  · exact (digitChart66_injective hq.pos hr.pos).injOn

/-- 回归例：digit chart 判据真调用（q=2,r=3 形）。 -/
example {X D : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))}
    (hX : X.card = 6) (hD : D.card = 6)
    (hfree : ∀ x ∈ X, ∀ d ∈ D,
      digitChart66 (by norm_num) (by norm_num) (x + d)
        = digitChart66 (by norm_num) (by norm_num) x) :
    TilesWith X ↑D :=
  tilesWith_of_digitChartFree66 (by norm_num) (by norm_num)
    hX hD hfree

end DigitChart66

#check @digitChart66_injective
#check @tilesWith_of_digitChartFree66
#print axioms digitChart66_injective
#print axioms tilesWith_of_digitChartFree66

end PaqBRC.SquareBatch66B1
