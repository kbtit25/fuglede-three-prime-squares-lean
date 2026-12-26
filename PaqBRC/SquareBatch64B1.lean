module

public import PaqBRC.SquareBatch63B1
public import PaqBRC.SquareBatch63A2

@[expose] public section

/-!
# 三平方 batch64 项 64B1：Odd23Residual63 与 BinaryClose
# 两支的 direct consumer（scoped 自备，不依赖 64A1/64A2）

派单 batch64 B1（基线 batch63 `0a85a77`）。64A1 通用
CM/no-both 与 64A2 singleton fold 为平行线，本文件不依赖
其未推送签名；在此 scoped 到 `C₄×C₉` / binary 情形自备：

* **真证**：第三坐标切片回提（`D×{0}`）与投影回提
  （`D×C₂`）；63B1 已证 `twoPrimeCanonicalSupply22_23/32`
  真消费——只要 mate 的每片与固定 `A₀⊂C₄×C₉`（镜像
  `C₉×C₄`）成两轴谱对，同一 `D` 铺砌一切 mate，
  `D×{0}` 即 `Odd23Residual63` 的共补集，进而经
  `fkmsOdd23_of_residual63` 得 `FKMSOdd23`；binary 两支
  同理接 `exists_common_binaryClose_63` 的
  `hqr_in/h2qr_in`（aperiodic 输入形，本文件 receiver
  不需要 aperiodic 假设）；无 mate 时空真、 有 mate 时
  13A smallpack 给双岸铺砌。
* **Terra 真消费登记**（bundle
  `coordination/terra-verified-batch64.zip`，SHA256
  `9f349eca…c5003fc`；#49/#50 源文件依赖 bundle 外的
  旧 Terra 命名空间，故不批量迁移、scoped 内联重证其
  有限核并真例调用）：
  - #49 `SmallWeightedNoBoth`：`two_weighted_obstruction64`
    （单 cube 形：missing 行列 + 小 quota + 加性
    `Q·A+R·B` + 总质量 `2QR` ⇒ 矛盾，`q,r≥3`）。
    这是 even 支 weighted no-both 的有限核。
  - #50 `BinaryRookReceiver`：`full_grid_rook_impossible64`
    （`q×r` 全格二染色、每色 rook clique、`q,r≥3`
    ⇒ 矛盾）与 `two_of_three_same_tag64`。这是 odd 支
    profile mismatch 的有限核。
* **精确残余（未证，不冒充）**：fold 输入
  `FoldInput64`（odd singleton 全折叠：mate 每片是同一
  `A₀` 的谱）与 binary 两支的 `D_H` 切片/投影铺砌输入
  （even weighted no-both 本体、odd profile 相等本体）
  仍是显式假设的 receiver 输入；它们正是 64A1/64A2
  平行线的产出形状。本文件不声称 `Odd23Residual63`
  或 binary aperiodic 本体无条件闭合。exact failed
  implication 见文末登记。STOP Bell/Uyar（未用）。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch64B1

open Finset
open PaqBRC.SquareMissing

/-! ## §1 切片/投影与回提（真证） -/

section SliceLift

variable {a b t : ℕ} [NeZero a] [NeZero b] [NeZero t]

/-- 第三坐标 `= j` 的横向切片（`C_{a²}×C_{b²}`）。 -/
def sliceH (Y : Finset (Red a b t)) (j : ZMod t) :
    Finset (ZMod (a ^ 2) × ZMod (b ^ 2)) :=
  (Y.filter fun y => y.2.2 = j).image fun y => (y.1, y.2.1)

/-- 横向投影像。 -/
def projH (Y : Finset (Red a b t)) :
    Finset (ZMod (a ^ 2) × ZMod (b ^ 2)) :=
  Y.image fun y => (y.1, y.2.1)

/-- **切片回提**：每片以同一 `C` 铺砌横向群 ⇒ `Y` 以
`C×{0}` 铺砌全群。odd23 fold 后与 binary even 支共用。 -/
theorem tilesWith_of_slice_tiles {Y : Finset (Red a b t)}
    {C : Set (ZMod (a ^ 2) × ZMod (b ^ 2))}
    (hslice : ∀ j : ZMod t, TilesWith (sliceH Y j) C) :
    TilesWith Y {z | z.2.2 = 0 ∧ (z.1, z.2.1) ∈ C} := by
  classical
  intro z
  obtain ⟨⟨⟨s, hs⟩, ⟨c, hc⟩⟩, hsum, huniq⟩ :=
    hslice z.2.2 (z.1, z.2.1)
  obtain ⟨y, hy, hys⟩ := mem_image.mp hs
  obtain ⟨hyY, hy2⟩ := mem_filter.mp hy
  have hy1 : (y.1, y.2.1) = s := hys
  refine ⟨(⟨y, hyY⟩, ⟨(c.1, c.2, 0), rfl, ?_⟩), ?_, ?_⟩
  · show ((c.1, c.2, (0 : ZMod t)).1,
        (c.1, c.2, (0 : ZMod t)).2.1) ∈ C
    exact hc
  · apply Prod.ext
    · show y.1 + c.1 = z.1
      have hsum2 : s + c = (z.1, z.2.1) := hsum
      have h : s.1 + c.1 = z.1 := congrArg Prod.fst hsum2
      have hy1f : y.1 = s.1 := congrArg Prod.fst hy1
      rw [hy1f]
      exact h
    · apply Prod.ext
      · show y.2.1 + c.2 = z.2.1
        have hsum2 : s + c = (z.1, z.2.1) := hsum
        have h : s.2 + c.2 = z.2.1 := congrArg Prod.snd hsum2
        have hy1s : y.2.1 = s.2 := congrArg Prod.snd hy1
        rw [hy1s]
        exact h
      · show y.2.2 + (0 : ZMod t) = z.2.2
        rw [add_zero, hy2]
  · rintro ⟨⟨y', hy'⟩, ⟨c', hc'⟩⟩ hsum'
    obtain ⟨hc'2, hc'1⟩ := hc'
    have hy'2 : y'.2.2 = z.2.2 := by
      have hsum'2 : y' + c' = z := hsum'
      have h := congrArg (fun w : Red a b t => w.2.2) hsum'2
      have h2 : y'.2.2 + c'.2.2 = z.2.2 := h
      rw [hc'2, add_zero] at h2
      exact h2
    have hfst : (y'.1, y'.2.1) + (c'.1, c'.2.1) =
        (z.1, z.2.1) := by
      have hsum'2 : y' + c' = z := hsum'
      apply Prod.ext
      · show y'.1 + c'.1 = z.1
        exact congrArg Prod.fst hsum'2
      · show y'.2.1 + c'.2.1 = z.2.1
        exact congrArg (fun w : Red a b t => w.2.1) hsum'2
    have hmem : (y'.1, y'.2.1) ∈ sliceH Y z.2.2 :=
      mem_image.mpr ⟨y', mem_filter.mpr ⟨hy', hy'2⟩, rfl⟩
    have hred := huniq (⟨(y'.1, y'.2.1), hmem⟩,
      ⟨(c'.1, c'.2.1), hc'1⟩) hfst
    have hy'1 : (y'.1, y'.2.1) = s :=
      congrArg (fun w => w.1.val) hred
    have hc'1eq : (c'.1, c'.2.1) = c :=
      congrArg (fun w => w.2.val) hred
    have hy'eq : y' = y := by
      apply Prod.ext
      · have h1 : y'.1 = s.1 := congrArg Prod.fst hy'1
        have h2 : y.1 = s.1 := congrArg Prod.fst hy1
        rw [h1, h2]
      · apply Prod.ext
        · have h1 : y'.2.1 = s.2 := congrArg Prod.snd hy'1
          have h2 : y.2.1 = s.2 := congrArg Prod.snd hy1
          rw [h1, h2]
        · rw [hy'2, hy2]
    have hc'eq : c' = (c.1, c.2, 0) := by
      apply Prod.ext
      · show c'.1 = c.1
        exact congrArg Prod.fst hc'1eq
      · apply Prod.ext
        · show c'.2.1 = c.2
          exact congrArg Prod.snd hc'1eq
        · show c'.2.2 = 0
          exact hc'2
    exact Prod.ext (Subtype.ext hy'eq) (Subtype.ext hc'eq)

/-- **投影回提**：横向投影在 `Y` 上单射且投影像以 `C`
铺砌 ⇒ `Y` 以 `C×ZMod t` 铺砌。binary odd 支
（`t = 2`，`D_H×C₂`）用。 -/
theorem tilesWith_of_proj_tiles {Y : Finset (Red a b t)}
    {C : Set (ZMod (a ^ 2) × ZMod (b ^ 2))}
    (hinj : Set.InjOn (fun y : Red a b t => (y.1, y.2.1))
      (↑Y : Set (Red a b t)))
    (hproj : TilesWith (projH Y) C) :
    TilesWith Y {z | (z.1, z.2.1) ∈ C} := by
  classical
  intro z
  obtain ⟨⟨⟨s, hs⟩, ⟨c, hc⟩⟩, hsum, huniq⟩ :=
    hproj (z.1, z.2.1)
  obtain ⟨y, hyY, hys⟩ := mem_image.mp hs
  have hy1 : (y.1, y.2.1) = s := hys
  refine ⟨(⟨y, hyY⟩, ⟨(c.1, c.2, z.2.2 - y.2.2), ?_⟩), ?_, ?_⟩
  · show ((c.1, c.2, z.2.2 - y.2.2).1,
        (c.1, c.2, z.2.2 - y.2.2).2.1) ∈ C
    exact hc
  · apply Prod.ext
    · show y.1 + c.1 = z.1
      have hsum2 : s + c = (z.1, z.2.1) := hsum
      have h : s.1 + c.1 = z.1 := congrArg Prod.fst hsum2
      have hy1f : y.1 = s.1 := congrArg Prod.fst hy1
      rw [hy1f]
      exact h
    · apply Prod.ext
      · show y.2.1 + c.2 = z.2.1
        have hsum2 : s + c = (z.1, z.2.1) := hsum
        have h : s.2 + c.2 = z.2.1 := congrArg Prod.snd hsum2
        have hy1s : y.2.1 = s.2 := congrArg Prod.snd hy1
        rw [hy1s]
        exact h
      · show y.2.2 + (z.2.2 - y.2.2) = z.2.2
        exact add_sub_cancel y.2.2 z.2.2
  · rintro ⟨⟨y', hy'⟩, ⟨c', hc'⟩⟩ hsum'
    have hfst : (y'.1, y'.2.1) + (c'.1, c'.2.1) =
        (z.1, z.2.1) := by
      have hsum'2 : y' + c' = z := hsum'
      apply Prod.ext
      · show y'.1 + c'.1 = z.1
        exact congrArg Prod.fst hsum'2
      · show y'.2.1 + c'.2.1 = z.2.1
        exact congrArg (fun w : Red a b t => w.2.1) hsum'2
    have hmem : (y'.1, y'.2.1) ∈ projH Y :=
      mem_image.mpr ⟨y', hy', rfl⟩
    have hred := huniq (⟨(y'.1, y'.2.1), hmem⟩,
      ⟨(c'.1, c'.2.1), hc'⟩) hfst
    have hy'1 : (y'.1, y'.2.1) = s :=
      congrArg (fun w => w.1.val) hred
    have hc'1eq : (c'.1, c'.2.1) = c :=
      congrArg (fun w => w.2.val) hred
    have hy'eq : y' = y :=
      hinj hy' hyY (by
        show (y'.1, y'.2.1) = (y.1, y.2.1)
        rw [hy'1, hy1])
    have hc'eq : c' = (c.1, c.2, z.2.2 - y.2.2) := by
      apply Prod.ext
      · show c'.1 = c.1
        exact congrArg Prod.fst hc'1eq
      · apply Prod.ext
        · show c'.2.1 = c.2
          exact congrArg Prod.snd hc'1eq
        · show c'.2.2 = z.2.2 - y.2.2
          have hsum'2 : y' + c' = z := hsum'
          have h := congrArg (fun w : Red a b t => w.2.2)
            hsum'2
          have h2 : y'.2.2 + c'.2.2 = z.2.2 := h
          rw [hy'eq] at h2
          rw [eq_sub_iff_add_eq, add_comm]
          exact h2
    exact Prod.ext (Subtype.ext hy'eq) (Subtype.ext hc'eq)

end SliceLift

/-! ## §2 无 mate 空真 / 有 mate smallpack 双岸铺砌 -/

/-- 无 mate 时任意补集空真铺砌一切 mate。 -/
theorem exists_common_of_no_mate {a b t : ℕ} [NeZero a]
    [NeZero b] [NeZero t] {S : Finset (Red a b t)}
    (hno : ∀ Y : Finset (Red a b t),
      ¬ IsSpectralPair S Y) :
    ∃ C : Set (Red a b t),
      ∀ Y : Finset (Red a b t), IsSpectralPair S Y →
        TilesWith Y C :=
  ⟨∅, fun Y hY => absurd hY (hno Y)⟩

/-- 有 mate 时固定岸与 mate 皆铺砌（13A smallpack v2
真消费，`a b c` 两两不同素数）。 -/
theorem tilesG_of_mate {a b c : ℕ} [NeZero a] [NeZero b]
    [NeZero c] (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    {S Y : Finset (Red a b c)} (hS : S.Nonempty)
    (hs : IsSpectralPair S Y) : TilesG S ∧ TilesG Y :=
  SquareBatch13A.smallPackV2Ordinary_proved ha hb hc hab
    hca hcb S Y hS hs


/-! ## §3 Odd23：fold 输入 + 63B1 supply 真消费 -/

/-- **fold 输入（精确残余形状）**：`Red a b p` 中基数
`3p/6p` 的固定岸 `S` 存在非空横向岸 `A₀`，使一切
mate `Y` 的每一第三坐标切片都是 `A₀` 的两轴谱。
这是 64A2 odd singleton 全折叠在 `H=C_{a²}×C_{b²}`
的产出形状；本文件不证它（见文末登记），只真消费。 -/
def FoldInput64 (a b : ℕ) [NeZero a] [NeZero b] : Prop :=
  ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
    ∀ S : Finset (Red a b p), S.Nonempty →
      (S.card = 3 * p ∨ S.card = 6 * p) →
      ∃ A₀ : Finset (ZMod (a ^ 2) × ZMod (b ^ 2)),
        A₀.Nonempty ∧
        ∀ Y : Finset (Red a b p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀ (sliceH Y j)

/-- fold 切片基数恒定（`= |A₀|`，真调用谱对基数）。 -/
theorem slice_card_of_fold {a b p : ℕ} [NeZero a] [NeZero b]
    [NeZero p] {A₀ : Finset (ZMod (a ^ 2) × ZMod (b ^ 2))}
    {Y : Finset (Red a b p)}
    (h : ∀ j : ZMod p,
      SquareBatch4D.IsSpectralPair₂₂ A₀ (sliceH Y j))
    (j : ZMod p) : (sliceH Y j).card = A₀.card :=
  (h j).card_eq.symm

/-- **`Red 2 3 p` 共补集（fold 输入形）**：63B1 已证
`twoPrimeCanonicalSupply22_23` 给同一横向 `D` 铺砌
一切 mate 的每片，§1 切片回提 `D×{0}`。 -/
theorem exists_common_odd23_of_fold {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (hcard : S.card = 3 * p ∨ S.card = 6 * p)
    (hfold : FoldInput64 2 3) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  obtain ⟨A₀, hA₀, hspec⟩ := hfold p hp hp2 hp3 S hS hcard
  obtain ⟨D, hD⟩ :=
    SquareBatch63B1.twoPrimeCanonicalSupply22_23
      (by norm_num) (by norm_num) (by norm_num) A₀ hA₀
  exact ⟨{z | z.2.2 = 0 ∧ (z.1, z.2.1) ∈ D},
    fun Y hY => tilesWith_of_slice_tiles
      (fun j => hD (sliceH Y j) (hspec Y hY j))⟩

/-- **`Red 3 2 p` 镜像**（63B1 `…22_32` 真消费）。 -/
theorem exists_common_odd32_of_fold {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 3 2 p)} (hS : S.Nonempty)
    (hcard : S.card = 3 * p ∨ S.card = 6 * p)
    (hfold : FoldInput64 3 2) :
    ∃ C : Set (Red 3 2 p),
      ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
        TilesWith Y C := by
  obtain ⟨A₀, hA₀, hspec⟩ := hfold p hp hp2 hp3 S hS hcard
  obtain ⟨D, hD⟩ :=
    SquareBatch63B1.twoPrimeCanonicalSupply22_32
      (by norm_num) (by norm_num) (by norm_num) A₀ hA₀
  exact ⟨{z | z.2.2 = 0 ∧ (z.1, z.2.1) ∈ D},
    fun Y hY => tilesWith_of_slice_tiles
      (fun j => hD (sliceH Y j) (hspec Y hY j))⟩

/-- **fold 输入 ⇒ `Odd23Residual63`**（原签名不改）。 -/
theorem odd23Residual63_of_fold (h23 : FoldInput64 2 3)
    (h32 : FoldInput64 3 2) :
    SquareBatch63B1.Odd23Residual63 := by
  intro p _ hp hp2 hp3
  constructor
  · intro S hS hcard
    exact exists_common_odd23_of_fold hp hp2 hp3 hS hcard h23
  · intro S hS hcard
    exact exists_common_odd32_of_fold hp hp2 hp3 hS hcard h32

/-- **fold 输入 ⇒ `FKMSOdd23`**（经 63B1
`fkmsOdd23_of_residual63` 真消费）。 -/
theorem fkmsOdd23_of_fold (h23 : FoldInput64 2 3)
    (h32 : FoldInput64 3 2) : SquareBatch52A.FKMSOdd23 :=
  SquareBatch63B1.fkmsOdd23_of_residual63
    (odd23Residual63_of_fold h23 h32)

/-! ## §4 BinaryClose 两支 receiver（接 63A2 组装） -/

section Binary64

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **even 支 `2qr` 输入形状**：存在横向 `D_H` 铺砌
一切 mate 的两个 binary 切片（64A1 weighted no-both
的产出：同一 `D_H` 铺砌 `B₀,B₁`；不推 binary fold）。 -/
def BinaryEvenInput64 (q r : ℕ) [NeZero q] [NeZero r] :
    Prop :=
  ∀ S : Finset (Red q r 2), S.Nonempty →
    S.card = 2 * q * r →
    ∃ D : Set (ZMod (q ^ 2) × ZMod (r ^ 2)),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2, TilesWith (sliceH Y j) D

/-- **odd 支 `qr` 输入形状**：存在横向 `D_H` 铺砌
一切 mate 的横向投影像且投影在 mate 上单射
（64A1 profile 相等 `S=T` 的产出；不假设 `C>0`）。 -/
def BinaryOddInput64 (q r : ℕ) [NeZero q] [NeZero r] :
    Prop :=
  ∀ S : Finset (Red q r 2), S.Nonempty →
    S.card = q * r →
    ∃ D : Set (ZMod (q ^ 2) × ZMod (r ^ 2)),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith (projH Y) D ∧
        Set.InjOn (fun y : Red q r 2 => (y.1, y.2.1))
          (↑Y : Set (Red q r 2))

/-- **even 支共补集**：`D_H×{0}`（§1 切片回提）。 -/
theorem exists_common_binary_even_of_input
    {S : Finset (Red q r 2)} (hS : S.Nonempty)
    (hcard : S.card = 2 * q * r)
    (hin : BinaryEvenInput64 q r) :
    ∃ C : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith Y C := by
  obtain ⟨D, hD⟩ := hin S hS hcard
  exact ⟨{z | z.2.2 = 0 ∧ (z.1, z.2.1) ∈ D},
    fun Y hY => tilesWith_of_slice_tiles (hD Y hY)⟩

/-- **odd 支共补集**：`D_H×C₂`（§1 投影回提）。 -/
theorem exists_common_binary_odd_of_input
    {S : Finset (Red q r 2)} (hS : S.Nonempty)
    (hcard : S.card = q * r)
    (hin : BinaryOddInput64 q r) :
    ∃ C : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith Y C := by
  obtain ⟨D, hD⟩ := hin S hS hcard
  exact ⟨{z | (z.1, z.2.1) ∈ D},
    fun Y hY => tilesWith_of_proj_tiles (hD Y hY).2
      (hD Y hY).1⟩

/-- **BinaryClose 组装**：两支输入 ⇒ 任意 `S` 共补集，
经 63A2 `exists_common_binaryClose_63`（其
`hqr_in/h2qr_in` aperiodic 输入由本节 receiver 供给，
aperiodic 假设不需要）。 -/
theorem exists_common_binaryClose_of_inputs (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r) {S : Finset (Red q r 2)} (hS : S.Nonempty)
    (hodd : BinaryOddInput64 q r)
    (heven : BinaryEvenInput64 q r) :
    ∃ C : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith Y C :=
  SquareBatch63A2.exists_common_binaryClose_63 hq hr hq2
    hr2 hqr hS
    (fun S' hS hcard _ =>
      exists_common_binary_odd_of_input hS hcard hodd)
    (fun S' hS hcard _ =>
      exists_common_binary_even_of_input hS hcard heven)

end Binary64

/-! ## §5 Terra #50 `BinaryRookReceiver` scoped 有限核

bundle 源依赖旧 Terra 命名空间，不批量迁移；此处以
`Finset.sum` 重证 odd 支 profile mismatch 所需有限核：
全格二染色、每色 rook clique、`q,r ≥ 3` 不可能
（每色至多 `max q r`，`2·max < qr`）。 -/

section Rook64

variable {q r : ℕ}

def bit64 (b : Bool) : ℕ := if b then 1 else 0

def gridCount64 (S : Fin q → Fin r → Bool) : ℕ :=
  ∑ i, ∑ j, bit64 (S i j)

def RookClique64 (S : Fin q → Fin r → Bool) : Prop :=
  ∀ i j i' j', S i j = true → S i' j' = true →
    i = i' ∨ j = j'

def colorClass64 (S : Fin q → Fin r → Bool)
    (c : Fin q → Fin r → Fin 2) (b : Fin 2) :
    Fin q → Fin r → Bool :=
  fun i j => S i j && decide (c i j = b)

/-- rook clique 定向：一行或一列（Terra #50
`rook_orientation` scoped 重证）。 -/
theorem rook_orientation64 {S : Fin q → Fin r → Bool}
    (h : RookClique64 S) {x : Fin q} {y : Fin r}
    (hxy : S x y = true) :
    (∀ i j, S i j = true → i = x) ∨
      (∀ i j, S i j = true → j = y) := by
  classical
  by_cases he : ∃ z : Fin q, ∃ w : Fin r,
      S z w = true ∧ z ≠ x
  · obtain ⟨z, w, hw, hzx⟩ := he
    have hy : w = y := (h z w x y hw hxy).resolve_left hzx
    right
    intro i j hij
    by_cases hj : j = y
    · exact hj
    · have hjw : j ≠ w := fun e => hj (e.trans hy)
      have hi1 : i = x := (h i j x y hij hxy).resolve_right hj
      have hi2 : i = z := (h i j z w hij hw).resolve_right hjw
      exact absurd (hi2.symm.trans hi1) hzx
  · left
    intro i j hij
    by_cases hi : i = x
    · exact hi
    · exact absurd ⟨i, j, hij, hi⟩ he

theorem gridCount64_le_of_row {S : Fin q → Fin r → Bool}
    {x : Fin q} (h : ∀ i j, S i j = true → i = x) :
    gridCount64 S ≤ r := by
  classical
  unfold gridCount64
  rw [Finset.sum_comm]
  calc ∑ j, ∑ i, bit64 (S i j)
      ≤ ∑ _j : Fin r, 1 := by
        apply Finset.sum_le_sum
        intro j _
        calc ∑ i, bit64 (S i j)
            ≤ ∑ i, (if i = x then 1 else 0) := by
              apply Finset.sum_le_sum
              intro i _
              unfold bit64
              by_cases hi : S i j = true
              · rw [if_pos hi, if_pos (h i j hi)]
              · have : S i j = false := by
                  cases hS : S i j with
                  | false => rfl
                  | true => exact absurd hS hi
                rw [if_neg (by simp [this])]
                exact Nat.zero_le _
          _ = 1 := by simp
    _ = r := by simp

theorem gridCount64_le_of_col {S : Fin q → Fin r → Bool}
    {y : Fin r} (h : ∀ i j, S i j = true → j = y) :
    gridCount64 S ≤ q := by
  classical
  unfold gridCount64
  calc ∑ i, ∑ j, bit64 (S i j)
      ≤ ∑ _i : Fin q, 1 := by
        apply Finset.sum_le_sum
        intro i _
        calc ∑ j, bit64 (S i j)
            ≤ ∑ j, (if j = y then 1 else 0) := by
              apply Finset.sum_le_sum
              intro j _
              unfold bit64
              by_cases hj : S i j = true
              · rw [if_pos hj, if_pos (h i j hj)]
              · have : S i j = false := by
                  cases hS : S i j with
                  | false => rfl
                  | true => exact absurd hS hj
                rw [if_neg (by simp [this])]
                exact Nat.zero_le _
          _ = 1 := by simp
    _ = q := by simp

/-- rook clique 计数界 `≤ max q r`。 -/
theorem rook_clique_bound64 {S : Fin q → Fin r → Bool}
    (h : RookClique64 S) : gridCount64 S ≤ max q r := by
  classical
  by_cases he : ∃ x y, S x y = true
  · obtain ⟨x, y, hxy⟩ := he
    rcases rook_orientation64 h hxy with hrow | hcol
    · exact le_trans (gridCount64_le_of_row hrow)
        (Nat.le_max_right q r)
    · exact le_trans (gridCount64_le_of_col hcol)
        (Nat.le_max_left q r)
  · have hz : ∀ i j, S i j = false := by
      intro i j
      cases hS : S i j with
      | false => rfl
      | true => exact absurd ⟨i, j, hS⟩ he
    unfold gridCount64 bit64
    simp [hz]

/-- 二染色拆分计数。 -/
theorem binary_class_split64 (S : Fin q → Fin r → Bool)
    (c : Fin q → Fin r → Fin 2) :
    gridCount64 S = gridCount64 (colorClass64 S c 0) +
      gridCount64 (colorClass64 S c 1) := by
  classical
  unfold gridCount64
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold colorClass64 bit64
  cases hS : S i j with
  | false => simp
  | true =>
    have hc : c i j = 0 ∨ c i j = 1 := by
      have hlt := (c i j).isLt
      interval_cases h : (c i j).val
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hc with hc | hc <;> simp [hc]

/-- **Terra #50 有限核**：`q,r ≥ 3` 全格二染色不能
两色皆 rook clique（odd 支 profile mismatch 排除）。 -/
theorem full_grid_rook_impossible64 (hq : 3 ≤ q)
    (hr : 3 ≤ r) (c : Fin q → Fin r → Fin 2) :
    ¬ ∀ b, RookClique64
      (colorClass64 (fun _ _ => true) c b) := by
  intro h
  have hsplit := binary_class_split64 (fun _ _ => true) c
  have hfull : gridCount64 (fun _ _ => true : Fin q → Fin r → Bool)
      = q * r := by
    unfold gridCount64 bit64
    simp
  have h0 := rook_clique_bound64 (h 0)
  have h1 := rook_clique_bound64 (h 1)
  have hlt : 2 * max q r < q * r := by
    rcases le_total q r with hle | hle
    · rw [Nat.max_eq_right hle]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    · rw [Nat.max_eq_left hle, Nat.mul_comm q r]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

/-- 三元二值同色（Terra #50 `two_of_three_binary`）。 -/
theorem two_of_three_same_tag64 (a b c : Fin 2) :
    a = b ∨ a = c ∨ b = c :=
  (show ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c from
    by decide) a b c

/-- 真例：`3×5` 全格任意二染色必有一色非 rook。 -/
example (c : Fin 3 → Fin 5 → Fin 2) :
    ¬ ∀ b, RookClique64
      (colorClass64 (fun _ _ => true) c b) :=
  full_grid_rook_impossible64 (by norm_num) (by norm_num) c

end Rook64

/-! ## §6 Terra #49 `SmallWeightedNoBoth` scoped 有限核

bundle 源依赖旧 Terra 命名空间，不批量迁移；此处以
`Finset.sum` 重证 even 支 weighted no-both 的单 cube
有限核：missing 行列 + 小 quota（`a<q`、`b<r`）+
加性 `Q·A+R·B` + 总质量 `2QR`（`q,r≥3`）不可能。
机制同 #49：missing cross 同余 → residue baseline
为零（小乘子）→ 归一化加性表质量 `2<min q r`，
与加性正表整行/整列质量矛盾。 -/

section Weighted64

variable {q r Q R : ℕ}

def Additive64 (N : Fin q → Fin r → ℕ) : Prop :=
  ∀ l l' k k', N l k + N l' k' = N l k' + N l' k

def combine64 (Q R : ℕ) (A B : Fin q → Fin r → ℕ) :
    Fin q → Fin r → ℕ :=
  fun l k => Q * A l k + R * B l k

def total64 {m n : ℕ} (N : Fin m → Fin n → ℕ) : ℕ :=
  ∑ l, ∑ k, N l k

/-- 加性非负表正元 ⇒ 整行或整列正 ⇒ 质量 `≥ min q r`
（Terra #49 `additive_positive_mass` scoped 重证）。 -/
theorem additive_positive_mass64 {N : Fin q → Fin r → ℕ}
    (h : Additive64 N) {l : Fin q} {k : Fin r}
    (hpos : 0 < N l k) : min q r ≤ total64 N := by
  classical
  have hline : (∀ k', 0 < N l k') ∨ (∀ l', 0 < N l' k) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨k', hk'⟩, ⟨l', hl'⟩⟩ := hcon
    have hk'0 : N l k' = 0 := by omega
    have hl'0 : N l' k = 0 := by omega
    have he := h l l' k k'
    omega
  unfold total64
  rcases hline with hrow | hcol
  · have h1 : r ≤ ∑ k', N l k' := by
      calc r = ∑ _k' : Fin r, 1 := by simp
        _ ≤ ∑ k', N l k' :=
            Finset.sum_le_sum (fun k' _ => hrow k')
    exact le_trans (Nat.min_le_right q r)
      (le_trans h1 (Finset.single_le_sum
        (f := fun l => ∑ k, N l k)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ l)))
  · have h1 : q ≤ ∑ l', N l' k := by
      calc q = ∑ _l' : Fin q, 1 := by simp
        _ ≤ ∑ l', N l' k :=
            Finset.sum_le_sum (fun l' _ => hcol l')
    rw [Finset.sum_comm]
    exact le_trans (Nat.min_le_left q r)
      (le_trans h1 (Finset.single_le_sum
        (f := fun k => ∑ l, N l k)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ k)))

/-- 互素交叉整除（Terra #49 `cross_moduli`）。 -/
theorem cross_moduli64 {a a' b b' : ℕ}
    (hc : Nat.Coprime Q R) (h : Q * a + R * b = Q * a' + R * b') :
    R ∣ a - a' ∧ R ∣ a' - a ∧ Q ∣ b - b' ∧ Q ∣ b' - b := by
  have h1 : Q * (a - a') = R * (b' - b) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    omega
  have h2 : Q * (a' - a) = R * (b - b') := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    omega
  exact ⟨hc.symm.dvd_of_dvd_mul_left ⟨_, h1⟩,
    hc.symm.dvd_of_dvd_mul_left ⟨_, h2⟩,
    hc.dvd_of_dvd_mul_left ⟨_, h2.symm⟩,
    hc.dvd_of_dvd_mul_left ⟨_, h1.symm⟩⟩

theorem mod_eq_of_dvd_sub64 {x y R : ℕ} (h1 : R ∣ x - y)
    (h2 : R ∣ y - x) : x % R = y % R := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  rcases le_total x y with hle | hle
  · have : y = x + R * v := by omega
    rw [this, Nat.add_mul_mod_self_left]
  · have : x = y + R * u := by omega
    rw [this, Nat.add_mul_mod_self_left]

/-- missing 行列 ⇒ 同余（Terra #49
`missing_cross_congruence` 单 cube 形）。 -/
theorem missing_cross_congruence64 {A B : Fin q → Fin r → ℕ}
    {k0 : Fin r} {l0 : Fin q}
    (hA : ∀ l, A l k0 = 0) (hB : ∀ k, B l0 k = 0)
    (hc : Additive64 (combine64 Q R A B))
    (hco : Nat.Coprime Q R) :
    (∀ k l l', A l k % R = A l' k % R) ∧
      (∀ l k k', B l k % Q = B l k' % Q) := by
  have hcross : ∀ l k, Q * A l k + R * B l k =
      Q * A l0 k + R * B l k0 := by
    intro l k
    have he := hc l l0 k k0
    unfold combine64 at he
    rw [hA l, hA l0, hB k, hB k0] at he
    omega
  constructor
  · intro k l l'
    have d1 := (cross_moduli64 hco (hcross l k)).1
    have d2 := (cross_moduli64 hco (hcross l k)).2.1
    have d3 := (cross_moduli64 hco (hcross l' k)).1
    have d4 := (cross_moduli64 hco (hcross l' k)).2.1
    have e1 : A l k % R = A l0 k % R :=
      mod_eq_of_dvd_sub64 d1 d2
    have e2 : A l' k % R = A l0 k % R :=
      mod_eq_of_dvd_sub64 d3 d4
    rw [e1, e2]
  · intro l k k'
    have d1 := (cross_moduli64 hco (hcross l k)).2.2.1
    have d2 := (cross_moduli64 hco (hcross l k)).2.2.2
    have d3 := (cross_moduli64 hco (hcross l k')).2.2.1
    have d4 := (cross_moduli64 hco (hcross l k')).2.2.2
    have e1 : B l k % Q = B l k0 % Q :=
      mod_eq_of_dvd_sub64 d1 d2
    have e2 : B l k' % Q = B l k0 % Q :=
      mod_eq_of_dvd_sub64 d3 d4
    rw [e1, e2]

/-- 小乘子 residue baseline 为零（Terra #49
`small_multiplier_hist_dvd` 单表形）：列同余 +
总质量 `aR`、`a<m`、`(m,R)=1` ⇒ 每元 `R` 整除。 -/
theorem small_multiplier_dvd64 {m n R a : ℕ} (hm : 0 < m)
    (hR : 0 < R) (hco : Nat.Coprime m R) (hsmall : a < m)
    {N : Fin m → Fin n → ℕ}
    (hmod : ∀ k l l', N l k % R = N l' k % R)
    (htot : total64 N = a * R) :
    ∀ l k, R ∣ N l k := by
  classical
  set z : Fin m := ⟨0, hm⟩ with hz
  -- total = m * S + R * T
  have hdecomp : total64 N =
      m * (∑ k, N z k % R) +
        R * (∑ k, ∑ l, N l k / R) := by
    unfold total64
    rw [Finset.sum_comm]
    have hcol : ∀ k : Fin n, (∑ l, N l k) =
        m * (N z k % R) + R * (∑ l, N l k / R) := by
      intro k
      have hterm : ∀ l : Fin m, N l k =
          N z k % R + R * (N l k / R) := by
        intro l
        have h1 : N l k % R = N z k % R := hmod k l z
        have h2 := Nat.mod_add_div (N l k) R
        omega
      rw [Finset.sum_congr rfl (fun l _ => hterm l),
        Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const, Finset.card_univ]
    rw [Finset.sum_congr rfl (fun k _ => hcol k),
      Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  set S := ∑ k, N z k % R with hS
  have hdvd : R ∣ S := by
    have h1 : R ∣ m * S := by
      refine ⟨a - (∑ k, ∑ l, N l k / R), ?_⟩
      have he := hdecomp
      rw [htot] at he
      rw [Nat.mul_sub_left_distrib, Nat.mul_comm R a]
      omega
    exact hco.symm.dvd_of_dvd_mul_left h1
  have hSlt : S < R := by
    by_contra hcon
    push Not at hcon
    have h1 : m * R ≤ m * S :=
      Nat.mul_le_mul_left m hcon
    have h2 : a * R < m * R :=
      Nat.mul_lt_mul_of_pos_right hsmall hR
    omega
  have hS0 : S = 0 := by
    obtain ⟨u, hu⟩ := hdvd
    rcases Nat.eq_zero_or_pos u with rfl | hu1
    · simp [hu]
    · have : R ≤ S := by
        rw [hu]
        exact Nat.le_mul_of_pos_right R hu1
      omega
  intro l k
  apply Nat.dvd_of_mod_eq_zero
  have hzk : N z k % R = 0 := by
    have h := Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun k => N z k % R)
      (fun k _ => Nat.zero_le _)
    exact (h.mp hS0) k (Finset.mem_univ k)
  rw [hmod k l z, hzk]

/-- **Terra #49 有限核（`M=2` 单 cube）**：even 支
weighted no-both 的计数矛盾。 -/
theorem two_weighted_obstruction64 (hq : 3 ≤ q) (hr : 3 ≤ r)
    (hQ : 0 < Q) (hR : 0 < R)
    (hco : Nat.Coprime Q R) (hqr : Nat.Coprime q R)
    (hrq : Nat.Coprime r Q)
    {A B : Fin q → Fin r → ℕ} {a b : ℕ}
    {k0 : Fin r} {l0 : Fin q}
    (hA0 : ∀ l, A l k0 = 0) (hB0 : ∀ k, B l0 k = 0)
    (ha : a < q) (hb : b < r)
    (hAtot : total64 A = a * R) (hBtot : total64 B = b * Q)
    (hmass : total64 (combine64 Q R A B) = 2 * (Q * R)) :
    ¬ Additive64 (combine64 Q R A B) := by
  classical
  intro hadd
  obtain ⟨hmodA, hmodB⟩ :=
    missing_cross_congruence64 hA0 hB0 hadd hco
  have hdvdA : ∀ l k, R ∣ A l k :=
    small_multiplier_dvd64 (by omega) hR hqr ha hmodA hAtot
  have hdvdB : ∀ l k, Q ∣ B l k := by
    have h := small_multiplier_dvd64 (m := r) (n := q)
      (R := Q) (a := b) (by omega) hQ hrq hb
      (N := fun k l => B l k)
      (fun l k k' => hmodB l k k')
      (by unfold total64 at hBtot ⊢; rwa [Finset.sum_comm])
    intro l k
    exact h k l
  -- 归一化表
  set N : Fin q → Fin r → ℕ :=
    fun l k => A l k / R + B l k / Q with hN
  have hpoint : ∀ l k, combine64 Q R A B l k =
      (Q * R) * N l k := by
    intro l k
    unfold combine64
    rw [hN]
    simp only []
    have eA := Nat.div_mul_cancel (hdvdA l k)
    have eB := Nat.div_mul_cancel (hdvdB l k)
    nlinarith [eA, eB]
  have hNadd : Additive64 N := by
    intro l l' k k'
    have he := hadd l l' k k'
    rw [hpoint l k, hpoint l' k', hpoint l k',
      hpoint l' k, ← Nat.mul_add, ← Nat.mul_add] at he
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos hQ hR) he
  have hNtot : total64 N = 2 := by
    have h1 : total64 (combine64 Q R A B) =
        (Q * R) * total64 N := by
      unfold total64
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact hpoint l k
    rw [hmass] at h1
    have h2 : (Q * R) * 2 = (Q * R) * total64 N := by
      rw [← h1]; ring
    exact (Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos hQ hR) h2).symm
  obtain ⟨l, k, hpos⟩ : ∃ l k, 0 < N l k := by
    by_contra hcon
    push Not at hcon
    have : total64 N = 0 := by
      unfold total64
      apply Finset.sum_eq_zero
      intro l _
      apply Finset.sum_eq_zero
      intro k _
      have := hcon l k; omega
    omega
  have hmin := additive_positive_mass64 hNadd hpos
  omega

/-- 真例（Terra #49 fixture 单 cube 形）：`q=3,r=5,
Q=3,R=5`，`A` 一点质量 5、`B` 一点质量 3，
加性不可能。 -/
example : ¬ Additive64 (combine64 3 5
    (fun l k => if l = 0 ∧ k = 0 then 5 else 0 :
      Fin 3 → Fin 5 → ℕ)
    (fun l k => if l = 1 ∧ k = 0 then 3 else 0 :
      Fin 3 → Fin 5 → ℕ)) := by
  apply two_weighted_obstruction64 (q := 3) (r := 5)
    (Q := 3) (R := 5) (a := 1) (b := 1)
    (k0 := 1) (l0 := 0) <;> decide

end Weighted64

/-! ## §7 接线引理：切片基数、无 mate 空真、投影单射 -/

section Wiring64

variable {a b t : ℕ} [NeZero a] [NeZero b] [NeZero t]

/-- 切片基数 = 纤维基数（固定第三坐标时投影单射）。 -/
theorem sliceH_card (Y : Finset (Red a b t)) (j : ZMod t) :
    (sliceH Y j).card =
      (Y.filter fun y => y.2.2 = j).card := by
  classical
  unfold sliceH
  rw [Finset.card_image_of_injOn]
  intro y hy y' hy' he
  simp only [Finset.coe_filter, Finset.mem_coe,
    Set.mem_setOf_eq] at hy hy'
  have he2 : (y.1, y.2.1) = (y'.1, y'.2.1) := he
  apply Prod.ext
  · exact congrArg (Prod.fst : ZMod (a ^ 2) × ZMod (b ^ 2) →
        ZMod (a ^ 2)) he2
  · apply Prod.ext
    · exact congrArg (Prod.snd : ZMod (a ^ 2) × ZMod (b ^ 2) →
        ZMod (b ^ 2)) he2
    · rw [hy.2, hy'.2]

/-- 切片基数和 = 总基数。 -/
theorem sum_sliceH_card (Y : Finset (Red a b t)) :
    ∑ j : ZMod t, (sliceH Y j).card = Y.card := by
  classical
  rw [Finset.sum_congr rfl (fun j _ => sliceH_card Y j)]
  exact (Finset.card_eq_sum_card_fiberwise
    (s := Y) (t := Finset.univ) (f := fun y => y.2.2)
    (fun y _ => Finset.mem_univ _)).symm

/-- fold + mate 基数 `3p/6p` ⇒ 横向岸基数 `3/6`
（与 63B1 六点 supply 的基数范围一致，真接线核查）。 -/
theorem fold_A0_card {p : ℕ} [NeZero p]
    {S Y : Finset (Red 2 3 p)}
    {A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))}
    (hs : IsSpectralPair S Y)
    (hcard : S.card = 3 * p ∨ S.card = 6 * p)
    (hspec : ∀ j : ZMod p,
      SquareBatch4D.IsSpectralPair₂₂ A₀ (sliceH Y j)) :
    A₀.card = 3 ∨ A₀.card = 6 := by
  have hsum := sum_sliceH_card Y
  rw [Finset.sum_congr rfl
    (fun j _ => slice_card_of_fold hspec j)] at hsum
  simp only [Finset.sum_const, Finset.card_univ,
    ZMod.card p, smul_eq_mul] at hsum
  have hY : Y.card = S.card := hs.card_eq.symm
  have hp : 0 < p := NeZero.pos p
  rcases hcard with h | h
  · refine Or.inl (Nat.eq_of_mul_eq_mul_left hp ?_)
    rw [hsum, hY, h]; ring
  · refine Or.inr (Nat.eq_of_mul_eq_mul_left hp ?_)
    rw [hsum, hY, h]; ring

/-- 无 mate 的固定岸 fold 输入空真（`A₀={0}`）。 -/
theorem fold_exists_of_no_mate {p : ℕ} [NeZero p]
    {S : Finset (Red 2 3 p)}
    (hno : ∀ Y : Finset (Red 2 3 p),
      ¬ IsSpectralPair S Y) :
    ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      A₀.Nonempty ∧
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        ∀ j : ZMod p,
          SquareBatch4D.IsSpectralPair₂₂ A₀ (sliceH Y j) :=
  ⟨{0}, by simp, fun Y hY => absurd hY (hno Y)⟩

/-- 投影像基数不降 ⇒ 投影单射（odd 支输入可由此供给
单射半边）。 -/
theorem injOn_proj_of_card {Y : Finset (Red a b t)}
    (h : (projH Y).card = Y.card) :
    Set.InjOn (fun y : Red a b t => (y.1, y.2.1))
      (↑Y : Set (Red a b t)) := by
  classical
  unfold projH at h
  exact Finset.card_image_iff.mp h

end Wiring64

/-! ## §8 真调用例与验收登记

已真证（无条件）：§1 切片/投影回提；§2 无 mate 空真
+ smallpack 双岸铺砌；§3 fold 输入 ⇒
`Odd23Residual63` ⇒ `FKMSOdd23`（63B1 supply +
`fkmsOdd23_of_residual63` 真消费）；§4 binary 两支
输入 ⇒ 共补集（63A2 `exists_common_binaryClose_63`
真消费）；§5 Terra #50 rook 有限核；§6 Terra #49
weighted no-both 单 cube 有限核；§7 切片基数接线。

精确残余（exact failed implication，未证）：
`FoldInput64 2 3 ∧ FoldInput64 3 2`（odd singleton
全折叠本体，64A2 产出）、`BinaryEvenInput64 q r`
（even weighted no-both 本体：同一 `D_H` 铺砌两片，
64A1 产出）、`BinaryOddInput64 q r`（odd profile
相等本体，64A1 产出）。三者任一到手，§3/§4 即
无条件化对应支；在此之前不声称 `Odd23Residual63`
或 binary aperiodic 本体闭合。Terra #49/#50 以
scoped 有限核真消费登记（源依赖 bundle 外命名空间，
不批量迁移）。 -/

example (h23 : FoldInput64 2 3) (h32 : FoldInput64 3 2) :
    SquareBatch52A.FKMSOdd23 :=
  fkmsOdd23_of_fold h23 h32

example {S : Finset (Red 3 5 2)} (hS : S.Nonempty)
    (hodd : BinaryOddInput64 3 5)
    (heven : BinaryEvenInput64 3 5) :
    ∃ C : Set (Red 3 5 2),
      ∀ Y : Finset (Red 3 5 2), IsSpectralPair S Y →
        TilesWith Y C :=
  exists_common_binaryClose_of_inputs (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hS hodd heven

example {S : Finset (Red 2 3 5)} (hS : S.Nonempty)
    (hcard : S.card = 15) (hfold : FoldInput64 2 3) :
    ∃ C : Set (Red 2 3 5),
      ∀ Y : Finset (Red 2 3 5), IsSpectralPair S Y →
        TilesWith Y C :=
  exists_common_odd23_of_fold (by norm_num) (by norm_num)
    (by norm_num) hS (Or.inl hcard) hfold

#check @tilesWith_of_slice_tiles
#check @tilesWith_of_proj_tiles
#check @exists_common_of_no_mate
#check @tilesG_of_mate
#check @FoldInput64
#check @exists_common_odd23_of_fold
#check @exists_common_odd32_of_fold
#check @odd23Residual63_of_fold
#check @fkmsOdd23_of_fold
#check @BinaryEvenInput64
#check @BinaryOddInput64
#check @exists_common_binary_even_of_input
#check @exists_common_binary_odd_of_input
#check @exists_common_binaryClose_of_inputs
#check @full_grid_rook_impossible64
#check @two_of_three_same_tag64
#check @additive_positive_mass64
#check @missing_cross_congruence64
#check @small_multiplier_dvd64
#check @two_weighted_obstruction64
#check @sum_sliceH_card
#check @fold_A0_card
#check @injOn_proj_of_card
#print axioms tilesWith_of_slice_tiles
#print axioms tilesWith_of_proj_tiles
#print axioms tilesG_of_mate
#print axioms exists_common_odd23_of_fold
#print axioms odd23Residual63_of_fold
#print axioms fkmsOdd23_of_fold
#print axioms exists_common_binaryClose_of_inputs
#print axioms full_grid_rook_impossible64
#print axioms two_weighted_obstruction64
#print axioms fold_A0_card

end PaqBRC.SquareBatch64B1
