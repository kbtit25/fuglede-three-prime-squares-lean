module

public import PaqBRC.SquareBatch76B5
public import PaqBRC.SquareBatch77A1
public import PaqBRC.SquareBatch77A2
public import PaqBRC.SquareBatch77A3
public import PaqBRC.SquareBatch77B1
public import PaqBRC.SquareBatch77B2
public import PaqBRC.SquareBatch77B3

@[expose] public section

/-!
# 三平方 batch77 集成 (77B5)

batch77 各线落地后的确切接线状态（不标全闭合）：

* 76A2 单射核心无条件（消费不重证）。
* 77A1：`BinaryComparator22011` 的 D² 支两方向无条件，
  原核心归约到原 `GridTiles220NonInjectiveSmallCore11`
  （`binaryComparator22011_of_noninj77`）。
* 77A3：`TilesOfSqDvd22011`/`TilesOfBigCube22011`/
  `PureFreeResidualSupply` 归约到非单射核心 + 二元比较器；
  代入 77A1 后只剩非单射核心一个原类型参数。
* 77A2：非单射核心 k=1 支全闭合、主约化到归一化
  profile 残余；原核心本体未无条件闭合。
* 77B1：One 前半 mode 压缩=实际投影、rank/trace、
  common line 接口无条件（`oneType_pq_mode_all` 等）。
* 77B2：`OneType221Core11` 归约到 PQ 单支参数 `hPQ`。
* 77B3：`TwoType221Core11` 归约到公共 P 数值包 `hB3P`。

字面 iff 现条件于恰三个残余参数：原非单射核心、
`hPQ`、`hB3P`（皆显式原类型，不打包新 supply）。
六原核心无一在本批无条件闭合；**不标双向闭合**。
-/

namespace PaqBRC.SquareBatch77B5

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-- 220 直接分支只剩非单射核心一个原参数。 -/
theorem pureFreeResidual_of_noninj77
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11) :
    SquareBatch2B.PureFreeResidualSupply :=
  SquareBatch77A3.pureFreeResidual_of_cores77 hnoninj
    (SquareBatch77A1.binaryComparator22011_of_noninj77 hnoninj)

/-- `TilesOfSqDvd22011` 只剩非单射核心。 -/
theorem tilesOfSqDvd22011_of_noninj77
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11) :
    SquareBatch11C.TilesOfSqDvd22011 :=
  SquareBatch77A3.tilesOfSqDvd22011_of_cores77 hnoninj
    (SquareBatch77A1.binaryComparator22011_of_noninj77 hnoninj)

/-- `TilesOfBigCube22011` 只剩非单射核心。 -/
theorem tilesOfBigCube22011_of_noninj77
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11) :
    SquareBatch11C.TilesOfBigCube22011 :=
  SquareBatch77A3.tilesOfBigCube22011_of_cores77 hnoninj
    (SquareBatch77A1.binaryComparator22011_of_noninj77 hnoninj)

/-- **字面顶层 iff batch77 版**：任意三不同素数含 2、
非空有限循环子集，谱伴存在 ⇔ 铺砌。条件于恰三个
残余参数（原非单射核心、`hPQ`、`hB3P`，逐字原类型）；
五接口、bothFull、221 Triple/None/Three、反向、单射
核心皆已无条件 discharge。**正向仍条件，不标双向
闭合。** -/
theorem cyclic_spectral_iff_tiles77
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (hPQ : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)
    (hB3P : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      SquareBatch4C.PairType02 X →
      ¬ SquareBatch4C.PairType12 X →
      (∃ m : ℕ, p < q ∧ p < r ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 = p ∧
  X.card = p ^ 2 * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r) ∨
(q < r ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ p * q) ∨
(r < q ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ p * r) ∨
(∃ mB mC dB dC : ℕ, q < p ∧ p < r ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ r ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = q) ∧
  r ≤ (centerCube Y).card) ∨
(∃ mB mC dB dC : ℕ, r < p ∧ p < q ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ r ∧ mC ≤ q ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = q) ∧ (2 ≤ dB → mB = r) ∧
  q ≤ (centerCube Y).card))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  SquareBatch76B5.cyclic_spectral_iff_tiles76_220direct_221cores
    (pureFreeResidual_of_noninj77 hnoninj)
    (SquareBatch77B2.oneType221Core11_of_pq77 hPQ)
    (SquareBatch77B3.twoType221Core11_of_hB3P hB3P)
    hp hq hr hpq hpr hqr hX

/-- 回归例：batch77 字面 iff 在 `(2,3,5)` 真调用
（三残余参数显式保留，不冒充无条件）。 -/
theorem example77b5_235
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (hPQ : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)
    (hB3P : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      SquareBatch4C.PairType02 X →
      ¬ SquareBatch4C.PairType12 X →
      (∃ m : ℕ, p < q ∧ p < r ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 = p ∧
  X.card = p ^ 2 * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r) ∨
(q < r ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ p * q) ∨
(r < q ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ p * r) ∨
(∃ mB mC dB dC : ℕ, q < p ∧ p < r ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ r ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = q) ∧
  r ≤ (centerCube Y).card) ∨
(∃ mB mC dB dC : ℕ, r < p ∧ p < q ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ r ∧ mC ≤ q ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = q) ∧ (2 ≤ dB → mB = r) ∧
  q ≤ (centerCube Y).card))
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  cyclic_spectral_iff_tiles77 hnoninj hPQ hB3P
    Nat.prime_two (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hX

#print axioms pureFreeResidual_of_noninj77
#print axioms tilesOfSqDvd22011_of_noninj77
#print axioms tilesOfBigCube22011_of_noninj77
#print axioms cyclic_spectral_iff_tiles77
#print axioms example77b5_235

end PaqBRC.SquareBatch77B5
