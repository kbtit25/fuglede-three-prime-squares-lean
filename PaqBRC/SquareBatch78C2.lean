module

public import PaqBRC.SquareBatch78A5
public import PaqBRC.SquareBatch78C4
public import PaqBRC.SquareBatch78B5
public import PaqBRC.SquareBatch75B

@[expose] public section

/-!
# 三平方 batch78 线 C2：顶层 iff 集成（只剩 hPQ 一残余）

batch77 B5 字面 iff `cyclic_spectral_iff_tiles77` 条件于
恰三个残余：原 `GridTiles220NonInjectiveSmallCore11`、
`hPQ`（77B2 参数）、`hB3P`（77B3 参数）。batch78 两残余
已真 discharge：

* `hnoninj`：78A5 `gridTiles220NonInjectiveSmallCore11_78A5`
  无条件（原核心本体，签名逐字）；
* `hB3P`：78C4 `hB3P78` 无输入包（五支 disjunction 与
  77B3 `hB3P` 参数结论逐字）。

代入 77B5 得本文件字面顶层 iff
`cyclic_spectral_iff_tiles78`：任意三不同素数含 2、
非空任意子集 `X ⊆ ZMod (p^2*q^2*r^2)`，普通谱伴存在
⇔ 铺砌，**条件于恰一个残余 `hPQ`**（77B2 参数逐字，
不打包新 supply Prop）。**正向仍条件，不标无条件/
双向全过。** 反向半边无条件（75B `cyclic_reverse75`，
经 62C2 + CRT 桥）。

另给 78B5 `hPQ78_of_pq_lt` 的等价归约版：`hPQ` 与
`p < q` 单支残余互相推出（`hPQ_iff_pq_lt78`），故顶层
iff 亦可只条件于 `p < q` 单支
（`cyclic_spectral_iff_tiles78_of_pq_lt`）；主版保持原
`hPQ` 逐字。`hPQ` 本体未闭（78B4/B5 进展见各文件
残余登记）。

无 sorry/自定义公理/新 supply Prop；不改旧签名、
不改根导入。边写边编（Modal）。
-/

namespace PaqBRC.SquareBatch78C2

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-- **字面顶层 iff batch78 版**：任意三不同素数含 2、
非空有限循环子集，谱伴存在 ⇔ 铺砌。条件于恰一个
残余参数 `hPQ`（77B2 参数逐字）；`hnoninj` 由 78A5、
`hB3P` 由 78C4 真 discharge 代入 77B5
`cyclic_spectral_iff_tiles77`。**正向仍条件于 `hPQ`，
不标无条件/双向全过。** -/
theorem cyclic_spectral_iff_tiles78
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
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  SquareBatch77B5.cyclic_spectral_iff_tiles77
    SquareBatch78A5.gridTiles220NonInjectiveSmallCore11_78A5
    hPQ
    (fun hhyps h01 h02 hnot12 =>
      SquareBatch78C4.hB3P78 hhyps h01 h02 hnot12)
    hp hq hr hpq hpr hqr hX

/-- **正向分离版 batch78**：谱伴存在 ⇒ 铺砌，条件于
恰一个残余 `hPQ`（77B2 参数逐字），经
`cyclic_spectral_iff_tiles78` 的 mp。 -/
theorem cyclic_spectral_forward78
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
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty)
    (hspec : ∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) :
    ReflectDigit.Tiles X :=
  (cyclic_spectral_iff_tiles78 hPQ hp hq hr hpq hpr hqr
    hX).mp hspec

/-- **反向分离版 batch78（无条件）**：任意三不同素数
含 2，非空 `X ⊆ ZMod (p^2*q^2*r^2)` 铺砌 ⇒ 存在非空
普通谱伴 `Y`。75B `cyclic_reverse75` 真消费（62C2
`square_reverse_62` + CRT 桥），无残余参数。 -/
theorem cyclic_tiles_reverse78
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty) (hTiles : ReflectDigit.Tiles X) :
    ∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y :=
  SquareBatch75B.cyclic_reverse75 hp hq hr hpq hpr hqr
    hX hTiles

/-- **`hPQ` 与 `p < q` 单支残余等价**：`hPQ`（77B2
参数逐字）⇔ 其 `p < q` 单支形（78B5
`hPQ78_of_pq_lt` 的输入逐字）。正向平凡限制，
反向经 78B5 的 `q < p` swap12 镜像。残余强度不变，
只是更弱的等价陈述形。 -/
theorem hPQ_iff_pq_lt78 :
    (∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) ↔
    (∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      p < q →
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) :=
  ⟨fun hPQ {_p _q _r} _ _ _ {_X _Y} _hlt hhyps h01
      hstruct => hPQ hhyps h01 hstruct,
    fun hlt => SquareBatch78B5.hPQ78_of_pq_lt hlt⟩

/-- **字面顶层 iff 等价归约版**：同
`cyclic_spectral_iff_tiles78`，残余换成等价的
`p < q` 单支形（经 `hPQ_iff_pq_lt78`）；主版仍以原
`hPQ` 逐字为准。**仍条件，不标无条件。** -/
theorem cyclic_spectral_iff_tiles78_of_pq_lt
    (hlt : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      p < q →
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  cyclic_spectral_iff_tiles78
    (hPQ_iff_pq_lt78.mpr hlt) hp hq hr hpq hpr hqr hX

/-! ## 回归真调用（`(2,3,5)` 型 ascription） -/

/-- 回归：batch78 字面 iff 在 `(2,3,5)` 真调用
（恰一残余 `hPQ` 显式保留，不冒充无条件）。 -/
theorem example78c2_iff_235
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
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  cyclic_spectral_iff_tiles78 hPQ
    Nat.prime_two (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hX

/-- 回归：正向分离版在 `(2,3,5)` 真调用。 -/
theorem example78c2_forward_235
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
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty)
    (hspec : ∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) :
    ReflectDigit.Tiles X :=
  cyclic_spectral_forward78 hPQ
    Nat.prime_two (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hX hspec

/-- 回归：反向无条件版在 `(2,3,5)` 真调用
（无残余参数）。 -/
theorem example78c2_reverse_235
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty) (hTiles : ReflectDigit.Tiles X) :
    ∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y :=
  cyclic_tiles_reverse78
    Nat.prime_two (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hX hTiles

/-- 回归：`p < q` 单支归约版在 `(2,3,5)` 真调用。 -/
theorem example78c2_iff_of_pq_lt_235
    (hlt : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      p < q →
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  cyclic_spectral_iff_tiles78_of_pq_lt hlt
    Nat.prime_two (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hX

#check @cyclic_spectral_iff_tiles78
#check @cyclic_spectral_forward78
#check @cyclic_tiles_reverse78
#check @hPQ_iff_pq_lt78
#check @cyclic_spectral_iff_tiles78_of_pq_lt

#print axioms cyclic_spectral_iff_tiles78
#print axioms cyclic_spectral_forward78
#print axioms cyclic_tiles_reverse78
#print axioms hPQ_iff_pq_lt78
#print axioms cyclic_spectral_iff_tiles78_of_pq_lt
#print axioms example78c2_iff_235
#print axioms example78c2_forward_235
#print axioms example78c2_reverse_235
#print axioms example78c2_iff_of_pq_lt_235

/-! ## 残余登记（batch78 C2 集成，2026-12-26）

字面顶层 iff 现条件于**恰一个**残余 `hPQ`（77B2
参数逐字；等价地 `p < q` 单支形，78B5 镜像）。
`hnoninj`（78A5）与 `hB3P`（78C4）已真 discharge
代入 77B5；反向半边无条件（75B）。正向/`hPQ` 本体
未闭，**不标无条件/双向全过**；`hPQ` 攻坚进展见
78B4/B5 残余登记。根 `PaqBRC.lean` 未改、仓库未改
（集成/根导入由协调线处理）。 -/

end PaqBRC.SquareBatch78C2
