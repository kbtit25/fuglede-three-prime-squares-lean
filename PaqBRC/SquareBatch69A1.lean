module

public import PaqBRC.SquareBatch68A1
public import PaqBRC.SquareBatch68B1

@[expose] public section

/-!
# 三平方 batch69 项 A1：aligned chart supply 证伪 foil + OR consumer

派单 batch69 A1/B1 root 纠正。68B1 的 universal
`hselOdd/hselEven`（selected + aligned）亦为**假**：把
68B1 genuine LOW×LOW source `foilS68` 的 TOP×TOP 谱
`foilY68` 整体沿 q 坐标平移 `+1`，平移保持与固定 `S`
的真谱性（§1 平移引理真证），然对任何 selected list `(εq, εr)`：
`εq = true` 时 LOW chart 在平移后 H 投影上常值 `1`
（两不同 q 坐标 `1, 1+q` 同 r literal 坐标 `0`，chart
非单射，与 `εr` 无关）；`εq = false` 时 `alignedAxis68`
要求 LOW residue `0`，而每点 q 坐标 `1 + qi` 的 residue
为 `1 ≠ 0`，全失败。一个 mate 即否证 universal
selected+aligned proxy（odd/even 两形，even 含 full
`C₂` factor 每片同理）。这不是 Fuglede 反例：
canonical COMPLEMENT（`compD68 false false`）对全局
平移不变，平移后 mate 仍被同一 `D` 铺砌（§3 真证）。
68 历史 conditional consumer 原样保留（import 不改）。

正确 consumer（§4）：同一 adaptive complementary
digitbox `D = compD68 εq εr` 对一切 mates 的
difference-order OR / difference-set avoidance
（68A1 `OR68`、`tilesWith_of_or68_card` 为接收端）。
supply 假设只用 actual 谱源 common selected conductor
list `(εq, εr)` + `OR68`（actual slice/projection、
`compD68` eps list），不用 `aligned68`/fixed LOW list；
`h23/h32` 原 `TilesG` 形状与 `hquota` 分开保留（仿
68B1 §4 consumer 形状，`hsel` 换 OR 形）。基数相等
⇒ OR 给 tiles。不因 consumer 编过宣称 universal OR：
OR supply 本体（selected conductor list → actual
slice/projection difference-avoidance，含 two-primary
ordinary CM no-both-unmarked mixed conductor 的接入、
full binary Red 的 weighted/modal 论证）未证，精确
所需陈述登记文末，不编造 note222 原步。

真证清单：
* §1 平移 foil（odd/even）：真谱对、基数、非空；
  `∀ εq εr, ¬(InjOn chart68 ∧ aligned68)` 于平移
  投影/每片；universal `hselOdd68/hselEven68` 为假。
* §2 `OR68`/`TilesWith` 平移不变性（一般有限加法
  交换群）、`projH/sliceH` 平移公式、OR 对称。
* §3 真实 source → actual OR：foil source 的一切
  平移 mate（任意平移向量）共用同一
  `D = compD68 false false`，OR + tiles 真证；
  supply 假设本身平移封闭（aligned 形则否，§1）。
* §4 OR consumer：`binaryEven/OddInput64_of_or69`、
  common-D fold、`note222_forward69`（与 68 同结论
  强度，末分量换 OR 形）。

定义对照：`Red/projH/sliceH/chart68/compD68/
aligned68/foilS68/foilY68/foilS2_68/foilY2_68` 沿
64B1/68B1 原义未改；`OR68/TilesWith` 沿 68A1/
SquareMissing 原义。本文件新定义仅
`foilY69/foilY2_69`（68 foil mate 的 q 向 `+1`
平移像，显式定义，非 supply 打包）；无新 supply
Prop，OR 假设以 68A1 既有 `OR68` 谓词逐字写出。
-/
set_option linter.unusedSectionVars false
namespace PaqBRC.SquareBatch69A1
open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65B1
open PaqBRC.SquareBatch67B1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1

/-! ## §1 平移引理与 aligned foil（odd/even） -/
section Foil69
variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **平移保持真谱性**（mate 岸整体平移）：character
列只多乘单位模相位，正交不变。`IsSpectralPair` 沿
SpectralPair 原义（基数相等 + `productChar` 列正交）。 -/
theorem spectralPair_image_add_right69 {m n k : ℕ}
    [NeZero m] [NeZero n] [NeZero k]
    {X Y : Finset (ZMod m × ZMod n × ZMod k)}
    (hs : IsSpectralPair X Y)
    (t : ZMod m × ZMod n × ZMod k) :
    IsSpectralPair X (Y.image (· + t)) := by
  classical
  have hchar : ∀ x y : ZMod m × ZMod n × ZMod k,
      productChar x (y + t) =
        productChar x y * productChar x t := by
    intro x y
    unfold productChar
    simp only [Prod.fst_add, Prod.snd_add, mul_add,
      AddChar.map_add_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _
      (fun a b h => add_right_cancel h)]
    exact hs.card_eq
  · intro y hy z hz hyz
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz
    have hyz0 : y0 ≠ z0 := fun h => hyz (by rw [h])
    unfold Selector.gram
    have hfactor : ∀ x : ZMod m × ZMod n × ZMod k,
        star (productChar x (y0 + t)) *
            productChar x (z0 + t) =
          star (productChar x y0) * productChar x z0 := by
      intro x
      rw [hchar, hchar, star_mul]
      have hnorm : star (productChar x t) *
          productChar x t = 1 :=
        star_mul_self_of_norm_one (productChar_norm x t)
      calc star (productChar x t) * star (productChar x y0)
            * (productChar x z0 * productChar x t)
          = (star (productChar x t) * productChar x t)
            * (star (productChar x y0) *
              productChar x z0) := by ring
        _ = star (productChar x y0) *
              productChar x z0 := by rw [hnorm, one_mul]
    rw [Finset.sum_congr rfl (fun x _ => hfactor x)]
    exact hs.orthogonal y0 hy0 z0 hz0 hyz0

/-- **foil odd 平移 mate**：68B1 `foilY68` 整体沿 q
坐标 `+1`。H q 坐标为 `1 + qi`（`i = 0..q-1`）。 -/
def foilY69 (q r : ℕ) : Finset (Red q r 2) :=
  (foilY68 q r).image (· + ((1 : ZMod (q ^ 2)), 0, 0))

/-- **foil even 平移 mate**：full `C₂` factor 版同样
沿 q 坐标 `+1`。 -/
def foilY2_69 (q r : ℕ) : Finset (Red q r 2) :=
  (foilY2_68 q r).image (· + ((1 : ZMod (q ^ 2)), 0, 0))

/-- **平移 foil 真谱（odd）**：与固定 LOW×LOW source
`foilS68` 仍真谱对。 -/
theorem foil69_spectral (hq : q.Prime) (hr : r.Prime) :
    IsSpectralPair (foilS68 q r) (foilY69 q r) :=
  spectralPair_image_add_right69 (foil68_spectral hq hr) _

theorem foilY69_card : (foilY69 q r).card = q * r := by
  unfold foilY69
  rw [Finset.card_image_of_injective _
    (fun a b h => add_right_cancel h), foilY68_card]

theorem foilY69_nonempty : (foilY69 q r).Nonempty := by
  obtain ⟨y, hy⟩ := foilY68_nonempty (q := q) (r := r)
  exact ⟨y + ((1 : ZMod (q ^ 2)), 0, 0),
    Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩

/-- **平移 foil 真谱（even）**。 -/
theorem foil2_69_spectral (hq : q.Prime) (hr : r.Prime) :
    IsSpectralPair (foilS2_68 q r) (foilY2_69 q r) :=
  spectralPair_image_add_right69 (foil2_68_spectral hq hr) _

theorem foilY2_69_card : (foilY2_69 q r).card = 2 * q * r := by
  unfold foilY2_69
  rw [Finset.card_image_of_injective _
    (fun a b h => add_right_cancel h), foilY2_68_card]

/-- 平移后 H 点 `(1 + qi, 0)` 在投影中（`i < q`）。 -/
theorem mem_projH_foilY69 {i : ℕ} (hi : i < q) :
    ((1 : ZMod (q ^ 2)) + ((q * i : ℕ) : ZMod (q ^ 2)),
      (0 : ZMod (r ^ 2))) ∈ projH (foilY69 q r) := by
  unfold projH foilY69 foilY68
  refine Finset.mem_image.mpr
    ⟨(((q * i : ℕ) : ZMod (q ^ 2)) + 1, 0, 0),
      Finset.mem_image.mpr
        ⟨(((q * i : ℕ) : ZMod (q ^ 2)), 0, 0),
          Finset.mem_product.mpr
            ⟨mem_topSet68.mpr ⟨i, hi, rfl⟩,
              Finset.mem_product.mpr
                ⟨zero_mem_topSet68 r,
                  Finset.mem_singleton_self 0⟩⟩, ?_⟩, ?_⟩
  · simp [Prod.ext_iff, add_comm]
  · exact Prod.ext (add_comm _ _) rfl

/-- 平移后 H 点 `(1 + qi, 0)` 在每片中（`i < q`）。 -/
theorem mem_sliceH_foilY2_69 (j : ZMod 2) {i : ℕ}
    (hi : i < q) :
    ((1 : ZMod (q ^ 2)) + ((q * i : ℕ) : ZMod (q ^ 2)),
      (0 : ZMod (r ^ 2))) ∈ sliceH (foilY2_69 q r) j := by
  unfold sliceH foilY2_69 foilY2_68
  refine Finset.mem_image.mpr
    ⟨(((q * i : ℕ) : ZMod (q ^ 2)) + 1, 0, j),
      Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr
          ⟨(((q * i : ℕ) : ZMod (q ^ 2)), 0, j),
            Finset.mem_product.mpr
              ⟨mem_topSet68.mpr ⟨i, hi, rfl⟩,
                Finset.mem_product.mpr
                  ⟨zero_mem_topSet68 r, Finset.mem_univ j⟩⟩,
            ?_⟩, rfl⟩, ?_⟩
  · simp [Prod.ext_iff, add_comm]
  · exact Prod.ext (add_comm _ _) rfl

/-- `εq = true`：LOW chart 在平移点 `(1 + qi, 0)`
恒为 `(1, 0)`，与 `εr` 无关。 -/
theorem chart68_true_foil69_point (εr : Bool) {i : ℕ}
    (hi : i < q) :
    chart68 (q := q) (r := r) true εr
        ((1 : ZMod (q ^ 2)) + ((q * i : ℕ) : ZMod (q ^ 2)),
          (0 : ZMod (r ^ 2))) =
      ((1 : ZMod q), (0 : ZMod r)) := by
  unfold chart68
  refine Prod.ext ?_ (axisChart68_zero εr r)
  show axisChart68 true q _ = 1
  rw [axisChart68_true, map_add, map_one,
    castHom_topSet68_eq_zero
      (mem_topSet68.mpr ⟨i, hi, rfl⟩), add_zero]

/-- 两平移点 `(1, 0)` 与 `(1 + q, 0)` 不同（`q` 素数）。 -/
theorem foil69_point_ne (hq : q.Prime) :
    ((1 : ZMod (q ^ 2)) + ((q * 0 : ℕ) : ZMod (q ^ 2)),
        (0 : ZMod (r ^ 2))) ≠
      ((1 : ZMod (q ^ 2)) + ((q * 1 : ℕ) : ZMod (q ^ 2)),
        (0 : ZMod (r ^ 2))) := by
  intro h
  have hfst := congrArg Prod.fst h
  simp only [Nat.mul_zero, Nat.cast_zero, add_zero,
    Nat.mul_one] at hfst
  have hq0 : ((q : ℕ) : ZMod (q ^ 2)) = 0 := by
    have := congrArg (· - 1) hfst
    simpa using this.symm
  have hval := congrArg ZMod.val hq0
  rw [ZMod.val_natCast_of_lt (by nlinarith [hq.one_lt])]
    at hval
  simp only [ZMod.val_zero] at hval
  have := hq.one_lt
  omega

/-- `εq = false`：aligned 在平移点 `(1, 0)` 失败
（LOW residue `1 % q = 1 ≠ 0`，`q` 素数）。 -/
theorem not_alignedAxis68_false_one69 (hq : q.Prime) :
    ¬ alignedAxis68 false q
      ((1 : ZMod (q ^ 2)) + ((q * 0 : ℕ) : ZMod (q ^ 2))) := by
  unfold alignedAxis68
  simp only [Nat.mul_zero, Nat.cast_zero, add_zero,
    Bool.false_eq_true, false_or]
  have hval : (1 : ZMod (q ^ 2)).val = 1 := by
    haveI : Fact (1 < q ^ 2) := ⟨by nlinarith [hq.one_lt]⟩
    exact ZMod.val_one (q ^ 2)
  rw [hval, Nat.mod_eq_of_lt hq.one_lt]
  norm_num

/-- **aligned foil 核心（odd）**：对任何 selected
list `(εq, εr)`，平移 mate 投影上 chart 单射与
aligned 不能同真。`εq = true` 时 chart 常值非单射；
`εq = false` 时 aligned 在 `(1, 0)` 失败。 -/
theorem not_injOn_and_aligned68_projH_foilY69
    (hq : q.Prime) (εq εr : Bool) :
    ¬ (Set.InjOn (chart68 (q := q) (r := r) εq εr)
        (↑(projH (foilY69 q r)) :
          Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧
      aligned68 εq εr (projH (foilY69 q r))) := by
  rintro ⟨hinj, hal⟩
  have h0 := mem_projH_foilY69 (q := q) (r := r) hq.pos
  cases εq with
  | false =>
    exact not_alignedAxis68_false_one69 hq
      (hal _ h0).1
  | true =>
    have h1 := mem_projH_foilY69 (q := q) (r := r)
      hq.one_lt
    have hchart : chart68 (q := q) (r := r) true εr
          ((1 : ZMod (q ^ 2)) +
            ((q * 0 : ℕ) : ZMod (q ^ 2)),
            (0 : ZMod (r ^ 2))) =
        chart68 (q := q) (r := r) true εr
          ((1 : ZMod (q ^ 2)) +
            ((q * 1 : ℕ) : ZMod (q ^ 2)),
            (0 : ZMod (r ^ 2))) := by
      rw [chart68_true_foil69_point εr hq.pos,
        chart68_true_foil69_point εr hq.one_lt]
    exact foil69_point_ne hq (hinj h0 h1 hchart)

/-- **aligned foil 核心（even，每片）**：full `C₂`
factor 版每片同理。 -/
theorem not_injOn_and_aligned68_sliceH_foilY2_69
    (hq : q.Prime) (εq εr : Bool) (j : ZMod 2) :
    ¬ (Set.InjOn (chart68 (q := q) (r := r) εq εr)
        (↑(sliceH (foilY2_69 q r) j) :
          Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧
      aligned68 εq εr (sliceH (foilY2_69 q r) j)) := by
  rintro ⟨hinj, hal⟩
  have h0 := mem_sliceH_foilY2_69 (q := q) (r := r) j
    hq.pos
  cases εq with
  | false =>
    exact not_alignedAxis68_false_one69 hq
      (hal _ h0).1
  | true =>
    have h1 := mem_sliceH_foilY2_69 (q := q) (r := r) j
      hq.one_lt
    have hchart : chart68 (q := q) (r := r) true εr
          ((1 : ZMod (q ^ 2)) +
            ((q * 0 : ℕ) : ZMod (q ^ 2)),
            (0 : ZMod (r ^ 2))) =
        chart68 (q := q) (r := r) true εr
          ((1 : ZMod (q ^ 2)) +
            ((q * 1 : ℕ) : ZMod (q ^ 2)),
            (0 : ZMod (r ^ 2))) := by
      rw [chart68_true_foil69_point εr hq.pos,
        chart68_true_foil69_point εr hq.one_lt]
    exact foil69_point_ne hq (hinj h0 h1 hchart)

/-- **universal hselOdd68 为假**（68B1 `note222_forward68`
的 `hselOdd` 原签名逐字）：一个平移 mate 即否证。
非 Fuglede 反例：同一 `compD68 false false` 仍铺砌
平移 mate（§3），假的只是 selected+aligned proxy。 -/
theorem hselOdd68_false69 (hq : q.Prime) (hr : r.Prime) :
    ¬ ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y →
        Set.InjOn (chart68 (q := q) (r := r) εq εr)
          (↑(projH Y) :
            Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧
        aligned68 εq εr (projH Y) := by
  intro h
  obtain ⟨εq, εr, hε⟩ := h (foilS68 q r)
    foilS68_nonempty foilS68_card
  exact not_injOn_and_aligned68_projH_foilY69 hq εq εr
    (hε (foilY69 q r) (foil69_spectral hq hr))

/-- **universal hselEven68 为假**（68B1 原签名逐字）。 -/
theorem hselEven68_false69 (hq : q.Prime) (hr : r.Prime) :
    ¬ ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y →
        ∀ j : ZMod 2,
          Set.InjOn (chart68 (q := q) (r := r) εq εr)
            (↑(sliceH Y j) :
              Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧
          aligned68 εq εr (sliceH Y j) := by
  intro h
  obtain ⟨εq, εr, hε⟩ := h (foilS2_68 q r)
    foilS2_68_nonempty foilS2_68_card
  exact not_injOn_and_aligned68_sliceH_foilY2_69 hq εq εr 0
    (hε (foilY2_69 q r) (foil2_69_spectral hq hr) 0)
end Foil69

/-! ## §2 OR / TilesWith 平移不变性（一般群） -/
section ORTranslate69
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A B : Finset G}

/-- **OR 左平移不变**：difference set 不变。 -/
theorem or68_image_add_left69 (t : G) :
    OR68 (A.image (· + t)) B ↔ OR68 A B := by
  constructor
  · intro h x hx x' hx' y hy y' hy' hsum
    have hsum' : (x + t) + y = (x' + t) + y' := by
      have e1 : (x + t) + y = (x + y) + t := by abel
      have e2 : (x' + t) + y' = (x' + y') + t := by abel
      rw [e1, e2, hsum]
    obtain ⟨h1, h2⟩ := h (x + t)
      (Finset.mem_image.mpr ⟨x, hx, rfl⟩) (x' + t)
      (Finset.mem_image.mpr ⟨x', hx', rfl⟩) y hy y' hy'
      hsum'
    exact ⟨add_right_cancel h1, h2⟩
  · intro h u hu u' hu' y hy y' hy' hsum
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hu'
    have hsum' : x + y = x' + y' := by
      have e1 : (x + t) + y = t + (x + y) := by abel
      have e2 : (x' + t) + y' = t + (x' + y') := by abel
      rw [e1, e2] at hsum
      exact add_left_cancel hsum
    obtain ⟨h1, h2⟩ := h x hx x' hx' y hy y' hy' hsum'
    exact ⟨by rw [h1], h2⟩

/-- **OR 右平移不变**（补集 `D` 全局平移不变）。 -/
theorem or68_image_add_right69 (t : G) :
    OR68 A (B.image (· + t)) ↔ OR68 A B := by
  constructor
  · intro h x hx x' hx' y hy y' hy' hsum
    have hsum' : x + (y + t) = x' + (y' + t) := by
      have e1 : x + (y + t) = (x + y) + t := by abel
      have e2 : x' + (y' + t) = (x' + y') + t := by abel
      rw [e1, e2, hsum]
    obtain ⟨h1, h2⟩ := h x hx x' hx' (y + t)
      (Finset.mem_image.mpr ⟨y, hy, rfl⟩) (y' + t)
      (Finset.mem_image.mpr ⟨y', hy', rfl⟩) hsum'
    exact ⟨h1, add_right_cancel h2⟩
  · intro h x hx x' hx' u hu u' hu' hsum
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hu'
    have hsum' : x + y = x' + y' := by
      have e1 : x + (y + t) = t + (x + y) := by abel
      have e2 : x' + (y' + t) = t + (x' + y') := by abel
      rw [e1, e2] at hsum
      exact add_left_cancel hsum
    obtain ⟨h1, h2⟩ := h x hx x' hx' y hy y' hy' hsum'
    exact ⟨h1, by rw [h2]⟩

/-- **OR 对称**。 -/
theorem or68_symm69 (h : OR68 A B) : OR68 B A := by
  intro y hy y' hy' x hx x' hx' hsum
  have hsum' : x + y = x' + y' := by
    rw [add_comm x y, add_comm x' y']
    exact hsum
  obtain ⟨h1, h2⟩ := h x hx x' hx' y hy y' hy' hsum'
  exact ⟨h2, h1⟩

/-- **TilesWith 左平移不变**（canonical complement
不随 mate 全局平移而变）。 -/
theorem tilesWith_image_add_left69 [Fintype G] (t : G) :
    TilesWith (A.image (· + t)) ↑B ↔ TilesWith A ↑B := by
  rw [tilesWith_iff_or68_card, tilesWith_iff_or68_card,
    or68_image_add_left69,
    Finset.card_image_of_injective _
      (fun a b h => add_right_cancel h)]

/-- **TilesWith 右平移不变**（补集平移仍铺砌）。 -/
theorem tilesWith_image_add_right69 [Fintype G] (t : G) :
    TilesWith A ↑(B.image (· + t)) ↔ TilesWith A ↑B := by
  rw [tilesWith_iff_or68_card, tilesWith_iff_or68_card,
    or68_image_add_right69,
    Finset.card_image_of_injective _
      (fun a b h => add_right_cancel h)]
end ORTranslate69

/-! ## §2b projH / sliceH 平移公式 -/
section ProjSliceTranslate69
variable {a b t : ℕ} [NeZero a] [NeZero b] [NeZero t]
  {Y : Finset (Red a b t)}

/-- `projH` 与平移交换（H 分量平移）。 -/
theorem projH_image_add69 (s : Red a b t) :
    projH (Y.image (· + s)) =
      (projH Y).image (· + (s.1, s.2.1)) := by
  ext x
  constructor
  · intro hx
    unfold projH at hx ⊢
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr
      ⟨(y0.1, y0.2.1),
        Finset.mem_image.mpr ⟨y0, hy0, rfl⟩, rfl⟩
  · intro hx
    unfold projH at hx ⊢
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr
      ⟨y0 + s, Finset.mem_image.mpr ⟨y0, hy0, rfl⟩, rfl⟩

/-- `sliceH` 与平移交换（片指标随第三坐标平移）。 -/
theorem sliceH_image_add69 (s : Red a b t) (j : ZMod t) :
    sliceH (Y.image (· + s)) (j + s.2.2) =
      (sliceH Y j).image (· + (s.1, s.2.1)) := by
  ext x
  constructor
  · intro hx
    unfold sliceH at hx ⊢
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hyY, hyj⟩ := Finset.mem_filter.mp hy
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hyY
    have hj0 : y0.2.2 = j := add_right_cancel hyj
    exact Finset.mem_image.mpr
      ⟨(y0.1, y0.2.1),
        Finset.mem_image.mpr
          ⟨y0, Finset.mem_filter.mpr ⟨hy0, hj0⟩, rfl⟩,
        rfl⟩
  · intro hx
    unfold sliceH at hx ⊢
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hy0Y, hj0⟩ := Finset.mem_filter.mp hy0
    refine Finset.mem_image.mpr
      ⟨y0 + s, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨y0, hy0Y, rfl⟩, ?_⟩, rfl⟩
    show y0.2.2 + s.2.2 = j + s.2.2
    rw [hj0]
end ProjSliceTranslate69

/-! ## §3 真实 source → actual OR（平移 mate 族共用同一 D） -/
section FoilOR69
variable {q r : ℕ} [NeZero q] [NeZero r]

/-- foil mate 投影对同一 `D = compD68 false false`
的 OR（68B1 tiles 经 `or68_card_of_tilesWith`）。 -/
theorem or68_projH_foilY68_compD69 :
    OR68 (projH (foilY68 q r))
      (compD68 (q := q) (r := r) false false) :=
  (or68_card_of_tilesWith
    tilesWith_projH_foilY68_compD68_false_false).1

/-- **平移 foil 仍 OR**：canonical COMPLEMENT 对全局
平移不变——§1 foil 不是 Fuglede 反例的实证。 -/
theorem or68_projH_foilY69_compD69 :
    OR68 (projH (foilY69 q r))
      (compD68 (q := q) (r := r) false false) := by
  unfold foilY69
  rw [projH_image_add69]
  exact (or68_image_add_left69 _).mpr
    or68_projH_foilY68_compD69

/-- **平移 foil 仍被同一 D 铺砌**。 -/
theorem tilesWith_projH_foilY69_compD69 :
    TilesWith (projH (foilY69 q r))
      ↑(compD68 (q := q) (r := r) false false) := by
  unfold foilY69
  rw [projH_image_add69]
  exact (tilesWith_image_add_left69 _).mpr
    tilesWith_projH_foilY68_compD68_false_false

/-- **任意平移 mate 共用同一 D（odd）**：真实 source
`foilS68` 的一切平移谱 mate，投影 OR + tiles 对同一
`compD68 false false` 成立（common D for family）。 -/
theorem exists_common_compD_foil69 (hq : q.Prime)
    (hr : r.Prime) :
    ∃ D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
      ∀ t : Red q r 2,
        IsSpectralPair (foilS68 q r)
            ((foilY68 q r).image (· + t)) ∧
          OR68 (projH ((foilY68 q r).image (· + t))) D ∧
          TilesWith (projH ((foilY68 q r).image (· + t)))
            ↑D := by
  refine ⟨compD68 (q := q) (r := r) false false,
    fun t => ⟨spectralPair_image_add_right69
      (foil68_spectral hq hr) t, ?_, ?_⟩⟩
  · rw [projH_image_add69]
    exact (or68_image_add_left69 _).mpr
      or68_projH_foilY68_compD69
  · rw [projH_image_add69]
    exact (tilesWith_image_add_left69 _).mpr
      tilesWith_projH_foilY68_compD68_false_false

/-- even foil 每片对同一 `D` 的 OR。 -/
theorem or68_sliceH_foilY2_68_compD69 (j : ZMod 2) :
    OR68 (sliceH (foilY2_68 q r) j)
      (compD68 (q := q) (r := r) false false) := by
  rw [sliceH_foilY2_68, ← projH_foilY68]
  exact or68_projH_foilY68_compD69

/-- **任意平移 mate 每片共用同一 D（even）**。 -/
theorem exists_common_compD_foil2_69 (hq : q.Prime)
    (hr : r.Prime) :
    ∃ D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
      ∀ t : Red q r 2,
        IsSpectralPair (foilS2_68 q r)
            ((foilY2_68 q r).image (· + t)) ∧
          ∀ j : ZMod 2,
            OR68 (sliceH ((foilY2_68 q r).image (· + t)) j)
                D ∧
              TilesWith
                (sliceH ((foilY2_68 q r).image (· + t)) j)
                ↑D := by
  refine ⟨compD68 (q := q) (r := r) false false,
    fun t => ⟨spectralPair_image_add_right69
      (foil2_68_spectral hq hr) t, fun j => ?_⟩⟩
  have hslice : sliceH ((foilY2_68 q r).image (· + t)) j =
      (sliceH (foilY2_68 q r) (j - t.2.2)).image
        (· + (t.1, t.2.1)) := by
    have h := sliceH_image_add69 (Y := foilY2_68 q r) t
      (j - t.2.2)
    rwa [sub_add_cancel] at h
  rw [hslice]
  exact ⟨(or68_image_add_left69 _).mpr
      (or68_sliceH_foilY2_68_compD69 _),
    (tilesWith_image_add_left69 _).mpr
      (tilesWith_compD68 (X := sliceH (foilY2_68 q r)
          (j - t.2.2))
        (sliceH_foilY2_68_card _)
        (by rw [sliceH_foilY2_68, ← projH_foilY68]
            exact injOn_chart68_false_false_projH_foilY68.1)
        (by rw [sliceH_foilY2_68, ← projH_foilY68]
            exact injOn_chart68_false_false_projH_foilY68.2))⟩

/-- **OR supply 假设平移封闭（投影形）**：mate 平移
后同一 `D` 的 OR 保持——与 aligned 形（§1 被平移
否证）对照，OR 是正确的平移不变接口。 -/
theorem or68_projH_image_add69 {Y : Finset (Red q r 2)}
    {D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (h : OR68 (projH Y) D) (t : Red q r 2) :
    OR68 (projH (Y.image (· + t))) D := by
  rw [projH_image_add69]
  exact (or68_image_add_left69 _).mpr h

/-- **OR supply 假设平移封闭（切片形，每片）**。 -/
theorem or68_sliceH_image_add69 {Y : Finset (Red q r 2)}
    {D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (h : ∀ j : ZMod 2, OR68 (sliceH Y j) D)
    (t : Red q r 2) (j : ZMod 2) :
    OR68 (sliceH (Y.image (· + t)) j) D := by
  have hslice : sliceH (Y.image (· + t)) j =
      (sliceH Y (j - t.2.2)).image (· + (t.1, t.2.1)) := by
    have hh := sliceH_image_add69 (Y := Y) t (j - t.2.2)
    rwa [sub_add_cancel] at hh
  rw [hslice]
  exact (or68_image_add_left69 _).mpr (h _)
end FoilOR69

/-! ## §4 OR consumer（hsel 换 OR 形，h23/h32/hquota 分开保留） -/
section Consumer69
variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **OR + 基数相等 ⇒ tiles**（`compD68` 接收端）：
`|X| = qr`、`|compD68 εq εr| = qr`、乘积 `= q²r²`
为 H 群阶，68A1 `tilesWith_of_or68_card` 消费。 -/
theorem tilesWith_compD68_of_or69 {εq εr : Bool}
    {X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX : X.card = q * r)
    (hOR : OR68 X (compD68 (q := q) (r := r) εq εr)) :
    TilesWith X ↑(compD68 (q := q) (r := r) εq εr) :=
  tilesWith_of_or68_card hOR (by
    rw [hX, compD68_card, Fintype.card_prod, ZMod.card,
      ZMod.card]
    ring)

/-- **even OR 消费者**：`hquota` 原样保留分开；
68B1 `hselEven`（selected+aligned，§1 已证假）换成
OR 形——每 `S` 存在由其 actual common selected
conductor list 决定的 `(εq, εr)`，同一
`D = compD68 εq εr` 对一切 mate 每片
difference-avoiding ⇒ `BinaryEvenInput64` 原签名。 -/
theorem binaryEvenInput64_of_or69
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r)
    (hor : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr)) :
    BinaryEvenInput64 q r := by
  intro S hS hcard
  obtain ⟨εq, εr, hε⟩ := hor S hS hcard
  refine ⟨↑(compD68 (q := q) (r := r) εq εr),
    fun Y hY j => ?_⟩
  exact tilesWith_compD68_of_or69
    (slice_card_eq_qr_of_quotaY67 hY hcard
      (hquota S hS hcard Y hY) j)
    (hε Y hY j)

/-- **odd OR 消费者**：`hselOdd`（§1 已证假）换 OR
形 ⇒ `BinaryOddInput64` 原签名。 -/
theorem binaryOddInput64_of_or69 (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hor : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y →
        OR68 (projH Y)
          (compD68 (q := q) (r := r) εq εr)) :
    BinaryOddInput64 q r := by
  apply binaryOddInput_of_tiles65 hq hr hq2 hr2
  intro S hS hcard
  obtain ⟨εq, εr, hε⟩ := hor S hS hcard
  refine ⟨↑(compD68 (q := q) (r := r) εq εr),
    fun Y hY => ?_⟩
  exact tilesWith_compD68_of_or69
    (binary_odd_injOn65 hq hr hq2 hr2 hY hcard).2.2.1
    (hε Y hY)

/-- **common D fold（even，exact）**：common selected
list + 每片 OR + quota 基数 ⇒ 同一 `D` 铺砌一切
mate 每片（不对 mate 逐个换 D）。 -/
theorem fold_exact_of_common_or69 {S : Finset (Red q r 2)}
    (hcard : S.card = 2 * q * r) (εq εr : Bool)
    (hquotaY : ∀ Y : Finset (Red q r 2),
      IsSpectralPair S Y → ∀ j : ZMod 2,
        (sliceH Y j).card ≤ q * r)
    (hcommon : ∀ Y : Finset (Red q r 2),
      IsSpectralPair S Y → ∀ j : ZMod 2,
        OR68 (sliceH Y j)
          (compD68 (q := q) (r := r) εq εr)) :
    ∃ D : Set (ZMod (q ^ 2) × ZMod (r ^ 2)),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2, TilesWith (sliceH Y j) D :=
  ⟨↑(compD68 (q := q) (r := r) εq εr), fun Y hY j =>
    tilesWith_compD68_of_or69
      (slice_card_eq_qr_of_quotaY67 hY hcard
        (hquotaY Y hY) j)
      (hcommon Y hY j)⟩

/-- **common D fold（odd，exact）**。 -/
theorem fold_exact_odd_of_common_or69 (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    {S : Finset (Red q r 2)} (hcard : S.card = q * r)
    (εq εr : Bool)
    (hcommon : ∀ Y : Finset (Red q r 2),
      IsSpectralPair S Y →
      OR68 (projH Y) (compD68 (q := q) (r := r) εq εr)) :
    ∃ D : Set (ZMod (q ^ 2) × ZMod (r ^ 2)),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith (projH Y) D :=
  ⟨↑(compD68 (q := q) (r := r) εq εr), fun Y hY =>
    tilesWith_compD68_of_or69
      (binary_odd_injOn65 hq hr hq2 hr2 hY hcard).2.2.1
      (hcommon Y hY)⟩

/-- OR even supply ⇒ `hquota` 形界（登记：quota 被
OR supply 蕴含，consumer 中仍按派单分开保留原
假设，未删）。 -/
theorem hquota_of_or69
    (hor : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr)) :
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r := by
  intro S hS hcard Y hY j
  obtain ⟨εq, εr, hε⟩ := hor S hS hcard
  have h := or68_card_mul_le (hε Y hY j)
  rw [compD68_card, Fintype.card_prod, ZMod.card,
    ZMod.card] at h
  have hqr : 0 < q * r :=
    Nat.mul_pos (NeZero.pos q) (NeZero.pos r)
  have h2 : (sliceH Y j).card * (q * r) ≤
      (q * r) * (q * r) := by
    have e : q ^ 2 * r ^ 2 = (q * r) * (q * r) := by ring
    rw [e] at h
    exact h
  exact Nat.le_of_mul_le_mul_right h2 hqr

/-- **note222 正向组装（batch69 OR 版）**：
`h23/h32` common fold（`TilesG S` 形）与 `hquota`
与 68 逐字相同；`hselEven/hselOdd`（selected+
aligned，§1 证假，不得再用）换成 OR 形。结论与
68 同强度（binary 共补集、CM canonical 共补集），
末分量为 OR 判据。OR supply 本体未证者具名文末，
不标无条件、不宣称 universal OR。 -/
theorem note222_forward69 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (h23 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 →
      p ≠ 3 → ∀ S : Finset (Red 2 3 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀
              (sliceH Y j))
    (h32 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 →
      p ≠ 3 → ∀ S : Finset (Red 3 2 p), TilesG S →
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
    (horEven : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr))
    (horOdd : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y →
        OR68 (projH Y)
          (compD68 (q := q) (r := r) εq εr)) :
    SquareBatch52A.FKMSOdd23 ∧
    (∀ S : Finset (Red q r 2), S.Nonempty →
        ∃ C : Set (Red q r 2),
          ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
            TilesWith Y C) ∧
    (∀ (X B : Finset (CRTBox.Crt q r 2 2 2 1)),
        SquareBatch65A1.CM65 X → IsSpectralPair X B →
        SquareBatch65A1.MateCover65 X B →
        TilesWith B ↑(SquareBatch65A1.dBox65 X)) ∧
    ∀ (εq εr : Bool)
        {X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))},
        X.card = q * r →
        OR68 X (compD68 (q := q) (r := r) εq εr) →
        TilesWith X ↑(compD68 (q := q) (r := r) εq εr) := by
  refine ⟨fkmsOdd23_of_fold_tilesG67 h23 h32,
    fun S hS => ?_,
    fun X B hCM hspec hcover => ?_,
    fun εq εr {X} hX hOR =>
      tilesWith_compD68_of_or69 hX hOR⟩
  · exact exists_common_binaryClose_of_inputs hq hr hq2
      hr2 hqr hS
      (binaryOddInput64_of_or69 hq hr hq2 hr2 horOdd)
      (binaryEvenInput64_of_or69 hquota horEven)
  · haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
    exact tilesWith_dBox65_of_mateCover67 hq hr
      (by norm_num) hCM hspec hcover
end Consumer69

/-! ## 回归真调用 -/
/-- 回归：平移 foil 真谱 + 任何 ε 不能 inj+aligned
（q=3, r=5 非空具体）。 -/
example : IsSpectralPair (foilS68 3 5) (foilY69 3 5) ∧
    (foilS68 3 5).card = 15 ∧
    ∀ εq εr : Bool,
      ¬ (Set.InjOn (chart68 (q := 3) (r := 5) εq εr)
          (↑(projH (foilY69 3 5)) :
            Set (ZMod (3 ^ 2) × ZMod (5 ^ 2))) ∧
        aligned68 εq εr (projH (foilY69 3 5))) :=
  ⟨foil69_spectral (by norm_num) (by norm_num),
    foilS68_card,
    fun εq εr =>
      not_injOn_and_aligned68_projH_foilY69
        (by norm_num) εq εr⟩
/-- 回归：universal hselOdd/Even68 为假真调用。 -/
example :
    (¬ ∀ S : Finset (Red 3 5 2), S.Nonempty →
      S.card = 15 → ∃ εq εr : Bool,
        ∀ Y : Finset (Red 3 5 2), IsSpectralPair S Y →
        Set.InjOn (chart68 (q := 3) (r := 5) εq εr)
          (↑(projH Y) : Set (ZMod (3 ^ 2) × ZMod (5 ^ 2))) ∧
        aligned68 εq εr (projH Y)) ∧
    (¬ ∀ S : Finset (Red 3 5 2), S.Nonempty →
      S.card = 30 → ∃ εq εr : Bool,
        ∀ Y : Finset (Red 3 5 2), IsSpectralPair S Y →
        ∀ j : ZMod 2,
          Set.InjOn (chart68 (q := 3) (r := 5) εq εr)
            (↑(sliceH Y j) :
              Set (ZMod (3 ^ 2) × ZMod (5 ^ 2))) ∧
          aligned68 εq εr (sliceH Y j)) :=
  ⟨hselOdd68_false69 (by norm_num) (by norm_num),
    hselEven68_false69 (by norm_num) (by norm_num)⟩
/-- 回归：平移 foil 同一 D 的 OR + tiles 真调用。 -/
example : OR68 (projH (foilY69 3 5))
      (compD68 (q := 3) (r := 5) false false) ∧
    TilesWith (projH (foilY69 3 5))
      ↑(compD68 (q := 3) (r := 5) false false) :=
  ⟨or68_projH_foilY69_compD69,
    tilesWith_projH_foilY69_compD69⟩
/-- 回归：任意平移 mate 共用 D 真调用。 -/
example : ∃ D : Finset (ZMod (3 ^ 2) × ZMod (5 ^ 2)),
    ∀ t : Red 3 5 2,
      IsSpectralPair (foilS68 3 5)
          ((foilY68 3 5).image (· + t)) ∧
        OR68 (projH ((foilY68 3 5).image (· + t))) D ∧
        TilesWith (projH ((foilY68 3 5).image (· + t))) ↑D :=
  exists_common_compD_foil69 (by norm_num) (by norm_num)
/-- 回归：OR consumer 真调用（假设形）。 -/
example
    (hquota : ∀ S : Finset (Red 3 5 2), S.Nonempty →
      S.card = 30 → ∀ Y : Finset (Red 3 5 2),
      IsSpectralPair S Y → ∀ j : ZMod 2,
        (sliceH Y j).card ≤ 15)
    (hor : ∀ S : Finset (Red 3 5 2), S.Nonempty →
      S.card = 30 → ∃ εq εr : Bool,
        ∀ Y : Finset (Red 3 5 2), IsSpectralPair S Y →
        ∀ j : ZMod 2, OR68 (sliceH Y j)
          (compD68 (q := 3) (r := 5) εq εr)) :
    BinaryEvenInput64 3 5 :=
  binaryEvenInput64_of_or69 hquota hor

#check @spectralPair_image_add_right69
#check @foil69_spectral
#check @foil2_69_spectral
#check @not_injOn_and_aligned68_projH_foilY69
#check @not_injOn_and_aligned68_sliceH_foilY2_69
#check @hselOdd68_false69
#check @hselEven68_false69
#print axioms spectralPair_image_add_right69
#print axioms foil69_spectral
#print axioms foil2_69_spectral
#print axioms not_injOn_and_aligned68_projH_foilY69
#print axioms not_injOn_and_aligned68_sliceH_foilY2_69
#print axioms hselOdd68_false69
#print axioms hselEven68_false69
#check @or68_image_add_left69
#check @or68_image_add_right69
#check @or68_symm69
#check @tilesWith_image_add_left69
#check @tilesWith_image_add_right69
#check @projH_image_add69
#check @sliceH_image_add69
#print axioms or68_image_add_left69
#print axioms or68_image_add_right69
#print axioms or68_symm69
#print axioms tilesWith_image_add_left69
#print axioms tilesWith_image_add_right69
#print axioms projH_image_add69
#print axioms sliceH_image_add69
#check @or68_projH_foilY69_compD69
#check @tilesWith_projH_foilY69_compD69
#check @exists_common_compD_foil69
#check @exists_common_compD_foil2_69
#check @or68_projH_image_add69
#check @or68_sliceH_image_add69
#print axioms or68_projH_foilY69_compD69
#print axioms tilesWith_projH_foilY69_compD69
#print axioms exists_common_compD_foil69
#print axioms exists_common_compD_foil2_69
#print axioms or68_projH_image_add69
#print axioms or68_sliceH_image_add69
#check @tilesWith_compD68_of_or69
#check @binaryEvenInput64_of_or69
#check @binaryOddInput64_of_or69
#check @fold_exact_of_common_or69
#check @fold_exact_odd_of_common_or69
#check @hquota_of_or69
#check @note222_forward69
#print axioms tilesWith_compD68_of_or69
#print axioms binaryEvenInput64_of_or69
#print axioms binaryOddInput64_of_or69
#print axioms fold_exact_of_common_or69
#print axioms fold_exact_odd_of_common_or69
#print axioms hquota_of_or69
#print axioms note222_forward69
/-!
## 残余 obligations（精确登记，未证，不 claim false）
forward 仍 conditional。68 历史 `note222_forward68`
原样保留，但其 `hselEven/hselOdd` 假设已被 §1 平移
foil 证**不可满足**（universal selected+aligned
proxy 假，与 67 fixed LOW 形同列历史兼容，不得再
以其推进）；corrected 路线为 `note222_forward69`
的 OR 形。OR 本身平移不变（§2/§3），foil 不否证
OR 形，canonical COMPLEMENT 平移不变已真证。
1. `h23/h32`（`TilesG S` 形，与 68 逐字）：odd
   singleton common fold 本体未证。
2. `hquota`（mate 岸形，与 68 逐字）：binary quota
   本体未证；foil 不否证它，OR even supply 蕴含它
   （`hquota_of_or69`），consumer 中仍分开保留。
3. `horEven/horOdd`（OR 形，本文件 REPLACE 的新
   接口）：每 `S` 由 actual common selected conductor
   list 决定 `(εq, εr)`，同一 `D = compD68 εq εr`
   对一切 mate actual slice/projection
   difference-avoiding。**本体未证**，精确所需中间
   陈述：actual 谱源的 common selected conductor
   list（pure mark list 反射）⇒ 一切 mate 的
   slice/projection 差阶与 `D` 差阶只交于 0
   （difference-order OR）。接入路径按派单：two-
   primary ordinary CM 的 no-both-unmarked mixed
   conductor 定理可用于任意交错 marks（不扩三素数
   ordinary CM）；full binary Red 不得仅凭奇基数
   假设删 2 保 ordinary 谱对，须 actual paper 的
   binary weighted/modal 论证——该原步（note222
   selected conductor list → OR 的推导）不在本地
   材料中，本文件不编造，只登记此精确缺口并证
   consumer + foil + 平移不变性 + foil 族 actual OR。
   若 genuine same-mate profile 需 T1 推导，须在该
   中间阶段以其 established 假设给出 legal transport
   到此 OR 形，不得加进 final。
4. CM 混合差 `MateCover65 X B` 本体未证（与 68
   相同登记）；普通 CM extra all-unmarked mixed zero
   例不自动是谱对反例，mixed mate OR 不 claim
   false，须保留 exact spectral 要求。
-/
end PaqBRC.SquareBatch69A1
