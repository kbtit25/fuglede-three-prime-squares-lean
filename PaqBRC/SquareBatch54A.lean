module

public import PaqBRC.ParallelS3
public import PaqBRC.SquareBatch4A
public import PaqBRC.SquareBatch53A
public import PaqBRC.SquareBatch53B

@[expose] public section

/-!
# 三平方 batch54 项 54M1：S3 unitless row + AtlasCrossPeriodRow11

派单：batch54（对方 commit `ce8a6d2`，基线 batch53 `11a6ea5`）54M1。
目标原签名：`ParallelS3.GraphAtlasUnitlessRow11`（note-215 §6
unitless 片 `A` 顶行非空）与 `SquareBatch11A.AtlasCrossPeriodRow11`
（note-215 §6 周期侧行非空 + 交叉侧图册）。不重做 S4
（53A 已核销 `SwitchPeriodSmall11`），不改命题、不加实质假设、
不把未证 Prop 供给叫完成；顶层正反仍条件，不标过 Lean。

## 本批实际结果（诚实登记）

1. **§6 计数/block 本体真证（新）**：unitless/周期片在
   `B` 顶平移封闭 + 无纯 `C` 顶时，固定 `(A 低 u, A 顶 i,
   C 低 δ)` 行恰为若干整条 `B` 线之并——每 `B` 低标签 `b`
   至多一条（同 `(i,b,δ)` 两点 `C` 顶必同，否则平移对齐
   `B` 顶得纯 `C` 顶比较），行基数 `= q · #{出现的 b}`。
   镜像 `Y` 侧同理（`C` 线、每 `C` 低标签至多一条）。
2. **质量计数真证（新）**：`massLowR X u δ = |{x∈X :
   lowP x = u ∧ lowR x = δ}| / p`（镜像 `massLowQ`）。
   故原签名输入 `massLowR = q`（`q < r` 时对岸单位图给出）
   给该 `(u,δ)` 层恰 `pq` 点，出现的 `(i,b)` 对恰 `p` 个；
   若某行 `(i₀,δ)` 空，则另一行必含 ≥2 条 `B` 线
   （`exists_doubled_row_of_missing_rowX`，镜像 `Y`）。
   这是 note-215 §6「`A` 顶标签全覆盖」论证的计数前半：
   缺行必然伴随重行，剩余须由对岸比较的谱分离排除重行
   （见下残余清单），计数本身不排除（`p` 个 `(i,b)` 对
   完全可以避开一个 `i`）。
3. **原签名接回正向供给路由（真消费）**：
   `GraphAtlasUnitlessRow11 + AtlasCrossPeriodRow11 +
   PeriodWedgeExit215 ⇒ CrossedWedge215`
   （经 S3 等价、10A/9A/8A 缩减、12A 错误一元已证、
   11A/10A/9A 交叉周期缩减、5A 图册打包、7A 锚支）；
   再消费 53A `switchPeriodSmall11_proved53A`
   （11A→10A→9A→8A 开关缩减链）得 `SwitchCore216`
   无条件成立，进而
   `bothFullField_of_rows54`：两行原签名 + 周期出口两供给
   ⇒ `ForwardSupplies'.bothFull` 字段形状。53B 的 218
   两接口真消费于 `exactlyOneSupplies'_of_remaining54`
   （`residual218` 字段由 `residual218Supply53_2B` 填，
   其余四字段原样保留为输入）；219 singleton 不喂 §2 楔，
   不硬凑消费。

## 精确残余（未核销，不冒充）

* `GraphAtlasUnitlessRow11` 本体未证。差的正是 note-215 §6
  谱分离段：`q < r` 时取对岸正确一元单位图片 `Y_s`
  （S3 已证图册）与异 `C` 低的真点 `y'`（`Y` 全局
  `C` 低一元时走共指标出口），同 `B` 低比较
  `y' - y`（`A²`、`C²` 满阶、`B` 阶 ≤ `B`）经相对
  `A/C` 分离迫使 unitless 层每 `A` 顶系数相等，与缺行
  + 重行（本批计数）+ 每行 `C` 顶标签至多 `q < r` 个
  的匹配结构矛盾。`r < q` 镜像。现有库有 `foldMoment`/
  `binMoment` 与单位锚矩零，但无此跨片比较的相对分离
  引理；纸稿有论证、非纸面缺失，是形式化未完成。
* `AtlasCrossPeriodRow11` 本体未证：周期侧行非空与
  unitless 行同源（§6 `A` 顶全覆盖），交叉侧图册
  （`CrossAnchor Y ⇒ AtlasSliceY`）是 §6 后半
  `Y` 图册收尾（`m_(s,b)=1` 计数 + 匹配否决 /
  直接打包两支），均未形式化。
* 周期出口共用补集（`PeriodWedgeExit215` /
  `PeriodExit216` 的 {2,3} 与二元族）不在本项，54M3 域。

Terra 模块本批未消费（无新附件；53A/53B 内已登记的
Terra 消费不重复登记）。
-/

namespace PaqBRC.SquareBatch54A

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. unitless/周期行 block 结构（215 §6 计数前半） -/

/-- **同 `(i,b,δ)` 两点 `C` 顶必同**（`X` 侧）：片 `u` 在
`B` 顶平移下封闭、无纯 `C` 顶时，`lowP = u`、`lowQ`、
`lowR`、`topP` 全同的两点 `topR` 必同——否则把第二点
`B` 顶平移到第一点处得纯 `C` 顶比较。纸稿 §6「同一
`C` 顶在不同 `B` 低出现给纯 `B²`、同 `B` 低同 `C` 顶
是同一条 `B` 线」匹配结构的行内一半。 -/
theorem topR_eq_of_shiftQ_closed (hq : 0 < q)
    {X : Finset (Sq p q r)} {u : ℕ}
    (hnR : ¬ PureTopR X)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q, shiftTopQ x j ∈ X)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hxu : lowP x = u) (hx'u : lowP x' = u)
    (hQ : lowQ x = lowQ x') (hR : lowR x = lowR x')
    (hP : topP x = topP x') :
    topR x = topR x' := by
  by_contra hne
  apply hnR
  refine ⟨x, hx, shiftTopQ x' (topQ x),
    hshift x' hx' hx'u (topQ x) (topQ_lt hq x), ?_, ?_, ?_, ?_⟩
  · show x.1 = x'.1
    rw [coordP_eq_cast x, coordP_eq_cast x', hxu, hx'u, hP]
  · show x.2.1 = (shiftTopQ x' (topQ x)).2.1
    rw [coordQ_eq_cast x, coordQ_eq_cast (shiftTopQ x' (topQ x)),
      lowQ_shiftTopQ hq x' (topQ_lt hq x), topQ_shiftTopQ hq x'
        (topQ_lt hq x), hQ]
  · show lowR x = lowR (shiftTopQ x' (topQ x))
    exact hR
  · show topR x ≠ topR (shiftTopQ x' (topQ x))
    exact hne

/-- **行基数公式（`X` 侧）**：片 `u` `B` 顶平移封闭、
无纯 `C` 顶时，行 `(i,δ)` 基数恰为 `q` 乘出现的
`B` 低标签个数（每标签至多一条整 `B` 线）。 -/
theorem card_rowX_eq (hq : 0 < q)
    {X : Finset (Sq p q r)} {u i δ : ℕ}
    (hnR : ¬ PureTopR X)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q, shiftTopQ x j ∈ X) :
    (X.filter fun x => lowP x = u ∧ topP x = i ∧
        lowR x = δ).card =
      q * ((range q).filter fun b => ∃ x ∈ X, lowP x = u ∧
        topP x = i ∧ lowR x = δ ∧ lowQ x = b).card := by
  classical
  set row := X.filter fun x => lowP x = u ∧ topP x = i ∧
    lowR x = δ with hrow
  have hfiber : ∀ b < q,
      (row.filter fun x => lowQ x = b).card =
        if (∃ x ∈ X, lowP x = u ∧ topP x = i ∧ lowR x = δ ∧
            lowQ x = b) then q else 0 := by
    intro b hb
    by_cases hex : ∃ x ∈ X, lowP x = u ∧ topP x = i ∧
        lowR x = δ ∧ lowQ x = b
    · rw [if_pos hex]
      obtain ⟨x₀, hx₀, hx₀u, hx₀i, hx₀δ, hx₀b⟩ := hex
      have heq : row.filter (fun x => lowQ x = b) =
          (range q).image (shiftTopQ x₀) := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzrow, hzb⟩ := mem_filter.mp hz
          obtain ⟨hzX, hzu, hzi, hzδ⟩ := mem_filter.mp hzrow
          refine mem_image.mpr ⟨topQ z, mem_range.mpr
            (topQ_lt hq z), ?_⟩
          apply eq_of_low_top
          · show lowP x₀ = lowP z
            rw [hx₀u, hzu]
          · show topP x₀ = topP z
            rw [hx₀i, hzi]
          · rw [lowQ_shiftTopQ hq x₀ (topQ_lt hq z), hx₀b, hzb]
          · rw [topQ_shiftTopQ hq x₀ (topQ_lt hq z)]
          · show lowR x₀ = lowR z
            rw [hx₀δ, hzδ]
          · show topR x₀ = topR z
            exact (topR_eq_of_shiftQ_closed hq hnR hshift hzX hx₀
              hzu hx₀u (by rw [hzb, hx₀b]) (by rw [hzδ, hx₀δ])
              (by rw [hzi, hx₀i])).symm
        · intro hz
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
          rw [mem_range] at hj
          apply mem_filter.mpr
          refine ⟨mem_filter.mpr
            ⟨hshift x₀ hx₀ hx₀u j hj, ?_, ?_, ?_⟩, ?_⟩
          · show lowP (shiftTopQ x₀ j) = u
            exact hx₀u
          · show topP (shiftTopQ x₀ j) = i
            exact hx₀i
          · show lowR (shiftTopQ x₀ j) = δ
            exact hx₀δ
          · rw [lowQ_shiftTopQ hq x₀ hj, hx₀b]
      rw [heq, card_image_of_injOn, card_range]
      intro j hj j' hj' hEq
      simp only [mem_coe, mem_range] at hj hj'
      have h := congrArg topQ hEq
      rwa [topQ_shiftTopQ hq x₀ hj, topQ_shiftTopQ hq x₀ hj'] at h
    · rw [if_neg hex]
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hzrow, hzb⟩ := mem_filter.mp hz
      obtain ⟨hzX, hzu, hzi, hzδ⟩ := mem_filter.mp hzrow
      exact hex ⟨z, hzX, hzu, hzi, hzδ, hzb⟩
  calc row.card
      = ∑ b ∈ range q, (row.filter fun x => lowQ x = b).card := by
        rw [card_eq_sum_card_fiberwise (s := row) (t := range q)
          (f := lowQ) (fun x _ => mem_range.mpr (lowQ_lt hq x))]
    _ = ∑ b ∈ range q, (if (∃ x ∈ X, lowP x = u ∧ topP x = i ∧
          lowR x = δ ∧ lowQ x = b) then q else 0) :=
        sum_congr rfl fun b hb => hfiber b (mem_range.mp hb)
    _ = ∑ b ∈ (range q).filter (fun b => ∃ x ∈ X, lowP x = u ∧
          topP x = i ∧ lowR x = δ ∧ lowQ x = b), q := by
        rw [Finset.sum_filter]
    _ = q * ((range q).filter fun b => ∃ x ∈ X, lowP x = u ∧
          topP x = i ∧ lowR x = δ ∧ lowQ x = b).card := by
        rw [sum_const, smul_eq_mul, mul_comm]

/-- **同 `(i,c,b)` 两点 `B` 顶必同**（`Y` 侧镜像）。 -/
theorem topQ_eq_of_shiftR_closed (hr : 0 < r)
    {Y : Finset (Sq p q r)} {s : ℕ}
    (hnQ : ¬ PureTopQ Y)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r, shiftTopR y t ∈ Y)
    {y y' : Sq p q r} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hys : lowP y = s) (hy's : lowP y' = s)
    (hR : lowR y = lowR y') (hQ : lowQ y = lowQ y')
    (hP : topP y = topP y') :
    topQ y = topQ y' := by
  by_contra hne
  apply hnQ
  refine ⟨y, hy, shiftTopR y' (topR y),
    hshift y' hy' hy's (topR y) (topR_lt hr y), ?_, ?_, ?_, ?_⟩
  · show y.1 = y'.1
    rw [coordP_eq_cast y, coordP_eq_cast y', hys, hy's, hP]
  · show y.2.2 = (shiftTopR y' (topR y)).2.2
    rw [coordR_eq_cast y, coordR_eq_cast (shiftTopR y' (topR y)),
      lowR_shiftTopR hr y' (topR_lt hr y), topR_shiftTopR hr y'
        (topR_lt hr y), hR]
  · show lowQ y = lowQ (shiftTopR y' (topR y))
    exact hQ
  · show topQ y ≠ topQ (shiftTopR y' (topR y))
    exact hne

/-- **行基数公式（`Y` 侧镜像）**：行 `(i,b)` 基数恰为
`r` 乘出现的 `C` 低标签个数。 -/
theorem card_rowY_eq (hr : 0 < r)
    {Y : Finset (Sq p q r)} {s i b : ℕ}
    (hnQ : ¬ PureTopQ Y)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r, shiftTopR y t ∈ Y) :
    (Y.filter fun y => lowP y = s ∧ topP y = i ∧
        lowQ y = b).card =
      r * ((range r).filter fun c => ∃ y ∈ Y, lowP y = s ∧
        topP y = i ∧ lowQ y = b ∧ lowR y = c).card := by
  classical
  set row := Y.filter fun y => lowP y = s ∧ topP y = i ∧
    lowQ y = b with hrow
  have hfiber : ∀ c < r,
      (row.filter fun y => lowR y = c).card =
        if (∃ y ∈ Y, lowP y = s ∧ topP y = i ∧ lowQ y = b ∧
            lowR y = c) then r else 0 := by
    intro c hc
    by_cases hex : ∃ y ∈ Y, lowP y = s ∧ topP y = i ∧
        lowQ y = b ∧ lowR y = c
    · rw [if_pos hex]
      obtain ⟨y₀, hy₀, hy₀s, hy₀i, hy₀b, hy₀c⟩ := hex
      have heq : row.filter (fun y => lowR y = c) =
          (range r).image (shiftTopR y₀) := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzrow, hzc⟩ := mem_filter.mp hz
          obtain ⟨hzY, hzs, hzi, hzb⟩ := mem_filter.mp hzrow
          refine mem_image.mpr ⟨topR z, mem_range.mpr
            (topR_lt hr z), ?_⟩
          apply eq_of_low_top
          · show lowP y₀ = lowP z
            rw [hy₀s, hzs]
          · show topP y₀ = topP z
            rw [hy₀i, hzi]
          · show lowQ y₀ = lowQ z
            rw [hy₀b, hzb]
          · show topQ y₀ = topQ z
            exact (topQ_eq_of_shiftR_closed hr hnQ hshift hzY hy₀
              hzs hy₀s (by rw [hzc, hy₀c]) (by rw [hzb, hy₀b])
              (by rw [hzi, hy₀i])).symm
          · rw [lowR_shiftTopR hr y₀ (topR_lt hr z), hy₀c, hzc]
          · rw [topR_shiftTopR hr y₀ (topR_lt hr z)]
        · intro hz
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
          rw [mem_range] at ht
          apply mem_filter.mpr
          refine ⟨mem_filter.mpr
            ⟨hshift y₀ hy₀ hy₀s t ht, ?_, ?_, ?_⟩, ?_⟩
          · show lowP (shiftTopR y₀ t) = s
            exact hy₀s
          · show topP (shiftTopR y₀ t) = i
            exact hy₀i
          · show lowQ (shiftTopR y₀ t) = b
            exact hy₀b
          · rw [lowR_shiftTopR hr y₀ ht, hy₀c]
      rw [heq, card_image_of_injOn, card_range]
      intro t ht t' ht' hEq
      simp only [mem_coe, mem_range] at ht ht'
      have h := congrArg topR hEq
      rwa [topR_shiftTopR hr y₀ ht, topR_shiftTopR hr y₀ ht'] at h
    · rw [if_neg hex]
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hzrow, hzc⟩ := mem_filter.mp hz
      obtain ⟨hzY, hzs, hzi, hzb⟩ := mem_filter.mp hzrow
      exact hex ⟨z, hzY, hzs, hzi, hzb, hzc⟩
  calc row.card
      = ∑ c ∈ range r, (row.filter fun y => lowR y = c).card := by
        rw [card_eq_sum_card_fiberwise (s := row) (t := range r)
          (f := lowR) (fun y _ => mem_range.mpr (lowR_lt hr y))]
    _ = ∑ c ∈ range r, (if (∃ y ∈ Y, lowP y = s ∧ topP y = i ∧
          lowQ y = b ∧ lowR y = c) then r else 0) :=
        sum_congr rfl fun c hc => hfiber c (mem_range.mp hc)
    _ = ∑ c ∈ (range r).filter (fun c => ∃ y ∈ Y, lowP y = s ∧
          topP y = i ∧ lowQ y = b ∧ lowR y = c), r := by
        rw [Finset.sum_filter]
    _ = r * ((range r).filter fun c => ∃ y ∈ Y, lowP y = s ∧
          topP y = i ∧ lowQ y = b ∧ lowR y = c).card := by
        rw [sum_const, smul_eq_mul, mul_comm]

/-! ## 2. 质量计数：`massLowR = q` ⇒ 出现对恰 `p` 个 -/

/-- **`C` 低质量计数式**：`massLowR X u δ` 恰为
`(u,δ)` 层点数除以 `p`。 -/
theorem massLowR_eq_card_div (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (X : Finset (Sq p q r)) (u δ : ℕ)
    (hδ : δ < r) :
    SquareBatch9A.massLowR X u δ =
      ((X.filter fun x => lowP x = u ∧ lowR x = δ).card : ℚ) / p := by
  classical
  have hcount : ∑ b ∈ range q, ∑ j ∈ range q, ∑ t ∈ range r,
        SquareBatch4B.foldCount X u
          (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((δ + r * t : ℕ) : ZMod (r ^ 2))) =
      (X.filter fun x => lowP x = u ∧ lowR x = δ).card := by
    rw [card_eq_sum_card_fiberwise
      (s := X.filter fun x => lowP x = u ∧ lowR x = δ)
      (t := range q ×ˢ range q ×ˢ range r)
      (f := fun x => (lowQ x, topQ x, topR x))
      (fun x _ => mem_product.mpr ⟨mem_range.mpr (lowQ_lt hq x),
        mem_product.mpr ⟨mem_range.mpr (topQ_lt hq x),
          mem_range.mpr (topR_lt hr x)⟩⟩), Finset.sum_product]
    apply sum_congr rfl
    intro b hb
    rw [mem_range] at hb
    rw [Finset.sum_product]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    unfold SquareBatch4B.foldCount
    congr 1
    ext x
    simp only [mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨hxX, hxu, hx2⟩
      have hβ : x.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2)) :=
        congrArg Prod.fst hx2
      have hγ : x.2.2 = ((δ + r * t : ℕ) : ZMod (r ^ 2)) :=
        congrArg Prod.snd hx2
      refine ⟨⟨hxX, hxu, ?_⟩, ?_, ?_, ?_⟩
      · show lowR x = δ
        unfold lowR
        rw [hγ, val_mkCoord hδ ht, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hδ]
      · show lowQ x = b
        unfold lowQ
        rw [hβ, val_mkCoord hb hj, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hb]
      · show topQ x = j
        unfold topQ
        rw [hβ, val_mkCoord hb hj, Nat.add_mul_div_left _ _ hq,
          Nat.div_eq_of_lt hb, zero_add]
      · show topR x = t
        unfold topR
        rw [hγ, val_mkCoord hδ ht, Nat.add_mul_div_left _ _ hr,
          Nat.div_eq_of_lt hδ, zero_add]
    · rintro ⟨⟨hxX, hxu, hxδ⟩, hxb, hxj, hxt⟩
      refine ⟨hxX, hxu, Prod.ext ?_ ?_⟩
      · show x.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2))
        rw [coordQ_eq_cast x, hxb, hxj]
      · show x.2.2 = ((δ + r * t : ℕ) : ZMod (r ^ 2))
        rw [coordR_eq_cast x, hxδ, hxt]
  unfold SquareBatch9A.massLowR SquareBatch4B.foldWeight
  simp only [← Finset.sum_div, ← Nat.cast_sum]
  rw [hcount]

/-- **`B` 低质量计数式**（镜像）。 -/
theorem massLowQ_eq_card_div (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (Y : Finset (Sq p q r)) (s b : ℕ)
    (hb : b < q) :
    SquareBatch9A.massLowQ Y s b =
      ((Y.filter fun y => lowP y = s ∧ lowQ y = b).card : ℚ) / p := by
  classical
  have hcount : ∑ j ∈ range q, ∑ c ∈ range r, ∑ t ∈ range r,
        SquareBatch4B.foldCount Y s
          (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) =
      (Y.filter fun y => lowP y = s ∧ lowQ y = b).card := by
    rw [card_eq_sum_card_fiberwise
      (s := Y.filter fun y => lowP y = s ∧ lowQ y = b)
      (t := range q ×ˢ range r ×ˢ range r)
      (f := fun y => (topQ y, lowR y, topR y))
      (fun y _ => mem_product.mpr ⟨mem_range.mpr (topQ_lt hq y),
        mem_product.mpr ⟨mem_range.mpr (lowR_lt hr y),
          mem_range.mpr (topR_lt hr y)⟩⟩), Finset.sum_product]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [Finset.sum_product]
    apply sum_congr rfl
    intro c hc
    rw [mem_range] at hc
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    unfold SquareBatch4B.foldCount
    congr 1
    ext y
    simp only [mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨hyY, hys, hy2⟩
      have hβ : y.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2)) :=
        congrArg Prod.fst hy2
      have hγ : y.2.2 = ((c + r * t : ℕ) : ZMod (r ^ 2)) :=
        congrArg Prod.snd hy2
      refine ⟨⟨hyY, hys, ?_⟩, ?_, ?_, ?_⟩
      · show lowQ y = b
        unfold lowQ
        rw [hβ, val_mkCoord hb hj, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hb]
      · show topQ y = j
        unfold topQ
        rw [hβ, val_mkCoord hb hj, Nat.add_mul_div_left _ _ hq,
          Nat.div_eq_of_lt hb, zero_add]
      · show lowR y = c
        unfold lowR
        rw [hγ, val_mkCoord hc ht, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hc]
      · show topR y = t
        unfold topR
        rw [hγ, val_mkCoord hc ht, Nat.add_mul_div_left _ _ hr,
          Nat.div_eq_of_lt hc, zero_add]
    · rintro ⟨⟨hyY, hys, hyb⟩, hyj, hyc, hyt⟩
      refine ⟨hyY, hys, Prod.ext ?_ ?_⟩
      · show y.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2))
        rw [coordQ_eq_cast y, hyb, hyj]
      · show y.2.2 = ((c + r * t : ℕ) : ZMod (r ^ 2))
        rw [coordR_eq_cast y, hyc, hyt]
  unfold SquareBatch9A.massLowQ SquareBatch4B.foldWeight
  simp only [← Finset.sum_div, ← Nat.cast_sum]
  rw [hcount]

/-- **出现 `(i,b)` 对恰 `p` 个（`X` 侧）**：原签名输入
`massLowR X u δ = q` + 行 block 结构 ⇒ `(u,δ)` 层出现的
`(A 顶 i, B 低 b)` 对恰 `p` 个。 -/
theorem card_presentPairsX_eq (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {X : Finset (Sq p q r)} {u δ : ℕ}
    (hδ : δ < r) (hnR : ¬ PureTopR X)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q, shiftTopQ x j ∈ X)
    (hmass : SquareBatch9A.massLowR X u δ = q) :
    ((range p ×ˢ range q).filter fun ib => ∃ x ∈ X,
      lowP x = u ∧ topP x = ib.1 ∧ lowR x = δ ∧
        lowQ x = ib.2).card = p := by
  classical
  have hcard : (X.filter fun x => lowP x = u ∧
      lowR x = δ).card = p * q := by
    rw [massLowR_eq_card_div hp hq hr X u δ hδ] at hmass
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have h : ((X.filter fun x => lowP x = u ∧
        lowR x = δ).card : ℚ) = p * q := by
      field_simp at hmass
      linarith [hmass]
    exact_mod_cast h
  have hsumrows : ∑ i ∈ range p,
        (X.filter fun x => lowP x = u ∧ topP x = i ∧
          lowR x = δ).card = p * q := by
    rw [← hcard, card_eq_sum_card_fiberwise
      (s := X.filter fun x => lowP x = u ∧ lowR x = δ)
      (t := range p) (f := topP)
      (fun x _ => mem_range.mpr (topP_lt hp x))]
    apply sum_congr rfl
    intro i _
    congr 1
    ext x
    simp only [mem_filter]
    tauto
  have hsumpresent : ∑ i ∈ range p,
        ((range q).filter fun b => ∃ x ∈ X, lowP x = u ∧
          topP x = i ∧ lowR x = δ ∧ lowQ x = b).card =
      ((range p ×ˢ range q).filter fun ib => ∃ x ∈ X,
        lowP x = u ∧ topP x = ib.1 ∧ lowR x = δ ∧
          lowQ x = ib.2).card := by
    rw [card_eq_sum_card_fiberwise
      (s := (range p ×ˢ range q).filter fun ib => ∃ x ∈ X,
        lowP x = u ∧ topP x = ib.1 ∧ lowR x = δ ∧ lowQ x = ib.2)
      (t := range p) (f := Prod.fst)
      (fun ib hib => (mem_product.mp
        (mem_filter.mp hib).1).1)]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    apply card_bij (fun b _ => (i, b))
    · intro b hb
      obtain ⟨hbq, hex⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr hi, hbq⟩, hex⟩, rfl⟩
    · intro b _ b' _ hEq
      exact congrArg Prod.snd hEq
    · intro ib hib
      obtain ⟨hibmem, hfst⟩ := mem_filter.mp hib
      obtain ⟨hibprod, hex⟩ := mem_filter.mp hibmem
      obtain ⟨x, hx, hxu, hxi, hxδ, hxb⟩ := hex
      refine ⟨ib.2, mem_filter.mpr
        ⟨(mem_product.mp hibprod).2, x, hx, hxu, hxi.trans hfst,
          hxδ, hxb⟩, Prod.ext hfst.symm rfl⟩
  have hqmul : q * ((range p ×ˢ range q).filter fun ib =>
        ∃ x ∈ X, lowP x = u ∧ topP x = ib.1 ∧ lowR x = δ ∧
          lowQ x = ib.2).card = q * p := by
    rw [← hsumpresent, Finset.mul_sum, Nat.mul_comm q p,
      ← hsumrows]
    apply sum_congr rfl
    intro i _
    rw [card_rowX_eq hq hnR hshift]
  have := Nat.mul_left_cancel hq hqmul
  omega

/-- **缺行 ⇒ 重行（`X` 侧）**：`massLowR = q` 时若行
`(i₀,δ)` 空，则另一行含 ≥2 条 `B` 线。note-215 §6
谱分离段要排除的正是此重行与缺行并存。 -/
theorem exists_doubled_row_of_missing_rowX (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) {X : Finset (Sq p q r)}
    {u δ i₀ : ℕ} (hδ : δ < r) (hi₀ : i₀ < p)
    (hnR : ¬ PureTopR X)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q, shiftTopQ x j ∈ X)
    (hmass : SquareBatch9A.massLowR X u δ = q)
    (hmissing : ¬ ∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧
      lowR x = δ) :
    ∃ i < p, i ≠ i₀ ∧ 2 ≤ ((range q).filter fun b =>
      ∃ x ∈ X, lowP x = u ∧ topP x = i ∧ lowR x = δ ∧
        lowQ x = b).card := by
  classical
  by_contra hcon
  push Not at hcon
  have hpresent := card_presentPairsX_eq hp hq hr hδ hnR
    hshift hmass
  have hsumpresent : ∑ i ∈ range p,
        ((range q).filter fun b => ∃ x ∈ X, lowP x = u ∧
          topP x = i ∧ lowR x = δ ∧ lowQ x = b).card = p := by
    conv_rhs => rw [← hpresent]
    rw [card_eq_sum_card_fiberwise
      (s := (range p ×ˢ range q).filter fun ib => ∃ x ∈ X,
        lowP x = u ∧ topP x = ib.1 ∧ lowR x = δ ∧ lowQ x = ib.2)
      (t := range p) (f := Prod.fst)
      (fun ib hib => (mem_product.mp (mem_filter.mp hib).1).1)]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    apply card_bij (fun b _ => (i, b))
    · intro b hb
      obtain ⟨hbq, hex⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr hi, hbq⟩, hex⟩, rfl⟩
    · intro b _ b' _ hEq
      exact congrArg Prod.snd hEq
    · intro ib hib
      obtain ⟨hibmem, hfst⟩ := mem_filter.mp hib
      obtain ⟨hibprod, hex⟩ := mem_filter.mp hibmem
      obtain ⟨x, hx, hxu, hxi, hxδ, hxb⟩ := hex
      refine ⟨ib.2, mem_filter.mpr
        ⟨(mem_product.mp hibprod).2, x, hx, hxu, hxi.trans hfst,
          hxδ, hxb⟩, Prod.ext hfst.symm rfl⟩
  have hzero : ((range q).filter fun b => ∃ x ∈ X, lowP x = u ∧
      topP x = i₀ ∧ lowR x = δ ∧ lowQ x = b).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨-, x, hx, hxu, hxi, hxδ, -⟩ := mem_filter.mp hb
    exact hmissing ⟨x, hx, hxu, hxi, hxδ⟩
  have hle : ∑ i ∈ range p,
        ((range q).filter fun b => ∃ x ∈ X, lowP x = u ∧
          topP x = i ∧ lowR x = δ ∧ lowQ x = b).card ≤
      ∑ i ∈ range p, (if i = i₀ then 0 else 1) := by
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    by_cases hii : i = i₀
    · subst hii
      rw [if_pos rfl, hzero]
    · rw [if_neg hii]
      have := hcon i hi hii
      omega
  have hsum1 : ∑ i ∈ range p, (if i = i₀ then (0 : ℕ) else 1) =
      p - 1 := by
    have h1 : ∑ i ∈ range p, (if i = i₀ then (0 : ℕ) else 1) =
        ((range p).filter fun i => i ≠ i₀).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hii : i = i₀ <;> simp [hii]
    rw [h1]
    have h2 : (range p).filter (fun i => i ≠ i₀) =
        range p \ {i₀} := by
      ext i
      simp [and_comm]
    have h3 : {i₀} ∩ range p = {i₀} :=
      singleton_inter_of_mem (mem_range.mpr hi₀)
    rw [h2, card_sdiff, h3, card_range, card_singleton]
  omega

/-- **出现 `(i,c)` 对恰 `p` 个（`Y` 侧镜像）**。 -/
theorem card_presentPairsY_eq (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {Y : Finset (Sq p q r)} {s b : ℕ}
    (hb : b < q) (hnQ : ¬ PureTopQ Y)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r, shiftTopR y t ∈ Y)
    (hmass : SquareBatch9A.massLowQ Y s b = r) :
    ((range p ×ˢ range r).filter fun ic => ∃ y ∈ Y,
      lowP y = s ∧ topP y = ic.1 ∧ lowQ y = b ∧
        lowR y = ic.2).card = p := by
  classical
  have hcard : (Y.filter fun y => lowP y = s ∧
      lowQ y = b).card = p * r := by
    rw [massLowQ_eq_card_div hp hq hr Y s b hb] at hmass
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have h : ((Y.filter fun y => lowP y = s ∧
        lowQ y = b).card : ℚ) = p * r := by
      field_simp at hmass
      linarith [hmass]
    exact_mod_cast h
  have hsumrows : ∑ i ∈ range p,
        (Y.filter fun y => lowP y = s ∧ topP y = i ∧
          lowQ y = b).card = p * r := by
    rw [← hcard, card_eq_sum_card_fiberwise
      (s := Y.filter fun y => lowP y = s ∧ lowQ y = b)
      (t := range p) (f := topP)
      (fun y _ => mem_range.mpr (topP_lt hp y))]
    apply sum_congr rfl
    intro i _
    congr 1
    ext y
    simp only [mem_filter]
    tauto
  have hsumpresent : ∑ i ∈ range p,
        ((range r).filter fun c => ∃ y ∈ Y, lowP y = s ∧
          topP y = i ∧ lowQ y = b ∧ lowR y = c).card =
      ((range p ×ˢ range r).filter fun ic => ∃ y ∈ Y,
        lowP y = s ∧ topP y = ic.1 ∧ lowQ y = b ∧
          lowR y = ic.2).card := by
    rw [card_eq_sum_card_fiberwise
      (s := (range p ×ˢ range r).filter fun ic => ∃ y ∈ Y,
        lowP y = s ∧ topP y = ic.1 ∧ lowQ y = b ∧ lowR y = ic.2)
      (t := range p) (f := Prod.fst)
      (fun ic hic => (mem_product.mp
        (mem_filter.mp hic).1).1)]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    apply card_bij (fun c _ => (i, c))
    · intro c hc
      obtain ⟨hcr, hex⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr hi, hcr⟩, hex⟩, rfl⟩
    · intro c _ c' _ hEq
      exact congrArg Prod.snd hEq
    · intro ic hic
      obtain ⟨hicmem, hfst⟩ := mem_filter.mp hic
      obtain ⟨hicprod, hex⟩ := mem_filter.mp hicmem
      obtain ⟨y, hy, hys, hyi, hyb, hyc⟩ := hex
      refine ⟨ic.2, mem_filter.mpr
        ⟨(mem_product.mp hicprod).2, y, hy, hys, hyi.trans hfst,
          hyb, hyc⟩, Prod.ext hfst.symm rfl⟩
  have hrmul : r * ((range p ×ˢ range r).filter fun ic =>
        ∃ y ∈ Y, lowP y = s ∧ topP y = ic.1 ∧ lowQ y = b ∧
          lowR y = ic.2).card = r * p := by
    rw [← hsumpresent, Finset.mul_sum, Nat.mul_comm r p,
      ← hsumrows]
    apply sum_congr rfl
    intro i _
    rw [card_rowY_eq hr hnQ hshift]
  have := Nat.mul_left_cancel hr hrmul
  omega

/-- **缺行 ⇒ 重行（`Y` 侧镜像）**。 -/
theorem exists_doubled_row_of_missing_rowY (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) {Y : Finset (Sq p q r)}
    {s b i₀ : ℕ} (hb : b < q) (hi₀ : i₀ < p)
    (hnQ : ¬ PureTopQ Y)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r, shiftTopR y t ∈ Y)
    (hmass : SquareBatch9A.massLowQ Y s b = r)
    (hmissing : ¬ ∃ y ∈ Y, lowP y = s ∧ topP y = i₀ ∧
      lowQ y = b) :
    ∃ i < p, i ≠ i₀ ∧ 2 ≤ ((range r).filter fun c =>
      ∃ y ∈ Y, lowP y = s ∧ topP y = i ∧ lowQ y = b ∧
        lowR y = c).card := by
  classical
  by_contra hcon
  push Not at hcon
  have hpresent := card_presentPairsY_eq hp hq hr hb hnQ
    hshift hmass
  have hsumpresent : ∑ i ∈ range p,
        ((range r).filter fun c => ∃ y ∈ Y, lowP y = s ∧
          topP y = i ∧ lowQ y = b ∧ lowR y = c).card = p := by
    conv_rhs => rw [← hpresent]
    rw [card_eq_sum_card_fiberwise
      (s := (range p ×ˢ range r).filter fun ic => ∃ y ∈ Y,
        lowP y = s ∧ topP y = ic.1 ∧ lowQ y = b ∧ lowR y = ic.2)
      (t := range p) (f := Prod.fst)
      (fun ic hic => (mem_product.mp (mem_filter.mp hic).1).1)]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    apply card_bij (fun c _ => (i, c))
    · intro c hc
      obtain ⟨hcr, hex⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr hi, hcr⟩, hex⟩, rfl⟩
    · intro c _ c' _ hEq
      exact congrArg Prod.snd hEq
    · intro ic hic
      obtain ⟨hicmem, hfst⟩ := mem_filter.mp hic
      obtain ⟨hicprod, hex⟩ := mem_filter.mp hicmem
      obtain ⟨y, hy, hys, hyi, hyb, hyc⟩ := hex
      refine ⟨ic.2, mem_filter.mpr
        ⟨(mem_product.mp hicprod).2, y, hy, hys, hyi.trans hfst,
          hyb, hyc⟩, Prod.ext hfst.symm rfl⟩
  have hzero : ((range r).filter fun c => ∃ y ∈ Y, lowP y = s ∧
      topP y = i₀ ∧ lowQ y = b ∧ lowR y = c).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro c hc
    obtain ⟨-, y, hy, hys, hyi, hyb, -⟩ := mem_filter.mp hc
    exact hmissing ⟨y, hy, hys, hyi, hyb⟩
  have hle : ∑ i ∈ range p,
        ((range r).filter fun c => ∃ y ∈ Y, lowP y = s ∧
          topP y = i ∧ lowQ y = b ∧ lowR y = c).card ≤
      ∑ i ∈ range p, (if i = i₀ then 0 else 1) := by
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    by_cases hii : i = i₀
    · subst hii
      rw [if_pos rfl, hzero]
    · rw [if_neg hii]
      have := hcon i hi hii
      omega
  have hsum1 : ∑ i ∈ range p, (if i = i₀ then (0 : ℕ) else 1) =
      p - 1 := by
    have h1 : ∑ i ∈ range p, (if i = i₀ then (0 : ℕ) else 1) =
        ((range p).filter fun i => i ≠ i₀).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hii : i = i₀ <;> simp [hii]
    rw [h1]
    have h2 : (range p).filter (fun i => i ≠ i₀) =
        range p \ {i₀} := by
      ext i
      simp [and_comm]
    have h3 : {i₀} ∩ range p = {i₀} :=
      singleton_inter_of_mem (mem_range.mpr hi₀)
    rw [h2, card_sdiff, h3, card_range, card_singleton]
  omega

/-! ## 3. 原签名接回正向供给路由（真消费 53A/53B） -/

/-- **错误一元硬核已证**（12A 本体 + 10A/9A 缩减真调用）。 -/
theorem wrongUnaryHard215_proved54 :
    SquareBatch8A.WrongUnaryHard215 :=
  SquareBatch9A.wrongUnaryHard215_of_ordinary
    (SquareBatch10A.wrongUnaryOrdinary215_of_lambda
      SquareBatch12A.wrongUnaryLambda215_proved)

/-- **S3 unitless row ⇒ 图册全局化核**（S3 等价 + 10A/9A
缩减真调用；原签名不改）。 -/
theorem graphUnitlessAtlas215_of_unitlessRow54
    (hcore : ParallelS3.GraphAtlasUnitlessRow11) :
    SquareBatch8A.GraphUnitlessAtlas215 :=
  SquareBatch9A.graphUnitlessAtlas215_of_hard
    (SquareBatch10A.graphAtlasHard215_of_rankOne
      (ParallelS3.graphAtlasRankOne215_of_unitlessRow hcore))

/-- **AtlasCrossPeriodRow11 ⇒ 交叉周期核**（11A/10A/9A
缩减真调用；原签名不改）。 -/
theorem atlasCrossPeriodCore215_of_row11_54
    (hcore : SquareBatch11A.AtlasCrossPeriodRow11) :
    SquareBatch8A.AtlasCrossPeriodCore215 :=
  SquareBatch9A.atlasCrossPeriodCore215_of_hard
    (SquareBatch10A.atlasCrossPeriodHard215_of_row
      (SquareBatch11A.atlasCrossPeriodRow215_of_11 hcore))

/-- **两行原签名 ⇒ 215 图册供给**（8A 三核合流真调用）。 -/
theorem atlasSupply215_of_rows54
    (hS3 : ParallelS3.GraphAtlasUnitlessRow11)
    (hCross : SquareBatch11A.AtlasCrossPeriodRow11) :
    SquareBatch5A.AtlasSupply215 :=
  SquareBatch8A.atlasSupply215_of_cores8
    wrongUnaryHard215_proved54
    (graphUnitlessAtlas215_of_unitlessRow54 hS3)
    (atlasCrossPeriodCore215_of_row11_54 hCross)

/-- **两行原签名 ⇒ 215 楔核心**（5A 图册打包真调用）。 -/
theorem wedgeCore215_of_rows54
    (hS3 : ParallelS3.GraphAtlasUnitlessRow11)
    (hCross : SquareBatch11A.AtlasCrossPeriodRow11) :
    SquareBatch4B.WedgeCore215 :=
  SquareBatch5A.wedgeCore215_of_atlasSupply
    (atlasSupply215_of_rows54 hS3 hCross)

/-- **两行原签名 + 周期出口 ⇒ 215 交叉楔原命题**
（4B 分工 + 7A 锚支真调用）。 -/
theorem crossedWedge215_of_rows54
    (hS3 : ParallelS3.GraphAtlasUnitlessRow11)
    (hCross : SquareBatch11A.AtlasCrossPeriodRow11)
    (hexit : SquareBatch5A.PeriodWedgeExit215) :
    SquareBatch2A.CrossedWedge215 :=
  SquareBatch4B.crossedWedge215_of_core_anchor
    (wedgeCore215_of_rows54 hS3 hCross)
    (SquareBatch7A.wedgeAnchor215_of_periodExit hexit)

/-- **216 开关核心无条件成立**（53A
`switchPeriodSmall11_proved53A` 经 11A→10A→9A→8A
缩减链真调用；S4 不重做）。 -/
theorem switchCore216_proved54 : SquareBatch4B.SwitchCore216 :=
  SquareBatch8A.switchCore216_of_noLineCore
    (SquareBatch9A.switchPeriodNoLineCore216_of_false
      (SquareBatch10A.switchPeriodFalse216_of_small
        (SquareBatch11A.switchPeriodSmall216_of_11
          SquareBatch53A.switchPeriodSmall11_proved53A)))

/-- **两行原签名 + 周期出口 ⇒ 216 开关约化原命题**
（4B 缩减真调用，开关核心已由 53A 核销）。 -/
theorem switchReduction216_of_rows54
    (hS3 : ParallelS3.GraphAtlasUnitlessRow11)
    (hCross : SquareBatch11A.AtlasCrossPeriodRow11)
    (hexit : SquareBatch5A.PeriodWedgeExit215) :
    SquareBatch3A.SwitchReduction216 :=
  SquareBatch4B.switchReduction216_of_wedge_core
    (crossedWedge215_of_rows54 hS3 hCross hexit)
    switchCore216_proved54

/-- **bothFull 字段形状**：两行原签名 + 周期出口两供给
⇒ `ForwardSupplies'.bothFull` 的逐 `(p,q,r)` 形状
（3A 路由组装真调用）。剩余输入恰为两行本体与周期
出口共用补集族，不标顶层过 Lean。 -/
theorem bothFullField_of_rows54
    (hS3 : ParallelS3.GraphAtlasUnitlessRow11)
    (hCross : SquareBatch11A.AtlasCrossPeriodRow11)
    (hexit : SquareBatch5A.PeriodWedgeExit215)
    (hperiod : SquareBatch3A.PeriodExit216)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  SquareBatch3A.bothFull_of_blockers
    (crossedWedge215_of_rows54 hS3 hCross hexit)
    (switchReduction216_of_rows54 hS3 hCross hexit)
    hperiod hp hq hr hpq hpr hqr

/-- **exactlyOne 缩减供给组装**：`residual218` 字段由
53B 已核 `residual218Supply53_2B` 真填，其余四字段
（周期商补集、219/220/221 本体）原样保留为输入。 -/
theorem exactlyOneSupplies'_of_remaining54
    (hperiodCarry :
      ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
        p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
        ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
        FullPrimPair X → FullLowStar Y → PureTopP X →
        PeriodP X →
        ∃ C' D' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)),
          SquareMissing.TilesWith (X.image quotP) D' ∧
          SquareBatch2A.CommonResetComplement Y C')
    (h219 : SquareBatch2B.PureFreeCenterlessSupply)
    (h220 : SquareBatch2B.PureFreeResidualSupply)
    (h221 : SquareBatch2B.PureFreePeeledSupply) :
    SquareBatch4A.ExactlyOneSupplies' where
  residual218 := SquareBatch53B.residual218Supply53_2B
  periodCarry := hperiodCarry
  pureFreeCenterless := h219
  pureFreeResidual := h220
  pureFreePeeled := h221

/-! ## 4. 真调用例（含 2，真实格模型） -/

/-- 例（含 `p = 2`，`Sq 2 3 5`）：单条 `B` 线
（`mkTop 0 1 2 1 0 3` 的 `B` 顶轨道）行 `(1,2)` 基数
经 `card_rowX_eq` 真调用得 `3`（出现 `B` 低标签恰
`{1}`）。 -/
theorem example_card_rowX_line_235 :
    (((range 3).image (shiftTopQ
        (mkTop (p := 2) (q := 3) (r := 5) 0 1 2 1 0 3))).filter
      fun x => lowP x = 0 ∧ topP x = 1 ∧ lowR x = 2).card = 3 := by
  classical
  set x₀ := mkTop (p := 2) (q := 3) (r := 5) 0 1 2 1 0 3 with hx₀
  have hx₀lowP : lowP x₀ = 0 :=
    lowP_mkTop (by norm_num) (by norm_num) 1 2 0 3
  have hx₀topP : topP x₀ = 1 :=
    topP_mkTop (by norm_num) (by norm_num) 1 2 0 3
  have hx₀lowQ : lowQ x₀ = 1 :=
    lowQ_mkTop (by norm_num) (by norm_num) 0 2 1 3
  have hx₀lowR : lowR x₀ = 2 :=
    lowR_mkTop (by norm_num) (by norm_num) 0 1 1 0
  have hnR : ¬ PureTopR ((range 3).image (shiftTopQ x₀)) := by
    rintro ⟨x, hx, x', hx', -, -, -, hne⟩
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    obtain ⟨j', -, rfl⟩ := mem_image.mp hx'
    exact hne rfl
  have hshift : ∀ x ∈ (range 3).image (shiftTopQ x₀),
      lowP x = 0 → ∀ j < 3, shiftTopQ x j ∈
        (range 3).image (shiftTopQ x₀) := by
    intro x hx _ j hj
    obtain ⟨j₀, hj₀, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hj₀
    refine mem_image.mpr ⟨j, mem_range.mpr hj, ?_⟩
    exact (SquareBatch11A.shiftTopQ_shiftTopQ (by norm_num) x₀
      hj₀ hj).symm
  rw [card_rowX_eq (by norm_num) hnR hshift]
  have hpresent : ((range 3).filter fun b =>
        ∃ x ∈ (range 3).image (shiftTopQ x₀), lowP x = 0 ∧
          topP x = 1 ∧ lowR x = 2 ∧ lowQ x = b) = {1} := by
    ext b
    constructor
    · intro hb
      obtain ⟨-, x, hx, -, -, -, hxb⟩ := mem_filter.mp hb
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      rw [mem_range] at hj
      rw [lowQ_shiftTopQ (by norm_num) x₀ hj, hx₀lowQ] at hxb
      simp [hxb]
    · intro hb
      simp only [mem_singleton] at hb
      subst hb
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by norm_num), x₀, ?_, hx₀lowP,
        hx₀topP, hx₀lowR, hx₀lowQ⟩
      exact mem_image.mpr ⟨topQ x₀,
        mem_range.mpr (topQ_lt (by norm_num) x₀),
        shiftTopQ_self x₀⟩
  rw [hpresent]
  norm_num

/-- 例（含 `r = 2`，`Sq 3 5 2`）：单条 `C` 线行 `(1,2)`
基数经 `card_rowY_eq` 真调用得 `2`。 -/
theorem example_card_rowY_line_352 :
    (((range 2).image (shiftTopR
        (mkTop (p := 3) (q := 5) (r := 2) 0 2 1 1 3 0))).filter
      fun y => lowP y = 0 ∧ topP y = 1 ∧ lowQ y = 2).card = 2 := by
  classical
  set y₀ := mkTop (p := 3) (q := 5) (r := 2) 0 2 1 1 3 0 with hy₀
  have hy₀lowP : lowP y₀ = 0 :=
    lowP_mkTop (by norm_num) (by norm_num) 2 1 3 0
  have hy₀topP : topP y₀ = 1 :=
    topP_mkTop (by norm_num) (by norm_num) 2 1 3 0
  have hy₀lowQ : lowQ y₀ = 2 :=
    lowQ_mkTop (by norm_num) (by norm_num) 0 1 1 0
  have hy₀lowR : lowR y₀ = 1 :=
    lowR_mkTop (by norm_num) (by norm_num) 0 2 1 3
  have hnQ : ¬ PureTopQ ((range 2).image (shiftTopR y₀)) := by
    rintro ⟨y, hy, y', hy', -, -, -, hne⟩
    obtain ⟨t, -, rfl⟩ := mem_image.mp hy
    obtain ⟨t', -, rfl⟩ := mem_image.mp hy'
    exact hne rfl
  have hshift : ∀ y ∈ (range 2).image (shiftTopR y₀),
      lowP y = 0 → ∀ t < 2, shiftTopR y t ∈
        (range 2).image (shiftTopR y₀) := by
    intro y hy _ t ht
    obtain ⟨t₀, ht₀, rfl⟩ := mem_image.mp hy
    rw [mem_range] at ht₀
    refine mem_image.mpr ⟨t, mem_range.mpr ht, ?_⟩
    exact (SquareBatch11A.shiftTopR_shiftTopR (by norm_num) y₀
      ht₀ ht).symm
  rw [card_rowY_eq (by norm_num) hnQ hshift]
  have hpresent : ((range 2).filter fun c =>
        ∃ y ∈ (range 2).image (shiftTopR y₀), lowP y = 0 ∧
          topP y = 1 ∧ lowQ y = 2 ∧ lowR y = c) = {1} := by
    ext c
    constructor
    · intro hc
      obtain ⟨-, y, hy, -, -, -, hyc⟩ := mem_filter.mp hc
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      rw [mem_range] at ht
      rw [lowR_shiftTopR (by norm_num) y₀ ht, hy₀lowR] at hyc
      simp [hyc]
    · intro hc
      simp only [mem_singleton] at hc
      subst hc
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by norm_num), y₀, ?_, hy₀lowP,
        hy₀topP, hy₀lowQ, hy₀lowR⟩
      exact mem_image.mpr ⟨topR y₀,
        mem_range.mpr (topR_lt (by norm_num) y₀),
        shiftTopR_self y₀⟩
  rw [hpresent]
  norm_num

#check @topR_eq_of_shiftQ_closed
#check @card_rowX_eq
#check @topQ_eq_of_shiftR_closed
#check @card_rowY_eq
#check @massLowR_eq_card_div
#check @massLowQ_eq_card_div
#check @card_presentPairsX_eq
#check @exists_doubled_row_of_missing_rowX
#check @card_presentPairsY_eq
#check @exists_doubled_row_of_missing_rowY
#check @wrongUnaryHard215_proved54
#check @graphUnitlessAtlas215_of_unitlessRow54
#check @atlasCrossPeriodCore215_of_row11_54
#check @atlasSupply215_of_rows54
#check @wedgeCore215_of_rows54
#check @crossedWedge215_of_rows54
#check @switchCore216_proved54
#check @switchReduction216_of_rows54
#check @bothFullField_of_rows54
#check @exactlyOneSupplies'_of_remaining54
#check @example_card_rowX_line_235
#check @example_card_rowY_line_352

#print axioms topR_eq_of_shiftQ_closed
#print axioms card_rowX_eq
#print axioms topQ_eq_of_shiftR_closed
#print axioms card_rowY_eq
#print axioms massLowR_eq_card_div
#print axioms massLowQ_eq_card_div
#print axioms card_presentPairsX_eq
#print axioms exists_doubled_row_of_missing_rowX
#print axioms card_presentPairsY_eq
#print axioms exists_doubled_row_of_missing_rowY
#print axioms wrongUnaryHard215_proved54
#print axioms graphUnitlessAtlas215_of_unitlessRow54
#print axioms atlasCrossPeriodCore215_of_row11_54
#print axioms atlasSupply215_of_rows54
#print axioms wedgeCore215_of_rows54
#print axioms crossedWedge215_of_rows54
#print axioms switchCore216_proved54
#print axioms switchReduction216_of_rows54
#print axioms bothFullField_of_rows54
#print axioms exactlyOneSupplies'_of_remaining54
#print axioms example_card_rowX_line_235
#print axioms example_card_rowY_line_352

end PaqBRC.SquareBatch54A
