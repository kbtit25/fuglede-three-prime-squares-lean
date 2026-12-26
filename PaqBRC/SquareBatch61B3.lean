module

public import PaqBRC.SquareBatch60B3
public import PaqBRC.SquareBatch54B

@[expose] public section

/-!
# 三平方 batch61 项 61B3：note-220 五案 selected 比较供给

派单：batch61 61B3/61B4 节（只做 note-220），基线 batch60
`b9e3e17`，原签名见 `coordination/BATCH51_NOTE222_MAP.md` §4：
220 五核心 `TilesOfBigCube22011`、`TilesOfSqDvd22011`、
`BinaryComparator22011`、`GridTiles220InjectiveSmallCore11`、
`GridTiles220NonInjectiveSmallCore11`（均 `SquareBatch11C`
原签名，本文件不改签名/定义、不新造 supply Prop）。

60B3 的 `mate_capacity` / `pair_dichotomy_center` 是接收器：
后者吃 selected 比较（常顶 pair `c,m`、外点 `x` 低常顶轴异时
横向臂入口相等）。53B/54B 的 selected 原签名要求中心空。
本批把 selected 机制推广到中心为正，结论是精确的二分：

## 本批实际结果

1. **中心修正版系数分离 / 一顶版**（`separation_center`、
   `one_top_center`）：53B peel 论证的中心为正版。原始方程
   `rowP + rowQ + |X|·entry_center = 0`；中心入口只含常顶轴
   的根（`center_entry_mem`），故相对分圆 peel 照常成立，
   两横向臂系数仍平坦。中心空是 `entry_center = 0` 的特例。
2. **selected 的无条件成立域**（`selected_center_of_top_ne`）：
   外点顶位在任一横向轴上异于 pair 两点时，selected 入口
   相等无条件成立（中心任意）。障碍恰为「两横向轴顶位都
   落在 pair 顶位集内」（等顶或交叉顶）。
3. **障碍案精确修正公式**（`selected_center_obstacle`）：
   障碍案中入口差与中心入口成正比，比例系数为
   `±pq/(p−q)`（等顶）或 `±pq/(p+q−pq)`（交叉顶）；
   两系数分母在不同素数下非零。故障碍案 selected 成立
   ⟺ 中心入口为零（`selected_center_obstacle_iff`）。
   即 60B3 接收器所缺的 selected 在一般中心为正时**不成立**，
   缺失项被精确锁定为中心 Fourier 系数
   `entry X (centerCube Y) x c`（低常顶轴差非零、其余低位同）
   的消失；note-220 纸稿 §1 用 generic 孔洞导出网格恒定、
   不走 selected，此消失不在纸稿供给内（见文末残余）。
4. **selected 真供给（消失域）+ 二分/容量消费**
   （`selected_center_of_entry_eq_zero`、
   `pair_dichotomy_topR_center`、`pair_dichotomy_topQ_center`）：
   中心入口消失时 selected 全域成立，经 swap23 搬运到
   常顶 Q 方向（220 单射层网格方向），消费 60B3
   `pair_dichotomy_center`（及 topR 实例化）与
   `mate_capacity_topR/Q_const`：一横向臂在 pair 差向量上
   恒等、有效臂比值 `≥ 1/2`、常顶臂与中心比值严格
   `< 1/2`、容量不等式。无障碍外点域亦有无条件版
   （`pair_dichotomy_topR_no_obstacle`）。

## 精确残余（逐案，不冒充核销）

* 五核心本体均未闭合。selected 路线的最小真障碍：
  障碍顶位外点存在且中心入口
  `entry X (centerCube Y) x c ≠ 0` 时 selected 字面为假
  （本文件公式），故 `pair_dichotomy_center` 不能无条件
  喂入；须先证中心入口消失（残余 `R` 的 `topMoment = 0`
  与线并 `L` 不蕴含之），或改走 note-220 §§1–4 的
  generic 孔洞网格 / product 图 / shear 本体。
* `TilesOfBigCube22011`：大立方平面 pair 的二分在消失域/
  无障碍域可用（本文件）；缺 product/shear 铺砌本体。
* `TilesOfSqDvd22011`：缺 §5 特征二入射 + shear，未碰。
* `BinaryComparator22011`：`q = 2` 时横向顶位只有两值，
  外点必落障碍域，selected ⟺ 中心入口消失，障碍最尖锐；
  缺二元孔洞比较本体（即该消失或 §5 shear）。
* `GridTiles220InjectiveSmallCore11`：常顶 Q 二分已接
  （消失域）；`k ≥ 3` 时 `hmate`（立方恰 pair）不成立，
  缺 `k ≥ 2` product/shear 本体与中心消失。
* `GridTiles220NonInjectiveSmallCore11`：无恒定顶层，
  缺 §1 网格导出本体。

顶层正反仍条件，不标三平方过 Lean。
-/

namespace PaqBRC.SquareBatch61B3

open Finset PaqBRC.SquareBranches
open PaqBRC.SquareBatch2B (proj ind)
open PaqBRC.SquareBatch58B2 (entry)
open PaqBRC.SquareBatch59B2 (pairVec)
open PaqBRC.Wave52TerraB219Inactive (cP cQ)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 原始系数图册（53B chart/peel 的中心为正版） -/

private noncomputable def ζ (n : ℕ) [NeZero n] : ℂ :=
  ZMod.stdAddChar (1 : ZMod n)

private noncomputable def row (n : ℕ) [NeZero n] (s : ℕ)
    (F : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range n, (ζ n ^ s) ^ i * F i

private theorem sub_cast_top {n a b l : ℕ} [NeZero n]
    (_hn : 0 < n) (ha : a < n) (hb : b < n) :
    ∃ s < n, (s = 0 ↔ a = b) ∧
      (((l + n * a : ℕ) : ZMod (n ^ 2)) -
        ((l + n * b : ℕ) : ZMod (n ^ 2))) =
        ((n * s : ℕ) : ZMod (n ^ 2)) := by
  have hz : (n : ZMod (n ^ 2)) * n = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  by_cases h : b ≤ a
  · refine ⟨a - b, by omega, by omega, ?_⟩
    have he : ((a - b : ℕ) : ZMod (n ^ 2)) =
        (a : ZMod (n ^ 2)) - b := Nat.cast_sub h
    push_cast
    rw [he]
    ring
  · refine ⟨a + n - b, by omega, by omega, ?_⟩
    have he : ((a + n - b : ℕ) : ZMod (n ^ 2)) =
        (a : ZMod (n ^ 2)) + n - b := by
      rw [Nat.cast_sub (by omega : b ≤ a + n), Nat.cast_add]
    push_cast
    rw [he, mul_sub, mul_add, hz, add_zero]
    ring

private theorem cP_zero (Y : Finset (Sq p q r)) (x z : Sq p q r) :
    cP Y x z 0 = 0 := by
  apply Finset.sum_eq_zero
  intro y hy
  rcases (mem_filter.mp hy) with ⟨ha, hi⟩
  exact False.elim ((mem_filter.mp ha).2.2.2 hi)

private theorem cQ_zero (Y : Finset (Sq p q r)) (x z : Sq p q r) :
    cQ Y x z 0 = 0 := by
  apply Finset.sum_eq_zero
  intro y hy
  rcases (mem_filter.mp hy) with ⟨ha, hi⟩
  exact False.elim ((mem_filter.mp ha).2.2.2 hi)

/-- P 臂入口图册：低 P/Q 同的比较上入口是原始系数行。 -/
private theorem chartP {X Y : Finset (Sq p q r)} {x z : Sq p q r}
    (hz : z ∈ X) (hp : p.Prime) {s t : ℕ}
    (hP : x.1 - z.1 = ((p * s : ℕ) : ZMod (p ^ 2)))
    (hQ : x.2.1 - z.2.1 = ((q * t : ℕ) : ZMod (q ^ 2))) :
    entry X (armP Y) x z = (X.card : ℂ)⁻¹ * row p s (cP Y x z) := by
  classical
  unfold entry proj
  congr 1
  have hphase (y : Sq p q r) (hy : y ∈ armP Y) :
      productChar x y * star (productChar z y) =
        (ζ p ^ s) ^ lowP y *
          ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) := by
    rw [mul_comm, star_productChar_mul]
    have hyq := (Finset.mem_filter.mp hy).2.1
    unfold productChar
    change ZMod.stdAddChar ((x.1 - z.1) * y.1) *
        ZMod.stdAddChar ((x.2.1 - z.2.1) * y.2.1) *
        ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) = _
    rw [hP, hQ, stdAddChar_top_mul, stdAddChar_top_mul]
    change ζ p ^ (s * lowP y) * ζ q ^ (t * lowQ y) * _ = _
    simp [hyq, pow_mul]
  rw [Finset.sum_congr rfl (fun y hy => by
    rw [SquareBatch2B.ind_sum (Finset.singleton_subset_iff.mpr hz),
      Finset.sum_singleton, hphase y hy])]
  unfold row cP
  rw [← sum_fiberwise_of_maps_to (s := armP Y) (t := range p)
    (g := lowP)
    (f := fun y => (ζ p ^ s) ^ lowP y *
      ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2))
    (fun y _ => mem_range.mpr (lowP_lt hp.pos y))]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2])

/-- Q 臂入口图册。 -/
private theorem chartQ {X Y : Finset (Sq p q r)} {x z : Sq p q r}
    (hz : z ∈ X) (hq : q.Prime) {s t : ℕ}
    (hP : x.1 - z.1 = ((p * s : ℕ) : ZMod (p ^ 2)))
    (hQ : x.2.1 - z.2.1 = ((q * t : ℕ) : ZMod (q ^ 2))) :
    entry X (armQ Y) x z = (X.card : ℂ)⁻¹ * row q t (cQ Y x z) := by
  classical
  unfold entry proj
  congr 1
  have hphase (y : Sq p q r) (hy : y ∈ armQ Y) :
      productChar x y * star (productChar z y) =
        (ζ q ^ t) ^ lowQ y *
          ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) := by
    rw [mul_comm, star_productChar_mul]
    have hyp := (Finset.mem_filter.mp hy).2.1
    unfold productChar
    change ZMod.stdAddChar ((x.1 - z.1) * y.1) *
        ZMod.stdAddChar ((x.2.1 - z.2.1) * y.2.1) *
        ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) = _
    rw [hP, hQ, stdAddChar_top_mul, stdAddChar_top_mul]
    change ζ p ^ (s * lowP y) * ζ q ^ (t * lowQ y) * _ = _
    simp [hyp, pow_mul]
  rw [Finset.sum_congr rfl (fun y hy => by
    rw [SquareBatch2B.ind_sum (Finset.singleton_subset_iff.mpr hz),
      Finset.sum_singleton, hphase y hy])]
  unfold row cQ
  rw [← sum_fiberwise_of_maps_to (s := armQ Y) (t := range q)
    (g := lowQ)
    (f := fun y => (ζ q ^ t) ^ lowQ y *
      ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2))
    (fun y _ => mem_range.mpr (lowQ_lt hq.pos y))]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2])

/-- 相对分圆 peel（53B 同形）：行方程 + 互素域成员 ⇒ 系数平坦。 -/
private theorem peel {n H : ℕ} [NeZero n] [NeZero H]
    (hn : n.Prime) (hc : n.Coprime H) (s : ℕ) (hs : ¬ n ∣ s)
    (F : ℕ → ℂ) (F0 : F 0 = 0) (v : ℂ)
    (hm : ∀ i < n, F i ∈ IntermediateField.adjoin ℚ
      ({ζ H} : Set ℂ))
    (hv : v ∈ IntermediateField.adjoin ℚ ({ζ H} : Set ℂ))
    (he : row n s F + v = 0) :
    ∀ {i}, i < n → i ≠ 0 → F i = v := by
  let G : ℕ → ℂ := fun i => if i = 0 then v else F i
  have hz : row n s G = 0 := by
    unfold row at *
    have ht (i : ℕ) : (ζ n ^ s) ^ i * G i =
        (ζ n ^ s) ^ i * F i + if i = 0 then v else 0 := by
      by_cases hi : i = 0 <;> simp [G, hi, F0]
    rw [sum_congr rfl (fun i _ => ht i), sum_add_distrib,
      Finset.sum_ite_eq']
    simp [hn.pos, he]
  have hG (i : ℕ) (hi : i < n) :
      G i ∈ IntermediateField.adjoin ℚ ({ζ H} : Set ℂ) := by
    by_cases ha : i = 0 <;> simp [G, ha, hv, hm i hi]
  intro i hi he'
  have hh := coeff_eq_of_prime_sum hn hc G hG s hs hz hi hn.pos
  simpa [G, he'] using hh

private theorem flat_row {n : ℕ} [NeZero n] (hn : n.Prime)
    {s : ℕ} (hs : s < n) {F : ℕ → ℂ} {a : ℂ} (h0 : F 0 = 0)
    (hF : ∀ i < n, i ≠ 0 → F i = a) :
    row n s F = (if s = 0 then (n : ℂ) - 1 else -1) * a := by
  classical
  have h₁ : row n s F = (∑ i ∈ range n, (ζ n ^ s) ^ i) * a - a := by
    unfold row
    rw [Finset.sum_mul]
    have ht (i : ℕ) (hi : i ∈ range n) :
        (ζ n ^ s) ^ i * F i + (if i = 0 then a else 0) =
          (ζ n ^ s) ^ i * a := by
      by_cases h : i = 0
      · simp [h, h0]
      · simp [h, hF i (mem_range.mp hi) h]
    have h := sum_congr rfl ht
    rw [sum_add_distrib, Finset.sum_ite_eq'] at h
    simp only [mem_range.mpr hn.pos, ite_true] at h
    linear_combination h
  rw [h₁]
  split_ifs with h
  · subst s
    simp
    ring
  · have hp : IsPrimitiveRoot (ζ n ^ s) n :=
      (CoarseChar.prim n).pow_of_coprime s
        ((hn.coprime_iff_not_dvd.mpr
          (fun hd => h (Nat.eq_zero_of_dvd_of_lt hd hs))).symm)
    rw [hp.geom_sum_eq_zero hn.one_lt]
    ring

/-- 中心入口在同低位第二端点上相等（中心行常数 + Hermitian）。
这是中心修正项对 pair 两点相同的来源。 -/
theorem center_entry_eq_of_low_eq {X Y : Finset (Sq p q r)}
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (h1 : lowP u = lowP v) (h2 : lowQ u = lowQ v)
    (h3 : lowR u = lowR v) :
    entry X (centerCube Y) x u = entry X (centerCube Y) x v := by
  have hrow : entry X (centerCube Y) u x =
      entry X (centerCube Y) v x :=
    SquareBatch11C.proj_center_eq_of_low_eq (ind {x}) h1 h2 h3
  have e1 : star (entry X (centerCube Y) x u) =
      entry X (centerCube Y) u x :=
    SquareBatch58B2.entry_hermitian hx hu
  have e2 : star (entry X (centerCube Y) x v) =
      entry X (centerCube Y) v x :=
    SquareBatch58B2.entry_hermitian hx hv
  rw [hrow] at e1
  have hstar := congrArg star (e1.trans e2.symm)
  simpa using hstar

/-- 中心入口的域成员：低 P/Q 同的比较上中心相位只含 R 轴根，
故 `|X|·entry_center ∈ ℚ(ζ_{r²})`（peel 互素性的来源）。 -/
theorem center_entry_mem {X Y : Finset (Sq p q r)}
    {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) {H : ℕ}
    [NeZero H] (hd : r ^ 2 ∣ H) :
    (X.card : ℂ) * entry X (centerCube Y) x z ∈
      IntermediateField.adjoin ℚ ({ζ H} : Set ℂ) := by
  classical
  obtain ⟨s, -, -, hsp⟩ := sub_cast_top (n := p) (l := lowP z)
    (Nat.pos_of_neZero p) (topP_lt (Nat.pos_of_neZero p) x)
    (topP_lt (Nat.pos_of_neZero p) z)
  obtain ⟨t, -, -, htq⟩ := sub_cast_top (n := q) (l := lowQ z)
    (Nat.pos_of_neZero q) (topQ_lt (Nat.pos_of_neZero q) x)
    (topQ_lt (Nat.pos_of_neZero q) z)
  have pstep : x.1 - z.1 = ((p * s : ℕ) : ZMod (p ^ 2)) := by
    rw [coordP_eq_cast x, coordP_eq_cast z, hP]; exact hsp
  have qstep : x.2.1 - z.2.1 = ((q * t : ℕ) : ZMod (q ^ 2)) := by
    rw [coordQ_eq_cast x, coordQ_eq_cast z, hQ]; exact htq
  rw [SquareBatch58B2.entry_formula hz, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast
      (Finset.card_pos.mpr ⟨z, hz⟩).ne' : (X.card : ℂ) ≠ 0),
    one_mul]
  apply sum_mem
  intro y hy
  obtain ⟨-, hyP, hyQ, -⟩ := mem_filter.mp hy
  have hterm : productChar x y * star (productChar z y) =
      ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) := by
    rw [mul_comm, star_productChar_mul]
    unfold productChar
    change ZMod.stdAddChar ((x.1 - z.1) * y.1) *
        ZMod.stdAddChar ((x.2.1 - z.2.1) * y.2.1) *
        ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) = _
    rw [pstep, qstep, stdAddChar_top_mul, stdAddChar_top_mul]
    change ζ p ^ (s * lowP y) * ζ q ^ (t * lowQ y) * _ = _
    simp [hyP, hyQ]
  rw [hterm]
  exact CoarseChar.memField hd _

/-! ## 2. 中心修正版分离与一顶版 -/

private theorem actual_chart {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) :
    ∃ s < p, ∃ t < q,
      (s = 0 ↔ topP x = topP z) ∧ (t = 0 ↔ topQ x = topQ z) ∧
      entry X (armP Y) x z = (X.card : ℂ)⁻¹ * row p s (cP Y x z) ∧
      entry X (armQ Y) x z = (X.card : ℂ)⁻¹ * row q t (cQ Y x z) := by
  obtain ⟨s, hs, hs0, hsp⟩ := sub_cast_top (n := p) (l := lowP z)
    hp.pos (topP_lt hp.pos x) (topP_lt hp.pos z)
  obtain ⟨t, ht, ht0, htq⟩ := sub_cast_top (n := q) (l := lowQ z)
    hq.pos (topQ_lt hq.pos x) (topQ_lt hq.pos z)
  have pstep : x.1 - z.1 = ((p * s : ℕ) : ZMod (p ^ 2)) := by
    rw [coordP_eq_cast x, coordP_eq_cast z, hP]; exact hsp
  have qstep : x.2.1 - z.2.1 = ((q * t : ℕ) : ZMod (q ^ 2)) := by
    rw [coordQ_eq_cast x, coordQ_eq_cast z, hQ]; exact htq
  exact ⟨s, hs, t, ht, hs0, ht0, chartP hz hp pstep qstep,
    chartQ hz hq pstep qstep⟩

/-- 原始方程（中心为正版）：低 P/Q 同、低 R 异的比较上
`rowP + rowQ + |X|·entry_center = 0`。中心空时即 53B 的
`centerless_raw_cancel`。 -/
private theorem raw_equation {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hR : lowR x ≠ lowR z) {A B : ℂ}
    (hA : entry X (armP Y) x z = (X.card : ℂ)⁻¹ * A)
    (hB : entry X (armQ Y) x z = (X.card : ℂ)⁻¹ * B) :
    A + B + (X.card : ℂ) * entry X (centerCube Y) x z = 0 := by
  have hD := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY
  have hR0 : entry X (armR Y) x z = 0 :=
    hD.2.2.2.1 x hx z hz hR
  have hxz : x ≠ z := fun h => hR (congrArg lowR h)
  have hsum := hD.1 (ind {z}) x hx
  have hi : ind {z} x = 0 := by simp [ind, hxz]
  rw [hi] at hsum
  -- hsum : entry center + entry armP + entry armQ + entry armR = 0
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  have hsum' : entry X (centerCube Y) x z +
      entry X (armP Y) x z + entry X (armQ Y) x z = 0 := by
    have h := hsum
    rw [show proj X (armR Y) (ind {z}) x = entry X (armR Y) x z
      from rfl, hR0, add_zero] at h
    exact h
  rw [hA, hB] at hsum'
  have hmul := congrArg (fun t : ℂ => (X.card : ℂ) * t) hsum'
  simp only [mul_add, mul_zero, ← mul_assoc, mul_inv_cancel₀ hN,
    one_mul] at hmul
  linear_combination hmul

/-- **中心修正版系数分离**：两横向顶位都变时两臂原始系数
平坦（中心任意；中心项只含 R 根，peel 互素性不变）。 -/
theorem separation_center {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x ≠ lowR z)
    (htP : topP x ≠ topP z) (htQ : topQ x ≠ topQ z) :
    (∀ i j, i < p → j < p → i ≠ 0 → j ≠ 0 →
      cP Y x z i = cP Y x z j) ∧
    (∀ i j, i < q → j < q → i ≠ 0 → j ≠ 0 →
      cQ Y x z i = cQ Y x z j) := by
  obtain ⟨s, hslt, t, htlt, hs0, ht0, hchartP, hchartQ⟩ :=
    actual_chart hp hq hz hP hQ
  have hsnd : ¬ p ∣ s :=
    fun h => htP (hs0.mp (Nat.eq_zero_of_dvd_of_lt h hslt))
  have htnd : ¬ q ∣ t :=
    fun h => htQ (ht0.mp (Nat.eq_zero_of_dvd_of_lt h htlt))
  have he := raw_equation hp hq hr hpq hpr hqr hs hY hx hz hR
    hchartP hchartQ
  set K : ℂ := (X.card : ℂ) * entry X (centerCube Y) x z with hK
  have hCP (H : ℕ) [NeZero H] (hd : r ^ 2 ∣ H) (i : ℕ) :
      cP Y x z i ∈ IntermediateField.adjoin ℚ
        ({ζ H} : Set ℂ) :=
    sum_mem (fun y _ => CoarseChar.memField hd
      ((x.2.2 - z.2.2) * y.2.2))
  have hCQ (H : ℕ) [NeZero H] (hd : r ^ 2 ∣ H) (i : ℕ) :
      cQ Y x z i ∈ IntermediateField.adjoin ℚ
        ({ζ H} : Set ℂ) :=
    sum_mem (fun y _ => CoarseChar.memField hd
      ((x.2.2 - z.2.2) * y.2.2))
  have hcp : p.Coprime (q * r ^ 2) :=
    (((Nat.coprime_primes hp hq).mpr hpq).mul_right
      (((Nat.coprime_primes hp hr).mpr hpr).pow_right 2))
  have hcq : q.Coprime (p * r ^ 2) :=
    (((Nat.coprime_primes hq hp).mpr hpq.symm).mul_right
      (((Nat.coprime_primes hq hr).mpr hqr).pow_right 2))
  have hKmem (H : ℕ) [NeZero H] (hd : r ^ 2 ∣ H) :
      K ∈ IntermediateField.adjoin ℚ ({ζ H} : Set ℂ) :=
    center_entry_mem hz hP hQ hd
  have hrowQmem : row q t (cQ Y x z) ∈
      IntermediateField.adjoin ℚ ({ζ (q * r ^ 2)} : Set ℂ) := by
    unfold row
    exact sum_mem (fun a _ => mul_mem
      (pow_mem (zeta_pow_mem_adjoin (Nat.dvd_mul_right q (r ^ 2))
        t) a)
      (hCQ _ (Nat.dvd_mul_left (r ^ 2) q) a))
  have hrowPmem : row p s (cP Y x z) ∈
      IntermediateField.adjoin ℚ ({ζ (p * r ^ 2)} : Set ℂ) := by
    unfold row
    exact sum_mem (fun a _ => mul_mem
      (pow_mem (zeta_pow_mem_adjoin (Nat.dvd_mul_right p (r ^ 2))
        s) a)
      (hCP _ (Nat.dvd_mul_left (r ^ 2) p) a))
  have a {i : ℕ} (hi : i < p) (hi0 : i ≠ 0) :
      cP Y x z i = row q t (cQ Y x z) + K :=
    peel hp hcp s hsnd (cP Y x z) (cP_zero Y x z) _
      (fun a _ => hCP _ (Nat.dvd_mul_left (r ^ 2) q) a)
      (add_mem hrowQmem (hKmem _ (Nat.dvd_mul_left (r ^ 2) q)))
      (by linear_combination he) hi hi0
  have b {i : ℕ} (hi : i < q) (hi0 : i ≠ 0) :
      cQ Y x z i = row p s (cP Y x z) + K :=
    peel hq hcq t htnd (cQ Y x z) (cQ_zero Y x z) _
      (fun a _ => hCQ _ (Nat.dvd_mul_left (r ^ 2) p) a)
      (add_mem hrowPmem (hKmem _ (Nat.dvd_mul_left (r ^ 2) p)))
      (by linear_combination he) hi hi0
  exact ⟨fun i j hi hj hi0 hj0 =>
      (a hi hi0).trans (a hj hj0).symm,
    fun i j hi hj hi0 hj0 =>
      (b hi hi0).trans (b hj hj0).symm⟩

/-- **中心修正版一顶版**：恰一横向顶位变时，变化轴系数平坦
且等于另一臂系数和加中心修正项。 -/
theorem one_top_center {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x ≠ lowR z) :
    ((topP x ≠ topP z) → (topQ x = topQ z) →
      ∀ i < p, i ≠ 0 → cP Y x z i =
        (∑ a ∈ range q, cQ Y x z a) +
          (X.card : ℂ) * entry X (centerCube Y) x z) ∧
    ((topQ x ≠ topQ z) → (topP x = topP z) →
      ∀ i < q, i ≠ 0 → cQ Y x z i =
        (∑ a ∈ range p, cP Y x z a) +
          (X.card : ℂ) * entry X (centerCube Y) x z) := by
  obtain ⟨s, hslt, t, htlt, hs0, ht0, hchartP, hchartQ⟩ :=
    actual_chart hp hq hz hP hQ
  have he := raw_equation hp hq hr hpq hpr hqr hs hY hx hz hR
    hchartP hchartQ
  set K : ℂ := (X.card : ℂ) * entry X (centerCube Y) x z with hK
  have hCP (i : ℕ) : cP Y x z i ∈
      IntermediateField.adjoin ℚ ({ζ (r ^ 2)} : Set ℂ) :=
    sum_mem (fun y _ => CoarseChar.memField (dvd_refl (r ^ 2))
      ((x.2.2 - z.2.2) * y.2.2))
  have hCQ (i : ℕ) : cQ Y x z i ∈
      IntermediateField.adjoin ℚ ({ζ (r ^ 2)} : Set ℂ) :=
    sum_mem (fun y _ => CoarseChar.memField (dvd_refl (r ^ 2))
      ((x.2.2 - z.2.2) * y.2.2))
  have hKmem : K ∈ IntermediateField.adjoin ℚ
      ({ζ (r ^ 2)} : Set ℂ) :=
    center_entry_mem hz hP hQ (dvd_refl (r ^ 2))
  constructor
  · intro htP htQ i hi hi0
    have hsnd : ¬ p ∣ s :=
      fun h => htP (hs0.mp (Nat.eq_zero_of_dvd_of_lt h hslt))
    have hcp : p.Coprime (r ^ 2) :=
      ((Nat.coprime_primes hp hr).mpr hpr).pow_right 2
    rw [ht0.mpr htQ] at he
    have hrow : row q 0 (cQ Y x z) = ∑ a ∈ range q, cQ Y x z a := by
      simp [row]
    rw [hrow] at he
    exact peel hp hcp s hsnd (cP Y x z) (cP_zero Y x z) _
      (fun a _ => hCP a)
      (add_mem (sum_mem (fun a _ => hCQ a)) hKmem)
      (by linear_combination he) hi hi0
  · intro htQ htP i hi hi0
    have htnd : ¬ q ∣ t :=
      fun h => htQ (ht0.mp (Nat.eq_zero_of_dvd_of_lt h htlt))
    have hcq : q.Coprime (r ^ 2) :=
      ((Nat.coprime_primes hq hr).mpr hqr).pow_right 2
    rw [hs0.mpr htP] at he
    have hrow : row p 0 (cP Y x z) = ∑ a ∈ range p, cP Y x z a := by
      simp [row]
    rw [hrow] at he
    exact peel hq hcq t htnd (cQ Y x z) (cQ_zero Y x z) _
      (fun a _ => hCQ a)
      (add_mem (sum_mem (fun a _ => hCP a)) hKmem)
      (by linear_combination he) hi hi0

/-! ## 3. selected 比较：无条件域、障碍公式、消失域 -/

/-- **selected 无条件成立域**（中心任意）：外点顶位在任一
横向轴上异于 pair 两点时，P 臂 selected 入口相等。
53B 中心空 selected 的中心为正推广（障碍域外）。 -/
theorem selected_center_of_top_ne {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x ≠ lowR u) (hRuv : lowR u = lowR v)
    (hpUV : topP u ≠ topP v) (hqUV : topQ u ≠ topQ v)
    (hcond : (topP x ≠ topP u ∧ topP x ≠ topP v) ∨
      (topQ x ≠ topQ u ∧ topQ x ≠ topQ v)) :
    entry X (armP Y) x u = entry X (armP Y) x v := by
  classical
  obtain ⟨s, hslt, t, htlt, hs0, ht0, hchartPu, hchartQu⟩ :=
    actual_chart hp hq hu hPu hQu
  obtain ⟨s', hslt', t', htlt', hs0v, ht0v, hchartPv, hchartQv⟩ :=
    actual_chart hp hq hv hPv hQv
  have hRv : lowR x ≠ lowR v := hRuv ▸ hRu
  have hf := PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_raw_coefficients_eq
    (Y := Y) (x := x) (x' := x) rfl hRuv
  have hFv : cP Y x v = cP Y x u := (funext hf.1).symm
  have hGv : cQ Y x v = cQ Y x u := (funext hf.2).symm
  rw [hFv] at hchartPv
  rw [hGv] at hchartQv
  set F : ℕ → ℂ := cP Y x u with hFdef
  set G : ℕ → ℂ := cQ Y x u with hGdef
  have hF0 : F 0 = 0 := cP_zero Y x u
  have hG0 : G 0 = 0 := cQ_zero Y x u
  have Eu := raw_equation hp hq hr hpq hpr hqr hs hY hx hu hRu
    hchartPu hchartQu
  have Ev := raw_equation hp hq hr hpq hpr hqr hs hY hx hv hRv
    hchartPv hchartQv
  have hKeq : entry X (centerCube Y) x u =
      entry X (centerCube Y) x v :=
    center_entry_eq_of_low_eq hx hu hv
      (hPu.symm.trans hPv) (hQu.symm.trans hQv) hRuv
  rw [hKeq] at Eu
  set K : ℂ := (X.card : ℂ) * entry X (centerCube Y) x v with hK
  rw [hchartPu, hchartPv]
  congr 1
  -- 目标化为 row p s F = row p s' F
  have flatF_of_sep_u (htPu : topP x ≠ topP u)
      (htQu : topQ x ≠ topQ u) :
      ∀ i < p, i ≠ 0 → F i = F 1 := by
    have hsep := (separation_center hp hq hr hpq hpr hqr hs hY
      hx hu hPu hQu hRu htPu htQu).1
    exact fun i hi hi0 =>
      hsep i 1 hi hp.one_lt hi0 (by decide)
  have flatF_of_sep_v (htPv : topP x ≠ topP v)
      (htQv : topQ x ≠ topQ v) :
      ∀ i < p, i ≠ 0 → F i = F 1 := by
    have hsep := (separation_center hp hq hr hpq hpr hqr hs hY
      hx hv hPv hQv hRv htPv htQv).1
    rw [hFv] at hsep
    exact fun i hi hi0 =>
      hsep i 1 hi hp.one_lt hi0 (by decide)
  have flatG_of_sep_v (htPv : topP x ≠ topP v)
      (htQv : topQ x ≠ topQ v) :
      ∀ i < q, i ≠ 0 → G i = G 1 := by
    have hsep := (separation_center hp hq hr hpq hpr hqr hs hY
      hx hv hPv hQv hRv htPv htQv).2
    rw [hGv] at hsep
    exact fun i hi hi0 =>
      hsep i 1 hi hq.one_lt hi0 (by decide)
  have flatG_of_sep_u (htPu : topP x ≠ topP u)
      (htQu : topQ x ≠ topQ u) :
      ∀ i < q, i ≠ 0 → G i = G 1 := by
    have hsep := (separation_center hp hq hr hpq hpr hqr hs hY
      hx hu hPu hQu hRu htPu htQu).2
    exact fun i hi hi0 =>
      hsep i 1 hi hq.one_lt hi0 (by decide)
  rcases hcond with ⟨hPu', hPv'⟩ | ⟨hQu', hQv'⟩
  · -- topP 异于两点：s, s' ≠ 0，F 平坦（分离在 Q 异侧）
    have hsne : s ≠ 0 := fun h => hPu' (hs0.mp h)
    have hsne' : s' ≠ 0 := fun h => hPv' (hs0v.mp h)
    have hflat : ∀ i < p, i ≠ 0 → F i = F 1 := by
      by_cases hQu'' : topQ x ≠ topQ u
      · exact flatF_of_sep_u hPu' hQu''
      · have hQeq : topQ x = topQ u := not_ne_iff.mp hQu''
        exact flatF_of_sep_v hPv' (hQeq ▸ hqUV)
    rw [flat_row hp hslt hF0 hflat, flat_row hp hslt' hF0 hflat,
      if_neg hsne, if_neg hsne']
  · -- topQ 异于两点：t, t' ≠ 0
    have htne : t ≠ 0 := fun h => hQu' (ht0.mp h)
    have htne' : t' ≠ 0 := fun h => hQv' (ht0v.mp h)
    by_cases hsne : s ≠ 0
    · by_cases hsne' : s' ≠ 0
      · have hflat := flatF_of_sep_u
          (fun h => hsne (hs0.mpr h)) hQu'
        rw [flat_row hp hslt hF0 hflat,
          flat_row hp hslt' hF0 hflat, if_neg hsne, if_neg hsne']
      · -- s' = 0：分离在 u，Ev - Eu 给 p·F1 = 0
        have hs'0 : s' = 0 := not_ne_iff.mp hsne'
        have htPv : topP x = topP v := hs0v.mp hs'0
        have htPu : topP x ≠ topP u := htPv ▸ (Ne.symm hpUV)
        have hflatF := flatF_of_sep_u htPu hQu'
        have hflatG := flatG_of_sep_u htPu hQu'
        rw [flat_row hp hslt hF0 hflatF,
          flat_row hq htlt hG0 hflatG, if_neg hsne, if_neg htne]
          at Eu
        rw [flat_row hp hslt' hF0 hflatF,
          flat_row hq htlt' hG0 hflatG, if_pos hs'0, if_neg htne']
          at Ev
        rw [flat_row hp hslt hF0 hflatF,
          flat_row hp hslt' hF0 hflatF, if_neg hsne, if_pos hs'0]
        linear_combination Eu - Ev
    · -- s = 0：分离在 v，Eu - Ev 给 p·F1 = 0
      have hs0' : s = 0 := not_ne_iff.mp hsne
      have htPu : topP x = topP u := hs0.mp hs0'
      have htPv : topP x ≠ topP v := htPu ▸ hpUV
      have hflatF := flatF_of_sep_v htPv hQv'
      have hflatG := flatG_of_sep_v htPv hQv'
      rw [flat_row hp hslt hF0 hflatF,
        flat_row hq htlt hG0 hflatG, if_pos hs0', if_neg htne]
        at Eu
      rw [flat_row hp hslt' hF0 hflatF,
        flat_row hq htlt' hG0 hflatG,
        if_neg (fun h => htPv (hs0v.mp h)), if_neg htne'] at Ev
      rw [flat_row hp hslt hF0 hflatF,
        flat_row hp hslt' hF0 hflatF, if_pos hs0',
        if_neg (fun h => htPv (hs0v.mp h))]
      linear_combination Eu - Ev

/-- **障碍案精确修正公式**：两横向轴顶位都落在 pair 顶位集
（等顶或交叉顶）时，selected 入口差与中心入口成正比。
系数分母 `p − q`、`p + q − pq` 在不同素数下非零，故障碍案
selected 成立 ⟺ 中心入口消失（下一条）。 -/
theorem selected_center_obstacle {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x ≠ lowR u) (hRuv : lowR u = lowR v)
    (hpUV : topP u ≠ topP v) (hqUV : topQ u ≠ topQ v)
    (hobsP : topP x = topP u ∨ topP x = topP v)
    (hobsQ : topQ x = topQ u ∨ topQ x = topQ v) :
    ((p : ℂ) - q) * ((X.card : ℂ) *
        (entry X (armP Y) x u - entry X (armP Y) x v)) =
      (p : ℂ) * q * ((X.card : ℂ) *
        entry X (centerCube Y) x u) ∨
    ((p : ℂ) - q) * ((X.card : ℂ) *
        (entry X (armP Y) x u - entry X (armP Y) x v)) =
      -((p : ℂ) * q * ((X.card : ℂ) *
        entry X (centerCube Y) x u)) ∨
    ((p : ℂ) + q - p * q) * ((X.card : ℂ) *
        (entry X (armP Y) x u - entry X (armP Y) x v)) =
      (p : ℂ) * q * ((X.card : ℂ) *
        entry X (centerCube Y) x u) ∨
    ((p : ℂ) + q - p * q) * ((X.card : ℂ) *
        (entry X (armP Y) x u - entry X (armP Y) x v)) =
      -((p : ℂ) * q * ((X.card : ℂ) *
        entry X (centerCube Y) x u)) := by
  classical
  obtain ⟨s, hslt, t, htlt, hs0, ht0, hchartPu, hchartQu⟩ :=
    actual_chart hp hq hu hPu hQu
  obtain ⟨s', hslt', t', htlt', hs0v, ht0v, hchartPv, hchartQv⟩ :=
    actual_chart hp hq hv hPv hQv
  have hRv : lowR x ≠ lowR v := hRuv ▸ hRu
  have hf := PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_raw_coefficients_eq
    (Y := Y) (x := x) (x' := x) rfl hRuv
  have hFv : cP Y x v = cP Y x u := (funext hf.1).symm
  have hGv : cQ Y x v = cQ Y x u := (funext hf.2).symm
  rw [hFv] at hchartPv
  rw [hGv] at hchartQv
  set F : ℕ → ℂ := cP Y x u with hFdef
  set G : ℕ → ℂ := cQ Y x u with hGdef
  have hF0 : F 0 = 0 := cP_zero Y x u
  have hG0 : G 0 = 0 := cQ_zero Y x u
  have Eu := raw_equation hp hq hr hpq hpr hqr hs hY hx hu hRu
    hchartPu hchartQu
  have Ev := raw_equation hp hq hr hpq hpr hqr hs hY hx hv hRv
    hchartPv hchartQv
  have hKeq : entry X (centerCube Y) x u =
      entry X (centerCube Y) x v :=
    center_entry_eq_of_low_eq hx hu hv
      (hPu.symm.trans hPv) (hQu.symm.trans hQv) hRuv
  rw [hKeq] at Eu
  set K : ℂ := (X.card : ℂ) * entry X (centerCube Y) x v with hK
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  have hdiff : (X.card : ℂ) *
      (entry X (armP Y) x u - entry X (armP Y) x v) =
      row p s F - row p s' F := by
    rw [hchartPu, hchartPv, mul_sub, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hN, one_mul, one_mul]
  rw [hdiff]
  have hK' : K = (X.card : ℂ) * entry X (centerCube Y) x u := by
    rw [hK, hKeq]
  rw [← hK']
  -- 平坦性来源：分离（两顶异侧）与一顶版（交叉案）
  have sep_flat (htPu : topP x ≠ topP u) (htQu : topQ x ≠ topQ u) :
      (∀ i < p, i ≠ 0 → F i = F 1) ∧
      (∀ i < q, i ≠ 0 → G i = G 1) := by
    have hsep := separation_center hp hq hr hpq hpr hqr hs hY
      hx hu hPu hQu hRu htPu htQu
    exact ⟨fun i hi hi0 =>
        hsep.1 i 1 hi hp.one_lt hi0 (by decide),
      fun i hi hi0 =>
        hsep.2 i 1 hi hq.one_lt hi0 (by decide)⟩
  have sep_flat_v (htPv : topP x ≠ topP v)
      (htQv : topQ x ≠ topQ v) :
      (∀ i < p, i ≠ 0 → F i = F 1) ∧
      (∀ i < q, i ≠ 0 → G i = G 1) := by
    have hsep := separation_center hp hq hr hpq hpr hqr hs hY
      hx hv hPv hQv hRv htPv htQv
    rw [hFv, hGv] at hsep
    exact ⟨fun i hi hi0 =>
        hsep.1 i 1 hi hp.one_lt hi0 (by decide),
      fun i hi hi0 =>
        hsep.2 i 1 hi hq.one_lt hi0 (by decide)⟩
  rcases hobsP with hPu' | hPv' <;> rcases hobsQ with hQu' | hQv'
  · -- 等顶 u：分离在 v
    have htPv : topP x ≠ topP v := hPu' ▸ hpUV
    have htQv : topQ x ≠ topQ v := hQu' ▸ hqUV
    obtain ⟨hflatF, hflatG⟩ := sep_flat_v htPv htQv
    have hs0' : s = 0 := hs0.mpr hPu'
    have ht0' : t = 0 := ht0.mpr hQu'
    have hsne' : s' ≠ 0 := fun h => htPv (hs0v.mp h)
    have htne' : t' ≠ 0 := fun h => htQv (ht0v.mp h)
    rw [flat_row hp hslt hF0 hflatF, flat_row hq htlt hG0 hflatG,
      if_pos hs0', if_pos ht0'] at Eu
    rw [flat_row hp hslt' hF0 hflatF,
      flat_row hq htlt' hG0 hflatG, if_neg hsne', if_neg htne']
      at Ev
    rw [flat_row hp hslt hF0 hflatF, flat_row hp hslt' hF0 hflatF,
      if_pos hs0', if_neg hsne']
    refine Or.inr (Or.inl ?_)
    linear_combination (p : ℂ) * Eu + (p : ℂ) * ((q : ℂ) - 1) * Ev
  · -- 交叉：topP 等 u、topQ 等 v
    have htPv : topP x ≠ topP v := hPu' ▸ hpUV
    have htQu : topQ x ≠ topQ u := hQv' ▸ (Ne.symm hqUV)
    have hone_u := one_top_center hp hq hr hpq hpr hqr hs hY
      hx hu hPu hQu hRu
    have hone_v := one_top_center hp hq hr hpq hpr hqr hs hY
      hx hv hPv hQv hRv
    rw [hFv, hGv] at hone_v
    rw [hKeq] at hone_u
    -- G 平坦，值 b = ∑F + K；F 平坦，值 a = ∑G + K
    have hGflat : ∀ i < q, i ≠ 0 → G i = G 1 := fun i hi hi0 =>
      (hone_u.2 htQu hPu' i hi hi0).trans
        (hone_u.2 htQu hPu' 1 hq.one_lt (by decide)).symm
    have hFflat : ∀ i < p, i ≠ 0 → F i = F 1 := fun i hi hi0 =>
      (hone_v.1 htPv hQv' i hi hi0).trans
        (hone_v.1 htPv hQv' 1 hp.one_lt (by decide)).symm
    have hsumF : ∑ a ∈ range p, F a = ((p : ℂ) - 1) * F 1 := by
      have h := flat_row hp (s := 0) hp.pos hF0 hFflat
      rw [if_pos rfl] at h
      have hrow0 : row p 0 F = ∑ a ∈ range p, F a := by
        simp [row]
      rw [hrow0] at h
      exact h
    have hsumG : ∑ a ∈ range q, G a = ((q : ℂ) - 1) * G 1 := by
      have h := flat_row hq (s := 0) hq.pos hG0 hGflat
      rw [if_pos rfl] at h
      have hrow0 : row q 0 G = ∑ a ∈ range q, G a := by
        simp [row]
      rw [hrow0] at h
      exact h
    have hb : G 1 = ((p : ℂ) - 1) * F 1 + K := by
      have h := hone_u.2 htQu hPu' 1 hq.one_lt (by decide)
      rw [hsumF] at h
      exact h
    have ha : F 1 = ((q : ℂ) - 1) * G 1 + K := by
      have h := hone_v.1 htPv hQv' 1 hp.one_lt (by decide)
      rw [hsumG] at h
      exact h
    have hs0' : s = 0 := hs0.mpr hPu'
    have hsne' : s' ≠ 0 := fun h => htPv (hs0v.mp h)
    rw [flat_row hp hslt hF0 hFflat, flat_row hp hslt' hF0 hFflat,
      if_pos hs0', if_neg hsne']
    refine Or.inr (Or.inr (Or.inl ?_))
    linear_combination (p : ℂ) * ha +
      (p : ℂ) * ((q : ℂ) - 1) * hb
  · -- 交叉：topP 等 v、topQ 等 u
    have htPu : topP x ≠ topP u := hPv' ▸ (Ne.symm hpUV)
    have htQv : topQ x ≠ topQ v := hQu' ▸ hqUV
    have hone_u := one_top_center hp hq hr hpq hpr hqr hs hY
      hx hu hPu hQu hRu
    have hone_v := one_top_center hp hq hr hpq hpr hqr hs hY
      hx hv hPv hQv hRv
    rw [hFv, hGv] at hone_v
    rw [hKeq] at hone_u
    have hFflat : ∀ i < p, i ≠ 0 → F i = F 1 := fun i hi hi0 =>
      (hone_u.1 htPu hQu' i hi hi0).trans
        (hone_u.1 htPu hQu' 1 hp.one_lt (by decide)).symm
    have hGflat : ∀ i < q, i ≠ 0 → G i = G 1 := fun i hi hi0 =>
      (hone_v.2 htQv hPv' i hi hi0).trans
        (hone_v.2 htQv hPv' 1 hq.one_lt (by decide)).symm
    have hsumF : ∑ a ∈ range p, F a = ((p : ℂ) - 1) * F 1 := by
      have h := flat_row hp (s := 0) hp.pos hF0 hFflat
      rw [if_pos rfl] at h
      have hrow0 : row p 0 F = ∑ a ∈ range p, F a := by
        simp [row]
      rw [hrow0] at h
      exact h
    have hsumG : ∑ a ∈ range q, G a = ((q : ℂ) - 1) * G 1 := by
      have h := flat_row hq (s := 0) hq.pos hG0 hGflat
      rw [if_pos rfl] at h
      have hrow0 : row q 0 G = ∑ a ∈ range q, G a := by
        simp [row]
      rw [hrow0] at h
      exact h
    have ha : F 1 = ((q : ℂ) - 1) * G 1 + K := by
      have h := hone_u.1 htPu hQu' 1 hp.one_lt (by decide)
      rw [hsumG] at h
      exact h
    have hb : G 1 = ((p : ℂ) - 1) * F 1 + K := by
      have h := hone_v.2 htQv hPv' 1 hq.one_lt (by decide)
      rw [hsumF] at h
      exact h
    have hsne : s ≠ 0 := fun h => htPu (hs0.mp h)
    have hs0' : s' = 0 := hs0v.mpr hPv'
    rw [flat_row hp hslt hF0 hFflat, flat_row hp hslt' hF0 hFflat,
      if_neg hsne, if_pos hs0']
    refine Or.inr (Or.inr (Or.inr ?_))
    linear_combination -((p : ℂ) * ha +
      (p : ℂ) * ((q : ℂ) - 1) * hb)
  · -- 等顶 v：分离在 u
    have htPu : topP x ≠ topP u := hPv' ▸ (Ne.symm hpUV)
    have htQu : topQ x ≠ topQ u := hQv' ▸ (Ne.symm hqUV)
    obtain ⟨hflatF, hflatG⟩ := sep_flat htPu htQu
    have hsne : s ≠ 0 := fun h => htPu (hs0.mp h)
    have htne : t ≠ 0 := fun h => htQu (ht0.mp h)
    have hs0' : s' = 0 := hs0v.mpr hPv'
    have ht0' : t' = 0 := ht0v.mpr hQv'
    rw [flat_row hp hslt hF0 hflatF, flat_row hq htlt hG0 hflatG,
      if_neg hsne, if_neg htne] at Eu
    rw [flat_row hp hslt' hF0 hflatF,
      flat_row hq htlt' hG0 hflatG, if_pos hs0', if_pos ht0']
      at Ev
    rw [flat_row hp hslt hF0 hflatF, flat_row hp hslt' hF0 hflatF,
      if_neg hsne, if_pos hs0']
    refine Or.inl ?_
    linear_combination -((p : ℂ) * Ev +
      (p : ℂ) * ((q : ℂ) - 1) * Eu)

/-- 系数 `p + q − pq ≠ 0`（不同素数）。 -/
private theorem pq_coeff_ne_zero (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : (p : ℂ) + q - p * q ≠ 0 := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have h1 : (1 : ℤ) ≤ (p : ℤ) * q - p - q := by
    rcases eq_or_lt_of_le hp2 with rfl | hp3
    · -- p = 2, q ≠ 2 故 q ≥ 3
      have hq3 : 3 ≤ q := by
        rcases eq_or_lt_of_le hq2 with h | h
        · exact absurd h hpq
        · omega
      have hq3' : (3 : ℤ) ≤ q := by exact_mod_cast hq3
      simp only [Nat.cast_ofNat]
      nlinarith
    · rcases eq_or_lt_of_le hq2 with rfl | hq3
      · have hp3' : (3 : ℤ) ≤ p := by exact_mod_cast hp3
        simp only [Nat.cast_ofNat]
        nlinarith
      · have hp3' : (3 : ℤ) ≤ p := by exact_mod_cast hp3
        have hq3' : (3 : ℤ) ≤ q := by exact_mod_cast hq3
        nlinarith [mul_le_mul (show (2 : ℤ) ≤ (p : ℤ) - 1 by linarith)
          (show (2 : ℤ) ≤ (q : ℤ) - 1 by linarith)
          (by norm_num) (by linarith)]
  intro h
  have h2 : ((p : ℤ) + q - p * q : ℤ) = 0 := by
    have h3 : ((p : ℂ) + q - p * q) =
        (((p : ℤ) + q - p * q : ℤ) : ℂ) := by push_cast; ring
    rw [h3] at h
    exact_mod_cast h
  omega

/-- **selected 真供给（中心入口消失域）**：中心入口为零时
selected 全域成立。中心空（53B）是特例；220 中心为正时
这是接收器所需的精确消失条件。 -/
theorem selected_center_of_entry_eq_zero {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x ≠ lowR u) (hRuv : lowR u = lowR v)
    (hpUV : topP u ≠ topP v) (hqUV : topQ u ≠ topQ v)
    (hK : entry X (centerCube Y) x u = 0) :
    entry X (armP Y) x u = entry X (armP Y) x v := by
  by_cases hP : topP x ≠ topP u ∧ topP x ≠ topP v
  · exact selected_center_of_top_ne hp hq hr hpq hpr hqr hs hY
      hx hu hv hPu hPv hQu hQv hRu hRuv hpUV hqUV (Or.inl hP)
  by_cases hQ : topQ x ≠ topQ u ∧ topQ x ≠ topQ v
  · exact selected_center_of_top_ne hp hq hr hpq hpr hqr hs hY
      hx hu hv hPu hPv hQu hQv hRu hRuv hpUV hqUV (Or.inr hQ)
  push Not at hP hQ
  have hobsP : topP x = topP u ∨ topP x = topP v := by
    by_cases h : topP x = topP u
    · exact Or.inl h
    · exact Or.inr (hP h)
  have hobsQ : topQ x = topQ u ∨ topQ x = topQ v := by
    by_cases h : topQ x = topQ u
    · exact Or.inl h
    · exact Or.inr (hQ h)
  have hform := selected_center_obstacle hp hq hr hpq hpr hqr
    hs hY hx hu hv hPu hPv hQu hQv hRu hRuv hpUV hqUV hobsP hobsQ
  simp only [hK, mul_zero, neg_zero] at hform
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  have hpq' : ((p : ℂ) - q) ≠ 0 := by
    have : (p : ℂ) ≠ q := by exact_mod_cast hpq
    exact sub_ne_zero.mpr this
  have hcoeff := pq_coeff_ne_zero hp hq hpq
  have hdiff : (X.card : ℂ) *
      (entry X (armP Y) x u - entry X (armP Y) x v) = 0 := by
    rcases hform with h | h | h | h
    · exact (mul_eq_zero.mp h).resolve_left hpq'
    · exact (mul_eq_zero.mp h).resolve_left hpq'
    · exact (mul_eq_zero.mp h).resolve_left hcoeff
    · exact (mul_eq_zero.mp h).resolve_left hcoeff
  have : entry X (armP Y) x u - entry X (armP Y) x v = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hN
  exact sub_eq_zero.mp this

/-- **障碍案 selected ⟺ 中心入口消失**：最小真障碍的精确
刻画。障碍顶位外点处 selected 字面成立当且仅当中心
Fourier 系数消失；残余数据（`topMoment R = 0`、线并）
不蕴含此消失。 -/
theorem selected_center_obstacle_iff {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x ≠ lowR u) (hRuv : lowR u = lowR v)
    (hpUV : topP u ≠ topP v) (hqUV : topQ u ≠ topQ v)
    (hobsP : topP x = topP u ∨ topP x = topP v)
    (hobsQ : topQ x = topQ u ∨ topQ x = topQ v) :
    entry X (armP Y) x u = entry X (armP Y) x v ↔
      entry X (centerCube Y) x u = 0 := by
  constructor
  · intro hsel
    have hform := selected_center_obstacle hp hq hr hpq hpr hqr
      hs hY hx hu hv hPu hPv hQu hQv hRu hRuv hpUV hqUV
      hobsP hobsQ
    simp only [hsel, sub_self, mul_zero] at hform
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hK : (X.card : ℂ) * entry X (centerCube Y) x u = 0 := by
      rcases hform with h | h | h | h
      · exact (mul_eq_zero.mp h.symm).resolve_left
          (mul_ne_zero hp0 hq0)
      · have h' := neg_eq_zero.mp h.symm
        exact (mul_eq_zero.mp h').resolve_left
          (mul_ne_zero hp0 hq0)
      · exact (mul_eq_zero.mp h.symm).resolve_left
          (mul_ne_zero hp0 hq0)
      · have h' := neg_eq_zero.mp h.symm
        exact (mul_eq_zero.mp h').resolve_left
          (mul_ne_zero hp0 hq0)
    exact (mul_eq_zero.mp hK).resolve_left hN
  · intro hK
    exact selected_center_of_entry_eq_zero hp hq hr hpq hpr hqr
      hs hY hx hu hv hPu hPv hQu hQv hRu hRuv hpUV hqUV hK

/-! ## 4. 常顶 Q 方向搬运（220 单射层网格方向） -/

/-- 入口沿 `swap23` 搬运。 -/
theorem entry_image_swap23 {X A : Finset (Sq p q r)}
    {x z : Sq p q r} :
    entry (X.image swap23) (A.image swap23) (swap23 x) (swap23 z) =
      entry X A x z :=
  SquareBatch54B.proj_image_perm swap23_injective
    productChar_swap23

/-- **常顶 Q selected 真供给（消失域）**：`swap23` 搬运
R 轴结果；外点低 Q 异、pair 顶 P/R 异、中心入口消失
⇒ P 臂 selected 入口相等。 -/
theorem selected_center_topQ_of_entry_eq_zero
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hRu : lowR x = lowR u) (hRv : lowR x = lowR v)
    (hQu : lowQ x ≠ lowQ u) (hQuv : lowQ u = lowQ v)
    (hpUV : topP u ≠ topP v) (hrUV : topR u ≠ topR v)
    (hK : entry X (centerCube Y) x u = 0) :
    entry X (armP Y) x u = entry X (armP Y) x v := by
  have hK' : entry (X.image swap23)
      (centerCube (Y.image swap23)) (swap23 x) (swap23 u) = 0 := by
    rw [SquareBatch54B.centerCube_image_swap23,
      entry_image_swap23]
    exact hK
  have h := selected_center_of_entry_eq_zero (p := p) (q := r)
    (r := q) hp hr hq hpr hpq (Ne.symm hqr)
    (spectralPair_swap23 hs)
    (SquareBatch54B.lowStar_image_swap23 hY)
    (mem_image.mpr ⟨x, hx, rfl⟩) (mem_image.mpr ⟨u, hu, rfl⟩)
    (mem_image.mpr ⟨v, hv, rfl⟩)
    hPu hPv hRu hRv hQu hQuv hpUV hrUV hK'
  rwa [SquareBatch54B.armP_image_swap23, entry_image_swap23,
    entry_image_swap23] at h

/-- **常顶 Q selected 无条件域**：外点顶 P 或顶 R 异于
pair 两点时 selected 成立（`swap23` 搬运无条件域）。 -/
theorem selected_center_topQ_of_top_ne {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hRu : lowR x = lowR u) (hRv : lowR x = lowR v)
    (hQu : lowQ x ≠ lowQ u) (hQuv : lowQ u = lowQ v)
    (hpUV : topP u ≠ topP v) (hrUV : topR u ≠ topR v)
    (hcond : (topP x ≠ topP u ∧ topP x ≠ topP v) ∨
      (topR x ≠ topR u ∧ topR x ≠ topR v)) :
    entry X (armP Y) x u = entry X (armP Y) x v := by
  have h := selected_center_of_top_ne (p := p) (q := r) (r := q)
    hp hr hq hpr hpq (Ne.symm hqr)
    (spectralPair_swap23 hs)
    (SquareBatch54B.lowStar_image_swap23 hY)
    (mem_image.mpr ⟨x, hx, rfl⟩) (mem_image.mpr ⟨u, hu, rfl⟩)
    (mem_image.mpr ⟨v, hv, rfl⟩)
    hPu hPv hRu hRv hQu hQuv hpUV hrUV hcond
  rwa [SquareBatch54B.armP_image_swap23, entry_image_swap23,
    entry_image_swap23] at h

/-! ## 5. 二分与容量消费（60B3 接收器真喂入） -/

/-- 立方恰两点 ⇒ `hmate`（pair 二分接收器的立方条件）。
220 网格 `k = 2` 案的真实来源。 -/
theorem hmate_of_cube_card_two {X : Finset (Sq p q r)}
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m)
    (hcard : (cube X (lowP c) (lowQ c) (lowR c)).card = 2) :
    ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x = lowR c → x = c ∨ x = m := by
  intro x hx h1 h2 h3
  have hxcube : x ∈ cube X (lowP c) (lowQ c) (lowR c) :=
    mem_filter.mpr ⟨hx, h1, h2, h3⟩
  have hccube : c ∈ cube X (lowP c) (lowQ c) (lowR c) :=
    mem_filter.mpr ⟨hc, rfl, rfl, rfl⟩
  have hmcube : m ∈ cube X (lowP c) (lowQ c) (lowR c) :=
    mem_filter.mpr ⟨hm, hlowP.symm, hlowQ.symm, hlowR.symm⟩
  by_cases hxc : x = c
  · exact Or.inl hxc
  by_cases hxm : x = m
  · exact Or.inr hxm
  exfalso
  have hsub : ({x, c, m} : Finset (Sq p q r)) ⊆
      cube X (lowP c) (lowQ c) (lowR c) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hxcube
    · exact hccube
    · exact hmcube
  have hle := Finset.card_le_card hsub
  rw [hcard, card_insert_of_notMem (by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hxc, hxm⟩),
    card_insert_of_notMem (by
      simp only [mem_singleton]
      exact hcm), card_singleton] at hle
  omega

/-- **常顶 R 二分 + 容量（中心入口消失域）**：selected 真供给
喂入 60B3 `pair_dichotomy_center_topR_const`，并合
`mate_capacity_topR_const` 容量不等式。一横向臂在 pair
差向量上恒等、有效臂比值 `≥ 1/2`、常顶臂与中心比值
严格 `< 1/2`。 -/
theorem pair_dichotomy_topR_center {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : 0 < (centerCube Y).card)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopR : topR c = topR m)
    (htopP : topP c ≠ topP m) (htopQ : topQ c ≠ topQ m)
    (hmate : ∀ x ∈ X, lowP x = lowP c → lowR x = lowR c →
      lowQ x = lowQ c → x = c ∨ x = m)
    (hvanish : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x ≠ lowR c → entry X (centerCube Y) x c = 0) :
    ((∀ x ∈ X, proj X (armP Y) (pairVec c m) x =
        pairVec c m x) ∨
      (∀ x ∈ X, proj X (armQ Y) (pairVec c m) x =
        pairVec c m x)) ∧
    (1 / 2 ≤ ((armP Y).card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ ((armQ Y).card : ℝ) / (X.card : ℝ)) ∧
    ((armR Y).card : ℝ) / (X.card : ℝ) < 1 / 2 ∧
    ((centerCube Y).card : ℝ) / (X.card : ℝ) < 1 / 2 ∧
    ((armR Y).card : ℝ) / (X.card : ℝ) +
        ((centerCube Y).card : ℝ) / (X.card : ℝ) ≤
      Real.sqrt (((armP Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armP Y).card : ℝ) / (X.card : ℝ))) +
        Real.sqrt (((armQ Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armQ Y).card : ℝ) / (X.card : ℝ))) := by
  have hsel : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x ≠ lowR c →
      entry X (armP Y) x c = entry X (armP Y) x m :=
    fun x hx h1 h2 h3 =>
      selected_center_of_entry_eq_zero hp hq hr hpq hpr hqr
        hs hY.1 hx hc hm h1 (h1.trans hlowP) h2 (h2.trans hlowQ)
        h3 hlowR htopP htopQ (hvanish x hx h1 h2 h3)
  have hdich := SquareBatch60B3.pair_dichotomy_center_topR_const
    hp hq hr hpq hpr hqr hs hY hcenter hc hm hcm
    hlowP hlowQ hlowR htopR hsel hmate
  have hcap := (SquareBatch60B3.mate_capacity_topR_const
    hp hq hr hpq hpr hqr hs hY hcenter hc hm hcm
    hlowP hlowQ hlowR htopR).2.2.2.2.2
  exact ⟨hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2, hcap⟩

/-- **常顶 R 二分 + 容量（无障碍外点域，无条件）**：selected
位置外点顶位均避开障碍域时二分成立，不需中心消失。 -/
theorem pair_dichotomy_topR_no_obstacle {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : 0 < (centerCube Y).card)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopR : topR c = topR m)
    (htopP : topP c ≠ topP m) (htopQ : topQ c ≠ topQ m)
    (hmate : ∀ x ∈ X, lowP x = lowP c → lowR x = lowR c →
      lowQ x = lowQ c → x = c ∨ x = m)
    (hnoobs : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x ≠ lowR c →
      (topP x ≠ topP c ∧ topP x ≠ topP m) ∨
        (topQ x ≠ topQ c ∧ topQ x ≠ topQ m)) :
    ((∀ x ∈ X, proj X (armP Y) (pairVec c m) x =
        pairVec c m x) ∨
      (∀ x ∈ X, proj X (armQ Y) (pairVec c m) x =
        pairVec c m x)) ∧
    (1 / 2 ≤ ((armP Y).card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ ((armQ Y).card : ℝ) / (X.card : ℝ)) ∧
    ((armR Y).card : ℝ) / (X.card : ℝ) < 1 / 2 ∧
    ((centerCube Y).card : ℝ) / (X.card : ℝ) < 1 / 2 ∧
    ((armR Y).card : ℝ) / (X.card : ℝ) +
        ((centerCube Y).card : ℝ) / (X.card : ℝ) ≤
      Real.sqrt (((armP Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armP Y).card : ℝ) / (X.card : ℝ))) +
        Real.sqrt (((armQ Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armQ Y).card : ℝ) / (X.card : ℝ))) := by
  have hsel : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x ≠ lowR c →
      entry X (armP Y) x c = entry X (armP Y) x m :=
    fun x hx h1 h2 h3 =>
      selected_center_of_top_ne hp hq hr hpq hpr hqr
        hs hY.1 hx hc hm h1 (h1.trans hlowP) h2 (h2.trans hlowQ)
        h3 hlowR htopP htopQ (hnoobs x hx h1 h2 h3)
  have hdich := SquareBatch60B3.pair_dichotomy_center_topR_const
    hp hq hr hpq hpr hqr hs hY hcenter hc hm hcm
    hlowP hlowQ hlowR htopR hsel hmate
  have hcap := (SquareBatch60B3.mate_capacity_topR_const
    hp hq hr hpq hpr hqr hs hY hcenter hc hm hcm
    hlowP hlowQ hlowR htopR).2.2.2.2.2
  exact ⟨hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2, hcap⟩

/-- **常顶 Q 二分 + 容量（中心入口消失域）**：220 单射层
网格方向。selected 经 swap23 真供给喂入 60B3 通用
`pair_dichotomy_center`，并合 `mate_capacity_topQ_const`。 -/
theorem pair_dichotomy_topQ_center {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : 0 < (centerCube Y).card)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopQ : topQ c = topQ m)
    (htopP : topP c ≠ topP m) (htopR : topR c ≠ topR m)
    (hmate : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x = lowR c → x = c ∨ x = m)
    (hvanish : ∀ x ∈ X, lowP x = lowP c → lowR x = lowR c →
      lowQ x ≠ lowQ c → entry X (centerCube Y) x c = 0) :
    ((∀ x ∈ X, proj X (armP Y) (pairVec c m) x =
        pairVec c m x) ∨
      (∀ x ∈ X, proj X (armR Y) (pairVec c m) x =
        pairVec c m x)) ∧
    (1 / 2 ≤ ((armP Y).card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ ((armR Y).card : ℝ) / (X.card : ℝ)) ∧
    ((armQ Y).card : ℝ) / (X.card : ℝ) < 1 / 2 ∧
    ((centerCube Y).card : ℝ) / (X.card : ℝ) < 1 / 2 ∧
    ((armQ Y).card : ℝ) / (X.card : ℝ) +
        ((centerCube Y).card : ℝ) / (X.card : ℝ) ≤
      Real.sqrt (((armP Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armP Y).card : ℝ) / (X.card : ℝ))) +
        Real.sqrt (((armR Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armR Y).card : ℝ) / (X.card : ℝ))) := by
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq
    hpr hqr hs hY.1
  have hsum := SquareBatch60B3.four_card_sum hs hY.1
  have hPpos := SquareBatch2B.armP_pos hp hY
  have hQpos := SquareBatch2B.armQ_pos hq hY
  have hRpos := SquareBatch2B.armR_pos hr hY
  have hsel : ∀ x ∈ X, lowP x = lowP c → lowR x = lowR c →
      lowQ x ≠ lowQ c →
      entry X (armP Y) x c = entry X (armP Y) x m :=
    fun x hx h1 h3 h2 =>
      selected_center_topQ_of_entry_eq_zero hp hq hr hpq hpr hqr
        hs hY.1 hx hc hm h1 (h1.trans hlowP) h3 (h3.trans hlowR)
        h2 hlowQ htopP htopR (hvanish x hx h1 h3 h2)
  have hdich := SquareBatch60B3.pair_dichotomy_center
    (A := armP Y) (B := armQ Y) (C := armR Y)
    (D := centerCube Y)
    lowP lowQ lowR hs
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Disjoint.symm SquareBatch2B.disjoint_armP_armQ)
    hc hm hcm hPpos hQpos hRpos hcenter
    (by omega) (by omega) (by omega)
    (fun w x hx => by
      have h := hproj.1 w x hx
      linear_combination h)
    (fun x hx z hz h => hproj.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.2.1 x hx z hz h)
    hlowP hlowQ hlowR
    (fun x => hproj.2.2.2.2.2.1 (ind {x}) c m hlowP hlowQ hlowR
      htopQ)
    (fun x => hproj.2.2.2.2.2.2.2 (ind {x}) c m hlowP hlowQ
      hlowR)
    hsel hmate
  have hcap := (SquareBatch60B3.mate_capacity_topQ_const
    hp hq hr hpq hpr hqr hs hY hcenter hc hm hcm
    hlowP hlowQ hlowR htopQ).2.2.2.2
  exact ⟨hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2, hcap⟩

/-! ## 6. 真调用例（含 `2`）与验收 -/

/-- 例（含 `(2,3,5)`）：常顶 Q 二分真调用（220 网格方向）。 -/
theorem example_pair_dichotomy_topQ_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : 0 < (centerCube Y).card)
    {c m : Sq 2 3 5} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopQ : topQ c = topQ m)
    (htopP : topP c ≠ topP m) (htopR : topR c ≠ topR m)
    (hmate : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x = lowR c → x = c ∨ x = m)
    (hvanish : ∀ x ∈ X, lowP x = lowP c → lowR x = lowR c →
      lowQ x ≠ lowQ c → entry X (centerCube Y) x c = 0) :
    (1 / 2 ≤ ((armP Y).card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ ((armR Y).card : ℝ) / (X.card : ℝ)) ∧
    ((armQ Y).card : ℝ) / (X.card : ℝ) < 1 / 2 ∧
    ((centerCube Y).card : ℝ) / (X.card : ℝ) < 1 / 2 :=
  let h := pair_dichotomy_topQ_center (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hY hcenter hc hm hcm hlowP hlowQ hlowR htopQ htopP htopR
    hmate hvanish
  ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- 例（含 `(2,3,5)`）：障碍案 selected ⟺ 中心消失真调用。 -/
theorem example_obstacle_iff_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x u v : Sq 2 3 5} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x ≠ lowR u) (hRuv : lowR u = lowR v)
    (hpUV : topP u ≠ topP v) (hqUV : topQ u ≠ topQ v)
    (hobsP : topP x = topP u ∨ topP x = topP v)
    (hobsQ : topQ x = topQ u ∨ topQ x = topQ v) :
    entry X (armP Y) x u = entry X (armP Y) x v ↔
      entry X (centerCube Y) x u = 0 :=
  selected_center_obstacle_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hY hx hu hv hPu hPv hQu hQv hRu hRuv hpUV hqUV
    hobsP hobsQ

#check @separation_center
#check @one_top_center
#check @selected_center_of_top_ne
#check @selected_center_obstacle
#check @selected_center_of_entry_eq_zero
#check @selected_center_obstacle_iff
#check @selected_center_topQ_of_entry_eq_zero
#check @selected_center_topQ_of_top_ne
#check @hmate_of_cube_card_two
#check @pair_dichotomy_topR_center
#check @pair_dichotomy_topR_no_obstacle
#check @pair_dichotomy_topQ_center
#check @example_pair_dichotomy_topQ_235
#check @example_obstacle_iff_235

#print axioms separation_center
#print axioms one_top_center
#print axioms selected_center_of_top_ne
#print axioms selected_center_obstacle
#print axioms selected_center_of_entry_eq_zero
#print axioms selected_center_obstacle_iff
#print axioms selected_center_topQ_of_entry_eq_zero
#print axioms selected_center_topQ_of_top_ne
#print axioms hmate_of_cube_card_two
#print axioms pair_dichotomy_topR_center
#print axioms pair_dichotomy_topR_no_obstacle
#print axioms pair_dichotomy_topQ_center
#print axioms example_pair_dichotomy_topQ_235
#print axioms example_obstacle_iff_235

end PaqBRC.SquareBatch61B3
