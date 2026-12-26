module

public import PaqBRC.SquareBatch9C

@[expose] public section

/-!
# 三平方支线第十批 C 路：exactlyOne 剩余 12 核心攻坚缩减

纸稿：`~/workspace/fuglede_square/纸稿/note-219.md`、`note-220.md`、
`note-221.md`。分支图 `BRANCH_MAP_SQUARE.md` 第九批节 C 路剩余
12 核心（`SquareBatch9C` 的 `Modal219Cube/SingletonCore9`、
`TilesOfBigCube2209` / `TilesOfSqDvd2209` / `BinaryComparator2209`、
`GridTiles220Injective/NonInjectiveSmallCore9`、221 五案
`Triple/OneType/TwoType/ThreeType/NoneType221Core9`）。
门槛线不动不写；已有文件不改，只新建本文件。

## 本文件结果（无损失缩减，逐核心加可派生数据）

无一核心本体在本批闭合：219 offblock 消失、220 product 图/shear
与二元特征二入射、221 局部投影核/一型显式铺砌/二型模态路由
仍是本体缺口（见各核心注释）。本批真证的新数据层：

1. **通用引理**（§1）：两/三素数 mask 比值严格界
   `min·(Σa) < N < max·(Σa)`；残余数据 ⇒ 奇素数积整除
   `OddProdDvd`（全奇 `pqr∣N`、二元轴时另两奇素数积 `∣N`）；
   二元轴臂自动均匀 `armTot = aCount`；低位单射 ⇒ 三轴切片
   基数界；`tableW ≤ 立方基数`、沿顶 q 求和 = 立方基数、
   `tableW = 立方基数 ⇒` 立方内顶 q 恒定；轴跟踪中心线数据
   `CenterLineData10`（中心线轴的纯顶与整除同时成立，强于
   9C 的三析取）；**四面体引理**：4 点两两恰差两坐标且无
   坐标恒定 ⇒ 每坐标像恰 2 值（221 §1 三对型立方结构，
   排除平面匹配型 4 点立方）。
2. **219 两核心**（§2）：立方核心带活跃对 mask 比值界
   （以 inactive 臂总量为尺）、inactive `aCount ≤ armTot`、
   臂下界、二元 inactive 臂 `= aCount`、见证立方
   `2 ≤ |cube| ≤` 某轴素数；单点核心带三轴切片界、
   `ΣaCount ≤ N`、每臂上界 `armTot_i ≤ N - Σ_{j≠i}(ℓ_j-1)`、
   二元臂等式。
3. **220 比较/小 k 核心**（§3）：五核心全带 `OddProdDvd`；
   大立方带 `q ≤ N`、`q ≤ cubeBound`；`q²∣N` 带合并整除
   `prq²∣N`（`p,r` 奇）/ `rq²∣N`（`p=2`）/ `pq²∣N`（`r=2`）
   与 `q² ≤ N`；二元比较带 `pr∣N`、`PureTopQ Y ⇒ 2pr∣N`、
   二元臂 `armTot = aCount`、`pr ≤ N`；单射层小 k 带顶 q
   标签只依赖低位 q 切片（`∀b<q, ∃j<q, ∀a c, 立方内
   topQ ≡ j`，220 §2 product 图的 q 向前兆）、`tableW` 行和
   `= k`、`k∣N`、`pqr∣N`；非单射层带见证 `tableW < k`
   （由 `≠k` 与 `≤k` 合成）与同样的行和/整除。
4. **221 五案核心**（§4）：五案全带 `CenterLineData10`；
   三重型带 `min·center < N < max·center`、`center ≥ 3`、
   每 `a_i < center`；恰一对型带逐对型蕴含（活跃对 mask
   比值界 + `center + aCount_inactive ≤ a_i + a_j`，inactive
   二元时等式）；恰二对型带共素数参数的中心公式
   `center + qr·t = a_0 + (q+r)t`（及轮换）与
   `center < a_common`（221 §§3–5 的中心质量比值面）；
   三对型带 armTot 精确值六置换与每立方三顶像恰 2 值
   （四面体结构）；无对型带切片界、
   `center + ΣaCount ≤ N`、`center < N`、二元臂等式。

无 sorry / 占位 / 改命题；剩余核心均为显式 `Prop` 且
`core10 ⇒ core9` 真证。含 2 真调用例见文末。
构建：`lake build PaqBRC.SquareBatch10C`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch10C

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 通用可派生数据 -/

/-- 两素数 mask 比值严格界：`min ℓ m·(a+b) < ℓa+mb <
max ℓ m·(a+b)`（`ℓ ≠ m`，`a,b > 0`）。 -/
theorem ratio_pair {ℓ m a b : ℕ} (hℓm : ℓ ≠ m) (ha : 0 < a)
    (hb : 0 < b) :
    min ℓ m * (a + b) < ℓ * a + m * b ∧
    ℓ * a + m * b < max ℓ m * (a + b) := by
  rcases lt_or_gt_of_ne hℓm with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    constructor <;>
      nlinarith [(Nat.mul_lt_mul_right hb).mpr h,
        (Nat.mul_lt_mul_right ha).mpr h]
  · rw [min_eq_right h.le, max_eq_left h.le]
    constructor <;>
      nlinarith [(Nat.mul_lt_mul_right hb).mpr h,
        (Nat.mul_lt_mul_right ha).mpr h]

/-- 三素数 mask 比值严格界（221 三重型中心比值）。 -/
theorem ratio_triple {a b c : ℕ} (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    min p (min q r) * (a + b + c) < p * a + q * b + r * c ∧
    p * a + q * b + r * c < max p (max q r) * (a + b + c) := by
  have hminp : min p (min q r) ≤ p := min_le_left _ _
  have hminq : min p (min q r) ≤ q :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hminr : min p (min q r) ≤ r :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hmaxp : p ≤ max p (max q r) := le_max_left _ _
  have hmaxq : q ≤ max p (max q r) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hmaxr : r ≤ max p (max q r) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hstrict1 : min p (min q r) < p ∨ min p (min q r) < q ∨
      min p (min q r) < r := by
    by_contra hcon
    push Not at hcon
    have e1 : min p (min q r) = p := le_antisymm hminp hcon.1
    have e2 : min p (min q r) = q := le_antisymm hminq hcon.2.1
    exact hpq (e1.symm.trans e2)
  have hstrict2 : p < max p (max q r) ∨ q < max p (max q r) ∨
      r < max p (max q r) := by
    by_contra hcon
    push Not at hcon
    have e1 : p = max p (max q r) := le_antisymm hmaxp hcon.1
    have e2 : q = max p (max q r) := le_antisymm hmaxq hcon.2.1
    exact hpq (e1.trans e2.symm)
  constructor
  · have s1 : min p (min q r) * a ≤ p * a :=
      Nat.mul_le_mul_right a hminp
    have s2 : min p (min q r) * b ≤ q * b :=
      Nat.mul_le_mul_right b hminq
    have s3 : min p (min q r) * c ≤ r * c :=
      Nat.mul_le_mul_right c hminr
    rcases hstrict1 with h | h | h
    · have := (Nat.mul_lt_mul_right ha).mpr h; nlinarith
    · have := (Nat.mul_lt_mul_right hb).mpr h; nlinarith
    · have := (Nat.mul_lt_mul_right hc).mpr h; nlinarith
  · have s1 : p * a ≤ max p (max q r) * a :=
      Nat.mul_le_mul_right a hmaxp
    have s2 : q * b ≤ max p (max q r) * b :=
      Nat.mul_le_mul_right b hmaxq
    have s3 : r * c ≤ max p (max q r) * c :=
      Nat.mul_le_mul_right c hmaxr
    rcases hstrict2 with h | h | h
    · have := (Nat.mul_lt_mul_right ha).mpr h; nlinarith
    · have := (Nat.mul_lt_mul_right hb).mpr h; nlinarith
    · have := (Nat.mul_lt_mul_right hc).mpr h; nlinarith

/-- 奇素数积整除数据：全奇 `pqr ∣ N`；某轴二元时另两
奇素数积整除 `N`（220 §1 残余纯顶标记的合并形）。 -/
def OddProdDvd (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X : Finset (Sq p q r)) : Prop :=
  (p ≠ 2 → q ≠ 2 → r ≠ 2 → p * q * r ∣ X.card) ∧
  (p = 2 → q * r ∣ X.card) ∧ (q = 2 → p * r ∣ X.card) ∧
  (r = 2 → p * q ∣ X.card)

/-- 残余数据 ⇒ `OddProdDvd`。 -/
theorem oddProdDvd_of_residual (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)}
    (hres : SquareBatch9C.ResidualData p q r X Y) :
    OddProdDvd p q r X := by
  obtain ⟨hP, hQ, hR⟩ := hres
  have cop : ∀ {u v : ℕ}, u.Prime → v.Prime → u ≠ v →
      Nat.Coprime u v :=
    fun hu hv h => (Nat.coprime_primes hu hv).mpr h
  refine ⟨fun hp2 hq2 hr2 => ?_, fun hp2 => ?_, fun hq2 => ?_,
    fun hr2 => ?_⟩
  · have h1 : p * q ∣ X.card :=
      SquareBatch9C.mul_dvd_of_coprime_dvd (cop hp hq hpq)
        (hP hp2).2 (hQ hq2).2
    have hcop : Nat.Coprime (p * q) r :=
      Nat.Coprime.mul_left (cop hp hr hpr) (cop hq hr hqr)
    exact SquareBatch9C.mul_dvd_of_coprime_dvd hcop h1 (hR hr2).2
  · have hq2 : q ≠ 2 := fun e => hpq (by rw [hp2, e])
    have hr2 : r ≠ 2 := fun e => hpr (by rw [hp2, e])
    exact SquareBatch9C.mul_dvd_of_coprime_dvd (cop hq hr hqr)
      (hQ hq2).2 (hR hr2).2
  · have hp2 : p ≠ 2 := fun e => hpq (by rw [e, hq2])
    have hr2 : r ≠ 2 := fun e => hqr (by rw [hq2, e])
    exact SquareBatch9C.mul_dvd_of_coprime_dvd (cop hp hr hpr)
      (hP hp2).2 (hR hr2).2
  · have hp2 : p ≠ 2 := fun e => hpr (by rw [e, hr2])
    have hq2 : q ≠ 2 := fun e => hqr (by rw [e, hr2])
    exact SquareBatch9C.mul_dvd_of_coprime_dvd (cop hp hq hpq)
      (hP hp2).2 (hQ hq2).2

/-- 二元轴臂自动均匀：`ℓ = 2 ⇒ armTot = aCount`
（非零标签只有一个）。 -/
theorem armTot_eq_aCount_of_prime_eq_two {Y : Finset (Sq p q r)} :
    (p = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
    (q = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
    (r = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 2 =
      SquareStar.aCount (Y.image SquareStar.ePt) 2) := by
  obtain ⟨h0, h1, h2⟩ := SquareBatch9C.armTot_eq_of_uniform (Y := Y)
  refine ⟨fun hp2 => ?_, fun hq2 => ?_, fun hr2 => ?_⟩
  · subst hp2
    have huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0 := by
      intro a ha
      have ha1 : a = 1 := by
        revert a ha
        show ∀ a : ZMod 2, a ≠ 0 → a = 1
        decide
      rw [ha1]
      rfl
    have h := h0 huni
    simpa using h
  · subst hq2
    have huni : SquareStar.Uniform (Y.image SquareStar.ePt) 1 := by
      intro a ha
      have ha1 : a = 1 := by
        revert a ha
        show ∀ a : ZMod 2, a ≠ 0 → a = 1
        decide
      rw [ha1]
      rfl
    have h := h1 huni
    simpa using h
  · subst hr2
    have huni : SquareStar.Uniform (Y.image SquareStar.ePt) 2 := by
      intro a ha
      have ha1 : a = 1 := by
        revert a ha
        show ∀ a : ZMod 2, a ≠ 0 → a = 1
        decide
      rw [ha1]
      rfl
    have h := h2 huni
    simpa using h

/-- 低位单射 ⇒ 三轴切片基数界（219 §3 / 221 无对型）。 -/
theorem slice_card_le_of_low_inj (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)}
    (hinj : ∀ x ∈ X, ∀ x' ∈ X, lowP x = lowP x' →
      lowQ x = lowQ x' → lowR x = lowR x' → x = x') :
    (∀ a : ℕ, (X.filter fun x => lowP x = a).card ≤ q * r) ∧
    (∀ b : ℕ, (X.filter fun x => lowQ x = b).card ≤ p * r) ∧
    (∀ c : ℕ, (X.filter fun x => lowR x = c).card ≤ p * q) := by
  classical
  have key : ∀ {S : Finset (Sq p q r)} {f g : Sq p q r → ℕ}
      {u v : ℕ},
      (∀ x ∈ S, f x < u) → (∀ x ∈ S, g x < v) →
      (∀ x ∈ S, ∀ x' ∈ S, f x = f x' → g x = g x' → x = x') →
      S.card ≤ u * v := by
    intro S f g u v hf hg hinjS
    calc S.card = (S.image fun x => (f x, g x)).card :=
          (card_image_of_injOn (fun x hx x' hx' hEq => by
            have h1 : f x = f x' := congrArg Prod.fst hEq
            have h2 : g x = g x' := congrArg Prod.snd hEq
            exact hinjS x hx x' hx' h1 h2)).symm
      _ ≤ (range u ×ˢ range v).card := card_le_card (fun w hw => by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
          exact mem_product.mpr ⟨mem_range.mpr (hf x hx),
            mem_range.mpr (hg x hx)⟩)
      _ = u * v := by rw [card_product, card_range, card_range]
  refine ⟨fun a => key (fun x _ => lowQ_lt hq.pos x)
      (fun x _ => lowR_lt hr.pos x) ?_,
    fun b => key (fun x _ => lowP_lt hp.pos x)
      (fun x _ => lowR_lt hr.pos x) ?_,
    fun c => key (fun x _ => lowP_lt hp.pos x)
      (fun x _ => lowQ_lt hq.pos x) ?_⟩
  · intro x hx x' hx' h1 h2
    rw [mem_filter] at hx hx'
    exact hinj x hx.1 x' hx'.1 (hx.2.trans hx'.2.symm) h1 h2
  · intro x hx x' hx' h1 h2
    rw [mem_filter] at hx hx'
    exact hinj x hx.1 x' hx'.1 h1 (hx.2.trans hx'.2.symm) h2
  · intro x hx x' hx' h1 h2
    rw [mem_filter] at hx hx'
    exact hinj x hx.1 x' hx'.1 h1 h2 (hx.2.trans hx'.2.symm)

/-- `tableW` 不超过立方基数。 -/
theorem tableW_le_cube_card {X : Finset (Sq p q r)} (a b c j : ℕ) :
    SquareBatch5C.tableW X b j a c ≤ ((cube X a b c).card : ℤ) := by
  unfold SquareBatch5C.tableW
  exact_mod_cast card_le_card (filter_subset _ _)

/-- `tableW` 沿顶 q 求和 = 立方基数。 -/
theorem sum_tableW_eq_cube_card (hq : q.Prime)
    {X : Finset (Sq p q r)} (a b c : ℕ) :
    ∑ j ∈ range q, SquareBatch5C.tableW X b j a c =
      ((cube X a b c).card : ℤ) := by
  classical
  unfold SquareBatch5C.tableW
  rw [← Nat.cast_sum]
  congr 1
  exact (card_eq_sum_card_fiberwise (fun x _ => mem_range.mpr
    (topQ_lt hq.pos x))).symm

/-- `tableW = 立方基数 ⇒` 立方内顶 q 恒为 `j`。 -/
theorem topQ_eq_of_tableW_eq {X : Finset (Sq p q r)} {a b c j : ℕ}
    (h : SquareBatch5C.tableW X b j a c =
      ((cube X a b c).card : ℤ)) :
    ∀ x ∈ cube X a b c, topQ x = j := by
  classical
  unfold SquareBatch5C.tableW at h
  have hcard : ((cube X a b c).filter fun x => topQ x = j).card =
      (cube X a b c).card := by exact_mod_cast h
  have heq : (cube X a b c).filter (fun x => topQ x = j) =
      cube X a b c :=
    eq_of_subset_of_card_le (filter_subset _ _) hcard.ge
  intro x hx
  have hx' : x ∈ (cube X a b c).filter (fun x => topQ x = j) := by
    rw [heq]; exact hx
  exact (mem_filter.mp hx').2

/-- 中心线数据（轴跟踪版）：中心含字面顶线，且该线轴的
纯顶比较与素数整除同时成立（221 §1 吸收中心线的轴信息，
强于 9C `CenterLineData` 的三析取）。 -/
def CenterLineData10 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Sq p q r)) : Prop :=
  (∃ ℓ : Finset (Sq p q r), ℓ ⊆ centerCube Y ∧ IsTopLine ℓ ∧
    ((ℓ.card = p ∧ PureTopP Y ∧ p ∣ X.card) ∨
     (ℓ.card = q ∧ PureTopQ Y ∧ q ∣ X.card) ∨
     (ℓ.card = r ∧ PureTopR Y ∧ r ∣ X.card))) ∧
  topMoment (centerCube Y) = 0

/-- 全剥离非空中心 ⇒ `CenterLineData10`。 -/
theorem centerLineData10_of_peeled (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hline : LineUnion (centerCube Y))
    (hcenterpos : 0 < (centerCube Y).card) :
    CenterLineData10 p q r X Y := by
  obtain ⟨hℓ, -, -, htop⟩ :=
    SquareBatch9C.centerLineData_of_peeled hp hq hr hs hline
      hcenterpos
  obtain ⟨ℓ, hℓsub, hℓline, -⟩ := hℓ
  have hℓY : ℓ ⊆ Y := fun w hw => (mem_filter.mp (hℓsub hw)).1
  refine ⟨⟨ℓ, hℓsub, hℓline, ?_⟩, htop⟩
  rcases hℓline with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have hpure := SquareBatch9C.pureTopP_of_lineP_subset hp hℓY
    refine Or.inl ⟨card_lineP hp.pos x, hpure, ?_⟩
    have hd := dvd_card_of_pureTopP hp hs.symm hpure
    rwa [← hs.card_eq] at hd
  · have hpure := SquareBatch9C.pureTopQ_of_lineQ_subset hq hℓY
    refine Or.inr (Or.inl ⟨card_lineQ hq.pos x, hpure, ?_⟩)
    have hd := dvd_card_of_pureTopQ hq hs.symm hpure
    rwa [← hs.card_eq] at hd
  · have hpure := SquareBatch9C.pureTopR_of_lineR_subset hr hℓY
    refine Or.inr (Or.inr ⟨card_lineR hr.pos x, hpure, ?_⟩)
    have hd := dvd_card_of_pureTopR hr hs.symm hpure
    rwa [← hs.card_eq] at hd

/-- 221 共同假设 ⇒ `CenterLineData10`。 -/
theorem centerLineData10_of_hyps {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y) :
    CenterLineData10 p q r X Y := by
  obtain ⟨hp, hq, hr, -, -, -, hs, -, -, -, -, -, hline,
    hcenterpos⟩ := hhyps
  exact centerLineData10_of_peeled hp hq hr hs hline hcenterpos

/-- 不同素数 `ℓ + m < ℓ * m`（221 二型中心公式的严格性）。 -/
theorem prime_add_lt_mul {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : m.Prime)
    (hℓm : ℓ ≠ m) : ℓ + m < ℓ * m := by
  rcases eq_or_ne ℓ 2 with rfl | hℓ2
  · have hm3 : 3 ≤ m := by
      by_contra hcon
      push Not at hcon
      have hm2 := hm.two_le
      omega
    omega
  · rcases eq_or_ne m 2 with rfl | hm2
    · have hℓ3 : 3 ≤ ℓ := by
        by_contra hcon
        push Not at hcon
        have hℓ2' := hℓ.two_le
        omega
      omega
    · have hℓ3 : 3 ≤ ℓ := by
        by_contra hcon
        push Not at hcon
        have hℓ2' := hℓ.two_le
        omega
      have hm3 : 3 ≤ m := by
        by_contra hcon
        push Not at hcon
        have hm2' := hm.two_le
        omega
      nlinarith [Nat.mul_le_mul hℓ3 hm3]

/-- 四面体引理：4 点两两恰差两坐标、无坐标恒定 ⇒ 每坐标
像恰 2 值（221 §1 三对型立方结构）。 -/
theorem image_card_two_of_hamming {α : Type*} [DecidableEq α]
    {C : Finset α} {f g h : α → ℕ} (hcard : C.card = 4)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      (f x = f y ∧ g x ≠ g y ∧ h x ≠ h y) ∨
      (f x ≠ f y ∧ g x = g y ∧ h x ≠ h y) ∨
      (f x ≠ f y ∧ g x ≠ g y ∧ h x = h y))
    (hf : ¬ ∀ x ∈ C, ∀ y ∈ C, f x = f y)
    (hg : ¬ ∀ x ∈ C, ∀ y ∈ C, g x = g y)
    (hh : ¬ ∀ x ∈ C, ∀ y ∈ C, h x = h y) :
    (C.image f).card = 2 ∧ (C.image g).card = 2 ∧
    (C.image h).card = 2 := by
  classical
  have key : ∀ {u v w : α → ℕ},
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        (u x = u y ∧ v x ≠ v y ∧ w x ≠ w y) ∨
        (u x ≠ u y ∧ v x = v y ∧ w x ≠ w y) ∨
        (u x ≠ u y ∧ v x ≠ v y ∧ w x = w y)) →
      (¬ ∀ x ∈ C, ∀ y ∈ C, u x = u y) →
      (¬ ∀ x ∈ C, ∀ y ∈ C, v x = v y) →
      (¬ ∀ x ∈ C, ∀ y ∈ C, w x = w y) →
      (C.image u).card = 2 := by
    intro u v w hpair' hu hv hw
    have hge : 2 ≤ (C.image u).card := by
      push Not at hu
      obtain ⟨x, hx, y, hy, hxy⟩ := hu
      have hsub : {u x, u y} ⊆ C.image u := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact mem_image.mpr ⟨x, hx, rfl⟩
        · exact mem_image.mpr ⟨y, hy, rfl⟩
      calc 2 = ({u x, u y} : Finset ℕ).card := (card_pair hxy).symm
        _ ≤ (C.image u).card := card_le_card hsub
    have hle : (C.image u).card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨t, htimg, ht3⟩ := exists_subset_card_eq (show 3 ≤ (C.image u).card from hgt)
      obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.mp ht3
      have hi : i ∈ C.image u := htimg (by simp)
      have hj : j ∈ C.image u := htimg (by simp)
      have hk : k ∈ C.image u := htimg (by simp)
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
      have hxy : x ≠ y := fun e => hij (by rw [e])
      have hxz : x ≠ z := fun e => hik (by rw [e])
      have hyz : y ≠ z := fun e => hjk (by rw [e])
      have hsub3 : ({x, y, z} : Finset α) ⊆ C := by
        intro s hs
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact hx
        · exact hy
        · exact hz
      have hcard3 : ({x, y, z} : Finset α).card = 3 :=
        card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      obtain ⟨s, hsC, hsnot⟩ : ∃ s ∈ C, s ∉ ({x, y, z} : Finset α) := by
        by_contra hcon
        push Not at hcon
        have : C ⊆ ({x, y, z} : Finset α) := hcon
        have := card_le_card this
        omega
      have hsx : s ≠ x := fun e => hsnot (by rw [e]; exact mem_insert_self x _)
      have hsy : s ≠ y := fun e => hsnot (by rw [e]; exact mem_insert_of_mem (mem_insert_self y _))
      have hsz : s ≠ z := fun e => hsnot (by rw [e]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))
      have hsub4 : ({x, y, z, s} : Finset α) ⊆ C := by
        intro t' ht'
        simp only [mem_insert, mem_singleton] at ht'
        rcases ht' with rfl | rfl | rfl | rfl
        · exact hx
        · exact hy
        · exact hz
        · exact hsC
      have hcard4 : ({x, y, z, s} : Finset α).card = 4 :=
        card_eq_four.mpr ⟨x, y, z, s, hxy, hxz, fun e => hsx e.symm,
          hyz, fun e => hsy e.symm, fun e => hsz e.symm, rfl⟩
      have hCeq : C = {x, y, z, s} := by
        apply eq_of_subset_of_card_le _ (card_le_card hsub4)
        intro t ht
        by_contra htnot
        have hsub5 : insert t {x, y, z, s} ⊆ C :=
          insert_subset ht hsub4
        have hle5 := card_le_card hsub5
        rw [card_insert_of_notMem htnot, hcard4, hcard] at hle5
        omega
      -- 三点间 v 全等或 w 全等
      have pxy := hpair' x hx y hy hxy
      have pxz := hpair' x hx z hz hxz
      have pyz := hpair' y hy z hz hyz
      have hall : (v x = v y ∧ v y = v z) ∨ (w x = w y ∧ w y = w z) := by
        rcases pxy with ⟨h1, -, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, h1⟩
        · exact absurd h1 hij
        · rcases pxz with ⟨h2, -, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h2⟩
          · exact absurd h2 hik
          · exact Or.inl ⟨h1, h1.symm.trans h2⟩
          · rcases pyz with ⟨h3, -, -⟩ | ⟨-, h3, -⟩ | ⟨-, -, h3⟩
            · exact absurd h3 hjk
            · exact Or.inl ⟨h1, h3⟩
            · exact Or.inr ⟨h2.trans h3.symm, h3⟩
        · rcases pxz with ⟨h2, -, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h2⟩
          · exact absurd h2 hik
          · rcases pyz with ⟨h3, -, -⟩ | ⟨-, h3, -⟩ | ⟨-, -, h3⟩
            · exact absurd h3 hjk
            · exact Or.inl ⟨h2.trans h3.symm, h3⟩
            · exact Or.inr ⟨h1, h3⟩
          · exact Or.inr ⟨h1, h1.symm.trans h2⟩
      -- 第四点迫使 v 或 w 在全 C 恒定，矛盾
      have psx := hpair' s hsC x hx hsx
      have psy := hpair' s hsC y hy hsy
      have psz := hpair' s hsC z hz hsz
      rcases hall with ⟨hvxy, hvyz⟩ | ⟨hwxy, hwyz⟩
      · apply hv
        have hvs : v s = v x := by
          rcases psx with ⟨h1, h2, h3⟩ | ⟨-, h2, -⟩ | ⟨h1, h2, h3⟩
          · -- u s = u x, v s ≠ v x, w s ≠ w x
            have hwy : w s = w y := by
              rcases psy with ⟨h4, -, -⟩ | ⟨-, h4, -⟩ | ⟨-, -, h4⟩
              · exact absurd (h1.symm.trans h4) hij
              · exact absurd (h4.trans hvxy.symm) h2
              · exact h4
            have hwz : w s = w z := by
              rcases psz with ⟨h4, -, -⟩ | ⟨-, h4, -⟩ | ⟨-, -, h4⟩
              · exact absurd (h1.symm.trans h4) hik
              · exact absurd (h4.trans (hvxy.trans hvyz).symm) h2
              · exact h4
            have hwyz' : w y ≠ w z := by
              rcases pyz with ⟨h4, -, -⟩ | ⟨-, -, h4⟩ | ⟨-, h4, -⟩
              · exact absurd h4 hjk
              · exact h4
              · exact absurd h4 (not_not_intro hvyz)
            exact absurd (hwy.symm.trans hwz) hwyz'
          · exact h2
          · -- w s = w x, v s ≠ v x, u s ≠ u x
            have huy : u s = u y := by
              rcases psy with ⟨h4, -, -⟩ | ⟨-, h4, -⟩ | ⟨-, -, h4⟩
              · exact h4
              · exact absurd (h4.trans hvxy.symm) h2
              · have hwxy' : w x ≠ w y := by
                  rcases pxy with ⟨h5, -, -⟩ | ⟨-, -, h5⟩ | ⟨-, h5, -⟩
                  · exact absurd h5 hij
                  · exact h5
                  · exact absurd h5 (not_not_intro hvxy)
                exact absurd (h3.symm.trans h4) hwxy'
            have huz : u s = u z := by
              rcases psz with ⟨h4, -, -⟩ | ⟨-, h4, -⟩ | ⟨-, -, h4⟩
              · exact h4
              · exact absurd (h4.trans (hvxy.trans hvyz).symm) h2
              · have hwxz' : w x ≠ w z := by
                  rcases pxz with ⟨h5, -, -⟩ | ⟨-, -, h5⟩ | ⟨-, h5, -⟩
                  · exact absurd h5 hik
                  · exact h5
                  · exact absurd h5 (not_not_intro (hvxy.trans hvyz))
                exact absurd (h3.symm.trans h4) hwxz'
            exact absurd (huy.symm.trans huz) hjk
        have hvall : ∀ t ∈ C, v t = v x := by
          intro t ht
          rw [hCeq] at ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · rfl
          · exact hvxy.symm
          · exact (hvxy.trans hvyz).symm
          · exact hvs
        intro t ht t' ht'
        rw [hvall t ht, hvall t' ht']
      · apply hw
        have hws : w s = w x := by
          rcases psx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨-, -, h3⟩
          · have hvy : v s = v y := by
              rcases psy with ⟨h4, -, -⟩ | ⟨-, h4, -⟩ | ⟨-, -, h4⟩
              · exact absurd (h1.symm.trans h4) hij
              · exact h4
              · exact absurd (h4.trans hwxy.symm) h3
            have hvz : v s = v z := by
              rcases psz with ⟨h4, -, -⟩ | ⟨-, h4, -⟩ | ⟨-, -, h4⟩
              · exact absurd (h1.symm.trans h4) hik
              · exact h4
              · exact absurd (h4.trans (hwxy.trans hwyz).symm) h3
            have hvyz' : v y ≠ v z := by
              rcases pyz with ⟨h4, -, -⟩ | ⟨-, -, h4⟩ | ⟨-, h4, -⟩
              · exact absurd h4 hjk
              · exact absurd h4 (not_not_intro hwyz)
              · exact h4
            exact absurd (hvy.symm.trans hvz) hvyz'
          · have huy : u s = u y := by
              rcases psy with ⟨h4, -, -⟩ | ⟨-, h4, -⟩ | ⟨-, -, h4⟩
              · exact h4
              · have hvxy' : v x ≠ v y := by
                  rcases pxy with ⟨h5, -, -⟩ | ⟨-, -, h5⟩ | ⟨-, h5, -⟩
                  · exact absurd h5 hij
                  · exact absurd h5 (not_not_intro hwxy)
                  · exact h5
                exact absurd (h2.symm.trans h4) hvxy'
              · exact absurd (h4.trans hwxy.symm) h3
            have huz : u s = u z := by
              rcases psz with ⟨h4, -, -⟩ | ⟨-, h4, -⟩ | ⟨-, -, h4⟩
              · exact h4
              · have hvxz' : v x ≠ v z := by
                  rcases pxz with ⟨h5, -, -⟩ | ⟨-, -, h5⟩ | ⟨-, h5, -⟩
                  · exact absurd h5 hik
                  · exact absurd h5 (not_not_intro (hwxy.trans hwyz))
                  · exact h5
                exact absurd (h2.symm.trans h4) hvxz'
              · exact absurd (h4.trans (hwxy.trans hwyz).symm) h3
            exact absurd (huy.symm.trans huz) hjk
          · exact h3
        have hwall : ∀ t ∈ C, w t = w x := by
          intro t ht
          rw [hCeq] at ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · rfl
          · exact hwxy.symm
          · exact (hwxy.trans hwyz).symm
          · exact hws
        intro t ht t' ht'
        rw [hwall t ht, hwall t' ht']
    omega
  refine ⟨key hpair hf hg hh, key ?_ hg hh hf, key ?_ hh hf hg⟩
  · intro x hx y hy hne
    rcases hpair x hx y hy hne with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inr ⟨h2, h3, h1⟩)
    · exact Or.inl ⟨h2, h3, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h3, h1⟩)
  · intro x hx y hy hne
    rcases hpair x hx y hy hne with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h3, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h3, h1, h2⟩)
    · exact Or.inl ⟨h3, h1, h2⟩

/-! ## 2. 各核心第十批数据（`Extra10`） -/

/-- 219 立方核心第十批数据：活跃对 mask 比值界（inactive
臂总量为尺）、inactive `aCount ≤ armTot`、臂下界、二元
inactive 臂等式、见证立方界。 -/
def Modal219CubeExtra10 (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] (X Y : Finset (Sq p q r)) : Prop :=
  ((min p q * SquareStar.armTot (Y.image SquareStar.ePt) 2 <
      X.card ∧
    X.card < max p q * SquareStar.armTot (Y.image SquareStar.ePt) 2 ∧
    SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤
      SquareStar.armTot (Y.image SquareStar.ePt) 2 ∧
    (r = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 2 =
      SquareStar.aCount (Y.image SquareStar.ePt) 2)) ∨
   (min p r * SquareStar.armTot (Y.image SquareStar.ePt) 1 <
      X.card ∧
    X.card < max p r * SquareStar.armTot (Y.image SquareStar.ePt) 1 ∧
    SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤
      SquareStar.armTot (Y.image SquareStar.ePt) 1 ∧
    (q = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1)) ∨
   (min q r * SquareStar.armTot (Y.image SquareStar.ePt) 0 <
      X.card ∧
    X.card < max q r * SquareStar.armTot (Y.image SquareStar.ePt) 0 ∧
    SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤
      SquareStar.armTot (Y.image SquareStar.ePt) 0 ∧
    (p = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0))) ∧
  (p - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 0 ∧
   q - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 1 ∧
   r - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 2) ∧
  ∃ a b c : ℕ, 2 ≤ (cube X a b c).card ∧
    ((cube X a b c).card ≤ p ∨ (cube X a b c).card ≤ q ∨
     (cube X a b c).card ≤ r)

/-- 219 单点核心第十批数据：三轴切片界、`ΣaCount ≤ N`、
每臂上界、二元臂等式。 -/
def Modal219SingletonExtra10 (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] (X Y : Finset (Sq p q r)) : Prop :=
  ((∀ a : ℕ, (X.filter fun x => lowP x = a).card ≤ q * r) ∧
   (∀ b : ℕ, (X.filter fun x => lowQ x = b).card ≤ p * r) ∧
   (∀ c : ℕ, (X.filter fun x => lowR x = c).card ≤ p * q)) ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 +
    SquareStar.aCount (Y.image SquareStar.ePt) 1 +
    SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ X.card ∧
  SquareStar.armTot (Y.image SquareStar.ePt) 0 ≤
    X.card - ((q - 1) + (r - 1)) ∧
  SquareStar.armTot (Y.image SquareStar.ePt) 1 ≤
    X.card - ((p - 1) + (r - 1)) ∧
  SquareStar.armTot (Y.image SquareStar.ePt) 2 ≤
    X.card - ((p - 1) + (q - 1)) ∧
  (p = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 0 =
    SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (q = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 1 =
    SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  (r = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 2 =
    SquareStar.aCount (Y.image SquareStar.ePt) 2)

/-- 220 大立方核心第十批数据。 -/
def TilesOfBigCube220Extra10 (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] (X Y : Finset (Sq p q r)) : Prop :=
  OddProdDvd p q r X ∧ q ≤ X.card ∧
  q ≤ SquareBatch7C.cubeBound p q r ∧ X.Nonempty ∧
  (5 ≤ q → ∃ a b c : ℕ, q ≤ (cube X a b c).card ∧
    (SquareBatch4C.PlanarCube (cube X a b c) ∨
     SquareBatch4C.TripleType X))

/-- 220 `q² ∣ N` 核心第十批数据：合并整除与 `q² ≤ N`。 -/
def TilesOfSqDvd220Extra10 (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] (X Y : Finset (Sq p q r)) : Prop :=
  OddProdDvd p q r X ∧
  (p ≠ 2 → r ≠ 2 → p * r * q ^ 2 ∣ X.card) ∧
  (p = 2 → r * q ^ 2 ∣ X.card) ∧
  (r = 2 → p * q ^ 2 ∣ X.card) ∧
  q ^ 2 ≤ X.card

/-- 220 二元比较核心第十批数据。 -/
def BinaryComparator220Extra10 (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] (X Y : Finset (Sq p q r)) : Prop :=
  OddProdDvd p q r X ∧ p * r ∣ X.card ∧
  (PureTopQ Y → 2 * p * r ∣ X.card) ∧
  SquareStar.armTot (Y.image SquareStar.ePt) 1 =
    SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  p * r ≤ X.card

/-- 220 单射层小 k 核心第十批数据：顶 q 标签只依赖低位
q 切片、`tableW` 行和、整除。 -/
def GridTiles220InjectiveSmallExtra10 (p q r : ℕ) [NeZero p]
    [NeZero q] [NeZero r] (X Y : Finset (Sq p q r)) (k : ℕ) :
    Prop :=
  OddProdDvd p q r X ∧ k ∣ X.card ∧ p * q * r ∣ X.card ∧
  (∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
    ∀ x ∈ cube X a b c, topQ x = j) ∧
  ∀ a < p, ∀ b < q, ∀ c < r,
    ∑ j ∈ range q, SquareBatch5C.tableW X b j a c = (k : ℤ)

/-- 220 非单射层小 k 核心第十批数据：见证 `tableW < k`、
行和、整除。 -/
def GridTiles220NonInjectiveSmallExtra10 (p q r : ℕ) [NeZero p]
    [NeZero q] [NeZero r] (X Y : Finset (Sq p q r)) (k : ℕ) :
    Prop :=
  OddProdDvd p q r X ∧ k ∣ X.card ∧ p * q * r ∣ X.card ∧
  (∃ b < q, ∀ j < q, ∃ a < p, ∃ c < r,
    SquareBatch5C.tableW X b j a c < (k : ℤ)) ∧
  ∀ a < p, ∀ b < q, ∀ c < r,
    ∑ j ∈ range q, SquareBatch5C.tableW X b j a c = (k : ℤ)

/-- 221 三重型核心第十批数据：中心比值界与 `a_i < center`。 -/
def Triple221Extra10 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Sq p q r)) : Prop :=
  CenterLineData10 p q r X Y ∧
  min p (min q r) * (centerCube Y).card < X.card ∧
  X.card < max p (max q r) * (centerCube Y).card ∧
  3 ≤ (centerCube Y).card ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 <
    (centerCube Y).card ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 1 <
    (centerCube Y).card ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 2 <
    (centerCube Y).card

/-- 221 恰一对型核心第十批数据：逐对型蕴含的 mask 比值界
与中心/inactive 计数约束。 -/
def OneType221Extra10 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Sq p q r)) : Prop :=
  CenterLineData10 p q r X Y ∧
  (SquareBatch4C.PairType01 X →
    min p q * (SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      SquareStar.aCount (Y.image SquareStar.ePt) 1) < X.card ∧
    X.card < max p q *
      (SquareStar.aCount (Y.image SquareStar.ePt) 0 +
       SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
    (centerCube Y).card +
      SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
    (r = 2 → (centerCube Y).card +
      SquareStar.aCount (Y.image SquareStar.ePt) 2 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      SquareStar.aCount (Y.image SquareStar.ePt) 1)) ∧
  (SquareBatch4C.PairType02 X →
    min p r * (SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      SquareStar.aCount (Y.image SquareStar.ePt) 2) < X.card ∧
    X.card < max p r *
      (SquareStar.aCount (Y.image SquareStar.ePt) 0 +
       SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
    (centerCube Y).card +
      SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
    (q = 2 → (centerCube Y).card +
      SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      SquareStar.aCount (Y.image SquareStar.ePt) 2)) ∧
  (SquareBatch4C.PairType12 X →
    min q r * (SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      SquareStar.aCount (Y.image SquareStar.ePt) 2) < X.card ∧
    X.card < max q r *
      (SquareStar.aCount (Y.image SquareStar.ePt) 1 +
       SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
    (centerCube Y).card +
      SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
    (p = 2 → (centerCube Y).card +
      SquareStar.aCount (Y.image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      SquareStar.aCount (Y.image SquareStar.ePt) 2))

/-- 221 恰二对型核心第十批数据：共素数参数的中心公式与
`center < a_common`（221 §§3–5 中心质量比值面）。 -/
def TwoType221Extra10 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Sq p q r)) : Prop :=
  CenterLineData10 p q r X Y ∧
  ((∃ t : ℕ, 0 < t ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 1 = r * t ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 2 = q * t ∧
      (centerCube Y).card + q * r * t =
        SquareStar.aCount (Y.image SquareStar.ePt) 0 + (q + r) * t ∧
      (centerCube Y).card <
        SquareStar.aCount (Y.image SquareStar.ePt) 0) ∨
   (∃ t : ℕ, 0 < t ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 0 = r * t ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 2 = p * t ∧
      (centerCube Y).card + p * r * t =
        SquareStar.aCount (Y.image SquareStar.ePt) 1 + (p + r) * t ∧
      (centerCube Y).card <
        SquareStar.aCount (Y.image SquareStar.ePt) 1) ∨
   (∃ t : ℕ, 0 < t ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 0 = q * t ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 1 = p * t ∧
      (centerCube Y).card + p * q * t =
        SquareStar.aCount (Y.image SquareStar.ePt) 2 + (p + q) * t ∧
      (centerCube Y).card <
        SquareStar.aCount (Y.image SquareStar.ePt) 2))

/-- 221 三对型核心第十批数据：armTot 精确值六置换与每
立方三顶像恰 2 值（四面体结构）。 -/
def ThreeType221Extra10 (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] (X Y : Finset (Sq p q r)) : Prop :=
  CenterLineData10 p q r X Y ∧
  ((p = 2 ∧ q = 3 ∧ r = 5 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 0 = 30 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 1 = 40 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 2 = 48) ∨
   (p = 2 ∧ q = 5 ∧ r = 3 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 0 = 30 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 1 = 48 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 2 = 40) ∨
   (p = 3 ∧ q = 2 ∧ r = 5 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 0 = 40 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 1 = 30 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 2 = 48) ∨
   (p = 3 ∧ q = 5 ∧ r = 2 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 0 = 40 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 1 = 48 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 2 = 30) ∨
   (p = 5 ∧ q = 2 ∧ r = 3 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 0 = 48 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 1 = 30 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 2 = 40) ∨
   (p = 5 ∧ q = 3 ∧ r = 2 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 0 = 48 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 1 = 40 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 2 = 30)) ∧
  ∀ a < p, ∀ b < q, ∀ c < r,
    ((cube X a b c).image topP).card = 2 ∧
    ((cube X a b c).image topQ).card = 2 ∧
    ((cube X a b c).image topR).card = 2

/-- 221 无对型核心第十批数据：切片界、中心计数、二元臂。 -/
def NoneType221Extra10 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Sq p q r)) : Prop :=
  CenterLineData10 p q r X Y ∧
  ((∀ a : ℕ, (X.filter fun x => lowP x = a).card ≤ q * r) ∧
   (∀ b : ℕ, (X.filter fun x => lowQ x = b).card ≤ p * r) ∧
   (∀ c : ℕ, (X.filter fun x => lowR x = c).card ≤ p * q)) ∧
  (centerCube Y).card +
    (SquareStar.aCount (Y.image SquareStar.ePt) 0 +
     SquareStar.aCount (Y.image SquareStar.ePt) 1 +
     SquareStar.aCount (Y.image SquareStar.ePt) 2) ≤ X.card ∧
  (centerCube Y).card < X.card ∧
  (p = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 0 =
    SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (q = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 1 =
    SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  (r = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 2 =
    SquareStar.aCount (Y.image SquareStar.ePt) 2)

/-! ## 3. 219 模态核心带数据缩减 -/

/-- **219 立方模态核心（第十批带数据版，未证）**：在 9C 核心
假设外带 `Modal219CubeExtra10`（活跃对 mask 比值界等）；
剩余本体 = 219 §2 offblock 消失 + 局部压缩特征向量。 -/
def Modal219CubeCore10 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → (centerCube Y).card = 0 →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∀ a b c : ℕ, SquareBatch4C.PlanarCube (cube X a b c)) →
    (∃ a b c : ℕ, 2 ≤ (cube X a b c).card) →
    (SquareBatch4C.PairType01 X ∨ SquareBatch4C.PairType02 X ∨
      SquareBatch4C.PairType12 X) →
    ((X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        SquareStar.aCount (Y.image SquareStar.ePt) 1 =
        SquareStar.armTot (Y.image SquareStar.ePt) 2) ∨
     (X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        SquareStar.aCount (Y.image SquareStar.ePt) 2 =
        SquareStar.armTot (Y.image SquareStar.ePt) 1) ∨
     (X.card = q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        SquareStar.aCount (Y.image SquareStar.ePt) 2 =
        SquareStar.armTot (Y.image SquareStar.ePt) 0)) →
    ((¬ SquareBatch4C.PairType12 X ∧ ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x') ∨
       (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topR x = topR x')) ∧
      (cube X a b c).card ≤ p) ∨
    (¬ SquareBatch4C.PairType02 X ∧ ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topQ x ≠ topQ x') ∧
      ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topP x = topP x') ∨
       (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topR x = topR x')) ∧
      (cube X a b c).card ≤ q) ∨
    (¬ SquareBatch4C.PairType01 X ∧ ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x') ∧
      ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topP x = topP x') ∨
       (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x')) ∧
      (cube X a b c).card ≤ r)) →
    (¬ SquareBatch4C.TripleType X ∧
     ((SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
       SquareStar.armTot (Y.image SquareStar.ePt) 0 =
         (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
       SquareStar.armTot (Y.image SquareStar.ePt) 1 =
         (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∨
      (SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
       SquareStar.armTot (Y.image SquareStar.ePt) 0 =
         (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
       SquareStar.armTot (Y.image SquareStar.ePt) 2 =
         (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∨
      (SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
       SquareStar.armTot (Y.image SquareStar.ePt) 1 =
         (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
       SquareStar.armTot (Y.image SquareStar.ePt) 2 =
         (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)) ∧
     ((p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
       q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card) ∨
      (p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
       r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card) ∨
      (q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
       r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card)) ∧
     ∃ a b c : ℕ, 2 ≤ (cube X a b c).card ∧
       (cube X a b c).card ≤ SquareBatch7C.cubeBound p q r ∧
       SquareBatch4C.PlanarCube (cube X a b c)) →
    Modal219CubeExtra10 p q r X Y →
    ∃ A : Finset (Sq p q r), A ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, SquareBatch2B.proj X A w x = (α : ℂ) * w x

/-- 带数据核心10 ⇒ 9C 立方模态核心。 -/
theorem modal219CubeCore9_of_core10 (hcore : Modal219CubeCore10) :
    SquareBatch9C.Modal219CubeCore9 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR hplanar hcube hpair hdata hcommon hdata9
  have ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  obtain ⟨hb0, hb1, hb2⟩ := armTot_eq_aCount_of_prime_eq_two (Y := Y)
  have hratio :
      (min p q * SquareStar.armTot (Y.image SquareStar.ePt) 2 <
          X.card ∧
        X.card <
          max p q * SquareStar.armTot (Y.image SquareStar.ePt) 2 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤
          SquareStar.armTot (Y.image SquareStar.ePt) 2 ∧
        (r = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 2 =
          SquareStar.aCount (Y.image SquareStar.ePt) 2)) ∨
      (min p r * SquareStar.armTot (Y.image SquareStar.ePt) 1 <
          X.card ∧
        X.card <
          max p r * SquareStar.armTot (Y.image SquareStar.ePt) 1 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤
          SquareStar.armTot (Y.image SquareStar.ePt) 1 ∧
        (q = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 1 =
          SquareStar.aCount (Y.image SquareStar.ePt) 1)) ∨
      (min q r * SquareStar.armTot (Y.image SquareStar.ePt) 0 <
          X.card ∧
        X.card <
          max q r * SquareStar.armTot (Y.image SquareStar.ePt) 0 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤
          SquareStar.armTot (Y.image SquareStar.ePt) 0 ∧
        (p = 2 → SquareStar.armTot (Y.image SquareStar.ePt) 0 =
          SquareStar.aCount (Y.image SquareStar.ePt) 0)) := by
    rcases hdata with ⟨hN, harm⟩ | ⟨hN, harm⟩ | ⟨hN, harm⟩
    · obtain ⟨h1, h2⟩ := ratio_pair hpq ha0 ha1
      refine Or.inl ⟨by rw [← harm, hN]; exact h1,
        by rw [← harm, hN]; exact h2,
        SquareBatch2B.aCount_le_armTot hp hq hr 2, hb2⟩
    · obtain ⟨h1, h2⟩ := ratio_pair hpr ha0 ha2
      refine Or.inr (Or.inl ⟨by rw [← harm, hN]; exact h1,
        by rw [← harm, hN]; exact h2,
        SquareBatch2B.aCount_le_armTot hp hq hr 1, hb1⟩)
    · obtain ⟨h1, h2⟩ := ratio_pair hqr ha1 ha2
      refine Or.inr (Or.inr ⟨by rw [← harm, hN]; exact h1,
        by rw [← harm, hN]; exact h2,
        SquareBatch2B.aCount_le_armTot hp hq hr 0, hb0⟩)
  have hcube' := hcube
  obtain ⟨a, b, c, hge⟩ := hcube'
  have hwit : ∃ a b c : ℕ, 2 ≤ (cube X a b c).card ∧
      ((cube X a b c).card ≤ p ∨ (cube X a b c).card ≤ q ∨
       (cube X a b c).card ≤ r) := by
    refine ⟨a, b, c, hge, ?_⟩
    rcases hcommon with ⟨-, hcom⟩ | ⟨-, hcom⟩ | ⟨-, hcom⟩
    · exact Or.inl (hcom a b c).2.2
    · exact Or.inr (Or.inl (hcom a b c).2.2)
    · exact Or.inr (Or.inr (hcom a b c).2.2)
  exact hcore hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
    hplanar hcube hpair hdata hcommon hdata9
    ⟨hratio, SquareBatch8C.armTot_lower_bounds hp hq hr hY, hwit⟩

/-- **219 单点模态核心（第十批带数据版，未证）**：带
`Modal219SingletonExtra10`（切片界等）；剩余本体 = 219 §3
直线分量对角标量特征向量。 -/
def Modal219SingletonCore10 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → (centerCube Y).card = 0 →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∀ a b c : ℕ, SquareBatch4C.PlanarCube (cube X a b c)) →
    (∀ a b c : ℕ, (cube X a b c).card ≤ 1) →
    ¬ SquareBatch4C.PairType01 X → ¬ SquareBatch4C.PairType02 X →
    ¬ SquareBatch4C.PairType12 X → X.card ≤ p * q * r →
    Y.card = SquareStar.armTot (Y.image SquareStar.ePt) 0 +
      SquareStar.armTot (Y.image SquareStar.ePt) 1 +
      SquareStar.armTot (Y.image SquareStar.ePt) 2 →
    p - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 0 →
    q - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 1 →
    r - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 2 →
    (p - 1) + (q - 1) + (r - 1) ≤ X.card →
    (X.card < p * q * r ∨ SquareMissing.TilesG X) →
    (¬ SquareBatch4C.TripleType X ∧
     (∀ x ∈ X, ∀ x' ∈ X, lowP x = lowP x' → lowQ x = lowQ x' →
       lowR x = lowR x' → x = x') ∧
     0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
     0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
     0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
     SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤
       SquareStar.armTot (Y.image SquareStar.ePt) 0 ∧
     SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤
       SquareStar.armTot (Y.image SquareStar.ePt) 1 ∧
     SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤
       SquareStar.armTot (Y.image SquareStar.ePt) 2) →
    Modal219SingletonExtra10 p q r X Y →
    ∃ A : Finset (Sq p q r), A ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, SquareBatch2B.proj X A w x = (α : ℂ) * w x

/-- 带数据核心10 ⇒ 9C 单点模态核心。 -/
theorem modal219SingletonCore9_of_core10
    (hcore : Modal219SingletonCore10) :
    SquareBatch9C.Modal219SingletonCore9 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR hplanar hle h01 h02 h12 hNle hpart harmlo0
    harmlo1 harmlo2 hNlower htiles hdata9
  have hdata9' := hdata9
  obtain ⟨-, hinj, -, -, -, hle0, hle1, hle2⟩ := hdata9'
  obtain ⟨hb0, hb1, hb2⟩ := armTot_eq_aCount_of_prime_eq_two (Y := Y)
  have hN : X.card = SquareStar.armTot (Y.image SquareStar.ePt) 0 +
      SquareStar.armTot (Y.image SquareStar.ePt) 1 +
      SquareStar.armTot (Y.image SquareStar.ePt) 2 := by
    rw [hs.card_eq]; exact hpart
  exact hcore hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
    hplanar hle h01 h02 h12 hNle hpart harmlo0 harmlo1 harmlo2
    hNlower htiles hdata9
    ⟨slice_card_le_of_low_inj hp hq hr hinj, by omega, by omega,
      by omega, by omega, hb0, hb1, hb2⟩

/-! ## 4. 220 比较与小 k 网格核心带数据缩减 -/

/-- **220 大立方核心（第十批带数据版，未证）**：带
`TilesOfBigCube220Extra10`；剩余本体 = 220 §§2–4 product
图/shear。 -/
def TilesOfBigCube22010 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    ¬ (∀ a b c, (cube X a b c).card < q) →
    ¬ (5 ≤ q ∧ p < q ∧ r < q) →
    X.card ≤ SquareBatch7C.cubeBound p q r * (p * q * r) →
    (q = 2 ∨ q = 3 ∨ (5 ≤ q ∧ (q < p ∨ q < r))) →
    (∃ a b c : ℕ, q ≤ (cube X a b c).card ∧
      (cube X a b c).card ≤ SquareBatch7C.cubeBound p q r ∧
      (5 ≤ q → SquareBatch4C.PlanarCube (cube X a b c) ∨
        SquareBatch4C.TripleType X)) →
    (SquareBatch9C.ResidualData p q r X Y ∧
     ∀ a b c : ℕ, (cube X a b c).card ≤ p ∨ (cube X a b c).card ≤ q ∨
       (cube X a b c).card ≤ r ∨ (cube X a b c).card ≤ 4) →
    TilesOfBigCube220Extra10 p q r X Y →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 带数据核心10 ⇒ 9C 大立方核心。 -/
theorem tilesOfBigCube2209_of_core10
    (hcore : TilesOfBigCube22010) :
    SquareBatch9C.TilesOfBigCube2209 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR hres hbig hnotlarge hbound hqcase hwit hdata9
  have hwit' := hwit
  obtain ⟨a, b, c, hqle, hboundle, hplanar'⟩ := hwit'
  have hqN : q ≤ X.card :=
    le_trans hqle (card_le_card (filter_subset _ _))
  have hX' := hX
  obtain ⟨x0, hx0, -⟩ := hX'
  exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres
    hbig hnotlarge hbound hqcase hwit hdata9
    ⟨oddProdDvd_of_residual hp hq hr hpq hpr hqr hdata9.1, hqN,
      le_trans hqle hboundle, ⟨x0, hx0⟩,
      fun h5 => ⟨a, b, c, hqle, hplanar' h5⟩⟩

/-- **220 `q² ∣ N` 核心（第十批带数据版，未证）**：带
`TilesOfSqDvd220Extra10`（合并整除）；剩余本体 = 220 §5
二元 `N = D²F` 特征二入射 + shear 铺砌。 -/
def TilesOfSqDvd22010 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    q ^ 2 ∣ X.card →
    ¬ (5 ≤ q ∧ p < q ∧ r < q ∧ p ≠ 2 ∧ r ≠ 2) →
    (p ≠ 2 → p ∣ X.card) → (r ≠ 2 → r ∣ X.card) →
    X.card ≤ SquareBatch7C.cubeBound p q r * (p * q * r) →
    (q = 2 ∨ q = 3 ∨
     (5 ≤ q ∧ p ≠ 2 ∧ r ≠ 2 ∧ q < p ∧ q < r ∧
       p * r * q ^ 2 ∣ X.card) ∨
     (5 ≤ q ∧ p ≠ 2 ∧ r ≠ 2 ∧ ((p < q ∧ q < r) ∨ (r < q ∧ q < p)) ∧
       X.card = p * r * q ^ 2 ∧
       ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = q) ∨
     (5 ≤ q ∧ p = 2 ∧ r < q ∧ ∃ t : ℕ, X.card = r * q ^ 2 * t ∧
       q * t ≤ 2 * SquareBatch7C.cubeBound p q r) ∨
     (5 ≤ q ∧ r = 2 ∧ p < q ∧ ∃ t : ℕ, X.card = p * q ^ 2 * t ∧
       q * t ≤ 2 * SquareBatch7C.cubeBound p q r) ∨
     (5 ≤ q ∧ p = 2 ∧ q < r ∧ ∃ t : ℕ, t ≤ 2 ∧
       X.card = r * q ^ 2 * t ∧
       (t = 2 → ∀ a < p, ∀ b < q, ∀ c < r,
         (cube X a b c).card = q)) ∨
     (5 ≤ q ∧ r = 2 ∧ q < p ∧ ∃ t : ℕ, t ≤ 2 ∧
       X.card = p * q ^ 2 * t ∧
       (t = 2 → ∀ a < p, ∀ b < q, ∀ c < r,
         (cube X a b c).card = q))) →
    (SquareBatch9C.ResidualData p q r X Y ∧
     (q = 2 → p * r * 4 ∣ X.card) ∧
     (∀ t : ℕ, X.card = r * q ^ 2 * t → 0 < t) ∧
     (∀ t : ℕ, X.card = p * q ^ 2 * t → 0 < t)) →
    TilesOfSqDvd220Extra10 p q r X Y →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 带数据核心10 ⇒ 9C `q² ∣ N` 核心。 -/
theorem tilesOfSqDvd2209_of_core10 (hcore : TilesOfSqDvd22010) :
    SquareBatch9C.TilesOfSqDvd2209 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR hres hqdvd hnotlarge hpdvd hrdvd hbound hcase hdata9
  have hX' := hX
  obtain ⟨x0, hx0, -⟩ := hX'
  have hNpos : 0 < X.card := card_pos.mpr ⟨x0, hx0⟩
  have copPQ : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have copPR : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
  have copRQ : Nat.Coprime r q :=
    (Nat.coprime_primes hr hq).mpr (fun e => hqr e.symm)
  refine hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres
    hqdvd hnotlarge hpdvd hrdvd hbound hcase hdata9
    ⟨oddProdDvd_of_residual hp hq hr hpq hpr hqr hdata9.1,
      fun hp2 hr2 => ?_, fun hp2 => ?_, fun hr2 => ?_,
      Nat.le_of_dvd hNpos hqdvd⟩
  · have hpr_dvd : p * r ∣ X.card :=
      SquareBatch9C.mul_dvd_of_coprime_dvd copPR (hpdvd hp2)
        (hrdvd hr2)
    have hcop : Nat.Coprime (p * r) (q ^ 2) :=
      Nat.Coprime.mul_left (copPQ.pow_right 2) (copRQ.pow_right 2)
    exact SquareBatch9C.mul_dvd_of_coprime_dvd hcop hpr_dvd hqdvd
  · have hr2 : r ≠ 2 := fun e => hpr (by rw [hp2, e])
    exact SquareBatch9C.mul_dvd_of_coprime_dvd
      (copRQ.pow_right 2) (hrdvd hr2) hqdvd
  · have hp2 : p ≠ 2 := fun e => hpr (by rw [e, hr2])
    exact SquareBatch9C.mul_dvd_of_coprime_dvd
      (copPQ.pow_right 2) (hpdvd hp2) hqdvd

/-- **220 二元比较核心（第十批带数据版，未证）**：带
`BinaryComparator220Extra10`；剩余本体 = 220 §1 二元例外
孔洞比较 + §5 shear。 -/
def BinaryComparator22010 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    ∀ L R : Finset (Sq p q r), L ⊆ centerCube Y →
      R ⊆ centerCube Y → Disjoint L R → L ∪ R = centerCube Y →
      LineUnion L → (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) →
      topMoment R = 0 → R.Nonempty →
    q = 2 →
    (((∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
        ∃ z ∈ R, topP z = topP y ∧ topR z = topR y) ∧
      (∃ y ∈ Y, ∃ z ∈ Y, y.1 = z.1 ∧ y.2.2 = z.2.2 ∧
        lowQ y ≠ lowQ z) ∧
      p ∣ X.card ∧ r ∣ X.card ∧ (PureTopQ Y → 4 ∣ X.card)) ∨
     ((∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ z ∈ R, topP z ≠ topP y ∨ topR z ≠ topR y) ∧
      (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ z ∈ R, topP z = topP y ∨ topR z = topR y) ∧
      (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ y' ∈ Y, lowP y' = 0 → lowQ y' ≠ 0 → lowR y' = 0 →
        topP y = topP y' ∧ topR y = topR y') ∧
      ∃ u v : ℕ,
        (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          topP y = u ∧ topR y = v) ∧
        (∀ z ∈ R, topP z ≠ u ∨ topR z ≠ v) ∧
        (∀ z ∈ R, topP z = u ∨ topR z = v)) ∨
     (¬ (∀ a b c, (cube X a b c).card < q) ∧
      ∃ a b c : ℕ, 2 ≤ (cube X a b c).card ∧
        (cube X a b c).card ≤ SquareBatch7C.cubeBound p q r ∧
        (SquareBatch4C.PairType01 X ∨ SquareBatch4C.PairType02 X ∨
         SquareBatch4C.PairType12 X ∨
         SquareBatch4C.TripleType X)) ∨
     (¬ PureTopQ Y ∧
      ((∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
          ∃ z ∈ R, topP z = topP y ∧ topR z = topR y) ∨
       (∃ y zP zR zM : Sq p q r, y ∈ Y ∧ zP ∈ Y ∧ zR ∈ Y ∧ zM ∈ Y ∧
          lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
          lowP zP = 0 ∧ lowQ zP = 0 ∧ lowR zP = 0 ∧
          lowP zR = 0 ∧ lowQ zR = 0 ∧ lowR zR = 0 ∧
          lowP zM = 0 ∧ lowQ zM = 0 ∧ lowR zM = 0 ∧
          topP y ≠ topP zP ∧ topR y = topR zP ∧
          topR y ≠ topR zR ∧ topP y = topP zR ∧
          topP y ≠ topP zM ∧ topR y ≠ topR zM) ∨
       ((∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          ∀ z ∈ R, topP z ≠ topP y ∨ topR z ≠ topR y) ∧
        (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          ∀ z ∈ R, topP z = topP y ∨ topR z = topR y) ∧
        (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          ∀ y' ∈ Y, lowP y' = 0 → lowQ y' ≠ 0 → lowR y' = 0 →
          topP y = topP y' ∧ topR y = topR y'))))) →
    (PureTopP Y ∧ PureTopR Y ∧ p ∣ X.card ∧ r ∣ X.card ∧
      p ≠ 2 ∧ r ≠ 2) →
    BinaryComparator220Extra10 p q r X Y →
    (SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) ∨
      (PureTopQ Y ∧ X.Nonempty ∧
        (∀ a b c, (cube X a b c).card < q) ∧
        ∃ y zP zR zM : Sq p q r, y ∈ Y ∧ zP ∈ Y ∧ zR ∈ Y ∧ zM ∈ Y ∧
          lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
          lowP zP = 0 ∧ lowQ zP = 0 ∧ lowR zP = 0 ∧
          lowP zR = 0 ∧ lowQ zR = 0 ∧ lowR zR = 0 ∧
          lowP zM = 0 ∧ lowQ zM = 0 ∧ lowR zM = 0 ∧
          topP y ≠ topP zP ∧ topR y = topR zP ∧
          topR y ≠ topR zR ∧ topP y = topP zR ∧
          topP y ≠ topP zM ∧ topR y ≠ topR zM)

/-- 带数据核心10 ⇒ 9C 二元比较核心。 -/
theorem binaryComparator2209_of_core10
    (hcore : BinaryComparator22010) :
    SquareBatch9C.BinaryComparator2209 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR L R hL hR hdisj hunion hline hfree htop hRne hq2 hdisj8
    hdata9
  have hp2 : p ≠ 2 := fun e => hpq (by rw [e, hq2])
  have hr2 : r ≠ 2 := fun e => hqr (by rw [hq2, e])
  have hresdata := SquareBatch9C.residualData_of_residual hp hq hr
    hpq hpr hqr hs hX
    ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop, hRne⟩
  have hodd := oddProdDvd_of_residual hp hq hr hpq hpr hqr hresdata
  have hpr_dvd : p * r ∣ X.card := hodd.2.2.1 hq2
  have hX' := hX
  obtain ⟨x0, hx0, -⟩ := hX'
  have hNpos : 0 < X.card := card_pos.mpr ⟨x0, hx0⟩
  refine hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR L R hL
    hR hdisj hunion hline hfree htop hRne hq2 hdisj8 hdata9
    ⟨hodd, hpr_dvd, fun hpure => ?_,
      (armTot_eq_aCount_of_prime_eq_two (Y := Y)).2.1 hq2,
      Nat.le_of_dvd hNpos hpr_dvd⟩
  have h2dvd : 2 ∣ X.card := by
    have hd := dvd_card_of_pureTopQ hq hs.symm hpure
    rw [← hs.card_eq] at hd
    obtain ⟨t, ht⟩ := hd
    exact ⟨t, by rw [ht, hq2]⟩
  have hcop : Nat.Coprime 2 (p * r) :=
    Nat.Coprime.mul_right
      ((Nat.coprime_primes (by norm_num) hp).mpr
        (fun e => hp2 e.symm))
      ((Nat.coprime_primes (by norm_num) hr).mpr
        (fun e => hr2 e.symm))
  have hmul := SquareBatch9C.mul_dvd_of_coprime_dvd hcop h2dvd
    hpr_dvd
  rwa [← mul_assoc] at hmul

/-- **220 单射层小 k 核心（第十批带数据版，未证）**：带
`GridTiles220InjectiveSmallExtra10`（顶 q 标签只依赖低位
q 切片等）；剩余本体 = 220 §§2–4 product 图/shear
（`k ≥ 2`）。 -/
def GridTiles220InjectiveSmallCore10 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    ∀ k : ℕ, 0 < k →
    (∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k) →
    ¬ (p ∣ k ∧ q ∣ k) → ¬ (p ∣ k ∧ r ∣ k) → ¬ (q ∣ k ∧ r ∣ k) →
    (∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c = (cube X a b c).card) →
    k ≤ min p r →
    X.card = k * (p * q * r) →
    (∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
        topQ x = topQ x')) →
    (k = p → ∀ a < p, ∀ b < q, ∀ c < r, ∀ t < p,
      ∃ x ∈ cube X a b c, topP x = t) →
    (k = r → ∀ a < p, ∀ b < q, ∀ c < r, ∀ t < r,
      ∃ x ∈ cube X a b c, topR x = t) →
    (SquareBatch9C.ResidualData p q r X Y ∧
     (k = 1 ∨ k = p ∨ k = r ∨ (2 ≤ k ∧ k < min p r)) ∧
     ∀ a < p, ∀ b < q, ∀ c < r,
       ((cube X a b c).image topP).card = k ∧
       ((cube X a b c).image topR).card = k) →
    GridTiles220InjectiveSmallExtra10 p q r X Y k →
    (k = 1 → SquareMissing.TilesG Y) ∧
      (2 ≤ k → SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)

/-- 带数据核心10 ⇒ 9C 单射层小 k 核心。 -/
theorem gridTiles220InjectiveSmallCore9_of_core10
    (hcore : GridTiles220InjectiveSmallCore10) :
    SquareBatch9C.GridTiles220InjectiveSmallCore9 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR hres k hk hgrid hd1 hd2 hd3 hinj hkmin hN hstruct
    hsurjP hsurjR hdata9
  refine hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres k
    hk hgrid hd1 hd2 hd3 hinj hkmin hN hstruct hsurjP hsurjR
    hdata9
    ⟨oddProdDvd_of_residual hp hq hr hpq hpr hqr hdata9.1,
      ⟨p * q * r, hN⟩, ⟨k, by rw [hN]; ring⟩, fun b hb => ?_,
      fun a ha b hb c hc => ?_⟩
  · obtain ⟨j, hj, hjW⟩ := hinj b hb
    exact ⟨j, hj, fun a ha c hc =>
      topQ_eq_of_tableW_eq (hjW a ha c hc)⟩
  · rw [sum_tableW_eq_cube_card hq a b c, hgrid a ha b hb c hc]

/-- **220 非单射层小 k 核心（第十批带数据版，未证）**：带
`GridTiles220NonInjectiveSmallExtra10`（见证 `tableW < k`
等）；剩余本体同上。 -/
def GridTiles220NonInjectiveSmallCore10 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    ∀ k : ℕ, 0 < k →
    (∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k) →
    ¬ (p ∣ k ∧ q ∣ k) → ¬ (p ∣ k ∧ r ∣ k) → ¬ (q ∣ k ∧ r ∣ k) →
    ¬ (∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c = (cube X a b c).card) →
    (∃ b < q, ∀ j < q, ∃ a < p, ∃ c < r,
      SquareBatch5C.tableW X b j a c ≠ (cube X a b c).card) →
    X.card = k * (p * q * r) →
    k ≤ SquareBatch7C.cubeBound p q r →
    (SquareBatch9C.ResidualData p q r X Y ∧
     ∃ b < q, ∀ j < q, ∃ a < p, ∃ c < r,
       SquareBatch5C.tableW X b j a c ≠ (k : ℤ)) →
    GridTiles220NonInjectiveSmallExtra10 p q r X Y k →
    (k = 1 → SquareMissing.TilesG Y) ∧
      (2 ≤ k → SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)

/-- 带数据核心10 ⇒ 9C 非单射层小 k 核心。 -/
theorem gridTiles220NonInjectiveSmallCore9_of_core10
    (hcore : GridTiles220NonInjectiveSmallCore10) :
    SquareBatch9C.GridTiles220NonInjectiveSmallCore9 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR hres k hk hgrid hd1 hd2 hd3 hinj hwit hN hkB hdata9
  obtain ⟨b, hb, hwit'⟩ := hdata9.2
  refine hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres k
    hk hgrid hd1 hd2 hd3 hinj hwit hN hkB hdata9
    ⟨oddProdDvd_of_residual hp hq hr hpq hpr hqr hdata9.1,
      ⟨p * q * r, hN⟩, ⟨k, by rw [hN]; ring⟩, ⟨b, hb, fun j hj => ?_⟩,
      fun a ha b hb c hc => ?_⟩
  · obtain ⟨a, ha, c, hc, hne⟩ := hwit' j hj
    refine ⟨a, ha, c, hc, ?_⟩
    have hle := tableW_le_cube_card (X := X) a b c j
    rw [hgrid a ha b hb c hc] at hle
    exact lt_of_le_of_ne hle hne
  · rw [sum_tableW_eq_cube_card hq a b c, hgrid a ha b hb c hc]

/-- **220 比较供给（第十批组装）**：三带数据核心10 ⇒
`Grid220ComparatorSupply`（经 9C 组装）。 -/
theorem grid220ComparatorSupply_of_cores10
    (hdiv : TilesOfSqDvd22010) (hbig : TilesOfBigCube22010)
    (hbin : BinaryComparator22010) :
    SquareBatch5C.Grid220ComparatorSupply :=
  SquareBatch9C.grid220ComparatorSupply_of_cores9
    (tilesOfSqDvd2209_of_core10 hdiv)
    (tilesOfBigCube2209_of_core10 hbig)
    (binaryComparator2209_of_core10 hbin)

/-! ## 5. 221 五案核心带数据缩减 -/

/-- **221 三重型核心（第十批带数据版，未证）**：带
`Triple221Extra10`（中心比值界等）；剩余本体 = 221 §1
局部投影特征值排除。 -/
def Triple221Core10 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, SquareBatch6C.Peeled221Hyps p q r X Y →
    SquareBatch4C.TripleType X →
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      X.card = p * a + q * b + r * c ∧
      (centerCube Y).card = a + b + c) →
    (∀ a b c : ℕ, (cube X a b c).card ≤ min p (min q r)) →
    X.card ≤ min p (min q r) * (p * q * r) →
    min p (min q r) ≤ (centerCube Y).card →
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      X.card = p * a + q * b + r * c ∧
      p * a < X.card ∧ q * b < X.card ∧ r * c < X.card) →
    (∀ a b c : ℕ, ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      x ≠ x' → topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
        topR x ≠ topR x') →
    (SquareBatch9C.CenterLineData p q r X Y ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
     SquareStar.armTot (Y.image SquareStar.ePt) 0 =
       (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
     SquareStar.armTot (Y.image SquareStar.ePt) 1 =
       (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
     SquareStar.armTot (Y.image SquareStar.ePt) 2 =
       (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
     (centerCube Y).card =
       SquareStar.aCount (Y.image SquareStar.ePt) 0 +
       SquareStar.aCount (Y.image SquareStar.ePt) 1 +
       SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
     X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
       q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
       r * SquareStar.aCount (Y.image SquareStar.ePt) 2) →
    Triple221Extra10 p q r X Y →
    False

/-- 带数据核心10 ⇒ 9C 三重型核心。 -/
theorem triple221Core9_of_core10 (hcore : Triple221Core10) :
    SquareBatch9C.Triple221Core9 := by
  intro p q r _ _ _ X Y hhyps htriple hdata hcube hN hcenter hmol
    hinj hdata9
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, -, -, -, -, hY, -, -, -, -, -⟩ := hhyps'
  have hdata9' := hdata9
  obtain ⟨-, -, -, -, -, -, -, hcent, hNform⟩ := hdata9'
  have ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  obtain ⟨h1, h2⟩ := ratio_triple (p := p) (q := q) (r := r) hpq ha0 ha1 ha2
  exact hcore hhyps htriple hdata hcube hN hcenter hmol hinj hdata9
    ⟨centerLineData10_of_hyps hhyps,
      by rw [hcent, hNform]; exact h1,
      by rw [hcent, hNform]; exact h2,
      by omega, by omega, by omega, by omega⟩

/-- **221 恰一对型核心（第十批带数据版，未证）**：带
`OneType221Extra10`（逐对型 mask 比值界与中心约束）；
剩余本体 = 221 §2 一型显式铺砌/奇旁观者降阶。 -/
def OneType221Core10 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, SquareBatch6C.Peeled221Hyps p q r X Y →
    ¬ SquareBatch4C.TripleType X →
    ((SquareBatch4C.PairType01 X ∧ ¬ SquareBatch4C.PairType02 X ∧
        ¬ SquareBatch4C.PairType12 X) ∨
     (¬ SquareBatch4C.PairType01 X ∧ SquareBatch4C.PairType02 X ∧
        ¬ SquareBatch4C.PairType12 X) ∨
     (¬ SquareBatch4C.PairType01 X ∧ ¬ SquareBatch4C.PairType02 X ∧
        SquareBatch4C.PairType12 X)) →
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (X.card = p * a + q * b ∨ X.card = p * a + r * b ∨
        X.card = q * a + r * b)) →
    X.card ≤ SquareBatch7C.cubeBound p q r * (p * q * r) →
    min p (min q r) ≤ (centerCube Y).card →
    ((X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
      ∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) ∨
     (X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card ∧
      ∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topR x ≠ topR x' ∧
            topQ x = topQ x') ∧
        (cube X a b c).card ≤ min p r) ∨
     (X.card = q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card ∧
      ∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧
            topP x = topP x') ∧
        (cube X a b c).card ≤ min q r)) →
    (SquareBatch9C.CenterLineData p q r X Y ∧
     (((centerCube Y).card +
         SquareStar.armTot (Y.image SquareStar.ePt) 2 =
         SquareStar.aCount (Y.image SquareStar.ePt) 0 +
         SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 1) ∨
      ((centerCube Y).card +
         SquareStar.armTot (Y.image SquareStar.ePt) 1 =
         SquareStar.aCount (Y.image SquareStar.ePt) 0 +
         SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 2) ∨
      ((centerCube Y).card +
         SquareStar.armTot (Y.image SquareStar.ePt) 0 =
         SquareStar.aCount (Y.image SquareStar.ePt) 1 +
         SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 2))) →
    OneType221Extra10 p q r X Y →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 带数据核心10 ⇒ 9C 恰一对型核心。 -/
theorem oneType221Core9_of_core10 (hcore : OneType221Core10) :
    SquareBatch9C.OneType221Core9 := by
  intro p q r _ _ _ X Y hhyps hnotriple hcase hdata hbound hcenter
    hstruct hdata9
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, -, -⟩ :=
    hhyps'
  have ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  obtain ⟨hb0, hb1, hb2⟩ := armTot_eq_aCount_of_prime_eq_two (Y := Y)
  obtain ⟨harm0, harm1, harm2⟩ :=
    SquareBatch9C.armTot_eq_of_uniform (Y := Y)
  have hpart := SquareBatch9C.card_partition_center hY
  have hYcard : Y.card = X.card := hs.card_eq.symm
  have k0 : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareStar.mul_eq_add_sub_one_mul hp.pos
  have k1 : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareStar.mul_eq_add_sub_one_mul hq.pos
  have k2 : r * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
      SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareStar.mul_eq_add_sub_one_mul hr.pos
  obtain ⟨hm01, hm02, hm12⟩ :=
    SquareBatch6C.pairType_mask_aCount hp hq hr hpq hpr hqr hs hY
  refine hcore hhyps hnotriple hcase hdata hbound hcenter hstruct
    hdata9
    ⟨centerLineData10_of_hyps hhyps, fun h01 => ?_, fun h02 => ?_,
      fun h12 => ?_⟩
  · obtain ⟨hu0, hu1⟩ := SquareBatch9C.uniform01_of_pairType01 hp
      hq hr hpq hpr hqr hs hY h01
    have e0 := harm0 hu0
    have e1 := harm1 hu1
    have hN := hm01 h01
    obtain ⟨h1, h2⟩ := ratio_pair hpq ha0 ha1
    have hcent : (centerCube Y).card +
        SquareStar.armTot (Y.image SquareStar.ePt) 2 =
        SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        SquareStar.aCount (Y.image SquareStar.ePt) 1 := by omega
    refine ⟨by rw [hN]; exact h1, by rw [hN]; exact h2, ?_,
      fun hr2 => ?_⟩
    · have := SquareBatch2B.aCount_le_armTot (Y := Y) hp hq hr 2
      omega
    · have := hb2 hr2
      omega
  · obtain ⟨hu0, hu2⟩ := SquareBatch9C.uniform02_of_pairType02 hp
      hq hr hpq hpr hqr hs hY h02
    have e0 := harm0 hu0
    have e2 := harm2 hu2
    have hN := hm02 h02
    obtain ⟨h1, h2⟩ := ratio_pair hpr ha0 ha2
    have hcent : (centerCube Y).card +
        SquareStar.armTot (Y.image SquareStar.ePt) 1 =
        SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        SquareStar.aCount (Y.image SquareStar.ePt) 2 := by omega
    refine ⟨by rw [hN]; exact h1, by rw [hN]; exact h2, ?_,
      fun hq2 => ?_⟩
    · have := SquareBatch2B.aCount_le_armTot (Y := Y) hp hq hr 1
      omega
    · have := hb1 hq2
      omega
  · obtain ⟨hu1, hu2⟩ := SquareBatch9C.uniform12_of_pairType12 hp
      hq hr hpq hpr hqr hs hY h12
    have e1 := harm1 hu1
    have e2 := harm2 hu2
    have hN := hm12 h12
    obtain ⟨h1, h2⟩ := ratio_pair hqr ha1 ha2
    have hcent : (centerCube Y).card +
        SquareStar.armTot (Y.image SquareStar.ePt) 0 =
        SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        SquareStar.aCount (Y.image SquareStar.ePt) 2 := by omega
    refine ⟨by rw [hN]; exact h1, by rw [hN]; exact h2, ?_,
      fun hp2 => ?_⟩
    · have := SquareBatch2B.aCount_le_armTot (Y := Y) hp hq hr 0
      omega
    · have := hb0 hp2
      omega

/-- **221 恰二对型核心（第十批带数据版，未证）**：带
`TwoType221Extra10`（中心公式 `center + qr·t = a_0 +
(q+r)t` 等）；剩余本体 = 221 §§3–5 二型模态路由否决。 -/
def TwoType221Core10 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, SquareBatch6C.Peeled221Hyps p q r X Y →
    ¬ SquareBatch4C.TripleType X →
    ((SquareBatch4C.PairType01 X ∧ SquareBatch4C.PairType02 X ∧
        ¬ SquareBatch4C.PairType12 X) ∨
     (SquareBatch4C.PairType01 X ∧ ¬ SquareBatch4C.PairType02 X ∧
        SquareBatch4C.PairType12 X) ∨
     (¬ SquareBatch4C.PairType01 X ∧ SquareBatch4C.PairType02 X ∧
        SquareBatch4C.PairType12 X)) →
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      ((X.card = p * a + q * b ∧ X.card = p * a + r * c) ∨
       (X.card = p * a + q * b ∧ X.card = q * b + r * c) ∨
       (X.card = p * a + r * c ∧ X.card = q * b + r * c))) →
    (∀ a b c : ℕ, (cube X a b c).card ≤ 4 ∨
      (cube X a b c).card ≤ min p q ∨
      (cube X a b c).card ≤ min p r ∨
      (cube X a b c).card ≤ min q r) →
    X.card ≤ SquareBatch7C.cubeBound p q r * (p * q * r) →
    ((p < q ∧ p < r) ∨ (q < p ∧ p < r) ∨ (r < p ∧ p < q) ∨
      (q < p ∧ r < p)) ∧
    ((q < p ∧ q < r) ∨ (p < q ∧ q < r) ∨ (r < q ∧ q < p) ∨
      (p < q ∧ r < q)) ∧
    ((r < p ∧ r < q) ∨ (p < r ∧ r < q) ∨ (q < r ∧ r < p) ∨
      (p < r ∧ q < r)) →
    (((∃ t : ℕ, 0 < t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = r * t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = q * t ∧
        X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
          q * r * t ∧
        p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
        q * r * t < X.card) ∧
      ∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x') ∧
        ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
            topQ x = topQ x') ∨
         (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
            topR x = topR x')) ∧
        (cube X a b c).card ≤ p) ∨
    ((∃ t : ℕ, 0 < t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = r * t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = p * t ∧
        X.card = q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
          p * r * t ∧
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
        p * r * t < X.card) ∧
      ∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topQ x ≠ topQ x') ∧
        ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
            topP x = topP x') ∨
         (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
            topR x = topR x')) ∧
        (cube X a b c).card ≤ q) ∨
    ((∃ t : ℕ, 0 < t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = q * t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = p * t ∧
        X.card = r * SquareStar.aCount (Y.image SquareStar.ePt) 2 +
          p * q * t ∧
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card ∧
        p * q * t < X.card) ∧
      ∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topR x ≠ topR x') ∧
        ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
            topP x = topP x') ∨
         (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
            topQ x = topQ x')) ∧
        (cube X a b c).card ≤ r)) →
    (SquareBatch9C.CenterLineData p q r X Y ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
     ((((centerCube Y).card +
         (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
         SquareStar.aCount (Y.image SquareStar.ePt) 0 +
         SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
       ((centerCube Y).card +
         (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
         SquareStar.aCount (Y.image SquareStar.ePt) 0 +
         SquareStar.aCount (Y.image SquareStar.ePt) 2)) ∨
      (((centerCube Y).card +
         (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
         SquareStar.aCount (Y.image SquareStar.ePt) 0 +
         SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
       ((centerCube Y).card +
         (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
         SquareStar.aCount (Y.image SquareStar.ePt) 1 +
         SquareStar.aCount (Y.image SquareStar.ePt) 2)) ∨
      (((centerCube Y).card +
         (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
         SquareStar.aCount (Y.image SquareStar.ePt) 0 +
         SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
       ((centerCube Y).card +
         (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
         SquareStar.aCount (Y.image SquareStar.ePt) 1 +
         SquareStar.aCount (Y.image SquareStar.ePt) 2)))) →
    TwoType221Extra10 p q r X Y →
    False

/-- 带数据核心10 ⇒ 9C 恰二对型核心。 -/
theorem twoType221Core9_of_core10 (hcore : TwoType221Core10) :
    SquareBatch9C.TwoType221Core9 := by
  intro p q r _ _ _ X Y hhyps hnotriple hcase hdata hcube hbound
    horder hstruct hdata9
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, -, -⟩ :=
    hhyps'
  have hdata9' := hdata9
  obtain ⟨-, hu0, hu1, hu2, -⟩ := hdata9'
  obtain ⟨harm0, harm1, harm2⟩ :=
    SquareBatch9C.armTot_eq_of_uniform (Y := Y)
  have e0 := harm0 hu0
  have e1 := harm1 hu1
  have e2 := harm2 hu2
  have hpart := SquareBatch9C.card_partition_center hY
  have hYcard : Y.card = X.card := hs.card_eq.symm
  have hexp0 : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareStar.mul_eq_add_sub_one_mul hp.pos
  have hexp1 : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareStar.mul_eq_add_sub_one_mul hq.pos
  have hexp2 : r * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
      SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareStar.mul_eq_add_sub_one_mul hr.pos
  refine hcore hhyps hnotriple hcase hdata hcube hbound horder
    hstruct hdata9
    ⟨centerLineData10_of_hyps hhyps, ?_⟩
  rcases hstruct with ⟨⟨t, ht, ha1, ha2, hN, -, -⟩, -⟩ |
    ⟨⟨t, ht, ha0, ha2, hN, -, -⟩, -⟩ |
    ⟨⟨t, ht, ha0, ha1, hN, -, -⟩, -⟩
  · have hform : (centerCube Y).card + q * r * t =
        SquareStar.aCount (Y.image SquareStar.ePt) 0 +
          (q + r) * t := by
      have hmul1 : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
          q * r * t := by rw [ha1]; ring
      have hmul2 : r * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
          q * r * t := by rw [ha2]; ring
      have hsum : (q + r) * t = q * t + r * t := by ring
      omega
    have hlt : (q + r) * t < q * r * t :=
      (Nat.mul_lt_mul_right ht).mpr (prime_add_lt_mul hq hr hqr)
    exact Or.inl ⟨t, ht, ha1, ha2, hform, by omega⟩
  · have hform : (centerCube Y).card + p * r * t =
        SquareStar.aCount (Y.image SquareStar.ePt) 1 +
          (p + r) * t := by
      have hmul0 : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
          p * r * t := by rw [ha0]; ring
      have hmul2 : r * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
          p * r * t := by rw [ha2]; ring
      have hsum : (p + r) * t = p * t + r * t := by ring
      omega
    have hlt : (p + r) * t < p * r * t :=
      (Nat.mul_lt_mul_right ht).mpr (prime_add_lt_mul hp hr hpr)
    exact Or.inr (Or.inl ⟨t, ht, ha0, ha2, hform, by omega⟩)
  · have hform : (centerCube Y).card + p * q * t =
        SquareStar.aCount (Y.image SquareStar.ePt) 2 +
          (p + q) * t := by
      have hmul0 : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
          p * q * t := by rw [ha0]; ring
      have hmul1 : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
          p * q * t := by rw [ha1]; ring
      have hsum : (p + q) * t = p * t + q * t := by ring
      omega
    have hlt : (p + q) * t < p * q * t :=
      (Nat.mul_lt_mul_right ht).mpr (prime_add_lt_mul hp hq hpq)
    exact Or.inr (Or.inr ⟨t, ht, ha0, ha1, hform, by omega⟩)

/-- **221 三对型核心（第十批带数据版，未证）**：带
`ThreeType221Extra10`（armTot 精确值与每立方四面体结构）；
剩余本体 = 221 §1 四面体投影排除。 -/
def ThreeType221Core10 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, SquareBatch6C.Peeled221Hyps p q r X Y →
    ¬ SquareBatch4C.TripleType X →
    SquareBatch4C.PairType01 X → SquareBatch4C.PairType02 X →
    SquareBatch4C.PairType12 X →
    ((p = 2 ∧ q = 3 ∧ r = 5) ∨ (p = 2 ∧ q = 5 ∧ r = 3) ∨
     (p = 3 ∧ q = 2 ∧ r = 5) ∨ (p = 3 ∧ q = 5 ∧ r = 2) ∨
     (p = 5 ∧ q = 2 ∧ r = 3) ∨ (p = 5 ∧ q = 3 ∧ r = 2)) →
    X.card = 120 → (centerCube Y).card = 2 →
    (∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 4) →
    (∃ ℓ : Finset (Sq p q r), IsTopLine ℓ ∧ ℓ = centerCube Y ∧
      (p = 2 ∨ q = 2 ∨ r = 2)) →
    (∀ a < p, ∀ b < q, ∀ c < r,
      (¬ ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topP x = topP x') ∧
      (¬ ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x') ∧
      (¬ ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topR x = topR x')) →
    p * SquareStar.aCount (Y.image SquareStar.ePt) 0 = 60 →
    q * SquareStar.aCount (Y.image SquareStar.ePt) 1 = 60 →
    r * SquareStar.aCount (Y.image SquareStar.ePt) 2 = 60 →
    (∀ a b c : ℕ, ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      x ≠ x' →
      (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x = topR x') ∨
      (topP x ≠ topP x' ∧ topR x ≠ topR x' ∧ topQ x = topQ x') ∨
      (topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧ topP x = topP x')) →
    (SquareBatch9C.CenterLineData p q r X Y ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
     ((p = 2 ∧ q = 3 ∧ r = 5 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 12) ∨
      (p = 2 ∧ q = 5 ∧ r = 3 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 20) ∨
      (p = 3 ∧ q = 2 ∧ r = 5 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 12) ∨
      (p = 3 ∧ q = 5 ∧ r = 2 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 30) ∨
      (p = 5 ∧ q = 2 ∧ r = 3 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 20) ∨
      (p = 5 ∧ q = 3 ∧ r = 2 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 30)) ∧
     ∃ ℓ : Finset (Sq p q r), ℓ ⊆ centerCube Y ∧ IsTopLine ℓ ∧
       ℓ.card = 2) →
    ThreeType221Extra10 p q r X Y →
    False

/-- 带数据核心10 ⇒ 9C 三对型核心。 -/
theorem threeType221Core9_of_core10 (hcore : ThreeType221Core10) :
    SquareBatch9C.ThreeType221Core9 := by
  intro p q r _ _ _ X Y hhyps hnotriple h01 h02 h12 hperm hN
    hcenter2 hcube4 hline hconst ha0 ha1 ha2 hdiff hdata9
  have hdata9' := hdata9
  obtain ⟨-, hu0, hu1, hu2, hvals, -⟩ := hdata9'
  obtain ⟨harm0, harm1, harm2⟩ :=
    SquareBatch9C.armTot_eq_of_uniform (Y := Y)
  have e0 := harm0 hu0
  have e1 := harm1 hu1
  have e2 := harm2 hu2
  have harms :
      (p = 2 ∧ q = 3 ∧ r = 5 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 0 = 30 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 1 = 40 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 2 = 48) ∨
      (p = 2 ∧ q = 5 ∧ r = 3 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 0 = 30 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 1 = 48 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 2 = 40) ∨
      (p = 3 ∧ q = 2 ∧ r = 5 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 0 = 40 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 1 = 30 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 2 = 48) ∨
      (p = 3 ∧ q = 5 ∧ r = 2 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 0 = 40 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 1 = 48 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 2 = 30) ∨
      (p = 5 ∧ q = 2 ∧ r = 3 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 0 = 48 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 1 = 30 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 2 = 40) ∨
      (p = 5 ∧ q = 3 ∧ r = 2 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 0 = 48 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 1 = 40 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 2 = 30) := by
    rcases hvals with ⟨rfl, rfl, rfl, hv0, hv1, hv2⟩ |
      ⟨rfl, rfl, rfl, hv0, hv1, hv2⟩ |
      ⟨rfl, rfl, rfl, hv0, hv1, hv2⟩ |
      ⟨rfl, rfl, rfl, hv0, hv1, hv2⟩ |
      ⟨rfl, rfl, rfl, hv0, hv1, hv2⟩ |
      ⟨rfl, rfl, rfl, hv0, hv1, hv2⟩
    · exact Or.inl ⟨rfl, rfl, rfl, by rw [e0, hv0],
        by rw [e1, hv1], by rw [e2, hv2]⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by rw [e0, hv0],
        by rw [e1, hv1], by rw [e2, hv2]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by rw [e0, hv0],
        by rw [e1, hv1], by rw [e2, hv2]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl,
        by rw [e0, hv0], by rw [e1, hv1], by rw [e2, hv2]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl,
        by rw [e0, hv0], by rw [e1, hv1], by rw [e2, hv2]⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl,
        by rw [e0, hv0], by rw [e1, hv1], by rw [e2, hv2]⟩))))
  refine hcore hhyps hnotriple h01 h02 h12 hperm hN hcenter2
    hcube4 hline hconst ha0 ha1 ha2 hdiff hdata9
    ⟨centerLineData10_of_hyps hhyps, harms, fun a ha b hb c hc => ?_⟩
  apply image_card_two_of_hamming (hcube4 a ha b hb c hc) _
    (hconst a ha b hb c hc).1 (hconst a ha b hb c hc).2.1
    (hconst a ha b hb c hc).2.2
  intro x hx y hy hne
  rcases hdiff a b c x hx y hy hne with ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
  · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)
  · exact Or.inl ⟨h3, h1, h2⟩

/-- **221 无对型核心（第十批带数据版，未证）**：带
`NoneType221Extra10`（切片界与中心计数）；剩余本体 =
221 §1 局部投影核（单点立方）。 -/
def NoneType221Core10 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, SquareBatch6C.Peeled221Hyps p q r X Y →
    ¬ SquareBatch4C.TripleType X →
    ¬ SquareBatch4C.PairType01 X → ¬ SquareBatch4C.PairType02 X →
    ¬ SquareBatch4C.PairType12 X →
    (∀ a b c : ℕ, (cube X a b c).card ≤ 1) →
    X.card ≤ p * q * r →
    Y.card = (centerCube Y).card +
      SquareStar.armTot (Y.image SquareStar.ePt) 0 +
      SquareStar.armTot (Y.image SquareStar.ePt) 1 +
      SquareStar.armTot (Y.image SquareStar.ePt) 2 →
    min p (min q r) ≤ (centerCube Y).card →
    p - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 0 →
    q - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 1 →
    r - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 2 →
    min p (min q r) + ((p - 1) + (q - 1) + (r - 1)) ≤ X.card →
    (X.card < p * q * r ∨ SquareMissing.TilesG X) →
    (SquareBatch9C.CenterLineData p q r X Y ∧
     (∀ x ∈ X, ∀ x' ∈ X, lowP x = lowP x' → lowQ x = lowQ x' →
       lowR x = lowR x' → x = x') ∧
     0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
     0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
     0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
     SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤
       SquareStar.armTot (Y.image SquareStar.ePt) 0 ∧
     SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤
       SquareStar.armTot (Y.image SquareStar.ePt) 1 ∧
     SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤
       SquareStar.armTot (Y.image SquareStar.ePt) 2) →
    NoneType221Extra10 p q r X Y →
    False

/-- 带数据核心10 ⇒ 9C 无对型核心。 -/
theorem noneType221Core9_of_core10 (hcore : NoneType221Core10) :
    SquareBatch9C.NoneType221Core9 := by
  intro p q r _ _ _ X Y hhyps hnotriple h01 h02 h12 hle hNle hpart
    hcenter harmlo0 harmlo1 harmlo2 hNlower htiles hdata9
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, -, -, -, hs, -, hY, -, -, -, -, -⟩ := hhyps'
  have hdata9' := hdata9
  obtain ⟨-, hinj, -, -, -, hle0, hle1, hle2⟩ := hdata9'
  obtain ⟨hb0, hb1, hb2⟩ := armTot_eq_aCount_of_prime_eq_two (Y := Y)
  have hYcard : Y.card = X.card := hs.card_eq.symm
  have hlower := SquareBatch8C.armTot_lower_bounds hp hq hr hY
  have hp2 := hp.two_le
  exact hcore hhyps hnotriple h01 h02 h12 hle hNle hpart hcenter
    harmlo0 harmlo1 harmlo2 hNlower htiles hdata9
    ⟨centerLineData10_of_hyps hhyps,
      slice_card_le_of_low_inj hp hq hr hinj, by omega, by omega,
      hb0, hb1, hb2⟩

/-- **221 五案供给（第十批组装）**：五带数据核心10 ⇒
`Peeled221CaseSupply`（经 9C 组装）。 -/
theorem peeled221CaseSupply_of_cores10
    (htriple : Triple221Core10) (hone : OneType221Core10)
    (htwo : TwoType221Core10) (hthree : ThreeType221Core10)
    (hnone : NoneType221Core10) :
    SquareBatch4C.Peeled221CaseSupply :=
  SquareBatch9C.peeled221CaseSupply_of_cores9
    (triple221Core9_of_core10 htriple)
    (oneType221Core9_of_core10 hone)
    (twoType221Core9_of_core10 htwo)
    (threeType221Core9_of_core10 hthree)
    (noneType221Core9_of_core10 hnone)

/-! ## 6. 含 2 真调用例与验收 -/

/-- 例一（含 2）：`Sq 2 3 5` 残余数据 ⇒ 奇素数积 `3*5 ∣ N`
真调用。 -/
theorem example_oddProdDvd_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hres : ∃ L R : Finset (Sq 2 3 5), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq 2 3 5), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) :
    3 * 5 ∣ X.card := by
  have hresdata := SquareBatch9C.residualData_of_residual (p := 2)
    (q := 3) (r := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hX hres
  exact (oddProdDvd_of_residual (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hresdata).2.1 rfl

/-- 例二（含 2）：`Sq 3 5 2` 全剥离中心轴跟踪数据真调用，
中心线轴纯顶与整除同时成立。 -/
theorem example_centerLineData10_352 {X Y : Finset (Sq 3 5 2)}
    (hs : IsSpectralPair X Y) (hline : LineUnion (centerCube Y))
    (hcenterpos : 0 < (centerCube Y).card) :
    ∃ ℓ : Finset (Sq 3 5 2), ℓ ⊆ centerCube Y ∧ IsTopLine ℓ ∧
      ((ℓ.card = 3 ∧ PureTopP Y ∧ 3 ∣ X.card) ∨
       (ℓ.card = 5 ∧ PureTopQ Y ∧ 5 ∣ X.card) ∨
       (ℓ.card = 2 ∧ PureTopR Y ∧ 2 ∣ X.card)) := by
  exact (centerLineData10_of_peeled (p := 3) (q := 5) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) hs hline
    hcenterpos).1

/-- 例三（含 2）：`Sq 2 3 5` 二元臂自动均匀真调用。 -/
theorem example_armTot_binary_235 {Y : Finset (Sq 2 3 5)} :
    SquareStar.armTot (Y.image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
  (armTot_eq_aCount_of_prime_eq_two (Y := Y)).1 rfl

#check @ratio_pair
#check @ratio_triple
#check @oddProdDvd_of_residual
#check @armTot_eq_aCount_of_prime_eq_two
#check @slice_card_le_of_low_inj
#check @tableW_le_cube_card
#check @sum_tableW_eq_cube_card
#check @topQ_eq_of_tableW_eq
#check @centerLineData10_of_peeled
#check @image_card_two_of_hamming
#check @prime_add_lt_mul
#check @modal219CubeCore9_of_core10
#check @modal219SingletonCore9_of_core10
#check @tilesOfBigCube2209_of_core10
#check @tilesOfSqDvd2209_of_core10
#check @binaryComparator2209_of_core10
#check @grid220ComparatorSupply_of_cores10
#check @gridTiles220InjectiveSmallCore9_of_core10
#check @gridTiles220NonInjectiveSmallCore9_of_core10
#check @peeled221CaseSupply_of_cores10
#check @example_oddProdDvd_235
#check @example_centerLineData10_352
#check @example_armTot_binary_235

#print axioms ratio_pair
#print axioms ratio_triple
#print axioms oddProdDvd_of_residual
#print axioms armTot_eq_aCount_of_prime_eq_two
#print axioms slice_card_le_of_low_inj
#print axioms tableW_le_cube_card
#print axioms sum_tableW_eq_cube_card
#print axioms topQ_eq_of_tableW_eq
#print axioms centerLineData10_of_peeled
#print axioms centerLineData10_of_hyps
#print axioms image_card_two_of_hamming
#print axioms prime_add_lt_mul
#print axioms modal219CubeCore9_of_core10
#print axioms modal219SingletonCore9_of_core10
#print axioms tilesOfBigCube2209_of_core10
#print axioms tilesOfSqDvd2209_of_core10
#print axioms binaryComparator2209_of_core10
#print axioms gridTiles220InjectiveSmallCore9_of_core10
#print axioms gridTiles220NonInjectiveSmallCore9_of_core10
#print axioms grid220ComparatorSupply_of_cores10
#print axioms triple221Core9_of_core10
#print axioms oneType221Core9_of_core10
#print axioms twoType221Core9_of_core10
#print axioms threeType221Core9_of_core10
#print axioms noneType221Core9_of_core10
#print axioms peeled221CaseSupply_of_cores10
#print axioms example_oddProdDvd_235
#print axioms example_centerLineData10_352
#print axioms example_armTot_binary_235

end PaqBRC.SquareBatch10C
