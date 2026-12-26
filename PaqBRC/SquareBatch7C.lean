module

public import PaqBRC.SquareBatch6C

@[expose] public section

/-!
# 三平方支线第七批 C 路：218 二元轴关闭 / 219 / 220 / 221 缩减

纸稿：`~/workspace/fuglede_square/纸稿/note-218.md`、`note-219.md`、
`note-220.md`、`note-221.md`。分支图 `BRANCH_MAP_SQUARE.md` 第六批节
C 路剩余：`Binary218ResidualCore`（字面签名强于纸面，已登记）、
`Modal219CubeCore` / `Modal219SingletonCore`、`TilesOfSqDvd220` /
`TilesOfBigCube220` / `BinaryComparator220`、220 小 `k` 网格两核心、
221 五案核心。门槛线不动不写；已有文件不改，只新建本文件。

## 本文件结果

1. **218 二元轴字面核心无条件关闭**（§1）：字面签名虽强于纸面，
   但其假设自相矛盾——纯顶 `p` 给每立方 `≤ p`，故
   `N ≤ p·(pqr) = 2p²r`（`q = 2`）；而假设 `p² ∣ N`、`r² ∣ N`
   （`r` 奇）给 `p²r² ∣ N`，`N > 0` 迫使 `r ≤ 2`，矛盾。
   故 `Binary218ResidualCore` 本体真证，进而字面
   `Residual218BinaryCoreSupply` 与 `Residual218BinaryAxisSupply`
   全部无条件闭合；且二元残余支实际**恒周期**
   （`periodP_of_binary218_q/r`，修正版整除支同样被计数排除）。
2. **219 模态两核心缩减**（§2）：立方核心带对型 + mask 方程 +
   中心零分区算术数据；单点核心带无对型 + `N ≤ pqr` 数据。
   模态支撑本体（offblock 消失）仍未证，登记为带数据核心。
3. **220 比较/小 k 核心缩减**（§3–§4）：统一立方界
   `≤ max 4 (两两 min 之 max)`（三重型亦含）；`q` 最大且 `≥ 5`
   时大立方支真空、`q² ∣ N` 支在 `p,r` 皆奇时真空（只剩二元
   例外 `N = q²·F` 型）；`q = 2` 孔洞三分真证，通用孔洞 +
   立方 `< 2` + 纯顶 `q` 子情形给出比较点组；小 `k` 网格
   `k = 1` 时 `X` 显式铺砌（自由顶位补集），单射层 `k ≤ min p r`。
4. **221 五案缩减**（§5）：三重型带立方 `≤ min` 与中心下界数据；
   恰一/二对型带 mask + 立方界 + 公共轴序数据；三对型中心恰为
   一条二元顶线、每立方无恒定顶坐标；无对型带单点 + 分区数据。

无 sorry / 占位 / 改命题；剩余核心均为显式 `Prop` 且蕴含真证。
含 2 真调用例见文末。构建：`lake build PaqBRC.SquareBatch7C`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch7C

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 218 二元轴：计数矛盾关闭字面核心

纯顶 `p` + 完整星形 ⇒ 每保留立方是偏 `p` 线的一部分，
基数 `≤ p`（2B `card_cube_le_p`），故 `N ≤ p²qr`。
`q = 2`、`r` 奇时 `p²r² ∣ N` 与之不相容：`N ≥ p²r² > 2p²r ≥ N`。
这同时排除 6C 修正版的整除支——二元残余支恒周期。 -/

/-- 纯顶 `p` ⇒ `N ≤ p²qr`（立方界求和）。 -/
theorem card_le_of_pureTopP (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hPure : PureTopP X) :
    X.card ≤ p * (p * q * r) :=
  SquareBatch6C.card_le_of_cube_le
    (fun a _ b _ c _ =>
      SquareBatch2B.card_cube_le_p hp hq hr hpq hpr hqr hs hY hPure a b c)

/-- **218 二元计数矛盾**：`q = 2`、`r ≠ 2` 时 `p² ∣ N` 与
`r² ∣ N` 不能同真（`N > 0`）。 -/
theorem not_sq_dvd_both_of_binary_q (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    (hq2 : q = 2) (hr2 : r ≠ 2)
    (hpdvd : p ^ 2 ∣ X.card) (hrdvd : r ^ 2 ∣ X.card) : False := by
  obtain ⟨x, hx, -⟩ := hX
  have hNpos : 0 < X.card := card_pos.mpr ⟨x, hx⟩
  have hcop : Nat.Coprime (p ^ 2) (r ^ 2) :=
    Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp hr).mpr hpr)
  have hdvd : p ^ 2 * r ^ 2 ∣ X.card :=
    hcop.mul_dvd_of_dvd_of_dvd hpdvd hrdvd
  have hge : p ^ 2 * r ^ 2 ≤ X.card := Nat.le_of_dvd hNpos hdvd
  have hle : X.card ≤ p * (p * q * r) :=
    card_le_of_pureTopP hp hq hr hpq hpr hqr hs hY hPure
  have hle2 : X.card ≤ 2 * p ^ 2 * r := by
    have heq : p * (p * q * r) = 2 * p ^ 2 * r := by rw [hq2]; ring
    rwa [heq] at hle
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hppos : 0 < p := hp.pos
  nlinarith [hge, hle2, hppos, hr3,
    Nat.mul_pos hppos hppos, sq_pos_of_pos hppos]

/-- 对称版：`r = 2`、`q ≠ 2` 时 `p² ∣ N` 与 `q² ∣ N` 不能同真。 -/
theorem not_sq_dvd_both_of_binary_r (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    (hr2 : r = 2) (hq2 : q ≠ 2)
    (hpdvd : p ^ 2 ∣ X.card) (hqdvd : q ^ 2 ∣ X.card) : False := by
  obtain ⟨x, hx, -⟩ := hX
  have hNpos : 0 < X.card := card_pos.mpr ⟨x, hx⟩
  have hcop : Nat.Coprime (p ^ 2) (q ^ 2) :=
    Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp hq).mpr hpq)
  have hdvd : p ^ 2 * q ^ 2 ∣ X.card :=
    hcop.mul_dvd_of_dvd_of_dvd hpdvd hqdvd
  have hge : p ^ 2 * q ^ 2 ≤ X.card := Nat.le_of_dvd hNpos hdvd
  have hle : X.card ≤ p * (p * q * r) :=
    card_le_of_pureTopP hp hq hr hpq hpr hqr hs hY hPure
  have hle2 : X.card ≤ 2 * p ^ 2 * q := by
    have heq : p * (p * q * r) = 2 * p ^ 2 * q := by rw [hr2]; ring
    rwa [heq] at hle
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hppos : 0 < p := hp.pos
  nlinarith [hge, hle2, hppos, hq3,
    Nat.mul_pos hppos hppos, sq_pos_of_pos hppos]

/-- **`Binary218ResidualCore` 无条件闭合**：字面核心假设
（非周期 + `p² ∣ N` + `r² ∣ N` + `q = 2`）自相矛盾，
结论 `4 ∣ N` 真空成立。字面签名强于纸面，但为真。 -/
theorem binary218ResidualCore_proved :
    SquareBatch6C.Binary218ResidualCore := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hPure
    L R hL hR hdisj hunion hline hfree htop hRne hcommon hq2 hper
    hpdvd hrdvd hbranch
  have hr2 : r ≠ 2 := fun e => hqr (by rw [hq2, e])
  exact absurd (not_sq_dvd_both_of_binary_q hp hq hr hpq hpr hqr hs hX
    hY hPure hq2 hr2 hpdvd hrdvd) (fun h => h.elim)

/-- **字面二元核心供给无条件闭合**（经 6C 缩减组装）。 -/
theorem residual218BinaryCoreSupply_proved :
    SquareBatch5C.Residual218BinaryCoreSupply :=
  SquareBatch6C.residual218BinaryCoreSupply_of_core
    binary218ResidualCore_proved

/-- **字面二元轴供给无条件闭合**（经 5C 共同纯顶组装）。 -/
theorem residual218BinaryAxisSupply_proved :
    SquareBatch4C.Residual218BinaryAxisSupply :=
  SquareBatch5C.binaryAxisSupply_of_core
    residual218BinaryCoreSupply_proved

/-- **218 二元残余支恒周期（q 轴）**：修正版整除支
`p²r² ∣ N` 被计数排除，故 `q = 2` 时必整顶 `p` 周期。 -/
theorem periodP_of_binary218_q (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    {L R : Finset (Sq p q r)} (hL : L ⊆ centerCube Y)
    (hR : R ⊆ centerCube Y) (hdisj : Disjoint L R)
    (hunion : L ∪ R = centerCube Y) (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (htop : topMoment R = 0) (hRne : R.Nonempty) (hq2 : q = 2) :
    PeriodP X := by
  rcases (SquareBatch6C.binary218_corrected hp hq hr hpq hpr hqr hs hX
      hY hPure hL hR hdisj hunion hline hfree htop hRne).1 hq2 with
    hper | hdvd
  · exact hper
  · exfalso
    have hr2 : r ≠ 2 := fun e => hqr (by rw [hq2, e])
    have hpdvd : p ^ 2 ∣ X.card := dvd_trans (Dvd.intro _ rfl) hdvd
    have hrdvd : r ^ 2 ∣ X.card := by
      obtain ⟨t, ht⟩ := hdvd
      exact ⟨p ^ 2 * t, by rw [ht]; ring⟩
    exact not_sq_dvd_both_of_binary_q hp hq hr hpq hpr hqr hs hX hY
      hPure hq2 hr2 hpdvd hrdvd

/-- **218 二元残余支恒周期（r 轴）**。 -/
theorem periodP_of_binary218_r (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    {L R : Finset (Sq p q r)} (hL : L ⊆ centerCube Y)
    (hR : R ⊆ centerCube Y) (hdisj : Disjoint L R)
    (hunion : L ∪ R = centerCube Y) (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (htop : topMoment R = 0) (hRne : R.Nonempty) (hr2 : r = 2) :
    PeriodP X := by
  rcases (SquareBatch6C.binary218_corrected hp hq hr hpq hpr hqr hs hX
      hY hPure hL hR hdisj hunion hline hfree htop hRne).2 hr2 with
    hper | hdvd
  · exact hper
  · exfalso
    have hq2 : q ≠ 2 := fun e => hqr (by rw [e, hr2])
    have hpdvd : p ^ 2 ∣ X.card := dvd_trans (Dvd.intro _ rfl) hdvd
    have hqdvd : q ^ 2 ∣ X.card := by
      obtain ⟨t, ht⟩ := hdvd
      exact ⟨p ^ 2 * t, by rw [ht]; ring⟩
    exact not_sq_dvd_both_of_binary_r hp hq hr hpq hpr hqr hs hX hY
      hPure hr2 hq2 hpdvd hqdvd

/-! ## 2. 219 平面模态：对型/mask/中心零数据缩减

219 §1：无中心 ⇒ 无三重型；立方 `≥ 2` ⇒ 某对型出现，
mask 方程 + 中心零分区给出臂计数算术（如型 `{0,1}`：
`N = p·a₀ + q·a₁` 且 `a₀ + a₁ = armTot₂`）。模态支撑
（§2 offblock 消失 + 局部压缩、§3 直线分量）仍是本体，
登记为带上述已证数据的核心。 -/

/-- 无中心 + 立方 `≥ 2` ⇒ 某对型出现（219 §1）。 -/
theorem pairType_of_cube_ge_two_centerless (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    {a b c : ℕ} (hcube : 2 ≤ (cube X a b c).card) :
    SquareBatch4C.PairType01 X ∨ SquareBatch4C.PairType02 X ∨
      SquareBatch4C.PairType12 X := by
  obtain ⟨x, hx, x', hx', hne⟩ := Finset.one_lt_card.mp hcube
  obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
  obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
  have hlow : lowP x = lowP x' ∧ lowQ x = lowQ x' ∧ lowR x = lowR x' :=
    ⟨by rw [hx1, hx'1], by rw [hx2, hx'2], by rw [hx3, hx'3]⟩
  rcases SquareBatch6C.cube_top_diff_cases hp hq hr hpq hpr hqr hs hY
      hnoP hnoQ hnoR hx hx' hne with hdiff | htriple
  · rcases hdiff with ⟨h1, h2, h3⟩ | ⟨h1, h3, h2⟩ | ⟨h2, h3, h1⟩
    · left
      have h1' : topP x ≠ topP x' := h1
      have h2' : topQ x ≠ topQ x' := h2
      have h3' : topR x = topR x' := h3
      refine ⟨x, hxX, x', hx'X, hlow.1, hlow.2.1, hlow.2.2, ?_⟩
      ext i
      fin_cases i <;>
        simp [SquareBatch2B.mem_topDiffSet, h1', h2', h3']
    · right; left
      have h1' : topP x ≠ topP x' := h1
      have h2' : topQ x = topQ x' := h2
      have h3' : topR x ≠ topR x' := h3
      refine ⟨x, hxX, x', hx'X, hlow.1, hlow.2.1, hlow.2.2, ?_⟩
      ext i
      fin_cases i <;>
        simp [SquareBatch2B.mem_topDiffSet, h1', h2', h3']
    · right; right
      have h1' : topP x = topP x' := h1
      have h2' : topQ x ≠ topQ x' := h2
      have h3' : topR x ≠ topR x' := h3
      refine ⟨x, hxX, x', hx'X, hlow.1, hlow.2.1, hlow.2.2, ?_⟩
      ext i
      fin_cases i <;>
        simp [SquareBatch2B.mem_topDiffSet, h1', h2', h3']
  · exact absurd ⟨x, hxX, x', hx'X, hlow.1, hlow.2.1, hlow.2.2,
      htriple.1, htriple.2.1, htriple.2.2⟩
      (SquareBatch6C.not_triple_of_centerless hp hq hr hpq hpr hqr hs
        hY hcenter)

/-- 对型 `{0,1}` + 中心零的 mask/分区算术数据。 -/
theorem pairType01_centerless_data (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hcenter : (centerCube Y).card = 0)
    (h01 : SquareBatch4C.PairType01 X) :
    X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        SquareStar.aCount (Y.image SquareStar.ePt) 1 =
        SquareStar.armTot (Y.image SquareStar.ePt) 2 ∧
      0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
      0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h01
  have hne : x ≠ x' := by
    intro e
    rw [e] at hS
    have hempty : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i; simp [SquareBatch2B.mem_topDiffSet]
    rw [hempty] at hS
    exact absurd hS (by decide)
  obtain ⟨-, huni, hcard⟩ :=
    SquareBatch2B.mask_sq hp hq hr hpq hpr hqr hs hY hx hx' hne h1 h2 h3
  rw [hS] at huni
  have huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0 :=
    huni 0 (by simp)
  have huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1 :=
    huni 1 (by simp)
  have hN : X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    (SquareBatch6C.pairType_mask_aCount hp hq hr hpq hpr hqr hs hY).1
      ⟨x, hx, x', hx', h1, h2, h3, hS⟩
  have hpart := SquareBatch2B.card_partition_sq hY
  rw [SquareBatch2B.centerCount_image_ePt, hcenter] at hpart
  have harm0 : SquareStar.armTot (Y.image SquareStar.ePt) 0 =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    have h := SquareStar.armTot_uniform huni0
    simpa using h
  have harm1 : SquareStar.armTot (Y.image SquareStar.ePt) 1 =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    have h := SquareStar.armTot_uniform huni1
    simpa using h
  refine ⟨hN, ?_,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1⟩
  have hYcard : Y.card = X.card := hs.card_eq.symm
  have hp1 : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareStar.mul_eq_add_sub_one_mul hp.pos
  have hq1 : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareStar.mul_eq_add_sub_one_mul hq.pos
  omega

/-- 对型 `{0,2}` + 中心零的 mask/分区算术数据。 -/
theorem pairType02_centerless_data (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hcenter : (centerCube Y).card = 0)
    (h02 : SquareBatch4C.PairType02 X) :
    X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        SquareStar.aCount (Y.image SquareStar.ePt) 2 =
        SquareStar.armTot (Y.image SquareStar.ePt) 1 ∧
      0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
      0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h02
  have hne : x ≠ x' := by
    intro e
    rw [e] at hS
    have hempty : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i; simp [SquareBatch2B.mem_topDiffSet]
    rw [hempty] at hS
    exact absurd hS (by decide)
  obtain ⟨-, huni, hcard⟩ :=
    SquareBatch2B.mask_sq hp hq hr hpq hpr hqr hs hY hx hx' hne h1 h2 h3
  rw [hS] at huni
  have huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0 :=
    huni 0 (by simp)
  have huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2 :=
    huni 2 (by simp)
  have hN : X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    (SquareBatch6C.pairType_mask_aCount hp hq hr hpq hpr hqr hs hY).2.1
      ⟨x, hx, x', hx', h1, h2, h3, hS⟩
  have hpart := SquareBatch2B.card_partition_sq hY
  rw [SquareBatch2B.centerCount_image_ePt, hcenter] at hpart
  have harm0 : SquareStar.armTot (Y.image SquareStar.ePt) 0 =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    have h := SquareStar.armTot_uniform huni0
    simpa using h
  have harm2 : SquareStar.armTot (Y.image SquareStar.ePt) 2 =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    have h := SquareStar.armTot_uniform huni2
    simpa using h
  refine ⟨hN, ?_,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 2⟩
  have hYcard : Y.card = X.card := hs.card_eq.symm
  have hp1 : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareStar.mul_eq_add_sub_one_mul hp.pos
  have hr1 : r * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
      SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareStar.mul_eq_add_sub_one_mul hr.pos
  omega

/-- 对型 `{1,2}` + 中心零的 mask/分区算术数据。 -/
theorem pairType12_centerless_data (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hcenter : (centerCube Y).card = 0)
    (h12 : SquareBatch4C.PairType12 X) :
    X.card = q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        SquareStar.aCount (Y.image SquareStar.ePt) 2 =
        SquareStar.armTot (Y.image SquareStar.ePt) 0 ∧
      0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h12
  have hne : x ≠ x' := by
    intro e
    rw [e] at hS
    have hempty : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i; simp [SquareBatch2B.mem_topDiffSet]
    rw [hempty] at hS
    exact absurd hS (by decide)
  obtain ⟨-, huni, hcard⟩ :=
    SquareBatch2B.mask_sq hp hq hr hpq hpr hqr hs hY hx hx' hne h1 h2 h3
  rw [hS] at huni
  have huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1 :=
    huni 1 (by simp)
  have huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2 :=
    huni 2 (by simp)
  have hN : X.card = q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    (SquareBatch6C.pairType_mask_aCount hp hq hr hpq hpr hqr hs hY).2.2
      ⟨x, hx, x', hx', h1, h2, h3, hS⟩
  have hpart := SquareBatch2B.card_partition_sq hY
  rw [SquareBatch2B.centerCount_image_ePt, hcenter] at hpart
  have harm1 : SquareStar.armTot (Y.image SquareStar.ePt) 1 =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    have h := SquareStar.armTot_uniform huni1
    simpa using h
  have harm2 : SquareStar.armTot (Y.image SquareStar.ePt) 2 =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    have h := SquareStar.armTot_uniform huni2
    simpa using h
  refine ⟨hN, ?_,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 2⟩
  have hYcard : Y.card = X.card := hs.card_eq.symm
  have hq1 : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareStar.mul_eq_add_sub_one_mul hq.pos
  have hr1 : r * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
      SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareStar.mul_eq_add_sub_one_mul hr.pos
  omega

/-- **219 立方模态核心（第七批带数据版，未证）**：在 6C
`Modal219CubeCore` 假设外带对型与 mask/中心零算术数据；
剩余本体 = 219 §2 offblock 消失 + 局部压缩特征向量。 -/
def Modal219CubeCore7 : Prop :=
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
    ∃ A : Finset (Sq p q r), A ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, SquareBatch2B.proj X A w x = (α : ℂ) * w x

/-- 带数据核心 ⇒ 6C 立方模态核心。 -/
theorem modal219CubeCore_of_core7 (hcore : Modal219CubeCore7) :
    SquareBatch6C.Modal219CubeCore := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR hplanar hcube
  obtain ⟨a, b, c, hc⟩ := hcube
  have hpair := pairType_of_cube_ge_two_centerless hp hq hr hpq hpr hqr
    hs hY hcenter hnoP hnoQ hnoR hc
  have hdata :
      (X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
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
          SquareStar.armTot (Y.image SquareStar.ePt) 0) := by
    rcases hpair with h01 | h02 | h12
    · obtain ⟨hN, hsum, -, -⟩ := pairType01_centerless_data hp hq hr
        hpq hpr hqr hs hY hcenter h01
      exact Or.inl ⟨hN, hsum⟩
    · obtain ⟨hN, hsum, -, -⟩ := pairType02_centerless_data hp hq hr
        hpq hpr hqr hs hY hcenter h02
      exact Or.inr (Or.inl ⟨hN, hsum⟩)
    · obtain ⟨hN, hsum, -, -⟩ := pairType12_centerless_data hp hq hr
        hpq hpr hqr hs hY hcenter h12
      exact Or.inr (Or.inr ⟨hN, hsum⟩)
  exact hcore hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
    hplanar ⟨a, b, c, hc⟩ hpair hdata

/-- **219 单点模态核心（第七批带数据版，未证）**：带无对型、
`N ≤ pqr`、中心零分区数据；剩余本体 = 219 §3 直线分量
对角标量特征向量。 -/
def Modal219SingletonCore7 : Prop :=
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
    ∃ A : Finset (Sq p q r), A ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, SquareBatch2B.proj X A w x = (α : ℂ) * w x

/-- 带数据核心 ⇒ 6C 单点模态核心。 -/
theorem modal219SingletonCore_of_core7
    (hcore : Modal219SingletonCore7) :
    SquareBatch6C.Modal219SingletonCore := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR hplanar hle
  obtain ⟨hNle, h01, h02, h12⟩ := SquareBatch6C.singleton219_data hle
  have hpart := SquareBatch2B.card_partition_sq hY
  rw [SquareBatch2B.centerCount_image_ePt, hcenter] at hpart
  exact hcore hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
    hplanar hle h01 h02 h12 hNle (by omega)


/-! ## 3. 220 比较核心：统一立方界与最大轴真空支

220 §1：纯顶-free 时每立方 `K ≤ max(F, 4) < D`（`D` 最大轴，
`F` 中间素数）。统一界取
`B = max 4 (max (min p q) (max (min p r) (min q r)))`，
三重型立方 `≤ min` 亦含于内。`q` 最大且 `≥ 5` 时 `B < q`：
大立方支真空；`q² ∣ N` 支在残余奇轴纯顶给出 `p ∣ N`、`r ∣ N`
（`p,r` 皆奇）时亦真空，只剩二元例外型。 -/

/-- 纯顶-free 统一立方界常数。 -/
def cubeBound (p q r : ℕ) : ℕ :=
  max 4 (max (min p q) (max (min p r) (min q r)))

/-- **统一立方界**（纯顶-free，三重型与对型统一）：每立方
基数 `≤ cubeBound p q r`。 -/
theorem cube_card_le_cubeBound (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (a b c : ℕ) :
    (cube X a b c).card ≤ cubeBound p q r := by
  unfold cubeBound
  by_cases htriple : SquareBatch4C.TripleType X
  · obtain ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ := htriple
    have hinj : ∀ u ∈ X, ∀ u' ∈ X, lowP u = lowP u' →
        lowQ u = lowQ u' → lowR u = lowR u' → u ≠ u' →
        topP u ≠ topP u' ∧ topQ u ≠ topQ u' ∧ topR u ≠ topR u' :=
      fun u hu u' hu' hl1 hl2 hl3 hne =>
        SquareBatch2B.triple_only hp hq hr hpq hpr hqr hs hY
          ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ hu hu' hne hl1 hl2 hl3
    have hlep : (cube X a b c).card ≤ p :=
      SquareBatch2B.card_cube_le_of_topP_inj hp
        (fun u hu u' hu' hl1 hl2 hl3 hne =>
          (hinj u hu u' hu' hl1 hl2 hl3 hne).1) a b c
    have hleq : (cube X a b c).card ≤ q :=
      SquareBatch2B.card_cube_le_of_topQ_inj hq
        (fun u hu u' hu' hl1 hl2 hl3 hne =>
          (hinj u hu u' hu' hl1 hl2 hl3 hne).2.1) a b c
    omega
  · have hnotriple : ∀ x ∈ X, ∀ x' ∈ X,
        lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
        ¬ (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x ≠ topR x') :=
      fun x hx x' hx' hl1 hl2 hl3 ht =>
        htriple ⟨x, hx, x', hx', hl1, hl2, hl3, ht.1, ht.2.1, ht.2.2⟩
    rcases SquareBatch6C.cube_card_bound_no_triple hp hq hr hpq hpr hqr
        hs hY hnoP hnoQ hnoR hnotriple a b c with h | h | h | h <;> omega

/-- `q` 最大且 `≥ 5` ⇒ 每立方 `< q`（无三重型假设版）。 -/
theorem cube_lt_of_q_largest' (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hpq' : p < q) (hrq : r < q) (hq5 : 5 ≤ q) (a b c : ℕ) :
    (cube X a b c).card < q := by
  have h := cube_card_le_cubeBound hp hq hr hpq hpr hqr hs hY hnoP hnoQ
    hnoR a b c
  unfold cubeBound at h
  omega

/-- 纯顶-free ⇒ `N ≤ cubeBound · pqr`。 -/
theorem card_le_cubeBound_mul (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X) :
    X.card ≤ cubeBound p q r * (p * q * r) :=
  SquareBatch6C.card_le_of_cube_le
    (fun a _ b _ c _ => cube_card_le_cubeBound hp hq hr hpq hpr hqr hs
      hY hnoP hnoQ hnoR a b c)

/-- 残余循环模型 ⇒ 每奇轴在 `Y` 有纯顶比较（三轴版，
6C q 轴版的推广；不需纯顶 p）。 -/
theorem pureTop_odd_of_residual (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X)
    {L R : Finset (Sq p q r)} (hL : L ⊆ centerCube Y)
    (hR : R ⊆ centerCube Y) (hdisj : Disjoint L R)
    (hunion : L ∪ R = centerCube Y) (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty) :
    (p ≠ 2 → PureTopP Y) ∧ (q ≠ 2 → PureTopQ Y) ∧
      (r ≠ 2 → PureTopR Y) := by
  have hscaled : ∀ u v w : ℕ, ¬ p ∣ u → ¬ q ∣ v → ¬ r ∣ w →
      SquareBatch2A.scaledTopMoment R u v w = 0 := by
    intro u v w hu hv hw
    have hcenter : SquareBatch2A.scaledTopMoment (cube Y 0 0 0)
        u v w = 0 :=
      SquareBatch2A.scaledTopMoment_cube_eq_zero_of_fullPrim hp hq hr
        hpq hpr hqr hs hX hp.pos hq.pos hr.pos hu hv hw
    have hL0 : SquareBatch2A.scaledTopMoment L u v w = 0 :=
      SquareBatch2A.scaledTopMoment_lineUnion hp hq hr hline hu hv hw
    have hunion' : SquareBatch2A.scaledTopMoment (L ∪ R) u v w = 0 := by
      rw [hunion]; exact hcenter
    rw [SquareBatch2A.scaledTopMoment_union_disjoint hdisj, hL0,
      zero_add] at hunion'
    exact hunion'
  obtain ⟨k, hkple, hkqle, hkrle, hk2, α, β, γ, hα, hβ, hγ, hmem⟩ :=
    SquareBatch3A.cyclicClassification214_proved hp hq hr hpq hpr hqr
      hp.pos hq.pos hr.pos hR hRne hfree hscaled
  have hRY : R ⊆ Y := fun z hz => (mem_filter.mp (hR hz)).1
  refine ⟨fun hp2 => ?_, fun hq2 => ?_, fun hr2 => ?_⟩
  · exact SquareBatch2A.pureTopP_mono hRY
      (SquareBatch4C.pureTopP_of_cyclicModel_odd hp.pos hq.pos hr.pos
        hk2 hkple (by have := hp.two_le; omega) hα hβ hγ hmem)
  · exact SquareBatch2A.pureTopQ_mono hRY
      (SquareBatch4C.pureTopQ_of_cyclicModel_odd hp.pos hq.pos hr.pos
        hk2 hkqle (by have := hq.two_le; omega) hα hβ hγ hmem)
  · exact SquareBatch2A.pureTopR_mono hRY
      (SquareBatch4C.pureTopR_of_cyclicModel_odd hp.pos hq.pos hr.pos
        hk2 hkrle (by have := hr.two_le; omega) hα hβ hγ hmem)

/-- 残余 + 奇轴 ⇒ 该素数整除 `N`（三轴）。 -/
theorem dvd_card_odd_of_residual (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X)
    {L R : Finset (Sq p q r)} (hL : L ⊆ centerCube Y)
    (hR : R ⊆ centerCube Y) (hdisj : Disjoint L R)
    (hunion : L ∪ R = centerCube Y) (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty) :
    (p ≠ 2 → p ∣ X.card) ∧ (q ≠ 2 → q ∣ X.card) ∧
      (r ≠ 2 → r ∣ X.card) := by
  obtain ⟨hP, hQ, hR'⟩ := pureTop_odd_of_residual hp hq hr hpq hpr hqr
    hs hX hL hR hdisj hunion hline hfree hRne
  refine ⟨fun hp2 => ?_, fun hq2 => ?_, fun hr2 => ?_⟩
  · have h := dvd_card_of_pureTopP hp hs.symm (hP hp2)
    rwa [← hs.card_eq] at h
  · have h := dvd_card_of_pureTopQ hq hs.symm (hQ hq2)
    rwa [← hs.card_eq] at h
  · have h := dvd_card_of_pureTopR hr hs.symm (hR' hr2)
    rwa [← hs.card_eq] at h

/-- **220 大立方核心（第七批缩减版，未证）**：`q` 最大且
`≥ 5` 支已真空关闭，剩余假设带其否定与立方界数据。 -/
def TilesOfBigCube2207 : Prop :=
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
    X.card ≤ cubeBound p q r * (p * q * r) →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 缩减版 ⇒ 6C 大立方核心。 -/
theorem tilesOfBigCube220_of_core7 (hcore : TilesOfBigCube2207) :
    SquareBatch6C.TilesOfBigCube220 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres hbig
  by_cases hlarge : 5 ≤ q ∧ p < q ∧ r < q
  · exact absurd (fun a b c => cube_lt_of_q_largest' hp hq hr hpq hpr
      hqr hs hY hnoP hnoQ hnoR hlarge.2.1 hlarge.2.2 hlarge.1 a b c) hbig
  · exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres hbig
      hlarge (card_le_cubeBound_mul hp hq hr hpq hpr hqr hs hY hnoP
        hnoQ hnoR)

/-- **220 `q² ∣ N` 核心（第七批缩减版，未证）**：`q` 最大
`≥ 5` 且 `p,r` 皆奇支计数真空（`prq² ∣ N` 与 `N ≤ B·pqr`、
`B < q` 不相容），剩余带其否定、奇轴整除与立方界数据；
二元例外型（`p = 2` 或 `r = 2`、`N = q²F`）仍在内。 -/
def TilesOfSqDvd2207 : Prop :=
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
    X.card ≤ cubeBound p q r * (p * q * r) →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 缩减版 ⇒ 6C `q² ∣ N` 核心。 -/
theorem tilesOfSqDvd220_of_core7 (hcore : TilesOfSqDvd2207) :
    SquareBatch6C.TilesOfSqDvd220 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres hqdvd
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop, hRne⟩ := hres
  obtain ⟨hpdvd, -, hrdvd⟩ := dvd_card_odd_of_residual hp hq hr hpq
    hpr hqr hs hX hL hR hdisj hunion hline hfree hRne
  by_cases hlarge : 5 ≤ q ∧ p < q ∧ r < q ∧ p ≠ 2 ∧ r ≠ 2
  · exfalso
    obtain ⟨hq5, hpq', hrq, hp2, hr2⟩ := hlarge
    obtain ⟨x, hx, -⟩ := hX
    have hNpos : 0 < X.card := card_pos.mpr ⟨x, hx⟩
    have hcop1 : Nat.Coprime (p * r) (q ^ 2) :=
      Nat.Coprime.mul_left (Nat.Coprime.pow_right 2
        ((Nat.coprime_primes hp hq).mpr hpq))
        (Nat.Coprime.pow_right 2
          ((Nat.coprime_primes hr hq).mpr (fun e => hqr e.symm)))
    have hpr_dvd : p * r ∣ X.card :=
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((Nat.coprime_primes hp hr).mpr hpr) (hpdvd hp2) (hrdvd hr2))
    have hdvd : p * r * q ^ 2 ∣ X.card :=
      hcop1.mul_dvd_of_dvd_of_dvd hpr_dvd hqdvd
    have hge : p * r * q ^ 2 ≤ X.card := Nat.le_of_dvd hNpos hdvd
    have hle := card_le_cubeBound_mul hp hq hr hpq hpr hqr hs hY hnoP
      hnoQ hnoR
    have hB : cubeBound p q r < q := by
      unfold cubeBound
      omega
    have hpos : 0 < p * r * q :=
      Nat.mul_pos (Nat.mul_pos hp.pos hr.pos) hq.pos
    nlinarith [hge, hle, hB, hpos,
      Nat.mul_pos (Nat.sub_pos_of_lt hB) hpos]
  · exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR
      ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop, hRne⟩ hqdvd
      hlarge hpdvd hrdvd
      (card_le_cubeBound_mul hp hq hr hpq hpr hqr hs hY hnoP hnoQ hnoR)


/-- **220 二元孔洞三分**（`q = 2`）：臂点投影或在残余内投影内，
或有通用孔洞比较点组（混合/纯 p/纯 r），或例外孔洞
（无内投影、无混合比较、臂顶位标签唯一）。218 §3 / 220 §1
孔洞分析在二元轴的真证版。 -/
theorem binary220_hole_trichotomy (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X)
    {L R : Finset (Sq p q r)} (hL : L ⊆ centerCube Y)
    (hR : R ⊆ centerCube Y) (hdisj : Disjoint L R)
    (hunion : L ∪ R = centerCube Y) (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty) (hq2 : q = 2) :
    (∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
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
        topP y = topP y' ∧ topR y = topR y')) := by
  classical
  have hp2 : p ≠ 2 := fun e => hpq (by rw [e, hq2])
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hRlow : ∀ z ∈ R, lowP z = 0 ∧ lowQ z = 0 ∧ lowR z = 0 :=
    fun z hz => (mem_filter.mp (hR hz)).2
  have hRY : R ⊆ Y := fun z hz => (mem_filter.mp (hR hz)).1
  by_cases hinside : ∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
      ∃ z ∈ R, topP z = topP y ∧ topR z = topR y
  · exact Or.inl hinside
  right
  have hscaled : ∀ u v w : ℕ, ¬ p ∣ u → ¬ q ∣ v → ¬ r ∣ w →
      SquareBatch2A.scaledTopMoment R u v w = 0 := by
    intro u v w hu hv hw
    have hcenter : SquareBatch2A.scaledTopMoment (cube Y 0 0 0)
        u v w = 0 :=
      SquareBatch2A.scaledTopMoment_cube_eq_zero_of_fullPrim hp hq hr
        hpq hpr hqr hs hX hp.pos hq.pos hr.pos hu hv hw
    have hL0 : SquareBatch2A.scaledTopMoment L u v w = 0 :=
      SquareBatch2A.scaledTopMoment_lineUnion hp hq hr hline hu hv hw
    have hunion' : SquareBatch2A.scaledTopMoment (L ∪ R) u v w = 0 := by
      rw [hunion]; exact hcenter
    rw [SquareBatch2A.scaledTopMoment_union_disjoint hdisj, hL0,
      zero_add] at hunion'
    exact hunion'
  obtain ⟨k, -, -, -, hk2, α, β, γ, hα, hβ, hγ, hmem⟩ :=
    SquareBatch3A.cyclicClassification214_proved hp hq hr hpq hpr hqr
      hp.pos hq.pos hr.pos hR hRne hfree hscaled
  have hproj : ∀ i t, (∃ z ∈ R, topP z = i.val ∧ topR z = t.val) ↔
      ¬ SquareBatch5C.CyclicHole α γ i t :=
    fun i t => SquareBatch5C.exists_mem_R_iff_not_hole hp hq hr hk2
      hβ hmem hRlow i t
  have hhole : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
      SquareBatch5C.CyclicHole α γ ⟨topP y, topP_lt hp.pos y⟩
        ⟨topR y, topR_lt hr.pos y⟩ := by
    intro y hy hyP hyQ hyR
    by_contra hnot
    obtain ⟨z, hzR, hzPtop, hzRtop⟩ := (hproj _ _).mpr hnot
    exact hinside ⟨y, hy, hyP, hyQ, hyR, z, hzR, hzPtop, hzRtop⟩
  by_cases hmix : ∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
      ∃ z ∈ R, topP z ≠ topP y ∧ topR z ≠ topR y
  · obtain ⟨y, hy, hyP, hyQ, hyR, zM, hzMR, hmP, hmR⟩ := hmix
    have hholey := hhole y hy hyP hyQ hyR
    obtain ⟨iP, hiPne, hiPnot⟩ :=
      SquareBatch5C.exists_not_hole_left hk2 hα hholey
    obtain ⟨zP, hzPR, hzPtop, hzRtopP⟩ :=
      (hproj iP ⟨topR y, topR_lt hr.pos y⟩).mpr hiPnot
    obtain ⟨tR, htRne, htRnot⟩ :=
      SquareBatch5C.exists_not_hole_right hk2 hγ hholey
    obtain ⟨zR, hzRR, hzPtopR, hzRtop⟩ :=
      (hproj ⟨topP y, topP_lt hp.pos y⟩ tR).mpr htRnot
    exact Or.inl ⟨y, zP, zR, zM, hy, hRY hzPR, hRY hzRR, hRY hzMR,
      hyP, hyQ, hyR,
      (hRlow zP hzPR).1, (hRlow zP hzPR).2.1, (hRlow zP hzPR).2.2,
      (hRlow zR hzRR).1, (hRlow zR hzRR).2.1, (hRlow zR hzRR).2.2,
      (hRlow zM hzMR).1, (hRlow zM hzMR).2.1, (hRlow zM hzMR).2.2,
      (fun htopEq => hiPne (Fin.ext (by
        show iP.val = topP y
        rw [← hzPtop]; exact htopEq.symm))),
      hzRtopP.symm,
      (fun htopEq => htRne (Fin.ext (by
        show tR.val = topR y
        rw [← hzRtop]; exact htopEq.symm))),
      hzPtopR.symm, Ne.symm hmP, Ne.symm hmR⟩
  · right
    have hmix' : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ z ∈ R, topP z ≠ topP y → topR z = topR y := by
      intro y hy hyP hyQ hyR z hzR hne
      by_contra hneR
      exact hmix ⟨y, hy, hyP, hyQ, hyR, z, hzR, hne, hneR⟩
    have htops : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ y' ∈ Y, lowP y' = 0 → lowQ y' ≠ 0 → lowR y' = 0 →
        topP y = topP y' ∧ topR y = topR y' := by
      intro y hy hyP hyQ hyR y' hy' hy'P hy'Q hy'R
      by_contra hne
      have hholey := hhole y hy hyP hyQ hyR
      have hholey' := hhole y' hy' hy'P hy'Q hy'R
      obtain ⟨iP, hiPne, hiPnot⟩ :=
        SquareBatch5C.exists_not_hole_left hk2 hα hholey
      obtain ⟨zP, hzPR, hzPtop, hzRtopP⟩ :=
        (hproj iP ⟨topR y, topR_lt hr.pos y⟩).mpr hiPnot
      by_cases htopP : topP y = topP y'
      · have htopR : topR y ≠ topR y' := fun h => hne ⟨htopP, h⟩
        have hneP : topP zP ≠ topP y' := by
          intro hEq
          apply hiPne
          apply Fin.ext
          show iP.val = topP y
          rw [← hzPtop, hEq, htopP]
        exact htopR (hzRtopP.symm.trans
          (hmix' y' hy' hy'P hy'Q hy'R zP hzPR hneP))
      · by_cases htopR : topR y = topR y'
        · obtain ⟨tR, htRne, htRnot⟩ :=
            SquareBatch5C.exists_not_hole_right hk2 hγ hholey
          obtain ⟨zR, hzRR, hzPtopR, hzRtop⟩ :=
            (hproj ⟨topP y, topP_lt hp.pos y⟩ tR).mpr htRnot
          by_cases hEq : topP zR = topP y'
          · exact htopP (hzPtopR.symm.trans hEq)
          · have h := hmix' y' hy' hy'P hy'Q hy'R zR hzRR hEq
            apply htRne
            apply Fin.ext
            show tR.val = topR y
            rw [← hzRtop, h, htopR]
        · have hαeq : (α ⟨topP y, topP_lt hp.pos y⟩).val =
              (α ⟨topP y', topP_lt hp.pos y'⟩).val := by
            apply SquareBatch5C.alpha_eq_of_hole_rows hp3
              (Fin.ne_of_val_ne htopP) _ _ hholey hholey'
            · intro i'' hi''ne
              by_contra hnot
              obtain ⟨z, hzR, hzPtop, hzRtop⟩ :=
                (hproj i'' ⟨topR y', topR_lt hr.pos y'⟩).mpr hnot
              by_cases hEq : topP z = topP y
              · apply hi''ne
                apply Fin.ext
                show i''.val = topP y
                rw [← hzPtop]; exact hEq
              · have h := hmix' y hy hyP hyQ hyR z hzR hEq
                exact htopR (hzRtop.symm.trans h).symm
            · intro i'' hi''ne
              by_contra hnot
              obtain ⟨z, hzR, hzPtop, hzRtop⟩ :=
                (hproj i'' ⟨topR y, topR_lt hr.pos y⟩).mpr hnot
              by_cases hEq : topP z = topP y'
              · apply hi''ne
                apply Fin.ext
                show i''.val = topP y'
                rw [← hzPtop]; exact hEq
              · have h := hmix' y' hy' hy'P hy'Q hy'R z hzR hEq
                exact htopR (hzRtop.symm.trans h)
          by_cases hEq : topP zP = topP y'
          · have hiPeq : iP = ⟨topP y', topP_lt hp.pos y'⟩ :=
              Fin.ext (by
                show iP.val = topP y'
                rw [← hzPtop]; exact hEq)
            apply hiPnot
            rw [hiPeq]
            unfold SquareBatch5C.CyclicHole at hholey ⊢
            rcases hholey with h1 | ⟨h1, h2⟩
            · left; omega
            · right; exact ⟨by omega, h2⟩
          · exact htopR (hzRtopP.symm.trans
              (hmix' y' hy' hy'P hy'Q hy'R zP hzPR hEq))
    refine ⟨?_, ?_, htops⟩
    · intro y hy hyP hyQ hyR z hzR
      by_cases h1 : topP z = topP y
      · right
        intro h2
        exact hinside ⟨y, hy, hyP, hyQ, hyR, z, hzR, h1, h2⟩
      · exact Or.inl h1
    · intro y hy hyP hyQ hyR z hzR
      by_cases h1 : topP z = topP y
      · exact Or.inl h1
      · exact Or.inr (hmix' y hy hyP hyQ hyR z hzR h1)

/-- **220 二元比较核心（第七批缩减版，未证）**：通用孔洞 +
立方 `< 2` + 纯顶 `q` 子情形已由孔洞三分给出比较点组；
剩余只须处理内投影 / 例外孔洞 / 大立方 / 无纯顶 `q` 四支。 -/
def BinaryComparator2207 : Prop :=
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
    ((∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
        ∃ z ∈ R, topP z = topP y ∧ topR z = topR y) ∨
     ((∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ z ∈ R, topP z ≠ topP y ∨ topR z ≠ topR y) ∧
      (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ z ∈ R, topP z = topP y ∨ topR z = topR y) ∧
      (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ y' ∈ Y, lowP y' = 0 → lowQ y' ≠ 0 → lowR y' = 0 →
        topP y = topP y' ∧ topR y = topR y')) ∨
     ¬ (∀ a b c, (cube X a b c).card < q) ∨
     ¬ PureTopQ Y) →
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

/-- 缩减版 ⇒ 6C 二元比较核心。 -/
theorem binaryComparator220_of_core7 (hcore : BinaryComparator2207) :
    SquareBatch6C.BinaryComparator220 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres hq2
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop, hRne⟩ := hres
  by_cases hcube : ∀ a b c, (cube X a b c).card < q
  · by_cases hPureQY : PureTopQ Y
    · rcases binary220_hole_trichotomy hp hq hr hpq hpr hqr hs hX hL hR
          hdisj hunion hline hfree hRne hq2 with
        hinside | hcomp | hexc
      · exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR L R hL hR
          hdisj hunion hline hfree htop hRne hq2 (Or.inl hinside)
      · obtain ⟨x0, hx0, -⟩ := hX
        exact Or.inr ⟨hPureQY, ⟨x0, hx0⟩, hcube, hcomp⟩
      · exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR L R hL hR
          hdisj hunion hline hfree htop hRne hq2 (Or.inr (Or.inl hexc))
    · exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR L R hL hR
        hdisj hunion hline hfree htop hRne hq2 (Or.inr (Or.inr (Or.inr hPureQY)))
  · exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR L R hL hR
      hdisj hunion hline hfree htop hRne hq2
      (Or.inr (Or.inr (Or.inl hcube)))

/-- **220 比较供给（第七批组装）**：三缩减核心 ⇒
`Grid220ComparatorSupply`（经 6C 组装）。 -/
theorem grid220ComparatorSupply_of_cores7
    (hdiv : TilesOfSqDvd2207) (hbig : TilesOfBigCube2207)
    (hbin : BinaryComparator2207) :
    SquareBatch5C.Grid220ComparatorSupply :=
  SquareBatch6C.grid220ComparatorSupply_of_cores
    (tilesOfSqDvd220_of_core7 hdiv) (tilesOfBigCube220_of_core7 hbig)
    (binaryComparator220_of_core7 hbin)


/-! ## 4. 220 小 k 网格：k = 1 显式铺砌与单射层界

220 §§2–5：正则网格 `N = k·pqr`、`k` 至多被一素数整除。
`k = 1` 时 `X` 每低位三元组恰一点，自由顶位集
`{low = 0}` 是显式补集（220 §3 k=1 的 X 侧）；`Y` 侧
shear 补集仍是本体。单射层（`topQ` 逐切片恒定）+ 无纯顶
⇒ 立方内顶 p、顶 r 皆单射，`k ≤ min p r`。 -/

/-- 低位零元相加不改变 p 低位。 -/
theorem lowP_add_of_lowP_eq_zero {x c : Sq p q r} (hc : lowP c = 0) :
    lowP (x + c) = lowP x := by
  have hcoord : (x + c).1 =
      ((lowP x + p * (topP x + topP c) : ℕ) : ZMod (p ^ 2)) := by
    show x.1 + c.1 = _
    rw [coordP_eq_cast x, coordP_eq_cast c, hc, ← Nat.cast_add]
    congr 1
    ring
  show (x + c).1.val % p = lowP x
  rw [hcoord, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ (⟨p, by ring⟩ : p ∣ p ^ 2),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lowP_lt (NeZero.pos p) x)]

/-- 低位零元相加不改变 q 低位。 -/
theorem lowQ_add_of_lowQ_eq_zero {x c : Sq p q r} (hc : lowQ c = 0) :
    lowQ (x + c) = lowQ x := by
  have hcoord : (x + c).2.1 =
      ((lowQ x + q * (topQ x + topQ c) : ℕ) : ZMod (q ^ 2)) := by
    show x.2.1 + c.2.1 = _
    rw [coordQ_eq_cast x, coordQ_eq_cast c, hc, ← Nat.cast_add]
    congr 1
    ring
  show (x + c).2.1.val % q = lowQ x
  rw [hcoord, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ (⟨q, by ring⟩ : q ∣ q ^ 2),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lowQ_lt (NeZero.pos q) x)]

/-- 低位零元相加不改变 r 低位。 -/
theorem lowR_add_of_lowR_eq_zero {x c : Sq p q r} (hc : lowR c = 0) :
    lowR (x + c) = lowR x := by
  have hcoord : (x + c).2.2 =
      ((lowR x + r * (topR x + topR c) : ℕ) : ZMod (r ^ 2)) := by
    show x.2.2 + c.2.2 = _
    rw [coordR_eq_cast x, coordR_eq_cast c, hc, ← Nat.cast_add]
    congr 1
    ring
  show (x + c).2.2.val % r = lowR x
  rw [hcoord, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ (⟨r, by ring⟩ : r ∣ r ^ 2),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lowR_lt (NeZero.pos r) x)]

/-- 坐标修正元：`↑(ℓ·((t + ℓ - s) % ℓ))` 低位为零且
`↑(a + ℓ·s) +` 它 `= ↑(a + ℓ·t)`（`a,s,t < ℓ`）。 -/
theorem coord_add_top_correction {ℓ a s t : ℕ} (hℓ : 0 < ℓ)
    (ha : a < ℓ) (hs : s < ℓ) (ht : t < ℓ) :
    ((a + ℓ * s : ℕ) : ZMod (ℓ ^ 2)) +
        ((ℓ * ((t + ℓ - s) % ℓ) : ℕ) : ZMod (ℓ ^ 2)) =
      ((a + ℓ * t : ℕ) : ZMod (ℓ ^ 2)) ∧
      (((ℓ * ((t + ℓ - s) % ℓ) : ℕ) : ZMod (ℓ ^ 2))).val % ℓ = 0 := by
  constructor
  · rw [← Nat.cast_add]
    have hdiv : (t + ℓ - s) % ℓ + ℓ * ((t + ℓ - s) / ℓ) = t + ℓ - s :=
      Nat.mod_add_div _ _
    have hmul : ℓ * ((t + ℓ - s) % ℓ) + ℓ ^ 2 * ((t + ℓ - s) / ℓ) +
        ℓ * s = ℓ * t + ℓ ^ 2 := by
      have h3 : ℓ * (t + ℓ - s) + ℓ * s = ℓ * t + ℓ ^ 2 := by
        have hle : ℓ * s ≤ ℓ * (t + ℓ) :=
          Nat.mul_le_mul_left ℓ (by omega)
        rw [Nat.mul_sub]
        have hexp : ℓ * (t + ℓ) = ℓ * t + ℓ ^ 2 := by ring
        omega
      calc ℓ * ((t + ℓ - s) % ℓ) + ℓ ^ 2 * ((t + ℓ - s) / ℓ) + ℓ * s
          = ℓ * ((t + ℓ - s) % ℓ + ℓ * ((t + ℓ - s) / ℓ)) + ℓ * s := by
            ring
        _ = ℓ * (t + ℓ - s) + ℓ * s := by rw [hdiv]
        _ = ℓ * t + ℓ ^ 2 := h3
    have heq : (a + ℓ * s + ℓ * ((t + ℓ - s) % ℓ)) +
        ℓ ^ 2 * ((t + ℓ - s) / ℓ) = (a + ℓ * t) + ℓ ^ 2 := by
      omega
    have hcast := congrArg (fun n : ℕ => (n : ZMod (ℓ ^ 2))) heq
    simp only [Nat.cast_add, Nat.cast_mul] at hcast
    rw [show ((ℓ ^ 2 : ℕ) : ZMod (ℓ ^ 2)) = 0 from ZMod.natCast_self _,
      zero_mul, add_zero, add_zero] at hcast
    push_cast
    exact hcast
  · rw [ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (⟨ℓ, by ring⟩ : ℓ ∣ ℓ ^ 2),
      Nat.mul_mod_right]

/-- **`k = 1` 网格 X 显式铺砌**：每低位三元组恰一点 ⇒
自由顶位集为补集。 -/
theorem tilesG_of_grid_one {X : Finset (Sq p q r)}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 1) :
    SquareMissing.TilesG X := by
  classical
  refine ⟨{z | lowP z = 0 ∧ lowQ z = 0 ∧ lowR z = 0}, fun z => ?_⟩
  have hcard : (cube X (lowP z) (lowQ z) (lowR z)).card = 1 :=
    hgrid (lowP z) (lowP_lt (NeZero.pos p) z) (lowQ z)
      (lowQ_lt (NeZero.pos q) z) (lowR z) (lowR_lt (NeZero.pos r) z)
  obtain ⟨x, hcube⟩ := Finset.card_eq_one.mp hcard
  have hxmem : x ∈ cube X (lowP z) (lowQ z) (lowR z) := by
    rw [hcube]; exact mem_singleton_self x
  obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hxmem
  set c : Sq p q r :=
    (((p * ((topP z + p - topP x) % p) : ℕ) : ZMod (p ^ 2)),
     ((q * ((topQ z + q - topQ x) % q) : ℕ) : ZMod (q ^ 2)),
     ((r * ((topR z + r - topR x) % r) : ℕ) : ZMod (r ^ 2))) with hcdef
  have hcorrP := coord_add_top_correction (NeZero.pos p)
    (lowP_lt (NeZero.pos p) x) (topP_lt (NeZero.pos p) x)
    (topP_lt (NeZero.pos p) z)
  have hcorrQ := coord_add_top_correction (NeZero.pos q)
    (lowQ_lt (NeZero.pos q) x) (topQ_lt (NeZero.pos q) x)
    (topQ_lt (NeZero.pos q) z)
  have hcorrR := coord_add_top_correction (NeZero.pos r)
    (lowR_lt (NeZero.pos r) x) (topR_lt (NeZero.pos r) x)
    (topR_lt (NeZero.pos r) z)
  have hclow : lowP c = 0 ∧ lowQ c = 0 ∧ lowR c = 0 :=
    ⟨hcorrP.2, hcorrQ.2, hcorrR.2⟩
  have hsum : x + c = z := by
    apply Prod.ext
    · show x.1 + c.1 = z.1
      rw [hcdef]
      show x.1 + ((p * ((topP z + p - topP x) % p) : ℕ) :
          ZMod (p ^ 2)) = z.1
      rw [coordP_eq_cast x, coordP_eq_cast z, ← hx1]
      exact hcorrP.1
    · apply Prod.ext
      · show x.2.1 + c.2.1 = z.2.1
        rw [hcdef]
        show x.2.1 + ((q * ((topQ z + q - topQ x) % q) : ℕ) :
            ZMod (q ^ 2)) = z.2.1
        rw [coordQ_eq_cast x, coordQ_eq_cast z, ← hx2]
        exact hcorrQ.1
      · show x.2.2 + c.2.2 = z.2.2
        rw [hcdef]
        show x.2.2 + ((r * ((topR z + r - topR x) % r) : ℕ) :
            ZMod (r ^ 2)) = z.2.2
        rw [coordR_eq_cast x, coordR_eq_cast z, ← hx3]
        exact hcorrR.1
  refine ⟨(⟨x, hxX⟩, ⟨c, hclow⟩), hsum, ?_⟩
  rintro ⟨⟨x', hx'X⟩, ⟨c', hc'⟩⟩ hsum'
  have hlowP' : lowP x' = lowP z := by
    have h := lowP_add_of_lowP_eq_zero (x := x') (c := c') hc'.1
    rw [hsum'] at h
    exact h.symm
  have hlowQ' : lowQ x' = lowQ z := by
    have h := lowQ_add_of_lowQ_eq_zero (x := x') (c := c') hc'.2.1
    rw [hsum'] at h
    exact h.symm
  have hlowR' : lowR x' = lowR z := by
    have h := lowR_add_of_lowR_eq_zero (x := x') (c := c') hc'.2.2
    rw [hsum'] at h
    exact h.symm
  have hx'mem : x' ∈ cube X (lowP z) (lowQ z) (lowR z) :=
    mem_filter.mpr ⟨hx'X, hlowP', hlowQ', hlowR'⟩
  rw [hcube] at hx'mem
  have hx'eq : x' = x := mem_singleton.mp hx'mem
  have hc'eq : c' = c := by
    apply add_left_cancel (a := x)
    calc x + c' = x' + c' := by rw [hx'eq]
      _ = z := hsum'
      _ = x + c := hsum.symm
  exact Prod.ext (Subtype.ext hx'eq) (Subtype.ext hc'eq)

/-- 单射层 + 无纯顶 ⇒ 网格 `k ≤ min p r`。 -/
theorem grid_card_le_min_of_injective (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)}
    (hnoP : ¬ PureTopP X) (hnoR : ¬ PureTopR X)
    {k : ℕ} (hgrid : ∀ a < p, ∀ b < q, ∀ c < r,
      (cube X a b c).card = k)
    (hinj : ∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c = (cube X a b c).card) :
    k ≤ min p r := by
  have htopQconst := SquareBatch6C.topQ_const_of_injective_layer hinj
  have hcube00 : (cube X 0 0 0).card = k :=
    hgrid 0 hp.pos 0 hq.pos 0 hr.pos
  have htopP_inj : ∀ u ∈ X, ∀ u' ∈ X, lowP u = lowP u' →
      lowQ u = lowQ u' → lowR u = lowR u' → u ≠ u' →
      topP u ≠ topP u' := by
    intro u hu u' hu' hl1 hl2 hl3 hne htopP
    obtain ⟨j, -, hj⟩ := htopQconst (lowQ u) (lowQ_lt hq.pos u)
    have htopQ : topQ u = topQ u' := by
      rw [hj u hu rfl, hj u' hu' hl2.symm]
    have htopR : topR u ≠ topR u' := by
      intro htopR
      exact hne (eq_of_low_top hl1 htopP hl2 htopQ hl3 htopR)
    exact hnoR ⟨u, hu, u', hu',
      by rw [coordP_eq_cast u, coordP_eq_cast u', hl1, htopP],
      by rw [coordQ_eq_cast u, coordQ_eq_cast u', hl2, htopQ],
      hl3, htopR⟩
  have htopR_inj : ∀ u ∈ X, ∀ u' ∈ X, lowP u = lowP u' →
      lowQ u = lowQ u' → lowR u = lowR u' → u ≠ u' →
      topR u ≠ topR u' := by
    intro u hu u' hu' hl1 hl2 hl3 hne htopR
    obtain ⟨j, -, hj⟩ := htopQconst (lowQ u) (lowQ_lt hq.pos u)
    have htopQ : topQ u = topQ u' := by
      rw [hj u hu rfl, hj u' hu' hl2.symm]
    have htopP : topP u ≠ topP u' := by
      intro htopP
      exact hne (eq_of_low_top hl1 htopP hl2 htopQ hl3 htopR)
    exact hnoP ⟨u, hu, u', hu',
      by apply Prod.ext
         · rw [coordQ_eq_cast u, coordQ_eq_cast u', hl2, htopQ]
         · rw [coordR_eq_cast u, coordR_eq_cast u', hl3, htopR],
      hl1, htopP⟩
  have hlep : k ≤ p := by
    rw [← hcube00]
    exact SquareBatch2B.card_cube_le_of_topP_inj hp htopP_inj 0 0 0
  have hler : k ≤ r := by
    rw [← hcube00]
    exact SquareBatch2B.card_cube_le_of_topR_inj hr htopR_inj 0 0 0
  exact le_min hlep hler

/-- **220 单射层小 k 核心（第七批缩减版，未证）**：带
`k ≤ min p r` 数据；`k = 1` 时只剩 `Y` 侧（`X` 已显式铺砌），
`k ≥ 2` 时双岸 product 图/shear 本体。 -/
def GridTiles220InjectiveSmallCore7 : Prop :=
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
    (k = 1 → SquareMissing.TilesG Y) ∧
      (2 ≤ k → SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)

/-- 缩减版 ⇒ 6C 单射层小 k 核心。 -/
theorem gridTiles220InjectiveSmallCore_of_core7
    (hcore : GridTiles220InjectiveSmallCore7) :
    SquareBatch6C.GridTiles220InjectiveSmallCore := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres k hk hgrid hd1 hd2 hd3 hinj
  obtain ⟨hk1, hk2⟩ := hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ
    hnoR hres k hk hgrid hd1 hd2 hd3 hinj
    (grid_card_le_min_of_injective hp hq hr hnoP hnoR hgrid hinj)
  by_cases hk1' : k = 1
  · refine ⟨?_, hk1 hk1'⟩
    apply tilesG_of_grid_one
    intro a ha b hb c hc
    rw [hgrid a ha b hb c hc, hk1']
  · exact hk2 (by omega)

/-- **220 非单射层小 k 核心（第七批缩减版，未证）**：带
非单射见证切片数据；`k = 1` 时只剩 `Y` 侧。 -/
def GridTiles220NonInjectiveSmallCore7 : Prop :=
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
    (k = 1 → SquareMissing.TilesG Y) ∧
      (2 ≤ k → SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)

/-- 缩减版 ⇒ 6C 非单射层小 k 核心。 -/
theorem gridTiles220NonInjectiveSmallCore_of_core7
    (hcore : GridTiles220NonInjectiveSmallCore7) :
    SquareBatch6C.GridTiles220NonInjectiveSmallCore := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres k hk hgrid hd1 hd2 hd3 hinj
  have hwit : ∃ b < q, ∀ j < q, ∃ a < p, ∃ c < r,
      SquareBatch5C.tableW X b j a c ≠ (cube X a b c).card := by
    by_contra hcon
    apply hinj
    intro b hb
    by_contra hcon2
    apply hcon
    refine ⟨b, hb, fun j hj => ?_⟩
    by_contra hcon3
    apply hcon2
    refine ⟨j, hj, fun a ha c hc => ?_⟩
    by_contra hne
    exact hcon3 ⟨a, ha, c, hc, hne⟩
  obtain ⟨hk1, hk2⟩ := hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ
    hnoR hres k hk hgrid hd1 hd2 hd3 hinj hwit
  by_cases hk1' : k = 1
  · refine ⟨?_, hk1 hk1'⟩
    apply tilesG_of_grid_one
    intro a ha b hb c hc
    rw [hgrid a ha b hb c hc, hk1']
  · exact hk2 (by omega)


/-! ## 5. 221 五案：带已证数据缩减

221 §1 三重型：立方三顶单射 ⇒ `N ≤ min(p,q,r)·pqr`，
全剥离正中心 ⇒ 中心 `≥ min` 素数。§§2–5 恰一/二对型：
mask 方程（6C 已带）外加统一立方界 `N ≤ B·pqr` 与公共轴
序（最小/中间/最大）数据——§3 公共最小、§4 公共最大、
§5 公共中间的模态路由仍是本体。§1 三对型：中心基数 2 +
线并 ⇒ 中心恰为一条二元顶线；每立方 4 点无恒定顶坐标。
无对型：单点立方 + 中心分区/下界数据。 -/

/-- 立方内函数单射 ⇒ 基数界（通用）。 -/
theorem card_cube_le_of_injOn {X : Finset (Sq p q r)} {a b c ℓ : ℕ}
    {f : Sq p q r → ℕ}
    (hinj : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      f x ≠ f x')
    (hlt : ∀ x ∈ cube X a b c, f x < ℓ) :
    (cube X a b c).card ≤ ℓ := by
  classical
  calc (cube X a b c).card = ((cube X a b c).image f).card :=
        (card_image_of_injOn (fun x hx x' hx' hEq => by
          by_contra hne
          exact hinj x hx x' hx' hne hEq)).symm
    _ ≤ (range ℓ).card :=
        card_le_card (fun v hv => by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
          exact mem_range.mpr (hlt x hx))
    _ = ℓ := card_range ℓ

/-- 三重型数据：每立方 `≤ min p (min q r)` 且
`N ≤ min p (min q r) · pqr`。 -/
theorem triple221_cube_data (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (htriple : SquareBatch4C.TripleType X) :
    (∀ a b c : ℕ, (cube X a b c).card ≤ min p (min q r)) ∧
      X.card ≤ min p (min q r) * (p * q * r) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ := htriple
  have hinj : ∀ u ∈ X, ∀ u' ∈ X, lowP u = lowP u' →
      lowQ u = lowQ u' → lowR u = lowR u' → u ≠ u' →
      topP u ≠ topP u' ∧ topQ u ≠ topQ u' ∧ topR u ≠ topR u' :=
    fun u hu u' hu' hl1 hl2 hl3 hne =>
      SquareBatch2B.triple_only hp hq hr hpq hpr hqr hs hY
        ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ hu hu' hne hl1 hl2 hl3
  have hcube : ∀ a b c : ℕ, (cube X a b c).card ≤ min p (min q r) := by
    intro a b c
    have hlep := SquareBatch2B.card_cube_le_of_topP_inj hp
      (fun u hu u' hu' hl1 hl2 hl3 hne =>
        (hinj u hu u' hu' hl1 hl2 hl3 hne).1) a b c
    have hleq := SquareBatch2B.card_cube_le_of_topQ_inj hq
      (fun u hu u' hu' hl1 hl2 hl3 hne =>
        (hinj u hu u' hu' hl1 hl2 hl3 hne).2.1) a b c
    have hler := SquareBatch2B.card_cube_le_of_topR_inj hr
      (fun u hu u' hu' hl1 hl2 hl3 hne =>
        (hinj u hu u' hu' hl1 hl2 hl3 hne).2.2) a b c
    omega
  exact ⟨hcube, SquareBatch6C.card_le_of_cube_le
    (fun a _ b _ c _ => hcube a b c)⟩

/-- 三对型中心数据：中心基数 2 + 线并 ⇒ 中心恰为一条
二元轴顶线。 -/
theorem threeType221_center_line (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {Y : Finset (Sq p q r)}
    (hpeel : LineUnion (centerCube Y))
    (hcenter : (centerCube Y).card = 2) :
    ∃ ℓ : Finset (Sq p q r), IsTopLine ℓ ∧ ℓ = centerCube Y ∧
      (p = 2 ∨ q = 2 ∨ r = 2) := by
  obtain ⟨lines, hline, -, heq⟩ := hpeel
  have hne : lines.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    rw [hcon] at heq
    simp at heq
    rw [heq] at hcenter
    simp at hcenter
  obtain ⟨ℓ, hℓ⟩ := hne
  have hℓsub : ℓ ⊆ centerCube Y := by
    rw [heq]
    exact subset_biUnion_of_mem id hℓ
  have hℓline : IsTopLine ℓ := hline ℓ hℓ
  have hcard : ℓ.card = 2 ∧ (p = 2 ∨ q = 2 ∨ r = 2) := by
    rcases hℓline with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · have hcardℓ : (lineP x).card = p := card_lineP hp.pos x
      have hle : p ≤ 2 := by
        have h := card_le_card hℓsub
        rw [hcardℓ, hcenter] at h
        exact h
      have hp2 : p = 2 := by have := hp.two_le; omega
      exact ⟨by rw [hcardℓ, hp2], Or.inl hp2⟩
    · have hcardℓ : (lineQ x).card = q := card_lineQ hq.pos x
      have hle : q ≤ 2 := by
        have h := card_le_card hℓsub
        rw [hcardℓ, hcenter] at h
        exact h
      have hq2 : q = 2 := by have := hq.two_le; omega
      exact ⟨by rw [hcardℓ, hq2], Or.inr (Or.inl hq2)⟩
    · have hcardℓ : (lineR x).card = r := card_lineR hr.pos x
      have hle : r ≤ 2 := by
        have h := card_le_card hℓsub
        rw [hcardℓ, hcenter] at h
        exact h
      have hr2 : r = 2 := by have := hr.two_le; omega
      exact ⟨by rw [hcardℓ, hr2], Or.inr (Or.inr hr2)⟩
  refine ⟨ℓ, hℓline, ?_, hcard.2⟩
  exact Finset.eq_of_subset_of_card_le hℓsub (by rw [hcard.1, hcenter])

/-- 三对型立方数据：每立方恰 4 点、无三重型、素数
`{2,3,5}` 置换 ⇒ 每立方无恒定顶坐标。 -/
theorem threeType221_cube_no_const (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnotriple : ¬ SquareBatch4C.TripleType X)
    (hperm : (p = 2 ∧ q = 3 ∧ r = 5) ∨ (p = 2 ∧ q = 5 ∧ r = 3) ∨
      (p = 3 ∧ q = 2 ∧ r = 5) ∨ (p = 3 ∧ q = 5 ∧ r = 2) ∨
      (p = 5 ∧ q = 2 ∧ r = 3) ∨ (p = 5 ∧ q = 3 ∧ r = 2))
    (hcube4 : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 4)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) :
    (¬ ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topP x = topP x') ∧
    (¬ ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x') ∧
    (¬ ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topR x = topR x') := by
  have hdiff : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x = topR x') ∨
      (topP x ≠ topP x' ∧ topR x ≠ topR x' ∧ topQ x = topQ x') ∨
      (topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧ topP x = topP x') := by
    intro x hx x' hx' hne
    rcases SquareBatch6C.cube_top_diff_cases hp hq hr hpq hpr hqr hs hY
        hnoP hnoQ hnoR hx hx' hne with h | h
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h3, h2⟩ | ⟨h2, h3, h1⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)
      · exact Or.inr (Or.inr ⟨h2, h3, h1⟩)
    · obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
      exact absurd ⟨x, hxX, x', hx'X, by rw [hx1, hx'1],
        by rw [hx2, hx'2], by rw [hx3, hx'3], h.1, h.2.1, h.2.2⟩
        hnotriple
  have hcard4 : (cube X a b c).card = 4 := hcube4 a ha b hb c hc
  refine ⟨fun hconst => ?_, fun hconst => ?_, fun hconst => ?_⟩
  · have hle : (cube X a b c).card ≤ q :=
      card_cube_le_of_injOn (f := topQ)
        (fun x hx x' hx' hne => by
          have hP : topP x = topP x' := hconst x hx x' hx'
          rcases hdiff x hx x' hx' hne with
            ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h2, -, -⟩
          · exact absurd hP h1
          · exact absurd hP h1
          · exact h2)
        (fun x _ => topQ_lt hq.pos x)
    have hle2 : (cube X a b c).card ≤ r :=
      card_cube_le_of_injOn (f := topR)
        (fun x hx x' hx' hne => by
          have hP : topP x = topP x' := hconst x hx x' hx'
          rcases hdiff x hx x' hx' hne with
            ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, h3, -⟩
          · exact absurd hP h1
          · exact absurd hP h1
          · exact h3)
        (fun x _ => topR_lt hr.pos x)
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;> omega
  · have hle : (cube X a b c).card ≤ p :=
      card_cube_le_of_injOn (f := topP)
        (fun x hx x' hx' hne => by
          have hQ : topQ x = topQ x' := hconst x hx x' hx'
          rcases hdiff x hx x' hx' hne with
            ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h2, -, -⟩
          · exact h1
          · exact h1
          · exact absurd hQ h2)
        (fun x _ => topP_lt hp.pos x)
    have hle2 : (cube X a b c).card ≤ r :=
      card_cube_le_of_injOn (f := topR)
        (fun x hx x' hx' hne => by
          have hQ : topQ x = topQ x' := hconst x hx x' hx'
          rcases hdiff x hx x' hx' hne with
            ⟨-, h2, -⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩
          · exact absurd hQ h2
          · exact h3
          · exact h3)
        (fun x _ => topR_lt hr.pos x)
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;> omega
  · have hle : (cube X a b c).card ≤ p :=
      card_cube_le_of_injOn (f := topP)
        (fun x hx x' hx' hne => by
          have hR : topR x = topR x' := hconst x hx x' hx'
          rcases hdiff x hx x' hx' hne with
            ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, h3, -⟩
          · exact h1
          · exact h1
          · exact absurd hR h3)
        (fun x _ => topP_lt hp.pos x)
    have hle2 : (cube X a b c).card ≤ q :=
      card_cube_le_of_injOn (f := topQ)
        (fun x hx x' hx' hne => by
          have hR : topR x = topR x' := hconst x hx x' hx'
          rcases hdiff x hx x' hx' hne with
            ⟨-, h2, -⟩ | ⟨-, h3, -⟩ | ⟨h2, -, -⟩
          · exact h2
          · exact absurd hR h3
          · exact h2)
        (fun x _ => topQ_lt hq.pos x)
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;> omega

/-- **221 三重型核心（第七批带数据版，未证）**。 -/
def Triple221Core7 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, SquareBatch6C.Peeled221Hyps p q r X Y →
    SquareBatch4C.TripleType X →
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      X.card = p * a + q * b + r * c ∧
      (centerCube Y).card = a + b + c) →
    (∀ a b c : ℕ, (cube X a b c).card ≤ min p (min q r)) →
    X.card ≤ min p (min q r) * (p * q * r) →
    min p (min q r) ≤ (centerCube Y).card → False

/-- 带数据版 ⇒ 6C 三重型核心。 -/
theorem triple221Core_of_core7 (hcore : Triple221Core7) :
    SquareBatch6C.Triple221Core := by
  intro p q r _ _ _ X Y hhyps htriple hdata
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenter⟩ := hhyps
  obtain ⟨hcube, hN⟩ := triple221_cube_data hp hq hr hpq hpr hqr hs hY
    htriple
  exact hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenter⟩ htriple hdata hcube hN
    (SquareBatch6C.min_prime_le_center_card hp hq hr hpeel hcenter)

/-- **221 恰一对型核心（第七批带数据版，未证）**。 -/
def OneType221Core7 : Prop :=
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
    X.card ≤ cubeBound p q r * (p * q * r) →
    min p (min q r) ≤ (centerCube Y).card →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 带数据版 ⇒ 6C 恰一对型核心。 -/
theorem oneType221Core_of_core7 (hcore : OneType221Core7) :
    SquareBatch6C.OneType221Core := by
  intro p q r _ _ _ X Y hhyps hnotriple hcase hdata
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenter⟩ := hhyps
  exact hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenter⟩ hnotriple hcase hdata
    (card_le_cubeBound_mul hp hq hr hpq hpr hqr hs hY hnoP hnoQ hnoR)
    (SquareBatch6C.min_prime_le_center_card hp hq hr hpeel hcenter)

/-- **221 恰二对型核心（第七批带数据版，未证）**：带公共轴
序数据（最小/中间/最大，221 §§3–5 分流）。 -/
def TwoType221Core7 : Prop :=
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
    X.card ≤ cubeBound p q r * (p * q * r) →
    ((p < q ∧ p < r) ∨ (q < p ∧ p < r) ∨ (r < p ∧ p < q) ∨
      (q < p ∧ r < p)) ∧
    ((q < p ∧ q < r) ∨ (p < q ∧ q < r) ∨ (r < q ∧ q < p) ∨
      (p < q ∧ r < q)) ∧
    ((r < p ∧ r < q) ∨ (p < r ∧ r < q) ∨ (q < r ∧ r < p) ∨
      (p < r ∧ q < r)) → False

/-- 带数据版 ⇒ 6C 恰二对型核心。 -/
theorem twoType221Core_of_core7 (hcore : TwoType221Core7) :
    SquareBatch6C.TwoType221Core := by
  intro p q r _ _ _ X Y hhyps hnotriple hcase hdata hcube
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenter⟩ := hhyps
  refine hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hpeel, hcenter⟩ hnotriple hcase hdata hcube
    (card_le_cubeBound_mul hp hq hr hpq hpr hqr hs hY hnoP hnoQ hnoR)
    ⟨?_, ?_, ?_⟩ <;> omega

/-- **221 三对型核心（第七批带数据版，未证）**：带中心二元
顶线与每立方无恒定顶坐标数据。 -/
def ThreeType221Core7 : Prop :=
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
    False

/-- 带数据版 ⇒ 6C 三对型核心。 -/
theorem threeType221Core_of_core7 (hcore : ThreeType221Core7) :
    SquareBatch6C.ThreeType221Core := by
  intro p q r _ _ _ X Y hhyps hnotriple h01 h02 h12 hperm hN hcenter2
    hcube4
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenter⟩ := hhyps
  exact hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenter⟩ hnotriple h01 h02 h12 hperm hN hcenter2 hcube4
    (threeType221_center_line hp hq hr hpeel hcenter2)
    (fun a ha b hb c hc => threeType221_cube_no_const hp hq hr hpq hpr
      hqr hs hY hnoP hnoQ hnoR hnotriple hperm hcube4 ha hb hc)

/-- **221 无对型核心（第七批带数据版，未证）**。 -/
def NoneType221Core7 : Prop :=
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
    min p (min q r) ≤ (centerCube Y).card → False

/-- 带数据版 ⇒ 6C 无对型核心。 -/
theorem noneType221Core_of_core7 (hcore : NoneType221Core7) :
    SquareBatch6C.NoneType221Core := by
  intro p q r _ _ _ X Y hhyps hnotriple h01 h02 h12 hle hNle
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenter⟩ := hhyps
  have hpart := SquareBatch2B.card_partition_sq hY
  rw [SquareBatch2B.centerCount_image_ePt] at hpart
  exact hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenter⟩ hnotriple h01 h02 h12 hle hNle (by omega)
    (SquareBatch6C.min_prime_le_center_card hp hq hr hpeel hcenter)

/-- **221 五案供给（第七批组装）**：五带数据核心 ⇒
`Peeled221CaseSupply`（经 6C 组装）。 -/
theorem peeled221CaseSupply_of_cores7
    (htriple : Triple221Core7) (hone : OneType221Core7)
    (htwo : TwoType221Core7) (hthree : ThreeType221Core7)
    (hnone : NoneType221Core7) :
    SquareBatch4C.Peeled221CaseSupply :=
  SquareBatch6C.peeled221CaseSupply_of_cores
    (triple221Core_of_core7 htriple) (oneType221Core_of_core7 hone)
    (twoType221Core_of_core7 htwo) (threeType221Core_of_core7 hthree)
    (noneType221Core_of_core7 hnone)


/-! ## 6. 含 2 真调用例与验收 -/

/-- 例一（含 2）：`Sq 3 2 5` 二元残余支恒周期真调用。 -/
theorem example_period218_325 {X Y L R : Finset (Sq 3 2 5)}
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hY : FullLowStar Y) (hPure : PureTopP X)
    (hL : L ⊆ centerCube Y) (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq 3 2 5), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (htop : topMoment R = 0) (hRne : R.Nonempty) :
    PeriodP X :=
  periodP_of_binary218_q (p := 3) (q := 2) (r := 5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs hX hY hPure hL hR hdisj hunion hline hfree htop
    hRne rfl

/-- 例二（含 2）：`Sq 2 5 3` 最大轴立方界真调用（无三重型
假设版），每立方 `< 5`。 -/
theorem example_cube_lt_253' {X Y : Finset (Sq 2 5 3)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X) (a b c : ℕ) :
    (cube X a b c).card < 5 :=
  cube_lt_of_q_largest' (p := 2) (q := 5) (r := 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs hY hnoP hnoQ hnoR (by norm_num) (by norm_num)
    (by norm_num) a b c

/-- 例三（含 2）：`Sq 2 3 5` k=1 网格显式铺砌真调用。 -/
theorem example_grid_one_tiles_235 {X : Finset (Sq 2 3 5)}
    (hgrid : ∀ a < 2, ∀ b < 3, ∀ c < 5, (cube X a b c).card = 1) :
    SquareMissing.TilesG X :=
  tilesG_of_grid_one hgrid

#check @binary218ResidualCore_proved
#check @residual218BinaryCoreSupply_proved
#check @residual218BinaryAxisSupply_proved
#check @periodP_of_binary218_q
#check @periodP_of_binary218_r
#check @modal219CubeCore_of_core7
#check @modal219SingletonCore_of_core7
#check @cube_card_le_cubeBound
#check @tilesOfSqDvd220_of_core7
#check @tilesOfBigCube220_of_core7
#check @binaryComparator220_of_core7
#check @grid220ComparatorSupply_of_cores7
#check @tilesG_of_grid_one
#check @gridTiles220InjectiveSmallCore_of_core7
#check @gridTiles220NonInjectiveSmallCore_of_core7
#check @peeled221CaseSupply_of_cores7
#check @example_period218_325
#check @example_cube_lt_253'
#check @example_grid_one_tiles_235

#print axioms binary218ResidualCore_proved
#print axioms residual218BinaryCoreSupply_proved
#print axioms residual218BinaryAxisSupply_proved
#print axioms periodP_of_binary218_q
#print axioms periodP_of_binary218_r
#print axioms pairType_of_cube_ge_two_centerless
#print axioms modal219CubeCore_of_core7
#print axioms modal219SingletonCore_of_core7
#print axioms cube_card_le_cubeBound
#print axioms cube_lt_of_q_largest'
#print axioms pureTop_odd_of_residual
#print axioms tilesOfSqDvd220_of_core7
#print axioms tilesOfBigCube220_of_core7
#print axioms binary220_hole_trichotomy
#print axioms binaryComparator220_of_core7
#print axioms grid220ComparatorSupply_of_cores7
#print axioms tilesG_of_grid_one
#print axioms grid_card_le_min_of_injective
#print axioms gridTiles220InjectiveSmallCore_of_core7
#print axioms gridTiles220NonInjectiveSmallCore_of_core7
#print axioms triple221_cube_data
#print axioms threeType221_center_line
#print axioms threeType221_cube_no_const
#print axioms peeled221CaseSupply_of_cores7
#print axioms example_period218_325
#print axioms example_cube_lt_253'
#print axioms example_grid_one_tiles_235


end PaqBRC.SquareBatch7C
