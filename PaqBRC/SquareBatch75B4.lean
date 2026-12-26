module

public import PaqBRC.SquareBatch66C1
public import PaqBRC.SquareBatch75B3

@[expose] public section

/-!
# 三平方 batch75 线 B4：note-220 五核心11 本体

目标原五核心（`SquareBatch11C`，原签名逐字）：
`TilesOfSqDvd22011`、`TilesOfBigCube22011`、
`BinaryComparator22011`、
`GridTiles220InjectiveSmallCore11`、
`GridTiles220NonInjectiveSmallCore11`；经 75B3
`pureFreeResidual_of_cores75` 供给
`PureFreeResidualSupply`。纸稿
`coordination/papers/note222-original/note-220.md`
§§1–5；接收器 62B3–66C1。

本文件逐核心真证可闭合部分、其余证到最小卡点精确
登记（文末），不加假设冒充闭合、无新 supply Prop、
无新定义冒充。已证（无条件）：
* 网格两核心的 X 侧显式铺砌：每立方恰 1 点 ⇒
  `TilesG X`（free-top 补集，220 §3 k=1 X 侧）；
  单射层 k=p / k=r ⇒ `TilesG X`（free 横向顶补集，
  220 §3 k=E X 侧的 p/r 两形）。
Y 侧 shear 与其余核心本体见文末残余登记。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75B4

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 数字与基数小引理 -/

/-- 差为 `p` 的倍数（`ZMod (p^2)` 中）⇒ 低位相等。 -/
theorem low_eq_of_sub_eq_mul {u v s : ZMod (p ^ 2)}
    (h : u - v = (p : ZMod (p ^ 2)) * s) :
    u.val % p = v.val % p := by
  have hdvd : p ∣ p ^ 2 := ⟨p, by ring⟩
  have hcast := congrArg (ZMod.castHom hdvd (ZMod p)) h
  rw [map_sub, map_mul, CRTBridge.castHom_apply_val,
    CRTBridge.castHom_apply_val] at hcast
  have hp0 : ZMod.castHom hdvd (ZMod p) (p : ZMod (p ^ 2)) = 0 := by
    rw [show (p : ZMod (p ^ 2)) = ((p : ℕ) : ZMod (p ^ 2)) by
      ring, map_natCast]
    simp
  rw [hp0, zero_mul, sub_eq_zero] at hcast
  exact (ZMod.natCast_eq_natCast_iff u.val v.val p).mp hcast

/-- `Sq p q r` 的基数。 -/
theorem card_Sq : Fintype.card (Sq p q r) = p ^ 2 * q ^ 2 * r ^ 2 := by
  simp [Sq, Fintype.card_prod, ZMod.card, mul_assoc]

/-- 每立方恰 `k` 点 ⇒ `X.card = k * (p*q*r)`。 -/
theorem card_of_cube_card_const {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k) :
    X.card = k * (p * q * r) := by
  rw [SquareBatch6C.card_eq_sum_cube]
  rw [sum_congr rfl (fun a ha => sum_congr rfl (fun b hb =>
    sum_congr rfl (fun c hc => hgrid a (mem_range.mp ha) b
      (mem_range.mp hb) c (mem_range.mp hc))))]
  simp [sum_const, card_range, smul_eq_mul]
  ring

/-! ## 1. 网格核心 X 侧：k=1 显式铺砌（220 §3） -/

/-- **每立方恰一点 ⇒ `TilesG X`**：补集为 free-top
shear 像 `(p·i, q·j, r·k)`；补集差的每坐标为对应素数
倍数，故与之相等的 `X` 差两端同立方，立方单点 ⇒ 两端
相等（63B3 `tilesWith_shear_of_diff_avoid` 真消费）。
这是两网格核心 k=1 支的 X 侧；结论所要的 `TilesG Y`
是 shear 本体，见残余登记。 -/
theorem tilesG_of_cube_card_one {X : Finset (Sq p q r)}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 1) :
    SquareMissing.TilesG X := by
  classical
  set φ : Fin p × Fin q × Fin r → Sq p q r := fun t =>
    (((p * t.1.val : ℕ) : ZMod (p ^ 2)),
     ((q * t.2.1.val : ℕ) : ZMod (q ^ 2)),
     ((r * t.2.2.val : ℕ) : ZMod (r ^ 2))) with hφdef
  have hφinj : Function.Injective φ := by
    intro t t' h
    have h1 : p * t.1.val = p * t'.1.val := by
      have hc := congrArg Prod.fst h
      simp only [hφdef] at hc
      have hlt : p * t.1.val < p ^ 2 := by
        have := t.1.isLt
        nlinarith [NeZero.pos p]
      have hlt' : p * t'.1.val < p ^ 2 := by
        have := t'.1.isLt
        nlinarith [NeZero.pos p]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    have h2 : q * t.2.1.val = q * t'.2.1.val := by
      have hc := congrArg (fun z : Sq p q r => z.2.1) h
      simp only [hφdef] at hc
      have hlt : q * t.2.1.val < q ^ 2 := by
        have := t.2.1.isLt
        nlinarith [NeZero.pos q]
      have hlt' : q * t'.2.1.val < q ^ 2 := by
        have := t'.2.1.isLt
        nlinarith [NeZero.pos q]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    have h3 : r * t.2.2.val = r * t'.2.2.val := by
      have hc := congrArg (fun z : Sq p q r => z.2.2) h
      simp only [hφdef] at hc
      have hlt : r * t.2.2.val < r ^ 2 := by
        have := t.2.2.isLt
        nlinarith [NeZero.pos r]
      have hlt' : r * t'.2.2.val < r ^ 2 := by
        have := t'.2.2.isLt
        nlinarith [NeZero.pos r]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left
      (NeZero.pos p) h1))
      (Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left
        (NeZero.pos q) h2))
        (Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos r) h3)))
  have hcardX : X.card = p * q * r := by
    have := card_of_cube_card_const hgrid
    simpa using this
  refine ⟨Set.range φ, SquareBatch63B3.tilesWith_shear_of_diff_avoid
    hφinj ?_ ?_⟩
  · rw [hcardX, card_Sq]
    simp [Fintype.card_prod]
    ring
  · intro x hx x' hx' hne t t' hEq
    apply hne
    have h1 : (x - x').1 = (p : ZMod (p ^ 2)) *
        ((t'.1.val : ZMod (p ^ 2)) - (t.1.val : ZMod (p ^ 2))) := by
      have hc := congrArg Prod.fst hEq
      simp only [hφdef, Prod.fst_sub] at hc
      show x.1 - x'.1 = _
      rw [hc]
      push_cast
      ring
    have h2 : (x - x').2.1 = (q : ZMod (q ^ 2)) *
        ((t'.2.1.val : ZMod (q ^ 2)) -
          (t.2.1.val : ZMod (q ^ 2))) := by
      have hc := congrArg (fun z : Sq p q r => z.2.1) hEq
      simp only [hφdef, Prod.fst_sub, Prod.snd_sub] at hc
      show x.2.1 - x'.2.1 = _
      rw [hc]
      push_cast
      ring
    have h3 : (x - x').2.2 = (r : ZMod (r ^ 2)) *
        ((t'.2.2.val : ZMod (r ^ 2)) -
          (t.2.2.val : ZMod (r ^ 2))) := by
      have hc := congrArg (fun z : Sq p q r => z.2.2) hEq
      simp only [hφdef, Prod.snd_sub] at hc
      show x.2.2 - x'.2.2 = _
      rw [hc]
      push_cast
      ring
    have hlowP : lowP x = lowP x' := low_eq_of_sub_eq_mul h1
    have hlowQ : lowQ x = lowQ x' := low_eq_of_sub_eq_mul h2
    have hlowR : lowR x = lowR x' := low_eq_of_sub_eq_mul h3
    have hmem : x ∈ cube X (lowP x) (lowQ x) (lowR x) :=
      mem_filter.mpr ⟨hx, rfl, rfl, rfl⟩
    have hmem' : x' ∈ cube X (lowP x) (lowQ x) (lowR x) :=
      mem_filter.mpr ⟨hx', hlowP.symm, hlowQ.symm, hlowR.symm⟩
    have hcard1 := hgrid (lowP x) (lowP_lt (NeZero.pos p) x)
      (lowQ x) (lowQ_lt (NeZero.pos q) x) (lowR x)
      (lowR_lt (NeZero.pos r) x)
    obtain ⟨z, hz⟩ := card_eq_one.mp hcard1
    rw [hz] at hmem hmem'
    rw [mem_singleton.mp hmem, mem_singleton.mp hmem']

/-! ## 2. 单射层网格 k=p / k=r：X 侧显式铺砌（220 §3 k=E） -/

/-- **单射层 k=p ⇒ `TilesG X`**：每立方 `p` 点、
`topP` 立方内单射（核心 `hstruct` 第一分量）；补集为
free 横向顶 `(0, q·j, r·k)`。补集差第一坐标为零 ⇒
两端 `topP` 同，另两坐标为素数倍数 ⇒ 低位全同，
同立方 + `topP` 单射 ⇒ 两端相等。 -/
theorem tilesG_of_grid_inj_k_eq_p {X : Finset (Sq p q r)}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = p)
    (hinjP : ∀ a b c : ℕ, ∀ x ∈ cube X a b c,
      ∀ x' ∈ cube X a b c, x ≠ x' → topP x ≠ topP x') :
    SquareMissing.TilesG X := by
  classical
  set φ : Fin q × Fin r → Sq p q r := fun t =>
    (0, ((q * t.1.val : ℕ) : ZMod (q ^ 2)),
     ((r * t.2.val : ℕ) : ZMod (r ^ 2))) with hφdef
  have hφinj : Function.Injective φ := by
    intro t t' h
    have h2 : q * t.1.val = q * t'.1.val := by
      have hc := congrArg (fun z : Sq p q r => z.2.1) h
      simp only [hφdef] at hc
      have hlt : q * t.1.val < q ^ 2 := by
        have := t.1.isLt
        nlinarith [NeZero.pos q]
      have hlt' : q * t'.1.val < q ^ 2 := by
        have := t'.1.isLt
        nlinarith [NeZero.pos q]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    have h3 : r * t.2.val = r * t'.2.val := by
      have hc := congrArg (fun z : Sq p q r => z.2.2) h
      simp only [hφdef] at hc
      have hlt : r * t.2.val < r ^ 2 := by
        have := t.2.isLt
        nlinarith [NeZero.pos r]
      have hlt' : r * t'.2.val < r ^ 2 := by
        have := t'.2.isLt
        nlinarith [NeZero.pos r]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left
      (NeZero.pos q) h2))
      (Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos r) h3))
  have hcardX : X.card = p * (p * q * r) :=
    card_of_cube_card_const hgrid
  refine ⟨Set.range φ, SquareBatch63B3.tilesWith_shear_of_diff_avoid
    hφinj ?_ ?_⟩
  · rw [hcardX, card_Sq]
    simp [Fintype.card_prod]
    ring
  · intro x hx x' hx' hne t t' hEq
    apply hne
    have hcoordP : x.1 = x'.1 := by
      have hc := congrArg Prod.fst hEq
      simp only [hφdef, Prod.fst_sub] at hc
      have : x.1 - x'.1 = 0 := by simpa using hc
      exact sub_eq_zero.mp this
    have h2 : (x - x').2.1 = (q : ZMod (q ^ 2)) *
        ((t'.1.val : ZMod (q ^ 2)) - (t.1.val : ZMod (q ^ 2))) := by
      have hc := congrArg (fun z : Sq p q r => z.2.1) hEq
      simp only [hφdef, Prod.fst_sub, Prod.snd_sub] at hc
      show x.2.1 - x'.2.1 = _
      rw [hc]
      push_cast
      ring
    have h3 : (x - x').2.2 = (r : ZMod (r ^ 2)) *
        ((t'.2.val : ZMod (r ^ 2)) - (t.2.val : ZMod (r ^ 2))) := by
      have hc := congrArg (fun z : Sq p q r => z.2.2) hEq
      simp only [hφdef, Prod.snd_sub] at hc
      show x.2.2 - x'.2.2 = _
      rw [hc]
      push_cast
      ring
    have hlowP : lowP x = lowP x' := by
      unfold lowP
      rw [hcoordP]
    have htopP : topP x = topP x' := by
      unfold topP
      rw [hcoordP]
    have hlowQ : lowQ x = lowQ x' := low_eq_of_sub_eq_mul h2
    have hlowR : lowR x = lowR x' := low_eq_of_sub_eq_mul h3
    have hmem : x ∈ cube X (lowP x) (lowQ x) (lowR x) :=
      mem_filter.mpr ⟨hx, rfl, rfl, rfl⟩
    have hmem' : x' ∈ cube X (lowP x) (lowQ x) (lowR x) :=
      mem_filter.mpr ⟨hx', hlowP.symm, hlowQ.symm, hlowR.symm⟩
    by_contra hxx
    exact hinjP _ _ _ x hmem x' hmem' hxx htopP

/-- **单射层 k=r ⇒ `TilesG X`**：对称形，补集 free
`(p·i, q·j, 0)`，`topR` 立方内单射。 -/
theorem tilesG_of_grid_inj_k_eq_r {X : Finset (Sq p q r)}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = r)
    (hinjR : ∀ a b c : ℕ, ∀ x ∈ cube X a b c,
      ∀ x' ∈ cube X a b c, x ≠ x' → topR x ≠ topR x') :
    SquareMissing.TilesG X := by
  classical
  set φ : Fin p × Fin q → Sq p q r := fun t =>
    (((p * t.1.val : ℕ) : ZMod (p ^ 2)),
     ((q * t.2.val : ℕ) : ZMod (q ^ 2)), 0) with hφdef
  have hφinj : Function.Injective φ := by
    intro t t' h
    have h1 : p * t.1.val = p * t'.1.val := by
      have hc := congrArg Prod.fst h
      simp only [hφdef] at hc
      have hlt : p * t.1.val < p ^ 2 := by
        have := t.1.isLt
        nlinarith [NeZero.pos p]
      have hlt' : p * t'.1.val < p ^ 2 := by
        have := t'.1.isLt
        nlinarith [NeZero.pos p]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    have h2 : q * t.2.val = q * t'.2.val := by
      have hc := congrArg (fun z : Sq p q r => z.2.1) h
      simp only [hφdef] at hc
      have hlt : q * t.2.val < q ^ 2 := by
        have := t.2.isLt
        nlinarith [NeZero.pos q]
      have hlt' : q * t'.2.val < q ^ 2 := by
        have := t'.2.isLt
        nlinarith [NeZero.pos q]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left
      (NeZero.pos p) h1))
      (Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos q) h2))
  have hcardX : X.card = r * (p * q * r) :=
    card_of_cube_card_const hgrid
  refine ⟨Set.range φ, SquareBatch63B3.tilesWith_shear_of_diff_avoid
    hφinj ?_ ?_⟩
  · rw [hcardX, card_Sq]
    simp [Fintype.card_prod]
    ring
  · intro x hx x' hx' hne t t' hEq
    apply hne
    have hcoordR : x.2.2 = x'.2.2 := by
      have hc := congrArg (fun z : Sq p q r => z.2.2) hEq
      simp only [hφdef, Prod.snd_sub] at hc
      have : x.2.2 - x'.2.2 = 0 := by simpa using hc
      exact sub_eq_zero.mp this
    have h1 : (x - x').1 = (p : ZMod (p ^ 2)) *
        ((t'.1.val : ZMod (p ^ 2)) - (t.1.val : ZMod (p ^ 2))) := by
      have hc := congrArg Prod.fst hEq
      simp only [hφdef, Prod.fst_sub] at hc
      show x.1 - x'.1 = _
      rw [hc]
      push_cast
      ring
    have h2 : (x - x').2.1 = (q : ZMod (q ^ 2)) *
        ((t'.2.val : ZMod (q ^ 2)) - (t.2.val : ZMod (q ^ 2))) := by
      have hc := congrArg (fun z : Sq p q r => z.2.1) hEq
      simp only [hφdef, Prod.fst_sub, Prod.snd_sub] at hc
      show x.2.1 - x'.2.1 = _
      rw [hc]
      push_cast
      ring
    have hlowP : lowP x = lowP x' := low_eq_of_sub_eq_mul h1
    have hlowQ : lowQ x = lowQ x' := low_eq_of_sub_eq_mul h2
    have hlowR : lowR x = lowR x' := by
      unfold lowR
      rw [hcoordR]
    have htopR : topR x = topR x' := by
      unfold topR
      rw [hcoordR]
    have hmem : x ∈ cube X (lowP x) (lowQ x) (lowR x) :=
      mem_filter.mpr ⟨hx, rfl, rfl, rfl⟩
    have hmem' : x' ∈ cube X (lowP x) (lowQ x) (lowR x) :=
      mem_filter.mpr ⟨hx', hlowP.symm, hlowQ.symm, hlowR.symm⟩
    by_contra hxx
    exact hinjR _ _ _ x hmem x' hmem' hxx htopR

/-! ## 3. 网格核心 X 侧组装（原核心假设形） -/

/-- **单射层网格 X 侧**：原核心
`GridTiles220InjectiveSmallCore11` 的网格/结构假设下，
`k = 1 ∨ k = p ∨ k = r` ⇒ `TilesG X`（§1/§2 真消费；
`k` 的四分形 `k=1∨k=p∨k=r∨2≤k<min p r` 是核心
`ResidualData` 数据分量）。核心结论的 Y 侧与
`2 ≤ k < min p r` 支见残余登记。 -/
theorem tilesG_X_of_grid_inj {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
        topQ x = topQ x'))
    (hk : k = 1 ∨ k = p ∨ k = r) :
    SquareMissing.TilesG X := by
  rcases hk with rfl | rfl | rfl
  · exact tilesG_of_cube_card_one hgrid
  · exact tilesG_of_grid_inj_k_eq_p hgrid
      (fun a b c => (hstruct a b c).1)
  · exact tilesG_of_grid_inj_k_eq_r hgrid
      (fun a b c => (hstruct a b c).2.1)

/-- **非单射层网格 k=1 X 侧**：原核心
`GridTiles220NonInjectiveSmallCore11` 网格假设下
`k = 1` ⇒ `TilesG X`（§1；非单射性在 k=1 时与
`tableW` 行和相容性是核心数据侧问题，X 铺砌只用
立方单点）。 -/
theorem tilesG_X_of_grid_noninj_k_eq_one
    {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hk : k = 1) :
    SquareMissing.TilesG X := by
  subst hk
  exact tilesG_of_cube_card_one hgrid

/-! ## 4. 二元比较核心：例外支组装（原结论形） -/

/-- **二元比较例外支**：`PureTopQ Y` + 每立方 `< q` +
例外配置（原核心 `BinaryComparator22011` 结论右支
逐字）⇒ 原结论析取。核心本体缺的是从四支假设
（内投影/孔洞唯一/大立方/¬PureTopQ 配置）导出
「双岸铺砌 ∨ 本例外支」，见残余登记。 -/
theorem binaryComparator_conclusion_of_exceptional
    {X Y : Finset (Sq p q r)}
    (hPureQ : PureTopQ Y) (hXne : X.Nonempty)
    (hcube : ∀ a b c, (cube X a b c).card < q)
    (hconfig : ∃ y zP zR zM : Sq p q r, y ∈ Y ∧ zP ∈ Y ∧
      zR ∈ Y ∧ zM ∈ Y ∧
      lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
      lowP zP = 0 ∧ lowQ zP = 0 ∧ lowR zP = 0 ∧
      lowP zR = 0 ∧ lowQ zR = 0 ∧ lowR zR = 0 ∧
      lowP zM = 0 ∧ lowQ zM = 0 ∧ lowR zM = 0 ∧
      topP y ≠ topP zP ∧ topR y = topR zP ∧
      topR y ≠ topR zR ∧ topP y = topP zR ∧
      topP y ≠ topP zM ∧ topR y ≠ topR zM) :
    (SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) ∨
      (PureTopQ Y ∧ X.Nonempty ∧
        (∀ a b c, (cube X a b c).card < q) ∧
        ∃ y zP zR zM : Sq p q r, y ∈ Y ∧ zP ∈ Y ∧ zR ∈ Y ∧
          zM ∈ Y ∧
          lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
          lowP zP = 0 ∧ lowQ zP = 0 ∧ lowR zP = 0 ∧
          lowP zR = 0 ∧ lowQ zR = 0 ∧ lowR zR = 0 ∧
          lowP zM = 0 ∧ lowQ zM = 0 ∧ lowR zM = 0 ∧
          topP y ≠ topP zP ∧ topR y = topR zP ∧
          topR y ≠ topR zR ∧ topP y = topP zR ∧
          topP y ≠ topP zM ∧ topR y ≠ topR zM) :=
  Or.inr ⟨hPureQ, hXne, hcube, hconfig⟩

/-! ## 5. 回归例（真调用） -/

/-- 回归例：k=1 X 铺砌在 `(2,3,5)` 真调用。 -/
theorem example75b4_tilesG_one_235 {X : Finset (Sq 2 3 5)}
    (hgrid : ∀ a < 2, ∀ b < 3, ∀ c < 5,
      (cube X a b c).card = 1) :
    SquareMissing.TilesG X :=
  tilesG_of_cube_card_one hgrid

/-- 回归例：单射层 k=p X 铺砌在 `(2,3,5)`（k=2）真调用。 -/
theorem example75b4_tilesG_kp_235 {X : Finset (Sq 2 3 5)}
    (hgrid : ∀ a < 2, ∀ b < 3, ∀ c < 5,
      (cube X a b c).card = 2)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
        topQ x = topQ x')) :
    SquareMissing.TilesG X :=
  tilesG_X_of_grid_inj hgrid hstruct (Or.inr (Or.inl rfl))

/-- 回归例：五核心 ⇒ `PureFreeResidualSupply` 接线
（75B3 `pureFreeResidual_of_cores75`，五核心显式假设
保留，不冒充无条件）。 -/
theorem example75b4_pureFreeResidual_of_cores
    (hdiv : SquareBatch11C.TilesOfSqDvd22011)
    (hbig : SquareBatch11C.TilesOfBigCube22011)
    (hbin : SquareBatch11C.BinaryComparator22011)
    (hinj : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11) :
    SquareBatch2B.PureFreeResidualSupply :=
  SquareBatch75B3.pureFreeResidual_of_cores75
    hdiv hbig hbin hinj hnoninj

/-! ## 残余登记（精确，不冒充闭合）

五核心本体**均未无条件闭合**。本文件无条件真证：
网格两核心的 X 侧（k=1 两核心、单射层 k=p/k=r）、
二元比较例外支组装。各核心最小卡点（缺的命题）：

1. `GridTiles220InjectiveSmallCore11`：缺 Y 侧与
   `2 ≤ k < min p r` 支。纸稿路线（§§2–3）：先由
   Y_Q/Y_P、Y_Q/Y_R 臂比较点的相对 `q²,p²`/`q²,r²`
   分离 + 缺失顶层 annihilation（63B3/64C1 接收器
   已备）导出 product 图（固定 topQ 层 `z` 上
   `topP` 图只依赖 lowP、`topR` 图只依赖 lowR）；
   再 bundle 对齐/质量计数排除 `1<k<min p r`
   （k=p/r 时 §3 显式 Y 补集 free 低位、k=1 时
   shear 补集逐案 Fourier 避零）。图配置的谱导出
   （comparer 矩形系数识别）是 66C1 登记的同一
   卡点，未形式化。
2. `GridTiles220NonInjectiveSmallCore11`：缺 §4
   非单射层处理：某低位切片 topQ 非恒定 ⇒ 该切片
   或 D-inactive（topQ 单值、EF matching）或与
   单射层表比较（上层表差加性 ⇒ 表全同，64C1
   接收器已备）导出矛盾/归一到单射层；谱导出
   同上未形式化。k=1 的 Y 侧同 1。
3. `TilesOfBigCube22011`：缺 §§2–4 大立方支：
   见证立方 `≥ q`（planar/triple）⇒ 网格恒定
   （§1 generic hole，65C1/66C1 二分已备：
   `q²∣N ∨ RegularGrid220`）后归网格两核心，
   或 `q²∣N` 支归 `TilesOfSqDvd22011`；组装
   本身依赖 1/2/4，未闭合。
4. `TilesOfSqDvd22011`：缺 §5 二元入射本体与
   非二元支的网格归约。二元支（`q=2` 或横向
   一轴为 2 的精确基数支）：66C1 已证
   Δ 对 ⇒ 带符号矩 ⇒ lowR 纤维计数 mod 2 同余；
   缺 Δ 对存在性（残余两盒 + 臂点选取）与
   shear 补集 `ψ` 三案 Fourier 避零。非二元支
   （`prq²∣N`、中间轴每立方 `=q` 等）缺 §1
   网格恒定后归网格核心的组装。
5. `BinaryComparator22011`：缺 §1+§5 二元孔洞
   比较本体：四支假设（内投影 ⇒ `4∣N` 支、
   孔洞唯一标签 + 残余十字、 大立方支、
   ¬PureTopQ 配置支）到「双岸铺砌 ∨ 例外支」
   的导出；例外支组装已证（§4），缺各支的
   shear/入射（同 4）与孔洞支的 `PureTopQ Y`
   + 配置 + 立方界组装。

无新定义、无新 supply Prop、无 sorry/新公理；
原五核心签名未改。
-/

#check @SquareBatch11C.TilesOfSqDvd22011
#check @SquareBatch11C.TilesOfBigCube22011
#check @SquareBatch11C.BinaryComparator22011
#check @SquareBatch11C.GridTiles220InjectiveSmallCore11
#check @SquareBatch11C.GridTiles220NonInjectiveSmallCore11
#check @low_eq_of_sub_eq_mul
#check @card_Sq
#check @card_of_cube_card_const
#check @tilesG_of_cube_card_one
#check @tilesG_of_grid_inj_k_eq_p
#check @tilesG_of_grid_inj_k_eq_r
#check @tilesG_X_of_grid_inj
#check @tilesG_X_of_grid_noninj_k_eq_one
#check @binaryComparator_conclusion_of_exceptional
#check @example75b4_tilesG_one_235
#check @example75b4_tilesG_kp_235
#check @example75b4_pureFreeResidual_of_cores
#print axioms low_eq_of_sub_eq_mul
#print axioms card_of_cube_card_const
#print axioms tilesG_of_cube_card_one
#print axioms tilesG_of_grid_inj_k_eq_p
#print axioms tilesG_of_grid_inj_k_eq_r
#print axioms tilesG_X_of_grid_inj
#print axioms tilesG_X_of_grid_noninj_k_eq_one
#print axioms binaryComparator_conclusion_of_exceptional
#print axioms example75b4_tilesG_one_235
#print axioms example75b4_tilesG_kp_235
#print axioms example75b4_pureFreeResidual_of_cores

end PaqBRC.SquareBatch75B4
