module

public import PaqBRC.SquareBatch2D
public import PaqBRC.PrimeBudget

@[expose] public section

/-!
# 三平方支线第三批 B 路：exactlyOne 残余本体（note-218 残余/219/220/221）

纸稿：`~/workspace/fuglede_square/纸稿/note-218.md`（残余）、
`note-219.md`、`note-220.md`、`note-221.md`、`note-222.md` §3。
Lean 输入：`SquareBranches`（恰一侧局部结论、中心剥离、周期商）、
`SquareStar`（完整星形分类、mask）、`SquareMissing`（`TilesG`）、
`SquareBatch2D`（`ForwardSupplies.exactlyOne` 签名、轴置换铺砌搬运、
无满阶差+边际全⇒完整星形中心）。根目录 `SquareBatch2B.lean`
（217 本体、218 全剥离支、218 残余/219/220/221 条件组装）不在库
模块树内、不可 import；其供给签名在本文件按字面重述，组装在本
模块内重证，不改已有文件，不写门槛目录。

## 本文件真证（无占位证明、无改命题）

1. **共指标终端**（note-207 §A 三平方版，218 残余整除支的提回）：
   真谱对非空且 `q^2 * r^2 ∣ N` ⇒ 原两边都 `TilesG`
   （`tiles_both_of_coindexP`，及轴置换版 `tiles_both_of_coindexQ/R`）。
   证明：对面纯 p 标记（PureZero 层 1/2）决定固定 `(q,r)` 纤维的
   大小界（无标记 ≤1、单标记 ≤p、双标记 ≤p²），计数饱和迫使
   每纤维恰满且呈单点/整顶线/低位图/全集四形之一，显式补集
   分别取整 p 轴/低位线/顶线/单点。218 残余供给的整除结论
   `q^2 ∣ N ∧ r^2 ∣ N` 由此无条件提回双岸铺砌，不再需要
   `p = 2 ∨ p^2 ∣ N` 附加条件。
2. **中心平移归约**：谱对沿频率岸平移不变、铺砌平移不变；
   无满阶差+边际全的一岸平移到中心 0 的完整低位星形
   （`exists_centered_star`）。
3. **轴置换归约**：纯顶轴经 `rotate/rotate2` 归到 p 轴
   （完整星形、满阶差、纯顶、谱对、铺砌双向搬运）。
4. **exactlyOne 条件组装**（`exactlyOne_of_supplies`）：签名与
   `SquareBatch2D.ForwardSupplies.exactlyOne` 字段完全一致；
   输入为下方六项供给（217/218 全剥离周期、218 残余、周期提回、
   219、220、221 本体），其余分流（纯顶/纯顶-free × 中心空/
   残余非空/全剥离）与共指标提回全部真接。

## 未证 / 最小卡点（精确签名见 §5 供给定义，不冒充闭合）

* `ExactlyOneSupplies.purePeriod`：217（中心空）与 218 全剥离支的周期结论；
  已在根目录 `SquareBatch2B.lean` 真证，但不在模块树内。
* `Residual218Supply`：218 残余中位引理本体（周期或共指标）。
* `ExactlyOneSupplies.periodCarry`：周期商提回（216 §3 公共补集 + 商铺砌；
  商为指数 (1,2,2) 谱对，与 missing 支同等难度）。
* `ExactlyOneSupplies.pureFreeCenterless`：219 平面匹配投影不可能。
* `ExactlyOneSupplies.pureFreeResidual`：220 正则网格/product-shear 铺砌。
* `ExactlyOneSupplies.pureFreePeeled`：221 一型铺砌/二型否决。

六项供给未证前不标 exactlyOne 无条件闭合、不标三平方正向过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch3B

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 共指标终端（note-207 §A）：纯 p 标记与纤维界 -/

/-- 对面纯 p 标记层 1（低位 p 边际均匀）。 -/
def MarkP1 (Y : Finset (Sq p q r)) : Prop :=
  CRTBox.PureZero (p := p) (q := q) (r := r) (A := 2) (B := 2) (C := 2) Y 0 1

/-- 对面纯 p 标记层 2（`∑ ζ_{p²}^{y_p} = 0`）。 -/
def MarkP2 (Y : Finset (Sq p q r)) : Prop :=
  CRTBox.PureZero (p := p) (q := q) (r := r) (A := 2) (B := 2) (C := 2) Y 0 2

theorem markP1_iff {Y : Finset (Sq p q r)} :
    MarkP1 Y ↔ ∑ y ∈ Y, (ZMod.stdAddChar (1 : ZMod p)) ^ lowP y = 0 := by
  rw [MarkP1, CRTBox.pureZero_iff]
  constructor <;> intro h
  · rw [← h]
    apply sum_congr rfl
    intro y _
    have key : ∀ n : ℕ, n = p → ∀ [NeZero n],
        ZMod.stdAddChar ((y.1.val : ℕ) : ZMod n) =
          (ZMod.stdAddChar (1 : ZMod p)) ^ lowP y := by
      intro n hn _
      subst hn
      rw [stdAddChar_natCast_pow, zeta_pow_val_eq_lowP]
    exact (key _ (by simp [CRTBox.axes])).symm
  · rw [← h]
    apply sum_congr rfl
    intro y _
    have key : ∀ n : ℕ, n = p → ∀ [NeZero n],
        ZMod.stdAddChar ((y.1.val : ℕ) : ZMod n) =
          (ZMod.stdAddChar (1 : ZMod p)) ^ lowP y := by
      intro n hn _
      subst hn
      rw [stdAddChar_natCast_pow, zeta_pow_val_eq_lowP]
    exact key _ (by simp [CRTBox.axes])

theorem markP2_iff {Y : Finset (Sq p q r)} :
    MarkP2 Y ↔
      ∑ y ∈ Y, (ZMod.stdAddChar (1 : ZMod (p ^ 2))) ^ y.1.val = 0 := by
  rw [MarkP2, CRTBox.pureZero_iff]
  constructor <;> intro h
  · rw [← h]
    apply sum_congr rfl
    intro y _
    have key : ∀ n : ℕ, n = p ^ 2 → ∀ [NeZero n],
        ZMod.stdAddChar ((y.1.val : ℕ) : ZMod n) =
          (ZMod.stdAddChar (1 : ZMod (p ^ 2))) ^ y.1.val := by
      intro n hn _
      subst hn
      rw [stdAddChar_natCast_pow]
    exact (key _ (by simp [CRTBox.axes])).symm
  · rw [← h]
    apply sum_congr rfl
    intro y _
    have key : ∀ n : ℕ, n = p ^ 2 → ∀ [NeZero n],
        ZMod.stdAddChar ((y.1.val : ℕ) : ZMod n) =
          (ZMod.stdAddChar (1 : ZMod (p ^ 2))) ^ y.1.val := by
      intro n hn _
      subst hn
      rw [stdAddChar_natCast_pow]
    exact key _ (by simp [CRTBox.axes])

/-- 标记计数整除：`p ^ (p 轴标记数) ∣ N`（`SupportTiling.marks_dvd`）。 -/
theorem pow_marks_dvd_card (hp : p.Prime) {Y : Finset (Sq p q r)} :
    p ^ (SupportTiling.marks (CRTBox.axes p q r) (CRTBox.axes 2 2 2)
      (CRTBox.boxImage Y) 0).card ∣ Y.card := by
  have h := SupportTiling.marks_dvd (CRTBox.axes p q r) (CRTBox.axes 2 2 2)
    (CRTBox.boxImage Y) 0 (by simpa [CRTBox.axes] using hp)
  rwa [show CRTBox.axes p q r 0 = p from rfl,
    Finset.card_map] at h

theorem mem_marks_iff {Y : Finset (Sq p q r)}
    {j : Fin (CRTBox.axes 2 2 2 0)} :
    j ∈ SupportTiling.marks (CRTBox.axes p q r)
        (CRTBox.axes 2 2 2) (CRTBox.boxImage Y) 0 ↔
      SupportTiling.PureZero (CRTBox.axes p q r) (CRTBox.axes 2 2 2)
        (CRTBox.boxImage Y) 0 (CRTBox.axes 2 2 2 0 - j.val) := by
  classical
  simp [SupportTiling.marks]

theorem axes_two_zero : CRTBox.axes 2 2 2 0 = 2 := rfl

/-- 任一纯 p 标记 ⇒ `p ∣ N`。 -/
theorem dvd_card_of_mark (hp : p.Prime) {Y : Finset (Sq p q r)}
    (h : MarkP1 Y ∨ MarkP2 Y) : p ∣ Y.card := by
  have hd := pow_marks_dvd_card hp (Y := Y)
  have hcard : 0 < (SupportTiling.marks (CRTBox.axes p q r)
      (CRTBox.axes 2 2 2) (CRTBox.boxImage Y) 0).card := by
    apply Finset.card_pos.mpr
    rcases h with h | h
    · refine ⟨⟨1, by rw [axes_two_zero]; norm_num⟩, ?_⟩
      rw [mem_marks_iff]
      simp only [axes_two_zero]
      exact h
    · refine ⟨⟨0, by rw [axes_two_zero]; norm_num⟩, ?_⟩
      rw [mem_marks_iff]
      simp only [axes_two_zero]
      exact h
  obtain ⟨k, hk⟩ : ∃ k, (SupportTiling.marks (CRTBox.axes p q r)
      (CRTBox.axes 2 2 2) (CRTBox.boxImage Y) 0).card = k + 1 :=
    ⟨(SupportTiling.marks (CRTBox.axes p q r)
      (CRTBox.axes 2 2 2) (CRTBox.boxImage Y) 0).card - 1, by omega⟩
  rw [hk, pow_succ] at hd
  exact dvd_trans (dvd_mul_left p _) hd

/-- 双纯 p 标记 ⇒ `p^2 ∣ N`。 -/
theorem sq_dvd_card_of_marks (hp : p.Prime) {Y : Finset (Sq p q r)}
    (h1 : MarkP1 Y) (h2 : MarkP2 Y) : p ^ 2 ∣ Y.card := by
  have hd := pow_marks_dvd_card hp (Y := Y)
  have hcard : (SupportTiling.marks (CRTBox.axes p q r)
      (CRTBox.axes 2 2 2) (CRTBox.boxImage Y) 0).card = 2 := by
    have huniv : SupportTiling.marks (CRTBox.axes p q r)
        (CRTBox.axes 2 2 2) (CRTBox.boxImage Y) 0 = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j
      rw [mem_marks_iff]
      simp only [axes_two_zero]
      have hj : j.val < 2 := by
        have h := j.isLt
        simp only [axes_two_zero] at h
        exact h
      interval_cases hval : j.val
      · exact h2
      · exact h1
    rw [huniv, Finset.card_univ, Fintype.card_fin, axes_two_zero]
  rwa [hcard] at hd

/-- 差形式正交：`x ≠ x'` 时 `∑_{y∈Y} χ((x'-x)·y) = 0`。 -/
theorem sum_productChar_sub_eq_zero {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) {x x' : Sq p q r}
    (hx : x ∈ X) (hx' : x' ∈ X) (hne : x ≠ x') :
    ∑ y ∈ Y, productChar (x' - x) y = 0 := by
  have h := hs.symm.orthogonal x hx x' hx' hne
  unfold Selector.gram at h
  rw [← h]
  apply sum_congr rfl
  intro y _
  rw [SquareStar.productChar_sub_left, SquareStar.productChar_comm y x,
    SquareStar.productChar_comm y x']

/-- 同 `(q,r)` 纤维内低位 p 不同 ⇒ 对面有纯标记层 2。
差的 p 分量为满平方阶单位倍，`∑ ζ^{Δ·y_p} = 0` 经分圆多项式
整除去缩放得 `∑ ζ^{y_p} = 0`。 -/
theorem markP2_of_lowP_ne (hp : p.Prime) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) {x x' : Sq p q r}
    (hx : x ∈ X) (hx' : x' ∈ X)
    (hq : x.2.1 = x'.2.1) (hr : x.2.2 = x'.2.2)
    (hlow : lowP x ≠ lowP x') : MarkP2 Y := by
  classical
  have hne : x ≠ x' := fun h => hlow (by rw [h])
  have hsum := sum_productChar_sub_eq_zero hs hx hx' hne
  -- 化为一维和 ∑ ζ^{Δ·y_p} = 0，Δ = (x'-x).1
  have hsum1 : ∑ y ∈ Y,
      (ZMod.stdAddChar (1 : ZMod (p ^ 2))) ^ ((x' - x).1.val * y.1.val) = 0 := by
    rw [← hsum]
    apply sum_congr rfl
    intro y _
    unfold productChar
    have e1 : (x' - x).2.1 = 0 := by
      show x'.2.1 - x.2.1 = 0
      rw [← hq, sub_self]
    have e2 : (x' - x).2.2 = 0 := by
      show x'.2.2 - x.2.2 = 0
      rw [← hr, sub_self]
    rw [e1, e2]
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    have hcast : (x' - x).1 * y.1 =
        (((x' - x).1.val * y.1.val : ℕ) : ZMod (p ^ 2)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, stdAddChar_natCast_pow]
  -- 分圆整除去缩放
  rw [markP2_iff]
  set M : Polynomial ℤ := ∑ y ∈ Y, Polynomial.X ^ y.1.val with hMdef
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod (p ^ 2)) with hζdef
  have hprim : IsPrimitiveRoot ζ (p ^ 2) := CoarseChar.prim (p ^ 2)
  have hΔ : ¬ p ∣ (x' - x).1.val := by
    have h1 : (x' - x).1.val % p ≠ 0 := sub_val_mod_ne_zero hlow
    intro hdvd
    exact h1 (Nat.dvd_iff_mod_eq_zero.mp hdvd)
  have hprimΔ : IsPrimitiveRoot (ζ ^ (x' - x).1.val) (p ^ 2) :=
    hprim.pow_of_coprime _
      (Nat.Coprime.pow_right 2 (hp.coprime_iff_not_dvd.mpr hΔ).symm)
  have hevalΔ : Polynomial.aeval (ζ ^ (x' - x).1.val) M = 0 := by
    rw [hMdef]
    simp only [map_sum, map_pow, Polynomial.aeval_X]
    rw [← hsum1]
    apply sum_congr rfl
    intro y _
    rw [← pow_mul]
  have hdvd : Polynomial.cyclotomic (p ^ 2) ℤ ∣ M := by
    rw [Polynomial.cyclotomic_eq_minpoly hprimΔ (pow_pos hp.pos 2),
      ← minpoly.isIntegrallyClosed_dvd_iff (hprimΔ.isIntegral (pow_pos hp.pos 2))]
    exact hevalΔ
  obtain ⟨F, hF⟩ := hdvd
  have heval : Polynomial.aeval ζ M = 0 := by
    rw [hF]
    simp only [map_mul]
    rw [show Polynomial.aeval ζ (Polynomial.cyclotomic (p ^ 2) ℤ) = 0 from by
      rw [Polynomial.cyclotomic_eq_minpoly hprim (pow_pos hp.pos 2)]
      exact minpoly.aeval _ _]
    simp
  rw [hMdef] at heval
  simpa only [map_sum, map_pow, Polynomial.aeval_X] using heval

/-- 同 `(q,r)` 纤维内低位 p 同、顶位不同 ⇒ 对面有纯标记层 1。 -/
theorem markP1_of_topP_ne (hp : p.Prime) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) {x x' : Sq p q r}
    (hx : x ∈ X) (hx' : x' ∈ X)
    (hq : x.2.1 = x'.2.1) (hr : x.2.2 = x'.2.2)
    (hlow : lowP x = lowP x') (htop : topP x ≠ topP x') :
    MarkP1 Y := by
  classical
  have hne : x ≠ x' := by
    intro h
    apply htop
    rw [h]
  have hsum := sum_productChar_sub_eq_zero hs hx hx' hne
  -- Δ.val = p * u，u = (topP x' + p - topP x) % p ≠ 0
  set u : ℕ := (topP x' + p - topP x) % p with hudef
  have hu_lt : u < p := Nat.mod_lt _ hp.pos
  have hu_ne : u ≠ 0 := by
    rw [hudef, Ne, ← Nat.dvd_iff_mod_eq_zero]
    intro hdvd
    have h1 : topP x' + p - topP x = p ∨ topP x' + p - topP x = 0 := by
      obtain ⟨k, hk⟩ := hdvd
      have htx := topP_lt hp.pos x
      have htx' := topP_lt hp.pos x'
      have : k ≤ 1 := by
        by_contra hk1
        push Not at hk1
        have : p * k ≥ p * 2 := Nat.mul_le_mul_left p hk1
        omega
      interval_cases k
      · right; omega
      · left; omega
    rcases h1 with h1 | h1
    · exact htop (by omega)
    · have htx := topP_lt hp.pos x
      omega
  have hΔval : (x' - x).1.val = p * u := by
    have hcoord : ∀ z : Sq p q r, z.1 =
        ((lowP z + p * topP z : ℕ) : ZMod (p ^ 2)) := by
      intro z
      rw [show lowP z + p * topP z = z.1.val from by
        unfold lowP topP
        rw [Nat.mod_add_div]]
      exact (ZMod.natCast_zmod_val z.1).symm
    have hsub : (x' - x).1 = ((p * u : ℕ) : ZMod (p ^ 2)) := by
      have hadd : x'.1 = x.1 + ((p * u : ℕ) : ZMod (p ^ 2)) := by
        rw [hcoord x', hcoord x, ← Nat.cast_add]
        have htx := topP_lt hp.pos x
        have htx' := topP_lt hp.pos x'
        by_cases hle : topP x ≤ topP x'
        · have hu : u = topP x' - topP x := by
            rw [hudef, show topP x' + p - topP x = (topP x' - topP x) + p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          congr 1
          rw [hu, Nat.mul_sub]
          have hle2 : p * topP x ≤ p * topP x' :=
            Nat.mul_le_mul_left p hle
          omega
        · push Not at hle
          have hu : u = topP x' + p - topP x := by
            rw [hudef]
            apply Nat.mod_eq_of_lt
            omega
          have heq : lowP x' + p * topP x' + p ^ 2 =
              lowP x + p * topP x + p * u := by
            rw [hu]
            have h1 : p * (topP x' + p - topP x) =
                p * topP x' + p ^ 2 - p * topP x := by
              rw [Nat.mul_sub, Nat.mul_add, pow_two]
            have hpu : p * u = p * topP x' + p ^ 2 - p * topP x := by
              rw [hu]; exact h1
            have hlt2 : p * topP x < p ^ 2 := by
              rw [pow_two]
              exact (Nat.mul_lt_mul_left hp.pos).mpr htx
            omega
          have hcast : ((lowP x' + p * topP x' : ℕ) : ZMod (p ^ 2)) =
              ((lowP x' + p * topP x' + p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
            simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
          rw [hcast, heq]
      show x'.1 - x.1 = _
      rw [hadd, add_sub_cancel_left]
    rw [hsub, ZMod.val_natCast_of_lt]
    have : p * u < p ^ 2 := by
      rw [pow_two]
      exact (Nat.mul_lt_mul_left hp.pos).mpr hu_lt
    exact this
  have hsum1 : ∑ y ∈ Y,
      ((ZMod.stdAddChar (1 : ZMod p)) ^ u) ^ lowP y = 0 := by
    rw [← hsum]
    apply sum_congr rfl
    intro y _
    unfold productChar
    have e1 : (x' - x).2.1 = 0 := by
      show x'.2.1 - x.2.1 = 0
      rw [← hq, sub_self]
    have e2 : (x' - x).2.2 = 0 := by
      show x'.2.2 - x.2.2 = 0
      rw [← hr, sub_self]
    rw [e1, e2]
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    have hcast : (x' - x).1 * y.1 =
        (((x' - x).1.val * y.1.val : ℕ) : ZMod (p ^ 2)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, stdAddChar_natCast_pow, hΔval]
    -- ζ_{p²}^{p*u*y1.val} = (ω^u)^{lowP y}
    have hζ : (ZMod.stdAddChar (1 : ZMod (p ^ 2))) ^ p =
        ZMod.stdAddChar (1 : ZMod p) := zeta_sq_pow p
    symm
    calc (ZMod.stdAddChar (1 : ZMod (p ^ 2))) ^ (p * u * y.1.val)
        = ((ZMod.stdAddChar (1 : ZMod (p ^ 2))) ^ p) ^ (u * y.1.val) := by
          rw [← pow_mul]; congr 1; ring
      _ = (ZMod.stdAddChar (1 : ZMod p)) ^ (u * y.1.val) := by rw [hζ]
      _ = ((ZMod.stdAddChar (1 : ZMod p)) ^ u) ^ y.1.val := by
          rw [← pow_mul, mul_comm u y.1.val]
      _ = ((ZMod.stdAddChar (1 : ZMod p)) ^ u) ^ lowP y := by
          conv_lhs => rw [← Nat.mod_add_div y.1.val p]
          rw [pow_add, pow_mul]
          have hω : ((ZMod.stdAddChar (1 : ZMod p)) ^ u) ^ p = 1 := by
            rw [← pow_mul, mul_comm u p, pow_mul,
              (CoarseChar.prim p).pow_eq_one, one_pow]
          rw [hω, one_pow, mul_one]
          rfl
  rw [markP1_iff]
  simpa using unscale_prime (H := 1) hp (Nat.coprime_one_right p) Y lowP
    (fun _ => 1) (fun y _ => lowP_lt hp.pos y)
    (fun y _ => by
      have h := natCast_mem_adjoin (H := 1) 1
      simpa using h)
    u (fun hdvd => hu_ne (Nat.eq_zero_of_dvd_of_lt hdvd hu_lt))
    (by simpa using hsum1)


/-! ## 2. 共指标终端：纤维界、饱和与显式补集 -/

/-- 固定 `(q,r)` 精确坐标的 p 纤维。 -/
def fiberP (X : Finset (Sq p q r)) (u : ZMod (q ^ 2)) (v : ZMod (r ^ 2)) :
    Finset (Sq p q r) :=
  X.filter fun x => x.2.1 = u ∧ x.2.2 = v

theorem mem_fiberP {X : Finset (Sq p q r)} {u : ZMod (q ^ 2)}
    {v : ZMod (r ^ 2)} {x : Sq p q r} :
    x ∈ fiberP X u v ↔ x ∈ X ∧ x.2.1 = u ∧ x.2.2 = v := by
  simp [fiberP]

theorem card_eq_sum_fiberP (X : Finset (Sq p q r)) :
    X.card = ∑ u, ∑ v, (fiberP X u v).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun x : Sq p q r => (x.2.1, x.2.2))
    (t := Finset.univ) (fun x _ => Finset.mem_univ _),
    Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => rfl

theorem sum_fiberP_le {X : Finset (Sq p q r)} {k : ℕ}
    (h : ∀ u v, (fiberP X u v).card ≤ k) :
    X.card ≤ q ^ 2 * r ^ 2 * k := by
  rw [card_eq_sum_fiberP]
  calc ∑ u, ∑ v, (fiberP X u v).card
      ≤ ∑ _u : ZMod (q ^ 2), ∑ _v : ZMod (r ^ 2), k :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => h u v
    _ = q ^ 2 * r ^ 2 * k := by
        simp [Finset.sum_const, Finset.card_univ, ZMod.card, mul_assoc]

theorem fiberP_card_eq_of_sum_eq {X : Finset (Sq p q r)} {k : ℕ}
    (h : ∀ u v, (fiberP X u v).card ≤ k)
    (hcard : X.card = q ^ 2 * r ^ 2 * k) :
    ∀ u v, (fiberP X u v).card = k := by
  have hsum : (∑ u, ∑ v, (fiberP X u v).card) =
      ∑ _u : ZMod (q ^ 2), ∑ _v : ZMod (r ^ 2), k := by
    rw [← card_eq_sum_fiberP, hcard]
    simp [Finset.sum_const, Finset.card_univ, ZMod.card, mul_assoc]
  have h1 := (Finset.sum_eq_sum_iff_of_le
    (fun u _ => sum_le_sum fun v _ => h u v)).mp hsum
  intro u v
  have h2 := h1 u (Finset.mem_univ u)
  exact (Finset.sum_eq_sum_iff_of_le (fun v _ => h u v)).mp h2 v
    (Finset.mem_univ v)

/-- 纤维内两点低/顶 p 相同则相等（其余坐标由纤维固定）。 -/
theorem eq_of_fiberP_low_top {x x' : Sq p q r}
    (hq : x.2.1 = x'.2.1) (hr : x.2.2 = x'.2.2)
    (hlow : lowP x = lowP x') (htop : topP x = topP x') : x = x' := by
  apply eq_of_low_top hlow htop
  · unfold lowQ; rw [hq]
  · unfold topQ; rw [hq]
  · unfold lowR; rw [hr]
  · unfold topR; rw [hr]

theorem fiberP_card_le_one (hp : p.Prime) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (h1 : ¬ MarkP1 Y) (h2 : ¬ MarkP2 Y)
    (u : ZMod (q ^ 2)) (v : ZMod (r ^ 2)) :
    (fiberP X u v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx x' hx'
  obtain ⟨hxX, hxu, hxv⟩ := mem_fiberP.mp hx
  obtain ⟨hx'X, hx'u, hx'v⟩ := mem_fiberP.mp hx'
  have hq : x.2.1 = x'.2.1 := by rw [hxu, hx'u]
  have hr : x.2.2 = x'.2.2 := by rw [hxv, hx'v]
  have hlow : lowP x = lowP x' := by
    by_contra hne
    exact h2 (markP2_of_lowP_ne hp hs hxX hx'X hq hr hne)
  have htop : topP x = topP x' := by
    by_contra hne
    exact h1 (markP1_of_topP_ne hp hs hxX hx'X hq hr hlow hne)
  exact eq_of_fiberP_low_top hq hr hlow htop

theorem fiberP_card_le_p_of_not_markP2 (hp : p.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (h2 : ¬ MarkP2 Y) (u : ZMod (q ^ 2)) (v : ZMod (r ^ 2)) :
    (fiberP X u v).card ≤ p := by
  classical
  have hinj : Set.InjOn topP (fiberP X u v : Set (Sq p q r)) := by
    intro x hx x' hx' htop
    obtain ⟨hxX, hxu, hxv⟩ := mem_fiberP.mp hx
    obtain ⟨hx'X, hx'u, hx'v⟩ := mem_fiberP.mp hx'
    have hq : x.2.1 = x'.2.1 := by rw [hxu, hx'u]
    have hr : x.2.2 = x'.2.2 := by rw [hxv, hx'v]
    have hlow : lowP x = lowP x' := by
      by_contra hne
      exact h2 (markP2_of_lowP_ne hp hs hxX hx'X hq hr hne)
    exact eq_of_fiberP_low_top hq hr hlow htop
  calc (fiberP X u v).card = ((fiberP X u v).image topP).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ (Finset.range p).card := card_le_card (by
        intro i hi
        obtain ⟨x, -, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (topP_lt hp.pos x))
    _ = p := card_range p

theorem fiberP_card_le_p_of_not_markP1 (hp : p.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (h1 : ¬ MarkP1 Y) (u : ZMod (q ^ 2)) (v : ZMod (r ^ 2)) :
    (fiberP X u v).card ≤ p := by
  classical
  have hinj : Set.InjOn lowP (fiberP X u v : Set (Sq p q r)) := by
    intro x hx x' hx' hlow
    obtain ⟨hxX, hxu, hxv⟩ := mem_fiberP.mp hx
    obtain ⟨hx'X, hx'u, hx'v⟩ := mem_fiberP.mp hx'
    have hq : x.2.1 = x'.2.1 := by rw [hxu, hx'u]
    have hr : x.2.2 = x'.2.2 := by rw [hxv, hx'v]
    have htop : topP x = topP x' := by
      by_contra hne
      exact h1 (markP1_of_topP_ne hp hs hxX hx'X hq hr hlow hne)
    exact eq_of_fiberP_low_top hq hr hlow htop
  calc (fiberP X u v).card = ((fiberP X u v).image lowP).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ (Finset.range p).card := card_le_card (by
        intro i hi
        obtain ⟨x, -, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (lowP_lt hp.pos x))
    _ = p := card_range p

/-! ### 低位 p 的环同态刻画（补集构造用） -/

/-- `ZMod (p^2) → ZMod p` 自然投影。 -/
def projP : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p)

theorem projP_apply (a : ZMod (p ^ 2)) :
    projP a = ((a.val % p : ℕ) : ZMod p) := by
  unfold projP
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast, ZMod.natCast_mod]

theorem lowP_eq_of_projP_eq {a b : ZMod (p ^ 2)}
    (h : projP a = projP b) : a.val % p = b.val % p := by
  rw [projP_apply, projP_apply] at h
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos p)),
    Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos p))] at hmod

theorem projP_eq_lowP (x : Sq p q r) :
    projP x.1 = ((lowP x : ℕ) : ZMod p) := projP_apply x.1

/-! ### 四形纤维的显式补集 -/

theorem tilesG_of_fiber_unique {X : Finset (Sq p q r)}
    (h : ∀ u v, ∃! x, x ∈ X ∧ x.2.1 = u ∧ x.2.2 = v) :
    SquareMissing.TilesG X := by
  classical
  refine ⟨Set.range (fun t : ZMod (p ^ 2) => (t, 0, 0)), fun z => ?_⟩
  obtain ⟨x, ⟨hxX, hxu, hxv⟩, huniq⟩ := h z.2.1 z.2.2
  refine ⟨(⟨x, hxX⟩, ⟨(z.1 - x.1, 0, 0), z.1 - x.1, rfl⟩), ?_, ?_⟩
  · apply Prod.ext
    · show x.1 + (z.1 - x.1) = z.1
      rw [add_comm, sub_add_cancel]
    · apply Prod.ext
      · show x.2.1 + 0 = z.2.1
        rw [hxu, add_zero]
      · show x.2.2 + 0 = z.2.2
        rw [hxv, add_zero]
  · rintro ⟨⟨x', hx'X⟩, ⟨t', s, rfl⟩⟩ hb
    have hb' : x' + (s, 0, 0) = z := hb
    have hq : x'.2.1 = z.2.1 := by
      have := congrArg (fun w : Sq p q r => w.2.1) hb'
      simpa using this
    have hr : x'.2.2 = z.2.2 := by
      have := congrArg (fun w : Sq p q r => w.2.2) hb'
      simpa using this
    have hx'x : x' = x := huniq x' ⟨hx'X, hq, hr⟩
    have hs : s = z.1 - x.1 := by
      have h1 : x'.1 + s = z.1 := congrArg Prod.fst hb'
      rw [hx'x] at h1
      exact eq_sub_of_add_eq' h1
    refine Prod.ext (Subtype.ext hx'x) (Subtype.ext ?_)
    show (s, (0 : ZMod (q ^ 2)), (0 : ZMod (r ^ 2))) = (z.1 - x.1, 0, 0)
    rw [hs]

theorem tilesG_of_fiber_topLine {X : Finset (Sq p q r)}
    (Λ : ZMod (q ^ 2) → ZMod (r ^ 2) → ℕ)
    (hΛ : ∀ u v, Λ u v < p)
    (hlow : ∀ x ∈ X, lowP x = Λ x.2.1 x.2.2)
    (hmem : ∀ z : Sq p q r, lowP z = Λ z.2.1 z.2.2 → z ∈ X) :
    SquareMissing.TilesG X := by
  classical
  refine ⟨{t : Sq p q r | t.2.1 = 0 ∧ t.2.2 = 0 ∧ t.1.val < p},
    fun z => ?_⟩
  set s : ℕ := (lowP z + p - Λ z.2.1 z.2.2) % p with hsdef
  have hs_lt : s < p := Nat.mod_lt _ (NeZero.pos p)
  have hs_cast : ((s : ℕ) : ZMod p) =
      ((lowP z : ℕ) : ZMod p) - ((Λ z.2.1 z.2.2 : ℕ) : ZMod p) := by
    rw [hsdef, ZMod.natCast_mod, Nat.cast_sub (by
      have := hΛ z.2.1 z.2.2
      omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  set w : Sq p q r := (z.1 - ((s : ℕ) : ZMod (p ^ 2)), z.2.1, z.2.2) with hwdef
  have hw_low : lowP w = Λ z.2.1 z.2.2 := by
    have hproj : projP w.1 = ((Λ z.2.1 z.2.2 : ℕ) : ZMod p) := by
      show projP (z.1 - ((s : ℕ) : ZMod (p ^ 2))) = _
      rw [map_sub, projP_eq_lowP, map_natCast, hs_cast]
      abel
    have h := lowP_eq_of_projP_eq (a := w.1)
      (b := ((Λ z.2.1 z.2.2 : ℕ) : ZMod (p ^ 2))) (by
        rw [hproj, projP_apply, ZMod.val_natCast_of_lt
          (lt_of_lt_of_le (hΛ z.2.1 z.2.2)
            (Nat.le_self_pow (by norm_num) p)),
          Nat.mod_eq_of_lt (hΛ z.2.1 z.2.2)])
    have hΛ2 : Λ z.2.1 z.2.2 < p ^ 2 :=
      lt_of_lt_of_le (hΛ z.2.1 z.2.2) (Nat.le_self_pow (by norm_num) p)
    simpa [lowP, ZMod.val_natCast_of_lt hΛ2,
      Nat.mod_eq_of_lt (hΛ z.2.1 z.2.2)] using h
  have hwX : w ∈ X := hmem w hw_low
  refine ⟨(⟨w, hwX⟩, ⟨(((s : ℕ) : ZMod (p ^ 2)), 0, 0), rfl, rfl, by
    rw [ZMod.val_natCast_of_lt
      (lt_of_lt_of_le hs_lt (Nat.le_self_pow (by norm_num) p))]
    exact hs_lt⟩), ?_, ?_⟩
  · apply Prod.ext
    · show (z.1 - ((s : ℕ) : ZMod (p ^ 2))) + ((s : ℕ) : ZMod (p ^ 2)) = z.1
      rw [sub_add_cancel]
    · apply Prod.ext <;> simp [hwdef]
  · rintro ⟨⟨x', hx'X⟩, ⟨t', ht'q, ht'r, ht'val⟩⟩ hb
    have hb' : x' + t' = z := hb
    have hq : x'.2.1 = z.2.1 := by
      have h1 : x'.2.1 + t'.2.1 = z.2.1 :=
        congrArg (fun w : Sq p q r => w.2.1) hb'
      rw [ht'q, add_zero] at h1
      exact h1
    have hr : x'.2.2 = z.2.2 := by
      have h1 : x'.2.2 + t'.2.2 = z.2.2 :=
        congrArg (fun w : Sq p q r => w.2.2) hb'
      rw [ht'r, add_zero] at h1
      exact h1
    have hx'low : lowP x' = Λ z.2.1 z.2.2 := by
      rw [hlow x' hx'X, hq, hr]
    have ht's : t'.1.val = s := by
      have h1 : x'.1 + t'.1 = z.1 := congrArg Prod.fst hb'
      have hproj := congrArg projP h1
      rw [map_add, projP_eq_lowP x', projP_eq_lowP t', projP_eq_lowP z,
        hx'low, show lowP t' = t'.1.val from Nat.mod_eq_of_lt ht'val] at hproj
      have hcast : ((t'.1.val : ℕ) : ZMod p) = ((s : ℕ) : ZMod p) := by
        rw [hs_cast]
        linear_combination hproj
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ht'val, Nat.mod_eq_of_lt hs_lt] at hmod
    have ht'eq : t' = (((s : ℕ) : ZMod (p ^ 2)), 0, 0) := by
      apply Prod.ext
      · apply ZMod.val_injective
        rw [ht's, ZMod.val_natCast_of_lt
          (lt_of_lt_of_le hs_lt (Nat.le_self_pow (by norm_num) p))]
      · apply Prod.ext
        · exact ht'q
        · exact ht'r
    have hx'eq : x' = w := by
      have h1 : x'.1 + t'.1 = z.1 := congrArg Prod.fst hb'
      rw [ht'eq] at h1
      apply Prod.ext
      · show x'.1 = z.1 - ((s : ℕ) : ZMod (p ^ 2))
        exact eq_sub_of_add_eq h1
      · apply Prod.ext
        · exact hq
        · exact hr
    exact Prod.ext (Subtype.ext hx'eq) (Subtype.ext ht'eq)

theorem tilesG_of_fiber_graph {X : Finset (Sq p q r)}
    (h : ∀ u v, ∀ lam : ℕ, lam < p → ∃! x, x ∈ X ∧ x.2.1 = u ∧ x.2.2 = v ∧
      lowP x = lam) :
    SquareMissing.TilesG X := by
  classical
  refine ⟨{t : Sq p q r | t.2.1 = 0 ∧ t.2.2 = 0 ∧ lowP t = 0},
    fun z => ?_⟩
  obtain ⟨x, ⟨hxX, hxu, hxv, hxlow⟩, huniq⟩ :=
    h z.2.1 z.2.2 (lowP z) (lowP_lt (NeZero.pos p) z)
  have ht_low : lowP (z - x) = 0 := by
    have hproj : projP (z - x).1 = 0 := by
      show projP (z.1 - x.1) = 0
      rw [map_sub, projP_eq_lowP, projP_eq_lowP, hxlow, sub_self]
    have h1 := lowP_eq_of_projP_eq (a := (z - x).1) (b := 0) (by
      rw [hproj, projP_apply]
      simp)
    simpa [lowP] using h1
  refine ⟨(⟨x, hxX⟩, ⟨z - x, by
    show (z - x).2.1 = 0
    simp [hxu], by
    show (z - x).2.2 = 0
    simp [hxv], ht_low⟩), ?_, ?_⟩
  · show x + (z - x) = z
    rw [add_comm, sub_add_cancel]
  · rintro ⟨⟨x', hx'X⟩, ⟨t', ht'q, ht'r, ht'low⟩⟩ hb
    have hb' : x' + t' = z := hb
    have hq : x'.2.1 = z.2.1 := by
      have h1 : x'.2.1 + t'.2.1 = z.2.1 :=
        congrArg (fun w : Sq p q r => w.2.1) hb'
      rw [ht'q, add_zero] at h1
      exact h1
    have hr : x'.2.2 = z.2.2 := by
      have h1 : x'.2.2 + t'.2.2 = z.2.2 :=
        congrArg (fun w : Sq p q r => w.2.2) hb'
      rw [ht'r, add_zero] at h1
      exact h1
    have hx'low : lowP x' = lowP z := by
      have h1 : x'.1 + t'.1 = z.1 := congrArg Prod.fst hb'
      have hproj := congrArg projP h1
      rw [map_add, projP_eq_lowP x', projP_eq_lowP t', projP_eq_lowP z, ht'low] at hproj
      simp only [Nat.cast_zero, add_zero] at hproj
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hproj
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (lowP_lt (NeZero.pos p) x'),
        Nat.mod_eq_of_lt (lowP_lt (NeZero.pos p) z)] at hmod
    have hx'x : x' = x := huniq x' ⟨hx'X, hq, hr, hx'low⟩
    have ht'eq : t' = z - x := by
      rw [← hb', hx'x, add_sub_cancel_left]
    exact Prod.ext (Subtype.ext hx'x) (Subtype.ext ht'eq)

theorem tilesG_univ_sq :
    SquareMissing.TilesG (Finset.univ : Finset (Sq p q r)) := by
  refine ⟨{0}, fun z => ?_⟩
  refine ⟨(⟨z, Finset.mem_univ z⟩, ⟨0, rfl⟩), by simp, ?_⟩
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hb
  have hb' : u + v = z := hb
  have hv0 : v = 0 := hv
  subst hv0
  simp only [add_zero] at hb'
  exact Prod.ext (Subtype.ext hb') (Subtype.ext rfl)


theorem injOn_topP_fiberP (hp : p.Prime) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (h2 : ¬ MarkP2 Y)
    (u : ZMod (q ^ 2)) (v : ZMod (r ^ 2)) :
    Set.InjOn topP (fiberP X u v : Set (Sq p q r)) := by
  intro x hx x' hx' htop
  obtain ⟨hxX, hxu, hxv⟩ := mem_fiberP.mp hx
  obtain ⟨hx'X, hx'u, hx'v⟩ := mem_fiberP.mp hx'
  have hq : x.2.1 = x'.2.1 := by rw [hxu, hx'u]
  have hr : x.2.2 = x'.2.2 := by rw [hxv, hx'v]
  have hlow : lowP x = lowP x' := by
    by_contra hne
    exact h2 (markP2_of_lowP_ne hp hs hxX hx'X hq hr hne)
  exact eq_of_fiberP_low_top hq hr hlow htop

theorem injOn_lowP_fiberP (hp : p.Prime) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (h1 : ¬ MarkP1 Y)
    (u : ZMod (q ^ 2)) (v : ZMod (r ^ 2)) :
    Set.InjOn lowP (fiberP X u v : Set (Sq p q r)) := by
  intro x hx x' hx' hlow
  obtain ⟨hxX, hxu, hxv⟩ := mem_fiberP.mp hx
  obtain ⟨hx'X, hx'u, hx'v⟩ := mem_fiberP.mp hx'
  have hq : x.2.1 = x'.2.1 := by rw [hxu, hx'u]
  have hr : x.2.2 = x'.2.2 := by rw [hxv, hx'v]
  have htop : topP x = topP x' := by
    by_contra hne
    exact h1 (markP1_of_topP_ne hp hs hxX hx'X hq hr hlow hne)
  exact eq_of_fiberP_low_top hq hr hlow htop

theorem coprime_p_qr_sq (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) : Nat.Coprime p (q ^ 2 * r ^ 2) :=
  Nat.Coprime.mul_right
    (Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp hq).mpr hpq))
    (Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp hr).mpr hpr))

/-- **共指标终端（单岸）**（note-207 §A）：真谱对非空、
`q^2 * r^2 ∣ N` ⇒ `X` 铺砌。纯 p 标记四情形分别给出
单点纤维/整顶线纤维/低位图纤维/全集。 -/
theorem tiles_of_coindexP (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hdvd : q ^ 2 * r ^ 2 ∣ X.card) :
    SquareMissing.TilesG X := by
  classical
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : 0 < m := by
    by_contra h
    push Not at h
    interval_cases m
    simp at hm
    rw [hm] at hX
    exact absurd (Finset.card_pos.mpr hX) (by simp)
  have hqr_pos : 0 < q ^ 2 * r ^ 2 :=
    Nat.mul_pos (pow_pos hq.pos 2) (pow_pos hr.pos 2)
  by_cases h1 : MarkP1 Y
  · by_cases h2 : MarkP2 Y
    · -- 双标记：X = 全集
      have hsq : p ^ 2 ∣ X.card := by
        rw [hs.card_eq]
        exact sq_dvd_card_of_marks hp h1 h2
      have hcop : Nat.Coprime (p ^ 2) (q ^ 2 * r ^ 2) :=
        Nat.Coprime.pow_left 2 (coprime_p_qr_sq hp hq hr hpq hpr)
      have hpm : p ^ 2 ∣ m := by
        apply hcop.dvd_of_dvd_mul_left
        rw [← hm]
        exact hsq
      have hle : m ≤ p ^ 2 := by
        have hcard_le : X.card ≤ p ^ 2 * (q ^ 2 * r ^ 2) := by
          calc X.card ≤ (Finset.univ : Finset (Sq p q r)).card :=
                Finset.card_le_univ X
            _ = p ^ 2 * (q ^ 2 * r ^ 2) := by
                simp [Finset.card_univ, Fintype.card_prod, ZMod.card]
        rw [hm] at hcard_le
        have : q ^ 2 * r ^ 2 * m ≤ q ^ 2 * r ^ 2 * p ^ 2 := by
          calc q ^ 2 * r ^ 2 * m ≤ p ^ 2 * (q ^ 2 * r ^ 2) := hcard_le
            _ = q ^ 2 * r ^ 2 * p ^ 2 := by ring
        exact Nat.le_of_mul_le_mul_left this hqr_pos
      have hm_eq : m = p ^ 2 := by
        obtain ⟨k, hk⟩ := hpm
        have hk_pos : 0 < k := by
          by_contra h
          push Not at h
          interval_cases k
          simp at hk
          omega
        have : p ^ 2 * k ≤ p ^ 2 * 1 := by
          rw [mul_one]
          omega
        have hk1 : k ≤ 1 :=
          Nat.le_of_mul_le_mul_left this (pow_pos hp.pos 2)
        have hk_eq : k = 1 := by omega
        subst hk_eq
        simpa using hk
      have hXuniv : X = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [hm, hm_eq]
        simp [Fintype.card_prod, ZMod.card]
        ring
      rw [hXuniv]
      exact tilesG_univ_sq
    · -- 仅标记 1：整顶线纤维
      have hbound : ∀ u v, (fiberP X u v).card ≤ p :=
        fun u v => fiberP_card_le_p_of_not_markP2 hp hs h2 u v
      have hpm : p ∣ m := by
        apply (coprime_p_qr_sq hp hq hr hpq hpr).dvd_of_dvd_mul_left
        rw [← hm, hs.card_eq]
        exact dvd_card_of_mark hp (Or.inl h1)
      have hle : m ≤ p := by
        have hsum := sum_fiberP_le hbound
        rw [hm] at hsum
        exact Nat.le_of_mul_le_mul_left hsum hqr_pos
      have hm_eq : m = p := by
        obtain ⟨k, hk⟩ := hpm
        have hk_pos : 0 < k := by
          by_contra h
          push Not at h
          interval_cases k
          simp at hk
          omega
        have hk1 : k ≤ 1 := by
          have : p * k ≤ p * 1 := by rw [mul_one]; omega
          exact Nat.le_of_mul_le_mul_left this hp.pos
        have hk_eq : k = 1 := by omega
        subst hk_eq
        simpa using hk
      have hfiber : ∀ u v, (fiberP X u v).card = p :=
        fiberP_card_eq_of_sum_eq hbound (by rw [hm, hm_eq])
      have hne : ∀ u v, ∃ x, x ∈ fiberP X u v := by
        intro u v
        exact Finset.card_pos.mp (by rw [hfiber u v]; exact hp.pos)
      choose x0 hx0 using hne
      apply tilesG_of_fiber_topLine (fun u v => lowP (x0 u v))
        (fun u v => lowP_lt hp.pos _)
      · intro x hxX
        obtain ⟨hx0X, hx0u, hx0v⟩ := mem_fiberP.mp (hx0 x.2.1 x.2.2)
        by_contra hne'
        exact h2 (markP2_of_lowP_ne hp hs hxX hx0X hx0u.symm hx0v.symm hne')
      · intro z hzlow
        have himage : (fiberP X z.2.1 z.2.2).image topP = Finset.range p := by
          apply Finset.eq_of_subset_of_card_le
          · intro i hi
            obtain ⟨x, -, rfl⟩ := mem_image.mp hi
            exact mem_range.mpr (topP_lt hp.pos x)
          · rw [card_range]
            exact le_of_eq ((hfiber z.2.1 z.2.2).symm.trans
              (card_image_of_injOn
                (injOn_topP_fiberP hp hs h2 z.2.1 z.2.2)).symm)
        have htop_mem : topP z ∈ (fiberP X z.2.1 z.2.2).image topP := by
          rw [himage]
          exact mem_range.mpr (topP_lt hp.pos z)
        obtain ⟨x, hxfiber, hxtop⟩ := mem_image.mp htop_mem
        obtain ⟨hxX, hxu, hxv⟩ := mem_fiberP.mp hxfiber
        have hxlow : lowP x = lowP z := by
          have h1' : lowP x = lowP (x0 z.2.1 z.2.2) := by
            by_contra hne'
            exact h2 (markP2_of_lowP_ne hp hs hxX
              (mem_fiberP.mp (hx0 z.2.1 z.2.2)).1
              (by rw [hxu, (mem_fiberP.mp (hx0 z.2.1 z.2.2)).2.1])
              (by rw [hxv, (mem_fiberP.mp (hx0 z.2.1 z.2.2)).2.2]) hne')
          rw [h1', ← hzlow]
        have hxz : x = z :=
          eq_of_fiberP_low_top hxu hxv hxlow hxtop
        rw [← hxz]
        exact hxX
  · by_cases h2 : MarkP2 Y
    · -- 仅标记 2：低位图纤维
      have hbound : ∀ u v, (fiberP X u v).card ≤ p :=
        fun u v => fiberP_card_le_p_of_not_markP1 hp hs h1 u v
      have hpm : p ∣ m := by
        apply (coprime_p_qr_sq hp hq hr hpq hpr).dvd_of_dvd_mul_left
        rw [← hm, hs.card_eq]
        exact dvd_card_of_mark hp (Or.inr h2)
      have hle : m ≤ p := by
        have hsum := sum_fiberP_le hbound
        rw [hm] at hsum
        exact Nat.le_of_mul_le_mul_left hsum hqr_pos
      have hm_eq : m = p := by
        obtain ⟨k, hk⟩ := hpm
        have hk_pos : 0 < k := by
          by_contra h
          push Not at h
          interval_cases k
          simp at hk
          omega
        have hk1 : k ≤ 1 := by
          have : p * k ≤ p * 1 := by rw [mul_one]; omega
          exact Nat.le_of_mul_le_mul_left this hp.pos
        have hk_eq : k = 1 := by omega
        subst hk_eq
        simpa using hk
      have hfiber : ∀ u v, (fiberP X u v).card = p :=
        fiberP_card_eq_of_sum_eq hbound (by rw [hm, hm_eq])
      apply tilesG_of_fiber_graph
      intro u v lam hlam
      have himage : (fiberP X u v).image lowP = Finset.range p := by
        apply Finset.eq_of_subset_of_card_le
        · intro i hi
          obtain ⟨x, -, rfl⟩ := mem_image.mp hi
          exact mem_range.mpr (lowP_lt hp.pos x)
        · rw [card_range]
          exact le_of_eq ((hfiber u v).symm.trans
            (card_image_of_injOn (injOn_lowP_fiberP hp hs h1 u v)).symm)
      have hlam_mem : lam ∈ (fiberP X u v).image lowP := by
        rw [himage]
        exact mem_range.mpr hlam
      obtain ⟨x, hxfiber, hxlow⟩ := mem_image.mp hlam_mem
      obtain ⟨hxX, hxu, hxv⟩ := mem_fiberP.mp hxfiber
      refine ⟨x, ⟨hxX, hxu, hxv, hxlow⟩, ?_⟩
      intro x' ⟨hx'X, hx'u, hx'v, hx'low⟩
      exact injOn_lowP_fiberP hp hs h1 u v
        (mem_fiberP.mpr ⟨hx'X, hx'u, hx'v⟩) hxfiber (by rw [hx'low, hxlow])
    · -- 无标记：单点纤维
      have hbound : ∀ u v, (fiberP X u v).card ≤ 1 :=
        fun u v => fiberP_card_le_one hp hs h1 h2 u v
      have hle : m ≤ 1 := by
        have hsum := sum_fiberP_le hbound
        rw [hm] at hsum
        simp only [mul_one] at hsum
        have : q ^ 2 * r ^ 2 * m ≤ q ^ 2 * r ^ 2 * 1 := by
          rwa [mul_one]
        exact Nat.le_of_mul_le_mul_left this hqr_pos
      have hm_eq : m = 1 := by omega
      have hfiber : ∀ u v, (fiberP X u v).card = 1 :=
        fiberP_card_eq_of_sum_eq hbound (by rw [hm, hm_eq])
      apply tilesG_of_fiber_unique
      intro u v
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hfiber u v)
      have ha_fiber : a ∈ fiberP X u v := by
        rw [ha]
        exact Finset.mem_singleton_self a
      obtain ⟨haX, hau, hav⟩ := mem_fiberP.mp ha_fiber
      refine ⟨a, ⟨haX, hau, hav⟩, ?_⟩
      intro x ⟨hxX, hxu, hxv⟩
      have hxfiber : x ∈ fiberP X u v := mem_fiberP.mpr ⟨hxX, hxu, hxv⟩
      rw [ha] at hxfiber
      exact Finset.mem_singleton.mp hxfiber

/-- **共指标终端（双岸）**：`q^2 * r^2 ∣ N` ⇒ 原两边都铺砌。
218 残余整除支由此提回，不需 `p = 2 ∨ p^2 ∣ N`。 -/
theorem tiles_both_of_coindexP (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hdvd : q ^ 2 * r ^ 2 ∣ X.card) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  refine ⟨tiles_of_coindexP hp hq hr hpq hpr hs hX hdvd, ?_⟩
  apply tiles_of_coindexP hp hq hr hpq hpr hs.symm
  · obtain ⟨x, hx⟩ := hX
    have hcard : 0 < Y.card := by
      rw [← hs.card_eq]
      exact Finset.card_pos.mpr ⟨x, hx⟩
    exact Finset.card_pos.mp hcard
  · rwa [← hs.card_eq]

/-- 共指标终端（q 轴自由版）：`r^2 * p^2 ∣ N` ⇒ 双岸铺砌。 -/
theorem tiles_both_of_coindexQ (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hdvd : r ^ 2 * p ^ 2 ∣ X.card) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have h := tiles_both_of_coindexP hq hr hp hqr (fun e => hpq e.symm)
    (spectralPair_rotate hs)
    (hX.image rotate)
    (by rwa [card_image_of_injective _ rotate_injective])
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h.1,
    SquareBatch2D.tilesG_rotate_iff.mp h.2⟩

/-- 三轴轮换逆的加法等价。 -/
def rotate2Equiv : Sq p q r ≃+ Sq r p q where
  toFun := rotate2
  invFun := rotate
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl

theorem tilesG_rotate2_iff {X : Finset (Sq p q r)} :
    SquareMissing.TilesG (X.image rotate2) ↔ SquareMissing.TilesG X :=
  SquareBatch2D.tilesG_image_addEquiv rotate2Equiv

/-- 共指标终端（r 轴自由版）：`p^2 * q^2 ∣ N` ⇒ 双岸铺砌。 -/
theorem tiles_both_of_coindexR (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hdvd : p ^ 2 * q ^ 2 ∣ X.card) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have h := tiles_both_of_coindexP hr hp hq (fun e => hpr e.symm)
    (fun e => hqr e.symm)
    (spectralPair_rotate2 hs)
    (hX.image rotate2)
    (by rwa [card_image_of_injective _ rotate2_injective])
  exact ⟨tilesG_rotate2_iff.mp h.1, tilesG_rotate2_iff.mp h.2⟩


/-! ## 3. 中心平移归约（note-222 §3 输入侧） -/

theorem productChar_add_right (x y t : Sq p q r) :
    productChar x (y + t) = productChar x y * productChar x t := by
  unfold productChar
  simp only [Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

theorem star_productChar_mul_self (x t : Sq p q r) :
    star (productChar x t) * productChar x t = 1 := by
  unfold productChar
  simp only [star_mul]
  have h1 := star_stdAddChar_mul_self (x.1 * t.1)
  have h2 := star_stdAddChar_mul_self (x.2.1 * t.2.1)
  have h3 := star_stdAddChar_mul_self (x.2.2 * t.2.2)
  calc star (ZMod.stdAddChar (x.2.2 * t.2.2)) *
        (star (ZMod.stdAddChar (x.2.1 * t.2.1)) *
          star (ZMod.stdAddChar (x.1 * t.1))) *
        (ZMod.stdAddChar (x.1 * t.1) * ZMod.stdAddChar (x.2.1 * t.2.1) *
          ZMod.stdAddChar (x.2.2 * t.2.2))
      = (star (ZMod.stdAddChar (x.1 * t.1)) *
          ZMod.stdAddChar (x.1 * t.1)) *
        (star (ZMod.stdAddChar (x.2.1 * t.2.1)) *
          ZMod.stdAddChar (x.2.1 * t.2.1)) *
        (star (ZMod.stdAddChar (x.2.2 * t.2.2)) *
          ZMod.stdAddChar (x.2.2 * t.2.2)) := by ring
    _ = 1 := by rw [h1, h2, h3]; ring

/-- 谱对沿频率岸平移不变。 -/
theorem spectralPair_translate_right {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (t : Sq p q r) :
    IsSpectralPair X (Y.image (· + t)) := by
  classical
  have hinj : Function.Injective (· + t : Sq p q r → Sq p q r) :=
    fun a b h => add_right_cancel h
  refine ⟨by rw [card_image_of_injective _ hinj]; exact hs.card_eq, ?_⟩
  intro y hy z hz hne
  obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hy
  obtain ⟨z0, hz0, rfl⟩ := mem_image.mp hz
  have hne0 : y0 ≠ z0 := fun h => hne (by rw [h])
  unfold Selector.gram
  rw [← hs.orthogonal y0 hy0 z0 hz0 hne0]
  apply sum_congr rfl
  intro x _
  rw [productChar_add_right, productChar_add_right]
  have hself := star_productChar_mul_self x t
  calc star (productChar x y0 * productChar x t) *
        (productChar x z0 * productChar x t)
      = (star (productChar x y0) * productChar x z0) *
          (star (productChar x t) * productChar x t) := by
        simp only [star_mul]; ring
    _ = star (productChar x y0) * productChar x z0 := by
        rw [hself, mul_one]

/-- 铺砌沿平移不变（补集反向平移）。 -/
theorem tilesG_translate_iff {Y : Finset (Sq p q r)} (t : Sq p q r) :
    SquareMissing.TilesG (Y.image (· + t)) ↔ SquareMissing.TilesG Y := by
  classical
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T, fun z => ?_⟩
    obtain ⟨⟨⟨y', hy'⟩, ⟨s, hs⟩⟩, hsum, huniq⟩ := hT (z + t)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    have hsum' : y + s = z := by
      have h1 : (y + t) + s = z + t := hsum
      have h2 : (y + s) + t = z + t := by
        rw [← h1]; abel
      exact add_right_cancel h2
    refine ⟨(⟨y, hy⟩, ⟨s, hs⟩), hsum', ?_⟩
    rintro ⟨⟨y1, hy1⟩, ⟨s1, hs1⟩⟩ hb
    have hb' : y1 + s1 = z := hb
    have hpair := huniq (⟨⟨y1 + t, mem_image_of_mem _ hy1⟩, ⟨s1, hs1⟩⟩)
      (by show (y1 + t) + s1 = z + t; rw [← hb']; abel)
    have hy1eq : y1 + t = y + t := congrArg (fun a => a.1.val) hpair
    have hs1eq : s1 = s := congrArg (fun a => a.2.val) hpair
    exact Prod.ext (Subtype.ext (add_right_cancel hy1eq))
      (Subtype.ext hs1eq)
  · rintro ⟨T, hT⟩
    refine ⟨T, fun z => ?_⟩
    obtain ⟨⟨⟨y, hy⟩, ⟨s, hs⟩⟩, hsum, huniq⟩ := hT (z - t)
    have hsum' : y + s = z - t := hsum
    refine ⟨(⟨⟨y + t, mem_image_of_mem _ hy⟩, ⟨s, hs⟩⟩), by
      show (y + t) + s = z
      rw [show (y + t) + s = (y + s) + t by abel, hsum']
      simp, ?_⟩
    rintro ⟨⟨y', hy'⟩, ⟨s1, hs1⟩⟩ hb
    obtain ⟨y1, hy1, rfl⟩ := mem_image.mp hy'
    have hb' : (y1 + t) + s1 = z := hb
    have hpair := huniq (⟨⟨y1, hy1⟩, ⟨s1, hs1⟩⟩) (by
      show y1 + s1 = z - t
      rw [← hb']; abel)
    have hy1eq : y1 = y := congrArg (fun a => a.1.val) hpair
    have hs1eq : s1 = s := congrArg (fun a => a.2.val) hpair
    exact Prod.ext (Subtype.ext (congrArg (· + t) hy1eq)) (Subtype.ext hs1eq)

/-- 单轴低位投影 `ZMod (ℓ^2) → ZMod ℓ`（通用版）。 -/
def projSq (ℓ : ℕ) [NeZero ℓ] : ZMod (ℓ ^ 2) →+* ZMod ℓ :=
  ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ)

theorem projSq_apply {ℓ : ℕ} [NeZero ℓ] (a : ZMod (ℓ ^ 2)) :
    projSq ℓ a = ((a.val % ℓ : ℕ) : ZMod ℓ) := by
  unfold projSq
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast, ZMod.natCast_mod]

/-- 减中心标签后低位为 `s` 的判据。 -/
theorem low_sub_cast_eq {ℓ : ℕ} [NeZero ℓ] (a : ZMod (ℓ ^ 2))
    (c : Fin ℓ) {s : ℕ} (hs : s < ℓ)
    (h : a.val % ℓ = (s + c.val) % ℓ) :
    (a - ((c.val : ℕ) : ZMod (ℓ ^ 2))).val % ℓ = s := by
  have hproj : projSq ℓ (a - ((c.val : ℕ) : ZMod (ℓ ^ 2))) =
      ((s : ℕ) : ZMod ℓ) := by
    rw [map_sub, projSq_apply, map_natCast, h, ZMod.natCast_mod,
      Nat.cast_add]
    abel
  have hcast : (((a - ((c.val : ℕ) : ZMod (ℓ ^ 2))).val % ℓ : ℕ) :
        ZMod ℓ) = ((s : ℕ) : ZMod ℓ) := by
    rw [← projSq_apply]
    exact hproj
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos ℓ)),
    Nat.mod_eq_of_lt hs] at hmod

theorem low_sub_cast_eq_zero {ℓ : ℕ} [NeZero ℓ] (a : ZMod (ℓ ^ 2))
    (c : Fin ℓ) (h : a.val % ℓ = c.val) :
    (a - ((c.val : ℕ) : ZMod (ℓ ^ 2))).val % ℓ = 0 := by
  apply low_sub_cast_eq a c (NeZero.pos ℓ)
  rw [zero_add, Nat.mod_eq_of_lt c.isLt]
  exact h

/-- **中心平移归约**：无满阶差 + 边际全的一岸可平移到中心 0 的
完整低位星形，谱对与铺砌结论不变。 -/
theorem exists_centered_star (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hYnot : ¬ FullPrimPair Y) (hYm : SquareStar.FullMarginal Y) :
    ∃ Y' : Finset (Sq p q r), IsSpectralPair X Y' ∧ FullLowStar Y' ∧
      (SquareMissing.TilesG Y' → SquareMissing.TilesG Y) ∧
      Y'.card = Y.card := by
  classical
  obtain ⟨c, hstar, harm⟩ :=
    SquareBatch2D.fullStar_of_not_fullPrim hp hq hr hpq hpr hqr hYnot hYm
  set d : Sq p q r := (((c.1.val : ℕ) : ZMod (p ^ 2)),
    ((c.2.1.val : ℕ) : ZMod (q ^ 2)), ((c.2.2.val : ℕ) : ZMod (r ^ 2)))
    with hddef
  refine ⟨Y.image (· - d), ?_, ?_, ?_, ?_⟩
  · have heq : Y.image (· - d) = Y.image (· + (-d)) := by
      apply Finset.image_congr
      intro y _
      show y - d = y + -d
      rw [sub_eq_add_neg]
    rw [heq]
    exact spectralPair_translate_right hs (-d)
  · -- 完整低位星形
    have hlowP_sub : ∀ y : Sq p q r,
        lowP (y - d) = (y.1 - ((c.1.val : ℕ) : ZMod (p ^ 2))).val % p :=
      fun y => rfl
    have hlowQ_sub : ∀ y : Sq p q r,
        lowQ (y - d) = (y.2.1 - ((c.2.1.val : ℕ) : ZMod (q ^ 2))).val % q :=
      fun y => rfl
    have hlowR_sub : ∀ y : Sq p q r,
        lowR (y - d) = (y.2.2 - ((c.2.2.val : ℕ) : ZMod (r ^ 2))).val % r :=
      fun y => rfl
    have hlow_triple : ∀ y : Sq p q r,
        (SquareStar.lowTriple y).1.val = y.1.val % p ∧
        (SquareStar.lowTriple y).2.1.val = y.2.1.val % q ∧
        (SquareStar.lowTriple y).2.2.val = y.2.2.val % r :=
      fun y => ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y' hy'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
      obtain ⟨h1, h2, h3⟩ := hlow_triple y
      rcases hstar y hy with ⟨hc1, hc2⟩ | ⟨hc1, hc3⟩ | ⟨hc2, hc3⟩
      · left
        constructor
        · rw [hlowP_sub]
          apply low_sub_cast_eq_zero
          rw [← h1, ← hc1]
        · rw [hlowQ_sub]
          apply low_sub_cast_eq_zero
          rw [← h2, ← hc2]
      · right; left
        constructor
        · rw [hlowP_sub]
          apply low_sub_cast_eq_zero
          rw [← h1, ← hc1]
        · rw [hlowR_sub]
          apply low_sub_cast_eq_zero
          rw [← h3, ← hc3]
      · right; right
        constructor
        · rw [hlowQ_sub]
          apply low_sub_cast_eq_zero
          rw [← h2, ← hc2]
        · rw [hlowR_sub]
          apply low_sub_cast_eq_zero
          rw [← h3, ← hc3]
    · intro a ha ha0
      set a' : Fin p := ⟨(a + c.1.val) % p, Nat.mod_lt _ hp.pos⟩ with ha'def
      have ha'ne : a' ≠ SquareStar.coordLow 0 c := by
        rw [SquareStar.coordLow_zero]
        intro h
        have hval : (a + c.1.val) % p = c.1.val := congrArg Fin.val h
        have hc1 := c.1.isLt
        by_cases hlt : a + c.1.val < p
        · rw [Nat.mod_eq_of_lt hlt] at hval
          omega
        · have hmod : (a + c.1.val) % p = a + c.1.val - p := by
            rw [Nat.mod_eq_sub_mod (le_of_not_gt hlt), Nat.mod_eq_of_lt (by omega)]
          omega
      obtain ⟨y, hy, hy0, hyother⟩ := harm 0 a' ha'ne
      have hy1 := hyother 1 (by decide)
      have hy2 := hyother 2 (by decide)
      rw [SquareStar.coordLow_zero] at hy0
      rw [SquareStar.coordLow_one, SquareStar.coordLow_one] at hy1
      rw [SquareStar.coordLow_two, SquareStar.coordLow_two] at hy2
      obtain ⟨h1, h2, h3⟩ := hlow_triple y
      refine ⟨y - d, mem_image_of_mem _ hy, ?_, ?_, ?_⟩
      · rw [hlowP_sub]
        apply low_sub_cast_eq _ _ ha
        rw [← h1, hy0]
      · rw [hlowQ_sub]
        apply low_sub_cast_eq_zero
        rw [← h2, hy1]
      · rw [hlowR_sub]
        apply low_sub_cast_eq_zero
        rw [← h3, hy2]
    · intro b hb hb0
      set b' : Fin q := ⟨(b + c.2.1.val) % q, Nat.mod_lt _ hq.pos⟩ with hb'def
      have hb'ne : b' ≠ SquareStar.coordLow 1 c := by
        rw [SquareStar.coordLow_one]
        intro h
        have hval : (b + c.2.1.val) % q = c.2.1.val := congrArg Fin.val h
        have hc2 := c.2.1.isLt
        by_cases hlt : b + c.2.1.val < q
        · rw [Nat.mod_eq_of_lt hlt] at hval
          omega
        · have hmod : (b + c.2.1.val) % q = b + c.2.1.val - q := by
            rw [Nat.mod_eq_sub_mod (le_of_not_gt hlt), Nat.mod_eq_of_lt (by omega)]
          omega
      obtain ⟨y, hy, hy1, hyother⟩ := harm 1 b' hb'ne
      have hy0 := hyother 0 (by decide)
      have hy2 := hyother 2 (by decide)
      rw [SquareStar.coordLow_one] at hy1
      rw [SquareStar.coordLow_zero, SquareStar.coordLow_zero] at hy0
      rw [SquareStar.coordLow_two, SquareStar.coordLow_two] at hy2
      obtain ⟨h1, h2, h3⟩ := hlow_triple y
      refine ⟨y - d, mem_image_of_mem _ hy, ?_, ?_, ?_⟩
      · rw [hlowP_sub]
        apply low_sub_cast_eq_zero
        rw [← h1, hy0]
      · rw [hlowQ_sub]
        apply low_sub_cast_eq _ _ hb
        rw [← h2, hy1]
      · rw [hlowR_sub]
        apply low_sub_cast_eq_zero
        rw [← h3, hy2]
    · intro e he he0
      set e' : Fin r := ⟨(e + c.2.2.val) % r, Nat.mod_lt _ hr.pos⟩ with he'def
      have he'ne : e' ≠ SquareStar.coordLow 2 c := by
        rw [SquareStar.coordLow_two]
        intro h
        have hval : (e + c.2.2.val) % r = c.2.2.val := congrArg Fin.val h
        have hc3 := c.2.2.isLt
        by_cases hlt : e + c.2.2.val < r
        · rw [Nat.mod_eq_of_lt hlt] at hval
          omega
        · have hmod : (e + c.2.2.val) % r = e + c.2.2.val - r := by
            rw [Nat.mod_eq_sub_mod (le_of_not_gt hlt), Nat.mod_eq_of_lt (by omega)]
          omega
      obtain ⟨y, hy, hy2, hyother⟩ := harm 2 e' he'ne
      have hy0 := hyother 0 (by decide)
      have hy1 := hyother 1 (by decide)
      rw [SquareStar.coordLow_two] at hy2
      rw [SquareStar.coordLow_zero, SquareStar.coordLow_zero] at hy0
      rw [SquareStar.coordLow_one, SquareStar.coordLow_one] at hy1
      obtain ⟨h1, h2, h3⟩ := hlow_triple y
      refine ⟨y - d, mem_image_of_mem _ hy, ?_, ?_, ?_⟩
      · rw [hlowP_sub]
        apply low_sub_cast_eq_zero
        rw [← h1, hy0]
      · rw [hlowQ_sub]
        apply low_sub_cast_eq_zero
        rw [← h2, hy1]
      · rw [hlowR_sub]
        apply low_sub_cast_eq _ _ he
        rw [← h3, hy2]
  · intro htiles
    have heq : Y.image (· - d) = Y.image (· + (-d)) := by
      apply Finset.image_congr
      intro y _
      show y - d = y + -d
      rw [sub_eq_add_neg]
    rw [heq] at htiles
    exact (tilesG_translate_iff (-d)).mp htiles
  · apply card_image_of_injective
    intro a b h
    have h2 := congrArg (· + d) h
    simpa using h2


/-! ## 4. 轴置换搬运（纯顶轴归到 p 轴） -/

theorem fullPrimPair_rotate {X : Finset (Sq p q r)}
    (hX : FullPrimPair X) : FullPrimPair (X.image rotate) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := hX
  exact ⟨rotate x, mem_image_of_mem _ hx, rotate x',
    mem_image_of_mem _ hx', h2, h3, h1⟩

theorem fullPrimPair_rotate2 {X : Finset (Sq p q r)}
    (hX : FullPrimPair X) : FullPrimPair (X.image rotate2) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := hX
  exact ⟨rotate2 x, mem_image_of_mem _ hx, rotate2 x',
    mem_image_of_mem _ hx', h3, h1, h2⟩

theorem fullLowStar_rotate {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) : FullLowStar (Y.image rotate) := by
  obtain ⟨hstar, harmP, harmQ, harmR⟩ := hY
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    rcases hstar y hy with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · right; left; exact ⟨h2, h1⟩
    · right; right; exact ⟨h3, h1⟩
    · left; exact ⟨h2, h3⟩
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmQ a ha ha0
    exact ⟨rotate y, mem_image_of_mem _ hy, h2, h3, h1⟩
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmR a ha ha0
    exact ⟨rotate y, mem_image_of_mem _ hy, h2, h3, h1⟩
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmP a ha ha0
    exact ⟨rotate y, mem_image_of_mem _ hy, h2, h3, h1⟩

theorem fullLowStar_rotate2 {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) : FullLowStar (Y.image rotate2) := by
  obtain ⟨hstar, harmP, harmQ, harmR⟩ := hY
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    rcases hstar y hy with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · right; right; exact ⟨h1, h2⟩
    · left; exact ⟨h3, h1⟩
    · right; left; exact ⟨h3, h2⟩
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmR a ha ha0
    exact ⟨rotate2 y, mem_image_of_mem _ hy, h3, h1, h2⟩
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmP a ha ha0
    exact ⟨rotate2 y, mem_image_of_mem _ hy, h3, h1, h2⟩
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmQ a ha ha0
    exact ⟨rotate2 y, mem_image_of_mem _ hy, h3, h1, h2⟩

theorem pureTopP_rotate_of_pureTopQ {X : Finset (Sq p q r)}
    (h : PureTopQ X) : PureTopP (X.image rotate) := by
  obtain ⟨x, hx, x', hx', h1, h3, hlow, htop⟩ := h
  refine ⟨rotate x, mem_image_of_mem _ hx, rotate x',
    mem_image_of_mem _ hx', ?_, hlow, htop⟩
  show (x.2.2, x.1) = (x'.2.2, x'.1)
  rw [h1, h3]

theorem pureTopP_rotate2_of_pureTopR {X : Finset (Sq p q r)}
    (h : PureTopR X) : PureTopP (X.image rotate2) := by
  obtain ⟨x, hx, x', hx', h1, h2, hlow, htop⟩ := h
  refine ⟨rotate2 x, mem_image_of_mem _ hx, rotate2 x',
    mem_image_of_mem _ hx', ?_, hlow, htop⟩
  show (x.1, x.2.1) = (x'.1, x'.2.1)
  rw [h1, h2]

/-! ## 5. 剩余供给（精确签名，未证本体） -/

/-- note-218 残余供给（与根目录 `SquareBatch2B.Residual218Supply`
字面一致）：残余非空时整周期或两奇轴平方共指标。 -/
def Residual218Supply : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → PureTopP X →
    ∀ L R : Finset (Sq p q r), L ⊆ centerCube Y → R ⊆ centerCube Y →
    Disjoint L R → L ∪ R = centerCube Y → LineUnion L →
    (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) →
    topMoment R = 0 → R.Nonempty →
    (PeriodP X ∨ q ^ 2 ∣ X.card) ∧ (PeriodP X ∨ r ^ 2 ∣ X.card) ∧
      (p = 2 ∨ PeriodP X ∨ p ^ 2 ∣ X.card)

/-- exactlyOne 剩余供给清单：217/218 全剥离周期、218 残余、
周期提回、219、220、221 本体。其余分流与共指标提回已在本文件
真证（见 `exactlyOne_of_supplies`）。 -/
structure ExactlyOneSupplies : Prop where
  /-- 217（中心空）+ 218 全剥离支：纯顶 p ⇒ 整 p 周期。
  已在根目录 `SquareBatch2B.lean` 真证，不在模块树内。 -/
  purePeriod :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
      p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
      FullPrimPair X → FullLowStar Y → PureTopP X →
      (centerCube Y).card = 0 ∨ LineUnion (centerCube Y) →
      PeriodP X
  /-- 218 残余中位引理本体。 -/
  residual218 : Residual218Supply
  /-- 周期提回（216 §3）：整 p 周期 + 满阶差 + 完整星形
  ⇒ 原两边铺砌（商指数 (1,2,2) 公共补集）。 -/
  periodCarry :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
      p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
      FullPrimPair X → FullLowStar Y → PureTopP X → PeriodP X →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y
  /-- 219 本体：无中心纯顶-free 不可能。 -/
  pureFreeCenterless :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
      p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
      FullPrimPair X → FullLowStar Y → (centerCube Y).card = 0 →
      ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X → False
  /-- 220 本体：纯顶-free + 残余非空 ⇒ 双岸铺砌
  （正则网格/product-shear，含二元 `N = D^2 F` 例外）。 -/
  pureFreeResidual :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
      p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
      FullPrimPair X → FullLowStar Y →
      ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
      (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
        R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
        LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
        topMoment R = 0 ∧ R.Nonempty) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y
  /-- 221 本体：纯顶-free + 中心全剥离（正中心）⇒ 双岸铺砌。 -/
  pureFreePeeled :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
      p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
      FullPrimPair X → FullLowStar Y →
      ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
      LineUnion (centerCube Y) → 0 < (centerCube Y).card →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-! ## 6. exactlyOne 组装 -/

/-- 纯顶 p 支组装：中心空/全剥离走周期供给，残余非空走
218 供给，整除支由共指标终端提回，周期支由周期提回供给。 -/
theorem tiles_both_of_pureTopP_centered (hsup : ExactlyOneSupplies)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop⟩ :=
    centerCube_peeling_of_fullPrim hp hq hr hpq hpr hqr hs hX
  by_cases hRne : R.Nonempty
  · obtain ⟨h1, h2, -⟩ := hsup.residual218 hp hq hr hpq hpr hqr hs hX hY
      hPure L R hL hR hdisj hunion hline hfree htop hRne
    by_cases hper : PeriodP X
    · exact hsup.periodCarry hp hq hr hpq hpr hqr hs hX hY hPure hper
    · have hq2 : q ^ 2 ∣ X.card := h1.resolve_left hper
      have hr2 : r ^ 2 ∣ X.card := h2.resolve_left hper
      have hcop : Nat.Coprime (q ^ 2) (r ^ 2) :=
        Nat.Coprime.pow 2 2 ((Nat.coprime_primes hq hr).mpr hqr)
      have hdvd : q ^ 2 * r ^ 2 ∣ X.card :=
        hcop.mul_dvd_of_dvd_of_dvd hq2 hr2
      obtain ⟨x, hx, -⟩ := hX
      exact tiles_both_of_coindexP hp hq hr hpq hpr hs ⟨x, hx⟩ hdvd
  · have hRempty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
    have hLcenter : L = centerCube Y := by
      rw [hRempty, Finset.union_empty] at hunion
      exact hunion
    have hper : PeriodP X := by
      apply hsup.purePeriod hp hq hr hpq hpr hqr hs hX hY hPure
      right
      rw [← hLcenter]
      exact hline
    exact hsup.periodCarry hp hq hr hpq hpr hqr hs hX hY hPure hper

/-- 中心化恰一侧组装：`X` 满阶差、`Y` 中心 0 完整星形
⇒ 原两边铺砌（条件于 `ExactlyOneSupplies`）。 -/
theorem tiles_both_of_centered (hsup : ExactlyOneSupplies)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  by_cases hPure : PureTopP X ∨ PureTopQ X ∨ PureTopR X
  · rcases hPure with hP | hQ | hR
    · exact tiles_both_of_pureTopP_centered hsup hp hq hr hpq hpr hqr
        hs hX hY hP
    · have h := tiles_both_of_pureTopP_centered hsup hq hr hp hqr
        (fun e => hpq e.symm) (fun e => hpr e.symm)
        (spectralPair_rotate hs) (fullPrimPair_rotate hX)
        (fullLowStar_rotate hY) (pureTopP_rotate_of_pureTopQ hQ)
      exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h.1,
        SquareBatch2D.tilesG_rotate_iff.mp h.2⟩
    · have h := tiles_both_of_pureTopP_centered hsup hr hp hq
        (fun e => hpr e.symm) (fun e => hqr e.symm)
        hpq
        (spectralPair_rotate2 hs) (fullPrimPair_rotate2 hX)
        (fullLowStar_rotate2 hY) (pureTopP_rotate2_of_pureTopR hR)
      exact ⟨tilesG_rotate2_iff.mp h.1, tilesG_rotate2_iff.mp h.2⟩
  · push Not at hPure
    obtain ⟨hnoP, hnoQ, hnoR⟩ := hPure
    obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop⟩ :=
      centerCube_peeling_of_fullPrim hp hq hr hpq hpr hqr hs hX
    by_cases hcenter : (centerCube Y).card = 0
    · exact absurd (hsup.pureFreeCenterless hp hq hr hpq hpr hqr hs hX hY
        hcenter hnoP hnoQ hnoR) (by simp)
    · have hcenter_pos : 0 < (centerCube Y).card :=
        Nat.pos_of_ne_zero hcenter
      by_cases hRne : R.Nonempty
      · exact hsup.pureFreeResidual hp hq hr hpq hpr hqr hs hX hY
          hnoP hnoQ hnoR
          ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop, hRne⟩
      · have hRempty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
        have hLcenter : L = centerCube Y := by
          rw [hRempty, Finset.union_empty] at hunion
          exact hunion
        apply hsup.pureFreePeeled hp hq hr hpq hpr hqr hs hX hY
          hnoP hnoQ hnoR _ hcenter_pos
        rw [← hLcenter]
        exact hline

/-- **exactlyOne 条件组装**：签名与
`SquareBatch2D.ForwardSupplies.exactlyOne` 字段完全一致。
供给未证前不标无条件闭合。 -/
theorem exactlyOne_of_supplies (hsup : ExactlyOneSupplies)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
      (¬ FullPrimPair X ∧ FullPrimPair Y) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  intro X Y hs hXm hYm hcase
  rcases hcase with ⟨hXfull, hYnot⟩ | ⟨hXnot, hYfull⟩
  · obtain ⟨Y', hs', hY'star, hY'tiles, -⟩ :=
      exists_centered_star hp hq hr hpq hpr hqr hs hYnot hYm
    have h := tiles_both_of_centered hsup hp hq hr hpq hpr hqr hs'
      hXfull hY'star
    exact ⟨h.1, hY'tiles h.2⟩
  · obtain ⟨X', hs', hX'star, hX'tiles, -⟩ :=
      exists_centered_star hp hq hr hpq hpr hqr hs.symm hXnot hXm
    have h := tiles_both_of_centered hsup hp hq hr hpq hpr hqr hs'
      hYfull hX'star
    exact ⟨hX'tiles h.2, h.1⟩


/-! ## 7. 含 2 真调用例（`Sq 2 3 5`） -/

/-- 单轴全集谱表（例用）。 -/
theorem spectralTable_univ_sq {n : ℕ} [NeZero n] :
    IsSpectralTable (fun x y : ZMod n => ZMod.stdAddChar (x * y))
      Finset.univ Finset.univ := by
  refine ⟨rfl, ?_⟩
  intro y _ z _ hne
  have hd : z - y ≠ 0 := sub_ne_zero.mpr hne.symm
  unfold Selector.gram
  rw [sum_congr rfl (g := fun x : ZMod n => ZMod.stdAddChar (x * (z - y)))
    (fun x _ => by
      rw [star_stdAddChar_mul]
      congr 1
      ring)]
  set ψ : AddChar (ZMod n) ℂ :=
    ZMod.stdAddChar.compAddMonoidHom
      { toFun := fun x => x * (z - y)
        map_zero' := by simp
        map_add' := fun a b => by ring } with hψdef
  have hψ : ψ ≠ 1 := by
    intro h1
    apply hd
    have h2 : ZMod.stdAddChar (z - y) = 1 := by
      have h3 := AddChar.ext_iff.mp h1 1
      simpa [ψ] using h3
    have h4 : (ZMod.stdAddChar (1 : ZMod n)) ^ (z - y).val = 1 := by
      rw [← stdAddChar_natCast_pow, ZMod.natCast_zmod_val]
      exact h2
    have hdvd : n ∣ (z - y).val :=
      ((CoarseChar.prim n).pow_eq_one_iff_dvd _).mp h4
    have hlt : (z - y).val < n := ZMod.val_lt _
    have hval : (z - y).val = 0 := by
      rcases Nat.eq_zero_or_pos (z - y).val with h | h
      · exact h
      · exact absurd (Nat.le_of_dvd h hdvd) (not_le.mpr hlt)
    have h5 : ((z - y).val : ZMod n) = 0 := by rw [hval]; simp
    rwa [ZMod.natCast_zmod_val] at h5
  have hsum := AddChar.sum_eq_zero_of_ne_one hψ
  rw [← hsum]
  apply sum_congr rfl
  intro x _
  rfl

/-- 例数据：`{0} × univ × univ ⊆ Sq 2 3 5`，基数 225。 -/
def exCoindexX : Finset (Sq 2 3 5) :=
  ({0} : Finset (ZMod (2 ^ 2))).product
    (Finset.univ.product Finset.univ)

theorem ex_coindex_spectral : IsSpectralPair exCoindexX exCoindexX :=
  spectralPair_product (spectralTable_singleton 0)
    spectralTable_univ_sq spectralTable_univ_sq

/-- 共指标终端真调用（含 2）：`3^2 * 5^2 = 225 ∣ 225`。 -/
theorem ex_coindex_235 :
    SquareMissing.TilesG exCoindexX ∧ SquareMissing.TilesG exCoindexX := by
  apply tiles_both_of_coindexP (p := 2) (q := 3) (r := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ex_coindex_spectral
  · exact ⟨(0, 0, 0), by simp [exCoindexX]⟩
  · have hcard : exCoindexX.card = 225 := by
      simp [exCoindexX]
    rw [hcard]
    decide

/-- 例数据：中心 0 完整低位星形（7 点，含 2）。 -/
def exStarY : Finset (Sq 2 3 5) :=
  {(1, 0, 0), (0, 1, 0), (0, 2, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3),
    (0, 0, 4)}

/-- 完整低位星形真调用（含 2）。 -/
theorem ex_fullLowStar_235 : FullLowStar exStarY := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    simp only [exStarY, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro a ha ha0
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    interval_cases a
    refine ⟨(1, 0, 0), by simp [exStarY], ?_, ?_, ?_⟩ <;> decide
  · intro a ha ha0
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    interval_cases a
    · refine ⟨(0, 1, 0), by simp [exStarY], ?_, ?_, ?_⟩ <;> decide
    · refine ⟨(0, 2, 0), by simp [exStarY], ?_, ?_, ?_⟩ <;> decide
  · intro a ha ha0
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    interval_cases a
    · refine ⟨(0, 0, 1), by simp [exStarY], ?_, ?_, ?_⟩ <;> decide
    · refine ⟨(0, 0, 2), by simp [exStarY], ?_, ?_, ?_⟩ <;> decide
    · refine ⟨(0, 0, 3), by simp [exStarY], ?_, ?_, ?_⟩ <;> decide
    · refine ⟨(0, 0, 4), by simp [exStarY], ?_, ?_, ?_⟩ <;> decide

/-- 平移归约真调用（含 2）：谱对与铺砌沿 `(1,0,0)` 平移不变。 -/
theorem ex_translate_235 :
    IsSpectralPair exCoindexX (exCoindexX.image (· + (1, 0, 0))) ∧
    SquareMissing.TilesG (exCoindexX.image (· + (1, 0, 0))) :=
  ⟨spectralPair_translate_right ex_coindex_spectral (1, 0, 0),
    (tilesG_translate_iff (1, 0, 0)).mpr ex_coindex_235.1⟩

/-! ## 8. 验收 -/

#check @tiles_of_coindexP
#check @tiles_both_of_coindexP
#check @tiles_both_of_coindexQ
#check @tiles_both_of_coindexR
#check @exists_centered_star
#check @ExactlyOneSupplies
#check @Residual218Supply
#check @tiles_both_of_pureTopP_centered
#check @tiles_both_of_centered
#check @exactlyOne_of_supplies
#check @ex_coindex_235
#check @ex_fullLowStar_235
#check @ex_translate_235

#print axioms tiles_both_of_coindexP
#print axioms tiles_both_of_coindexQ
#print axioms tiles_both_of_coindexR
#print axioms exists_centered_star
#print axioms exactlyOne_of_supplies
#print axioms ex_coindex_235
#print axioms ex_fullLowStar_235
#print axioms ex_translate_235

end PaqBRC.SquareBatch3B
