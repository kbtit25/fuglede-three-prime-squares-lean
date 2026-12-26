module

public import PaqBRC.SquareBatch64B1
public import PaqBRC.SquareBatch70A1
public import PaqBRC.SquareBatch70B1
public import PaqBRC.FourierDuality
public import PaqBRC.SmallPackV2.FugledeAudit.CoprimeCyclotomic

@[expose] public section

/-!
# 三平方 batch75 线 A6：horOdd both-mismatch 三形排除

派单 batch75 A.3 后半，纸稿
`coordination/papers/square-odd-common-OR-reflected-profiles.md`
§3–§5。A5 线证投影 CM / 标记 / exactly-one-mismatch；
本线不等待它：主定理以显式 actual 数据为假设——
`S Y : Finset (Red q r 2)` 真谱对、`|S| = |Y| = qr`、
`projH` 基数 `qr`（⇒ 投影单射、binary tag 附着）、
投影 CM（`CM65 ((projH ·).image embedH70)`，65A1 原义）、
两岸标记相同（both-mismatch `f_q = e_q ∧ f_r = e_r`，
标记即 `sel65` 单点集，深度 `1` = LOW selected digit、
`2` = TOP selected digit，与纸稿 `e ∈ {1,2}` 同向：
`self_cover65` 差阶为 `s^(3-e)`）。三形各一精确签名定理：

* §3 both LOW（标记 `{1},{1}` 两岸）：三元组鸽巢同
  binary tag ⇒ primitive `q²r²` both-unmarked 零点，
  与 70A1 `no_both_unmarked70` 本体矛盾。
* §4 both TOP（标记 `{2},{2}` 两岸）：lower offset
  函数独立性（`self_cover65`）⇒ 至少一常数 ⇒ 纯
  `q`（或 `r`）order 素数 unmarked 零点，与纯标记
  定义（`sel65` / PureZero）矛盾。
* §5 mixed（`{1},{2}` 及对称 `{2},{1}`）：固定 `i`
  变 `j` 鸽巢 ⇒ `(q,r)` primitive Fourier 零点；
  投影图求值 + `FugledeAudit.coprime_prime_coefficient_rigidity`
  相对分圆独立性迫使 `g_Y` 常数；再纯 `q²` unmarked
  矛盾。对称形经 swap 数据搬运复用同一核心引理。

假设逐条 actual 数据，不打包新 supply Prop；核心引理
的假设（pt 图、cover、pure-unmarked、tag 正交）皆在
wrapper 内由 CM / 标记 / 真谱对当场导出。组装 horOdd
所需 A5 输入见文末登记。顶层三平方正向仍 conditional，
不标双向全过。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75A6

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch70A1
open PaqBRC.SquareBatch70B1

variable {q r : ℕ} [NeZero q] [NeZero r]

/-! ## §0 digit / 阶辅助（`ZMod (s^2)`） -/

section DigitOrder

variable {s : ℕ} [NeZero s]

theorem digitAt_one75 (x : ZMod (s ^ 2)) :
    digitAt65 1 x = x.val % s := by
  simp [digitAt65]

theorem digitAt_two75 (x : ZMod (s ^ 2)) :
    digitAt65 2 x = x.val / s % s := by
  simp [digitAt65]

theorem digitAt_lt75 (hs : s.Prime) (α : ℕ) (x : ZMod (s ^ 2)) :
    digitAt65 α x < s := by
  unfold digitAt65
  exact Nat.mod_lt _ hs.pos

theorem val_decomp75 (hs : s.Prime) (x : ZMod (s ^ 2)) :
    x.val = digitAt65 1 x + s * digitAt65 2 x := by
  rw [digitAt_one75, digitAt_two75]
  have hlt : x.val < s ^ 2 := ZMod.val_lt x
  have h1 : x.val / s < s := by
    rw [Nat.div_lt_iff_lt_mul hs.pos]
    nlinarith [hlt]
  rw [Nat.mod_eq_of_lt h1]
  exact (Nat.mod_add_div x.val s).symm

theorem eq_of_digits75 (hs : s.Prime) {x y : ZMod (s ^ 2)}
    (h1 : digitAt65 1 x = digitAt65 1 y)
    (h2 : digitAt65 2 x = digitAt65 2 y) : x = y := by
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  apply ZMod.val_injective (s ^ 2)
  rw [val_decomp75 hs x, val_decomp75 hs y, h1, h2]

theorem val_modEq_sub75 (x x' : ZMod (s ^ 2)) :
    x'.val ≡ x.val + (x' - x).val [MOD s ^ 2] := by
  have hcast : ((x'.val : ℕ) : ZMod (s ^ 2))
      = ((x.val + (x' - x).val : ℕ) : ZMod (s ^ 2)) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    abel
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

theorem dvd_val_sub_iff75 (hs : s.Prime) (x x' : ZMod (s ^ 2)) :
    s ∣ (x' - x).val ↔ digitAt65 1 x = digitAt65 1 x' := by
  have hcong := (val_modEq_sub75 x x').of_dvd (dvd_pow_self s (by norm_num : 2 ≠ 0))
  rw [digitAt_one75, digitAt_one75]
  constructor
  · intro hdvd
    have h0 : (x' - x).val % s = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hcong
    rw [Nat.ModEq, Nat.add_mod, h0, add_zero, Nat.mod_mod] at this
    exact this.symm
  · intro heq
    have hmod : x'.val ≡ x.val [MOD s] := heq.symm
    have h2 : x.val + (x' - x).val ≡ x.val + 0 [MOD s] := by
      rw [add_zero]
      exact hcong.symm.trans hmod
    have h3 := Nat.ModEq.add_left_cancel' x.val h2
    exact Nat.dvd_of_mod_eq_zero h3

theorem smul_eq_zero_iff75 (hs : s.Prime) (w : ZMod (s ^ 2)) :
    s • w = 0 ↔ s ∣ w.val := by
  have h1 : s • w = ((s * w.val : ℕ) : ZMod (s ^ 2)) := by
    rw [nsmul_eq_mul]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h1, ZMod.natCast_eq_zero_iff]
  constructor
  · intro hdvd
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨t, ?_⟩
    apply Nat.mul_left_cancel hs.pos
    rw [ht]
    ring
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [ht]; ring⟩

theorem order_dvd_sq75 (hs : s.Prime) (w : ZMod (s ^ 2)) :
    addOrderOf w ∣ s ^ 2 := by
  have h := addOrderOf_dvd_card (x := w)
  rwa [ZMod.card] at h

theorem order_eq_sq_of_digit1_ne75 (hs : s.Prime)
    {x x' : ZMod (s ^ 2)}
    (h1 : digitAt65 1 x ≠ digitAt65 1 x') :
    addOrderOf (x' - x) = s ^ 2 := by
  obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hs).mp
    (order_dvd_sq75 hs (x' - x))
  have hw : x' - x ≠ 0 := by
    intro h0
    apply h1
    have : x' = x := sub_eq_zero.mp h0
    rw [this]
  have hk1 : k ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hk
    exact hw (AddMonoid.addOrderOf_eq_one_iff.mp hk)
  have hkne1 : k ≠ 1 := by
    rintro rfl
    rw [pow_one] at hk
    have hsmul : s • (x' - x) = 0 := by
      have h := addOrderOf_nsmul_eq_zero (x' - x)
      rw [hk] at h
      exact h
    exact h1 ((dvd_val_sub_iff75 hs x x').mp
      ((smul_eq_zero_iff75 hs _).mp hsmul))
  have : k = 2 := by omega
  rw [hk, this]

theorem order_eq_of_digit1_eq75 (hs : s.Prime)
    {x x' : ZMod (s ^ 2)} (hne : x ≠ x')
    (h1 : digitAt65 1 x = digitAt65 1 x') :
    addOrderOf (x' - x) = s := by
  have hdvd : s ∣ (x' - x).val := (dvd_val_sub_iff75 hs x x').mpr h1
  have hsmul : s • (x' - x) = 0 := (smul_eq_zero_iff75 hs _).mpr hdvd
  have hdvdord : addOrderOf (x' - x) ∣ s :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsmul
  rcases (Nat.dvd_prime hs).mp hdvdord with h | h
  · exfalso
    apply hne
    have hw : x' - x = 0 := AddMonoid.addOrderOf_eq_one_iff.mp h
    exact (sub_eq_zero.mp hw).symm
  · exact h

theorem digit1_eq_of_order_eq75 (hs : s.Prime)
    {x x' : ZMod (s ^ 2)}
    (hord : addOrderOf (x' - x) = s) :
    digitAt65 1 x = digitAt65 1 x' := by
  have hsmul : s • (x' - x) = 0 := by
    have h := addOrderOf_nsmul_eq_zero (x' - x)
    rw [hord] at h
    exact h
  exact (dvd_val_sub_iff75 hs x x').mp
    ((smul_eq_zero_iff75 hs _).mp hsmul)

theorem digit2_ne_of_order_eq75 (hs : s.Prime)
    {x x' : ZMod (s ^ 2)}
    (hord : addOrderOf (x' - x) = s) :
    digitAt65 2 x ≠ digitAt65 2 x' :=
  digitAt65_ne_of_order hs ⟨by norm_num, by norm_num⟩
    (by simpa using hord)

end DigitOrder

/-! ## §0.1 投影 CM 数据导出：pt 图、cover、pure、mixed -/

section ProjData

variable {P : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}

theorem sel_two_empty75 :
    sel65 (P.image embedH70) 2 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro γ hγ
  have hb := sel65_bounds (P.image embedH70) 2 γ hγ
  have hb2 : γ ≤ 0 := by simpa [CRTBox.axes] using hb.2
  omega

/-- **selected digit 图**：投影 CM + 两轴单点标记 ⇒
每对 selected tag `(i,j)` 恰一投影点（`selTuple65_bijective`
65A1 本体），pt 图覆盖 `P`。 -/
theorem exists_pt75 (hq : q.Prime) (hr : r.Prime)
    (hCM : CM65 (P.image embedH70)) {eq er : ℕ}
    (hsel0 : sel65 (P.image embedH70) 0 = {eq})
    (hsel1 : sel65 (P.image embedH70) 1 = {er}) :
    ∃ pt : Fin q → Fin r → ZMod (q ^ 2) × ZMod (r ^ 2),
      (∀ i j, pt i j ∈ P)
      ∧ (∀ i j, digitAt65 eq (pt i j).1 = i.val)
      ∧ (∀ i j, digitAt65 er (pt i j).2 = j.val)
      ∧ (∀ x ∈ P, ∃ i j, pt i j = x) := by
  classical
  have hbij := selTuple65_bijective hq hr (show (2 : ℕ).Prime by norm_num) hCM
  -- 唯一性：同 selected digit 的两点相等
  have huniq : ∀ x ∈ P, ∀ x' ∈ P,
      digitAt65 eq x.1 = digitAt65 eq x'.1 →
      digitAt65 er x.2 = digitAt65 er x'.2 → x = x' := by
    intro x hx x' hx' hd0 hd1
    have htuple : selTuple65 (P.image embedH70) (embedH70 x)
        = selTuple65 (P.image embedH70) (embedH70 x') := by
      unfold selTuple65
      refine Prod.ext (funext fun α => ?_) (Prod.ext
        (funext fun β => ?_) (funext fun γ => ?_))
      · have hα : α.val = eq := Finset.mem_singleton.mp (by
          rw [← hsel0]; exact α.property)
        apply Fin.ext
        show digitAt65 α.val x.1 = digitAt65 α.val x'.1
        rw [hα]
        exact hd0
      · have hβ : β.val = er := Finset.mem_singleton.mp (by
          rw [← hsel1]; exact β.property)
        apply Fin.ext
        show digitAt65 β.val x.2 = digitAt65 β.val x'.2
        rw [hβ]
        exact hd1
      · exfalso
        exact Finset.notMem_empty _ (by
          rw [← sel_two_empty75 (P := P)]; exact γ.property)
    have hinj := hbij.injective
      (a₁ := ⟨embedH70 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩)
      (a₂ := ⟨embedH70 x', Finset.mem_image.mpr ⟨x', hx', rfl⟩⟩)
      htuple
    have hembed : embedH70 x = embedH70 x' :=
      congrArg Subtype.val hinj
    exact embedH70_injective hembed
  -- 存在性：tuple 双射满射
  have hex : ∀ i : Fin q, ∀ j : Fin r, ∃ x ∈ P,
      digitAt65 eq x.1 = i.val ∧ digitAt65 er x.2 = j.val := by
    intro i j
    obtain ⟨⟨z, hz⟩, hzt⟩ := hbij.surjective
      ((fun _ => i : sel65 (P.image (embedH70 (q := q) (r := r))) 0 → Fin q),
        (fun _ => j : sel65 (P.image (embedH70 (q := q) (r := r))) 1 → Fin r),
        (fun γ => (Finset.notMem_empty γ.val
          (by rw [← sel_two_empty75 (P := P)]; exact γ.property)).elim
          : sel65 (P.image (embedH70 (q := q) (r := r))) 2 → Fin 2))
    have hz' : z ∈ P.image (embedH70 (q := q) (r := r)) := hz
    obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hz'
    refine ⟨x, hxP, ?_, ?_⟩
    · have h := congrFun (congrArg Prod.fst hzt)
        ⟨eq, by rw [hsel0]; exact Finset.mem_singleton_self eq⟩
      have h' : digitAt65 eq x.1 = i.val := congrArg Fin.val h
      exact h'
    · have h := congrFun (congrArg Prod.fst (congrArg Prod.snd hzt))
        ⟨er, by rw [hsel1]; exact Finset.mem_singleton_self er⟩
      have h' : digitAt65 er x.2 = j.val := congrArg Fin.val h
      exact h'
  choose pt hptmem hpt0 hpt1 using hex
  refine ⟨pt, hptmem, hpt0, hpt1, ?_⟩
  intro x hx
  refine ⟨⟨digitAt65 eq x.1, digitAt_lt75 hq eq x.1⟩,
    ⟨digitAt65 er x.2, digitAt_lt75 hr er x.2⟩, ?_⟩
  apply huniq _ (hptmem _ _) x hx
  · rw [hpt0]
  · rw [hpt1]

/-- **cover 数据**：投影 CM 两点首差于某轴 selected 位，
差阶为反射层级（`self_cover65` 65A1 本体，第三轴空）。 -/
theorem cover75 (hq : q.Prime) (hr : r.Prime)
    (hCM : CM65 (P.image embedH70)) {eq er : ℕ}
    (hsel0 : sel65 (P.image embedH70) 0 = {eq})
    (hsel1 : sel65 (P.image embedH70) 1 = {er})
    {x x' : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (hx : x ∈ P) (hx' : x' ∈ P) (hne : x ≠ x') :
    addOrderOf (x'.1 - x.1) = q ^ (3 - eq)
      ∨ addOrderOf (x'.2 - x.2) = r ^ (3 - er) := by
  have hne' : embedH70 x ≠ embedH70 x' :=
    fun h => hne (embedH70_injective h)
  rcases self_cover65 hq hr (show (2 : ℕ).Prime by norm_num) hCM
      (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      (Finset.mem_image.mpr ⟨x', hx', rfl⟩) hne' with
    ⟨α, hα, hord⟩ | ⟨β, hβ, hord⟩ | ⟨γ, hγ, -⟩
  · left
    rw [hsel0] at hα
    have hαeq : α = eq := Finset.mem_singleton.mp hα
    rw [hαeq] at hord
    exact hord
  · right
    rw [hsel1] at hβ
    have hβeq : β = er := Finset.mem_singleton.mp hβ
    rw [hβeq] at hord
    exact hord
  · rw [sel_two_empty75] at hγ
    exact (Finset.notMem_empty γ hγ).elim

/-- **纯零点 ⇒ marked（q 轴）**：投影 Fourier 纯 `q^k`
零点迫使 `k ∈ sel65 · 0`（`cyclotomic_dvd_sum_pow_val65`
+ mask 桥，65A1/ReverseT1 本体）。 -/
theorem pure_marked_axis075 (hq : q.Prime) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2) {u : ZMod (q ^ 2)}
    (hord : addOrderOf u = q ^ k)
    (hzero : fourier (P.image embedH70) (embedH70 (u, 0)) = 0) :
    k ∈ sel65 (P.image embedH70) 0 := by
  haveI : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  have hsum : ∑ y ∈ P, ZMod.stdAddChar (y.1 * u) = 0 := by
    rw [← hzero]
    unfold ReverseDirection.fourier
    rw [Finset.sum_image
      (fun a _ b _ h => embedH70_injective h)]
    apply Finset.sum_congr rfl
    intro y _
    simp [embedH70, productChar]
  have hdvd := cyclotomic_dvd_sum_pow_val65 hq hk1 hord hsum
  have hmask : Polynomial.cyclotomic ((CRTBox.axes q r 2 0) ^ k) ℤ
      ∣ PaqBRC.ReverseT1.axisMask (P.image embedH70) 0 := by
    have heq : PaqBRC.ReverseT1.axisMask (P.image embedH70) 0
        = ∑ y ∈ P, (Polynomial.X : Polynomial ℤ) ^ (y.1.val) := by
      unfold PaqBRC.ReverseT1.axisMask
      rw [Finset.sum_image
        (fun a _ b _ h => embedH70_injective h)]
      apply Finset.sum_congr rfl
      intro y _
      rfl
    rw [heq]
    simpa [CRTBox.axes] using hdvd
  have hPure := (PaqBRC.ReverseT1.cyclotomic_dvd_axisMask_iff_pureZero hk1).mp hmask
  exact mem_sel65.mpr ⟨hk1, by simpa [CRTBox.axes] using hk2, hPure⟩

/-- **纯零点 ⇒ marked（r 轴）**。 -/
theorem pure_marked_axis175 (hr : r.Prime) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2) {v : ZMod (r ^ 2)}
    (hord : addOrderOf v = r ^ k)
    (hzero : fourier (P.image embedH70) (embedH70 (0, v)) = 0) :
    k ∈ sel65 (P.image embedH70) 1 := by
  haveI : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  have hsum : ∑ y ∈ P, ZMod.stdAddChar (y.2 * v) = 0 := by
    rw [← hzero]
    unfold ReverseDirection.fourier
    rw [Finset.sum_image
      (fun a _ b _ h => embedH70_injective h)]
    apply Finset.sum_congr rfl
    intro y _
    simp [embedH70, productChar]
  have hdvd := cyclotomic_dvd_sum_pow_val65 hr hk1 hord hsum
  have hmask : Polynomial.cyclotomic ((CRTBox.axes q r 2 1) ^ k) ℤ
      ∣ PaqBRC.ReverseT1.axisMask (P.image embedH70) 1 := by
    have heq : PaqBRC.ReverseT1.axisMask (P.image embedH70) 1
        = ∑ y ∈ P, (Polynomial.X : Polynomial ℤ) ^ (y.2.val) := by
      unfold PaqBRC.ReverseT1.axisMask
      rw [Finset.sum_image
        (fun a _ b _ h => embedH70_injective h)]
      apply Finset.sum_congr rfl
      intro y _
      rfl
    rw [heq]
    simpa [CRTBox.axes] using hdvd
  have hPure := (PaqBRC.ReverseT1.cyclotomic_dvd_axisMask_iff_pureZero hk1).mp hmask
  exact mem_sel65.mpr ⟨hk1, by simpa [CRTBox.axes] using hk2, hPure⟩

/-- **both-unmarked 混合零点不可能**（70A1
`no_both_unmarked70` 本体消费）：投影 CM、两分量阶
`q^i r^j` 皆 unmarked 的 Fourier 零点不存在。 -/
theorem mixed_zero_false75 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hCM : CM65 (P.image embedH70))
    {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) (hj1 : 1 ≤ j)
    (hj2 : j ≤ 2) (hiS : i ∉ sel65 (P.image embedH70) 0)
    (hjS : j ∉ sel65 (P.image embedH70) 1)
    {ξ : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (hord0 : addOrderOf ξ.1 = q ^ i)
    (hord1 : addOrderOf ξ.2 = r ^ j)
    (hzero : fourier (P.image embedH70) (embedH70 ξ) = 0) :
    False := by
  have h2 : (2 : ℕ).Prime := by norm_num
  exact no_both_unmarked70 hq hr h2 hqr hq2 hr2
    hCM hi1 hi2 hj1 hj2 hiS hjS
    ⟨embedH70 ξ, hord0, hord1, hzero⟩

end ProjData


/-! ## §1 actual bridge：binary tag 附着 + actual orthogonality -/

section ActualBridge

/-- 投影单射 ⇒ binary tag 附着函数（投影点唯一原像的
第三坐标；投影外取 0）。 -/
noncomputable def tagOf75 {S : Finset (Red q r 2)}
    (_hinj : Set.InjOn (fun x : Red q r 2 => (x.1, x.2.1)) S) :
    ZMod (q ^ 2) × ZMod (r ^ 2) → ZMod 2 :=
  fun h => if hh : ∃ x ∈ S, (x.1, x.2.1) = h
    then (Classical.choose hh).2.2 else 0

theorem tagOf75_apply {S : Finset (Red q r 2)}
    (hinj : Set.InjOn (fun x : Red q r 2 => (x.1, x.2.1)) S)
    {x : Red q r 2} (hx : x ∈ S) :
    tagOf75 hinj (x.1, x.2.1) = x.2.2 := by
  unfold tagOf75
  rw [dif_pos ⟨x, hx, rfl⟩]
  obtain ⟨hx', hproj⟩ :=
    Classical.choose_spec (show ∃ y ∈ S, (y.1, y.2.1) = (x.1, x.2.1)
      from ⟨x, hx, rfl⟩)
  have hEq : Classical.choose (show ∃ y ∈ S,
        (y.1, y.2.1) = (x.1, x.2.1) from ⟨x, hx, rfl⟩) = x :=
    hinj (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hx) hproj
  rw [hEq]

theorem injOn_projH_of_card75 {S : Finset (Red q r 2)}
    (hcard : (projH S).card = S.card) :
    Set.InjOn (fun x : Red q r 2 => (x.1, x.2.1)) S :=
  Finset.card_image_iff.mp hcard

/-- **actual orthogonality（投影形）**：真谱对 + 两岸
投影单射 ⇒ 同 binary tag 的投影两点差是另一岸投影的
Fourier 零点（两方向；`IsSpectralPair.symm` +
`isSpectralPair_iff_fourier` 本体）。 -/
theorem horth_of_spectral75 {S Y : Finset (Red q r 2)}
    (hspec : IsSpectralPair S Y)
    (hinjS : Set.InjOn (fun x : Red q r 2 => (x.1, x.2.1)) S)
    (hinjY : Set.InjOn (fun x : Red q r 2 => (x.1, x.2.1)) Y) :
    (∀ a ∈ projH S, ∀ a' ∈ projH S, a ≠ a' →
      tagOf75 hinjS a = tagOf75 hinjS a' →
      fourier ((projH Y).image embedH70) (embedH70 (a' - a)) = 0)
    ∧ (∀ a ∈ projH Y, ∀ a' ∈ projH Y, a ≠ a' →
      tagOf75 hinjY a = tagOf75 hinjY a' →
      fourier ((projH S).image embedH70) (embedH70 (a' - a)) = 0) := by
  have key : ∀ {A B : Finset (Red q r 2)},
      IsSpectralPair B A →
      (hinjA : Set.InjOn (fun x : Red q r 2 => (x.1, x.2.1)) A) →
      Set.InjOn (fun x : Red q r 2 => (x.1, x.2.1)) B →
      ∀ a ∈ projH A, ∀ a' ∈ projH A, a ≠ a' →
      tagOf75 hinjA a = tagOf75 hinjA a' →
      fourier ((projH B).image embedH70) (embedH70 (a' - a)) = 0 := by
    intro A B hspecBA hinjA hinjB a ha a' ha' hne htag
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp ha'
    have hxne : x ≠ x' := fun h => hne (by rw [h])
    have htag' : x.2.2 = x'.2.2 := by
      rw [tagOf75_apply hinjA hx, tagOf75_apply hinjA hx'] at htag
      exact htag
    have hfour : fourier B (x' - x) = 0 :=
      (isSpectralPair_iff_fourier.mp hspecBA).2 x hx x' hx' hxne
    rw [← hfour]
    unfold ReverseDirection.fourier
    rw [Finset.sum_image (fun u _ v _ h => embedH70_injective h)]
    unfold projH
    rw [Finset.sum_image (fun u hu v hv h =>
      hinjB (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) h)]
    apply Finset.sum_congr rfl
    intro y _
    simp [embedH70, productChar, ← htag']
  exact ⟨key hspec.symm hinjS hinjY, key hspec hinjY hinjS⟩

/-- 三点 binary tag 鸽巢。 -/
theorem exists_pair_tag75 {ι : Type*} (τ : ι → ZMod 2)
    (x0 x1 x2 : ι) :
    τ x0 = τ x1 ∨ τ x0 = τ x2 ∨ τ x1 = τ x2 := by
  have h : ∀ a b c : ZMod 2, a = b ∨ a = c ∨ b = c := by decide
  exact h _ _ _

end ActualBridge

/-! ## §2 both LOW（纸稿 §3） -/

/-- **both-mismatch both LOW 排除**（纸稿 §3）：
`q r` 奇不同素数、`S Y` 真谱对、`|S| = |Y| = qr`、
`projH` 基数 `qr`、两岸投影 CM、两岸标记皆
`{1}`（LOW）⇒ 矛盾。三元组 `(0,0),(1,1),(2,2)`
鸽巢同 tag ⇒ primitive `q²r²` both-unmarked 零点。 -/
theorem bothLow75 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {S Y : Finset (Red q r 2)} (hspec : IsSpectralPair S Y)
    (hScard : S.card = q * r) (hYcard : Y.card = q * r)
    (hprojS : (projH S).card = q * r)
    (hprojY : (projH Y).card = q * r)
    (hCMS : CM65 ((projH S).image embedH70))
    (hCMY : CM65 ((projH Y).image embedH70))
    (hselS0 : sel65 ((projH S).image embedH70) 0 = {1})
    (hselS1 : sel65 ((projH S).image embedH70) 1 = {1})
    (hselY0 : sel65 ((projH Y).image embedH70) 0 = {1})
    (hselY1 : sel65 ((projH Y).image embedH70) 1 = {1}) :
    False := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le; omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le; omega
  have hinjS := injOn_projH_of_card75 (by rw [hprojS, hScard])
  have hinjY := injOn_projH_of_card75 (by rw [hprojY, hYcard])
  obtain ⟨horthS, -⟩ := horth_of_spectral75 hspec hinjS hinjY
  obtain ⟨pt, hptmem, hpt0, hpt1, -⟩ :=
    exists_pt75 hq hr hCMS hselS0 hselS1
  -- 同 tag 且两轴 LOW digit 皆不同 ⇒ both-unmarked 零点
  have key : ∀ a ∈ projH S, ∀ a' ∈ projH S,
      digitAt65 1 a.1 ≠ digitAt65 1 a'.1 →
      digitAt65 1 a.2 ≠ digitAt65 1 a'.2 →
      tagOf75 hinjS a = tagOf75 hinjS a' → False := by
    intro a ha a' ha' hd0 hd1 htag
    have hne : a ≠ a' := fun h => hd0 (by rw [h])
    exact mixed_zero_false75 hq hr hq2 hr2 hqr hCMY
      (i := 2) (j := 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [hselY0]; simp) (by rw [hselY1]; simp)
      (order_eq_sq_of_digit1_ne75 hq hd0)
      (order_eq_sq_of_digit1_ne75 hr hd1)
      (horthS a ha a' ha' hne htag)
  set x0 := pt ⟨0, by omega⟩ ⟨0, by omega⟩ with hx0
  set x1 := pt ⟨1, by omega⟩ ⟨1, by omega⟩ with hx1
  set x2 := pt ⟨2, by omega⟩ ⟨2, by omega⟩ with hx2
  have hd : ∀ a ∈ projH S, ∀ a' ∈ projH S, a = x0 ∨ a = x1 ∨ a = x2 →
      a' = x0 ∨ a' = x1 ∨ a' = x2 → a ≠ a' →
      digitAt65 1 a.1 ≠ digitAt65 1 a'.1
      ∧ digitAt65 1 a.2 ≠ digitAt65 1 a'.2 := by
    intro a _ a' _ ha ha' hne
    rcases ha with rfl | rfl | rfl <;>
      rcases ha' with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | (refine ⟨?_, ?_⟩ <;> simp [hx0, hx1, hx2, hpt0, hpt1])
  rcases exists_pair_tag75 (tagOf75 hinjS) x0 x1 x2 with
    htag | htag | htag
  · have hne : x0 ≠ x1 := by
      intro h
      have := congrArg (fun z => digitAt65 1 z.1) h
      rw [hx0, hx1, hpt0, hpt0] at this
      simp at this
    obtain ⟨hd0, hd1⟩ := hd x0 (hptmem _ _) x1 (hptmem _ _)
      (Or.inl rfl) (Or.inr (Or.inl rfl)) hne
    exact key x0 (hptmem _ _) x1 (hptmem _ _) hd0 hd1 htag
  · have hne : x0 ≠ x2 := by
      intro h
      have := congrArg (fun z => digitAt65 1 z.1) h
      rw [hx0, hx2, hpt0, hpt0] at this
      simp at this
    obtain ⟨hd0, hd1⟩ := hd x0 (hptmem _ _) x2 (hptmem _ _)
      (Or.inl rfl) (Or.inr (Or.inr rfl)) hne
    exact key x0 (hptmem _ _) x2 (hptmem _ _) hd0 hd1 htag
  · have hne : x1 ≠ x2 := by
      intro h
      have := congrArg (fun z => digitAt65 1 z.1) h
      rw [hx1, hx2, hpt0, hpt0] at this
      simp at this
    obtain ⟨hd0, hd1⟩ := hd x1 (hptmem _ _) x2 (hptmem _ _)
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hne
    exact key x1 (hptmem _ _) x2 (hptmem _ _) hd0 hd1 htag

/-! ## §3 both TOP（纸稿 §4） -/

/-- **both-mismatch both TOP 排除**（纸稿 §4）：
假设同 `bothLow75` 但两岸标记皆 `{2}`（TOP）。
lower offset 独立性 ⇒ 至少一常数 ⇒ 纯 order 素数
unmarked 零点矛盾。 -/
theorem bothTop75 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {S Y : Finset (Red q r 2)} (hspec : IsSpectralPair S Y)
    (hScard : S.card = q * r) (hYcard : Y.card = q * r)
    (hprojS : (projH S).card = q * r)
    (hprojY : (projH Y).card = q * r)
    (hCMS : CM65 ((projH S).image embedH70))
    (hCMY : CM65 ((projH Y).image embedH70))
    (hselS0 : sel65 ((projH S).image embedH70) 0 = {2})
    (hselS1 : sel65 ((projH S).image embedH70) 1 = {2})
    (hselY0 : sel65 ((projH Y).image embedH70) 0 = {2})
    (hselY1 : sel65 ((projH Y).image embedH70) 1 = {2}) :
    False := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le; omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le; omega
  have hinjS := injOn_projH_of_card75 (by rw [hprojS, hScard])
  have hinjY := injOn_projH_of_card75 (by rw [hprojY, hYcard])
  obtain ⟨horthS, -⟩ := horth_of_spectral75 hspec hinjS hinjY
  obtain ⟨pt, hptmem, hpt0, hpt1, -⟩ :=
    exists_pt75 hq hr hCMS hselS0 hselS1
  -- lower offset 函数
  set A : Fin r → ℕ := fun j =>
    digitAt65 1 (pt ⟨0, by omega⟩ j).1 with hAdef
  set B : Fin q → ℕ := fun i =>
    digitAt65 1 (pt i ⟨0, by omega⟩).2 with hBdef
  have hA : ∀ i j, digitAt65 1 (pt i j).1 = A j := by
    intro i j
    by_cases hEq : pt ⟨0, by omega⟩ j = pt i j
    · rw [← hEq]
    · rcases cover75 hq hr hCMS hselS0 hselS1
          (hptmem _ _) (hptmem _ _) hEq with hord | hord
      · have h := digit1_eq_of_order_eq75 hq (by simpa using hord)
        exact h.symm
      · exfalso
        have h := digit2_ne_of_order_eq75 hr (by simpa using hord)
        apply h
        rw [hpt1, hpt1]
  have hB : ∀ i j, digitAt65 1 (pt i j).2 = B i := by
    intro i j
    by_cases hEq : pt i ⟨0, by omega⟩ = pt i j
    · rw [← hEq]
    · rcases cover75 hq hr hCMS hselS0 hselS1
          (hptmem _ _) (hptmem _ _) hEq with hord | hord
      · exfalso
        have h := digit2_ne_of_order_eq75 hq (by simpa using hord)
        apply h
        rw [hpt0, hpt0]
      · have h := digit1_eq_of_order_eq75 hr (by simpa using hord)
        exact h.symm
  by_cases hBconst : ∀ i, B i = B ⟨0, by omega⟩
  · -- r offset 常数：固定 j=0，变 i，纯 q order q
    have key : ∀ i i' : Fin q, i.val ≠ i'.val →
        tagOf75 hinjS (pt i ⟨0, by omega⟩)
          = tagOf75 hinjS (pt i' ⟨0, by omega⟩) → False := by
      intro i i' hival htag
      set a := pt i ⟨0, by omega⟩ with ha
      set a' := pt i' ⟨0, by omega⟩ with ha'
      have hne : a ≠ a' := by
        intro h
        apply hival
        have := congrArg (fun z => digitAt65 2 z.1) h
        rw [ha, ha', hpt0, hpt0] at this
        exact this
      have hrcoord : a.2 = a'.2 := by
        apply eq_of_digits75 hr
        · rw [ha, ha', hB, hB, hBconst i, hBconst i']
        · rw [ha, ha', hpt1, hpt1]
      have hzero := horthS a (hptmem _ _) a' (hptmem _ _) hne htag
      have hξ : a' - a = ((a' - a).1, 0) := by
        refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
        show a'.2 - a.2 = 0
        rw [hrcoord, sub_self]
      rw [hξ] at hzero
      have hord : addOrderOf (a' - a).1 = q ^ 1 := by
        have h1 : digitAt65 1 a.1 = digitAt65 1 a'.1 := by
          rw [ha, ha', hA, hA]
        have hne1 : a.1 ≠ a'.1 := by
          intro h
          apply hival
          have := congrArg (digitAt65 2) h
          rw [ha, ha', hpt0, hpt0] at this
          exact this
        have h := order_eq_of_digit1_eq75 hq hne1 h1
        simpa using h
      have hmark := pure_marked_axis075 hq (k := 1)
        (by norm_num) (by norm_num) hord hzero
      rw [hselY0] at hmark
      simp at hmark
    rcases exists_pair_tag75 (tagOf75 hinjS)
        (pt ⟨0, by omega⟩ ⟨0, by omega⟩)
        (pt ⟨1, by omega⟩ ⟨0, by omega⟩)
        (pt ⟨2, by omega⟩ ⟨0, by omega⟩) with
      htag | htag | htag
    · exact key ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) htag
    · exact key ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) htag
    · exact key ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) htag
  · by_cases hAconst : ∀ j, A j = A ⟨0, by omega⟩
    · -- q offset 常数：固定 i=0，变 j，纯 r order r
      have key : ∀ j j' : Fin r, j.val ≠ j'.val →
          tagOf75 hinjS (pt ⟨0, by omega⟩ j)
            = tagOf75 hinjS (pt ⟨0, by omega⟩ j') → False := by
        intro j j' hjval htag
        set a := pt ⟨0, by omega⟩ j with ha
        set a' := pt ⟨0, by omega⟩ j' with ha'
        have hne : a ≠ a' := by
          intro h
          apply hjval
          have := congrArg (fun z => digitAt65 2 z.2) h
          rw [ha, ha', hpt1, hpt1] at this
          exact this
        have hqcoord : a.1 = a'.1 := by
          apply eq_of_digits75 hq
          · rw [ha, ha', hA, hA, hAconst j, hAconst j']
          · rw [ha, ha', hpt0, hpt0]
        have hzero := horthS a (hptmem _ _) a' (hptmem _ _) hne htag
        have hξ : a' - a = (0, (a' - a).2) := by
          refine Prod.ext_iff.mpr ⟨?_, rfl⟩
          show a'.1 - a.1 = 0
          rw [hqcoord, sub_self]
        rw [hξ] at hzero
        have hord : addOrderOf (a' - a).2 = r ^ 1 := by
          have h1 : digitAt65 1 a.2 = digitAt65 1 a'.2 := by
            rw [ha, ha', hB, hB]
          have hne1 : a.2 ≠ a'.2 := by
            intro h
            apply hjval
            have := congrArg (digitAt65 2) h
            rw [ha, ha', hpt1, hpt1] at this
            exact this
          have h := order_eq_of_digit1_eq75 hr hne1 h1
          simpa using h
        have hmark := pure_marked_axis175 hr (k := 1)
          (by norm_num) (by norm_num) hord hzero
        rw [hselY1] at hmark
        simp at hmark
      rcases exists_pair_tag75 (tagOf75 hinjS)
          (pt ⟨0, by omega⟩ ⟨0, by omega⟩)
          (pt ⟨0, by omega⟩ ⟨1, by omega⟩)
          (pt ⟨0, by omega⟩ ⟨2, by omega⟩) with
        htag | htag | htag
      · exact key ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) htag
      · exact key ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) htag
      · exact key ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) htag
    · -- 两 offset 皆非常数：cover 直接矛盾
      push Not at hBconst hAconst
      obtain ⟨i, hiB⟩ := hBconst
      obtain ⟨j, hjA⟩ := hAconst
      set a := pt ⟨0, by omega⟩ ⟨0, by omega⟩ with ha
      set a' := pt i j with ha'
      have hd0 : digitAt65 1 a.1 ≠ digitAt65 1 a'.1 := by
        rw [ha, ha', hA, hA]
        exact fun h => hjA h.symm
      have hd1 : digitAt65 1 a.2 ≠ digitAt65 1 a'.2 := by
        rw [ha, ha', hB, hB]
        exact fun h => hiB h.symm
      have hne : a ≠ a' := fun h => hd0 (by rw [h])
      have hmem : a ∈ projH S := by rw [ha]; exact hptmem _ _
      have hmem' : a' ∈ projH S := by rw [ha']; exact hptmem _ _
      rcases cover75 hq hr hCMS hselS0 hselS1
          hmem hmem' hne with hord | hord
      · exact hd0 (digit1_eq_of_order_eq75 hq (by simpa using hord))
      · exact hd1 (digit1_eq_of_order_eq75 hr (by simpa using hord))


/-! ## §4 mixed（纸稿 §5）：核心引理 + 两形 wrapper -/

section MixedCore

variable {s t : ℕ} [NeZero s] [NeZero t]

theorem digit1_ne_of_order_eq_sq75 (hs : s.Prime)
    {x x' : ZMod (s ^ 2)}
    (hord : addOrderOf (x' - x) = s ^ 2) :
    digitAt65 1 x ≠ digitAt65 1 x' := by
  intro h1
  have hdvd : s ∣ (x' - x).val := (dvd_val_sub_iff75 hs x x').mpr h1
  have hsmul : s • (x' - x) = 0 := (smul_eq_zero_iff75 hs _).mpr hdvd
  have hdvdord : addOrderOf (x' - x) ∣ s :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsmul
  rw [hord] at hdvdord
  have hle := Nat.le_of_dvd hs.pos hdvdord
  nlinarith [hs.two_le]

theorem eq_digitCast75 (hs : s.Prime) (x : ZMod (s ^ 2)) :
    x = (digitAt65 1 x : ZMod (s ^ 2))
      + s * (digitAt65 2 x : ZMod (s ^ 2)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, val_decomp75 hs x]
  push_cast
  ring

/-- **mixed 核心**（纸稿 §5，`s` LOW / `t` TOP）：
假设皆 actual 数据的显式形——两岸 pt 图（selected
digit 双射）、cover（CM 首差）、tag 正交、纯 unmarked
零点不存在（标记定义）。固定 `i` 变 `j` 鸽巢得
`(s,t)` primitive 零点，相对分圆刚性迫使 `g_Y` 常数，
再纯 `s²` unmarked 矛盾。 -/
theorem mixed_core75 (hs : s.Prime) (ht : t.Prime)
    (hs2 : s ≠ 2) (ht2 : t ≠ 2) (hst : s ≠ t)
    {PS PY : Finset (ZMod (s ^ 2) × ZMod (t ^ 2))}
    {τS τY : ZMod (s ^ 2) × ZMod (t ^ 2) → ZMod 2}
    {ptS : Fin s → Fin t → ZMod (s ^ 2) × ZMod (t ^ 2)}
    {ptY : Fin s → Fin t → ZMod (s ^ 2) × ZMod (t ^ 2)}
    (hptS_mem : ∀ i j, ptS i j ∈ PS)
    (hptS0 : ∀ i j, digitAt65 1 (ptS i j).1 = i.val)
    (hptS1 : ∀ i j, digitAt65 2 (ptS i j).2 = j.val)
    (hptY_mem : ∀ i j, ptY i j ∈ PY)
    (hptY0 : ∀ i j, digitAt65 1 (ptY i j).1 = i.val)
    (hptY1 : ∀ i j, digitAt65 2 (ptY i j).2 = j.val)
    (hptY_surj : ∀ y ∈ PY, ∃ i j, ptY i j = y)
    (hcoverS : ∀ x ∈ PS, ∀ x' ∈ PS, x ≠ x' →
      addOrderOf (x'.1 - x.1) = s ^ 2
        ∨ addOrderOf (x'.2 - x.2) = t)
    (hcoverY : ∀ x ∈ PY, ∀ x' ∈ PY, x ≠ x' →
      addOrderOf (x'.1 - x.1) = s ^ 2
        ∨ addOrderOf (x'.2 - x.2) = t)
    (horthS : ∀ a ∈ PS, ∀ a' ∈ PS, a ≠ a' → τS a = τS a' →
      fourier (PY.image embedH70) (embedH70 (a' - a)) = 0)
    (horthY : ∀ a ∈ PY, ∀ a' ∈ PY, a ≠ a' → τY a = τY a' →
      fourier (PS.image embedH70) (embedH70 (a' - a)) = 0)
    (hpureY : ∀ v : ZMod (t ^ 2), addOrderOf v = t →
      fourier (PY.image embedH70) (embedH70 (0, v)) ≠ 0)
    (hpureS : ∀ u : ZMod (s ^ 2), addOrderOf u = s ^ 2 →
      fourier (PS.image embedH70) (embedH70 (u, 0)) ≠ 0) :
    False := by
  have hs3 : 3 ≤ s := by
    have := hs.two_le; omega
  have ht3 : 3 ≤ t := by
    have := ht.two_le; omega
  -- lower offset 独立性（两岸）
  set gS : Fin s → ℕ := fun i =>
    digitAt65 1 (ptS i ⟨0, by omega⟩).2 with hgSdef
  set gY : Fin s → ℕ := fun i =>
    digitAt65 1 (ptY i ⟨0, by omega⟩).2 with hgYdef
  have hgS : ∀ i j, digitAt65 1 (ptS i j).2 = gS i := by
    intro i j
    by_cases hEq : ptS i ⟨0, by omega⟩ = ptS i j
    · rw [← hEq]
    · rcases hcoverS _ (hptS_mem _ _) _ (hptS_mem _ _) hEq with
        hord | hord
      · exfalso
        have h := digit1_ne_of_order_eq_sq75 hs hord
        apply h
        rw [hptS0, hptS0]
      · exact (digit1_eq_of_order_eq75 ht hord).symm
  have hgY : ∀ i j, digitAt65 1 (ptY i j).2 = gY i := by
    intro i j
    by_cases hEq : ptY i ⟨0, by omega⟩ = ptY i j
    · rw [← hEq]
    · rcases hcoverY _ (hptY_mem _ _) _ (hptY_mem _ _) hEq with
        hord | hord
      · exfalso
        have h := digit1_ne_of_order_eq_sq75 hs hord
        apply h
        rw [hptY0, hptY0]
      · exact (digit1_eq_of_order_eq75 ht hord).symm
  -- 固定 i=0 变 j 鸽巢 ⇒ (s,t) primitive 零点
  obtain ⟨ξ, hξ0, hξ1, hzero⟩ :
      ∃ ξ : ZMod (s ^ 2) × ZMod (t ^ 2),
        addOrderOf ξ.1 = s ∧ addOrderOf ξ.2 = t
        ∧ fourier (PY.image embedH70) (embedH70 ξ) = 0 := by
    have key : ∀ j j' : Fin t, j.val ≠ j'.val →
        τS (ptS ⟨0, by omega⟩ j) = τS (ptS ⟨0, by omega⟩ j') →
        ∃ ξ : ZMod (s ^ 2) × ZMod (t ^ 2),
          addOrderOf ξ.1 = s ∧ addOrderOf ξ.2 = t
          ∧ fourier (PY.image embedH70) (embedH70 ξ) = 0 := by
      intro j j' hjval htag
      set a := ptS ⟨0, by omega⟩ j with ha
      set a' := ptS ⟨0, by omega⟩ j' with ha'
      have hne : a ≠ a' := by
        intro h
        apply hjval
        have := congrArg (fun z => digitAt65 2 z.2) h
        rw [ha, ha', hptS1, hptS1] at this
        exact this
      have hord1 : addOrderOf (a' - a).2 = t := by
        have h1 : digitAt65 1 a.2 = digitAt65 1 a'.2 := by
          rw [ha, ha', hgS, hgS]
        have hne1 : a.2 ≠ a'.2 := by
          intro h
          apply hjval
          have := congrArg (digitAt65 2) h
          rw [ha, ha', hptS1, hptS1] at this
          exact this
        exact order_eq_of_digit1_eq75 ht hne1 h1
      have hzero := horthS a (hptS_mem _ _) a' (hptS_mem _ _)
        hne htag
      by_cases hqeq : a.1 = a'.1
      · exfalso
        have hξ : a' - a = (0, (a' - a).2) := by
          refine Prod.ext_iff.mpr ⟨?_, rfl⟩
          show a'.1 - a.1 = 0
          rw [hqeq, sub_self]
        rw [hξ] at hzero
        exact hpureY _ hord1 hzero
      · refine ⟨a' - a, ?_, hord1, hzero⟩
        have h1 : digitAt65 1 a.1 = digitAt65 1 a'.1 := by
          rw [ha, ha', hptS0, hptS0]
        exact order_eq_of_digit1_eq75 hs hqeq h1
    rcases exists_pair_tag75 τS
        (ptS ⟨0, by omega⟩ ⟨0, by omega⟩)
        (ptS ⟨0, by omega⟩ ⟨1, by omega⟩)
        (ptS ⟨0, by omega⟩ ⟨2, by omega⟩) with
      htag | htag | htag
    · exact key ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) htag
    · exact key ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) htag
    · exact key ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) htag
  -- 投影图求值：r · Σ_i η^(gY i) ζ^i = 0
  set ζ : ℂ := ZMod.stdAddChar ξ.1 with hζdef
  set η : ℂ := ZMod.stdAddChar ξ.2 with hηdef
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  haveI : NeZero (t ^ 2) := ⟨pow_ne_zero 2 ht.ne_zero⟩
  have hζ : IsPrimitiveRoot ζ s := by
    have h := PaqBRC.SupportTiling.stdAddChar_isPrimitiveRoot_addOrder ξ.1
    rw [hξ0] at h
    exact h
  have hη : IsPrimitiveRoot η t := by
    have h := PaqBRC.SupportTiling.stdAddChar_isPrimitiveRoot_addOrder ξ.2
    rw [hξ1] at h
    exact h
  have hsξ : (s : ZMod (s ^ 2)) * ξ.1 = 0 := by
    have h : s • ξ.1 = 0 := by
      have h' := addOrderOf_nsmul_eq_zero ξ.1
      rw [hξ0] at h'
      exact h'
    rwa [nsmul_eq_mul] at h
  have htξ : (t : ZMod (t ^ 2)) * ξ.2 = 0 := by
    have h : t • ξ.2 = 0 := by
      have h' := addOrderOf_nsmul_eq_zero ξ.2
      rw [hξ1] at h'
      exact h'
    rwa [nsmul_eq_mul] at h
  have hterm : ∀ i : Fin s, ∀ j : Fin t,
      productChar (embedH70 (ptY i j)) (embedH70 ξ)
        = ζ ^ i.val * η ^ (gY i) := by
    intro i j
    have h1 : (ptY i j).1 * ξ.1 = i.val • ξ.1 := by
      have hdecomp := eq_digitCast75 hs (ptY i j).1
      rw [hptY0] at hdecomp
      calc (ptY i j).1 * ξ.1
          = (i.val : ZMod (s ^ 2)) * ξ.1
            + (digitAt65 2 (ptY i j).1 : ZMod (s ^ 2))
              * ((s : ZMod (s ^ 2)) * ξ.1) := by
            nth_rewrite 1 [hdecomp]; ring
        _ = i.val • ξ.1 := by
            rw [hsξ, mul_zero, add_zero, nsmul_eq_mul]
    have h2 : (ptY i j).2 * ξ.2 = (gY i) • ξ.2 := by
      have hdecomp := eq_digitCast75 ht (ptY i j).2
      rw [hgY, hptY1] at hdecomp
      calc (ptY i j).2 * ξ.2
          = (gY i : ZMod (t ^ 2)) * ξ.2
            + (j.val : ZMod (t ^ 2))
              * ((t : ZMod (t ^ 2)) * ξ.2) := by
            rw [hdecomp]; ring
        _ = (gY i) • ξ.2 := by
            rw [htξ, mul_zero, add_zero, nsmul_eq_mul]
    simp only [embedH70, productChar]
    rw [h1, h2, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow]
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one,
      hζdef, hηdef]
  have hPYeq : PY = Finset.univ.image
      (fun p : Fin s × Fin t => ptY p.1 p.2) := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, j, hij⟩ := hptY_surj y hy
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, hij⟩
    · intro hy
      obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hy
      exact hptY_mem i j
  have hsum : ∑ i : Fin s, η ^ (gY i) * ζ ^ i.val = 0 := by
    have hsum0 : ∑ i : Fin s, ∑ j : Fin t,
        ζ ^ i.val * η ^ (gY i) = 0 := by
      rw [← hzero]
      unfold ReverseDirection.fourier
      rw [Finset.sum_image (fun u _ v _ h => embedH70_injective h),
        hPYeq,
        Finset.sum_image (fun p _ p' _ h => by
          have h1 : p.1.val = p'.1.val := by
            have := congrArg (fun z => digitAt65 1 z.1) h
            rwa [hptY0, hptY0] at this
          have h2 : p.2.val = p'.2.val := by
            have := congrArg (fun z => digitAt65 2 z.2) h
            rwa [hptY1, hptY1] at this
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)),
        ← Finset.univ_product_univ, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact (hterm i j).symm
    have hfactor : (∑ i : Fin s, ∑ j : Fin t,
          ζ ^ i.val * η ^ (gY i))
        = t • ∑ i : Fin s, ζ ^ i.val * η ^ (gY i) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hfactor] at hsum0
    have ht0 : (t : ℂ) ≠ 0 := by
      exact_mod_cast ht.pos.ne'
    have hsum1 : ∑ i : Fin s, ζ ^ i.val * η ^ (gY i) = 0 := by
      have h := hsum0
      rw [nsmul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left ht0
    rw [← hsum1]
    apply Finset.sum_congr rfl
    intro i _
    ring
  -- 相对分圆刚性 ⇒ gY 常数
  set c : Fin s → IntermediateField.adjoin ℚ {η} := fun i =>
    (IntermediateField.AdjoinSimple.gen ℚ η) ^ (gY i) with hcdef
  have hcoe : ∀ i : Fin s, (c i : ℂ) = η ^ (gY i) := by
    intro i
    rw [hcdef]
    simp only [IntermediateField.AdjoinSimple.coe_gen]
    push_cast
    rfl
  have hall := FugledeAudit.coprime_prime_coefficient_rigidity
    s t hs ((Nat.coprime_primes hs ht).mpr hst) ζ η hζ hη c
    (by
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcoe i, mul_comm])
  have hgYconst : ∀ i : Fin s, gY i = gY ⟨0, by omega⟩ := by
    intro i
    have hceq : η ^ (gY i) = η ^ (gY ⟨0, by omega⟩) := by
      have h := hall i ⟨0, by omega⟩
      have h' := congrArg Subtype.val h
      rw [hcoe i, hcoe ⟨0, by omega⟩] at h'
      exact h'
    exact hη.pow_inj (digitAt_lt75 ht 1 _)
      (digitAt_lt75 ht 1 _) hceq
  -- 固定 j=0 变 i 鸽巢 ⇒ 纯 s² unmarked 矛盾
  have key : ∀ i i' : Fin s, i.val ≠ i'.val →
      τY (ptY i ⟨0, by omega⟩) = τY (ptY i' ⟨0, by omega⟩) →
      False := by
    intro i i' hival htag
    set a := ptY i ⟨0, by omega⟩ with ha
    set a' := ptY i' ⟨0, by omega⟩ with ha'
    have hne : a ≠ a' := by
      intro h
      apply hival
      have := congrArg (fun z => digitAt65 1 z.1) h
      rw [ha, ha', hptY0, hptY0] at this
      exact this
    have hrcoord : a.2 = a'.2 := by
      apply eq_of_digits75 ht
      · rw [ha, ha', hgY, hgY, hgYconst i, hgYconst i']
      · rw [ha, ha', hptY1, hptY1]
    have hzero := horthY a (hptY_mem _ _) a' (hptY_mem _ _)
      hne htag
    have hξ : a' - a = ((a' - a).1, 0) := by
      refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
      show a'.2 - a.2 = 0
      rw [hrcoord, sub_self]
    rw [hξ] at hzero
    have hord : addOrderOf (a' - a).1 = s ^ 2 := by
      apply order_eq_sq_of_digit1_ne75 hs
      rw [ha, ha', hptY0, hptY0]
      exact hival
    exact hpureS _ hord hzero
  rcases exists_pair_tag75 τY
      (ptY ⟨0, by omega⟩ ⟨0, by omega⟩)
      (ptY ⟨1, by omega⟩ ⟨0, by omega⟩)
      (ptY ⟨2, by omega⟩ ⟨0, by omega⟩) with
    htag | htag | htag
  · exact key ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) htag
  · exact key ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) htag
  · exact key ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) htag

end MixedCore

/-- swap 搬运 Fourier 和（mixed 对称形用）。 -/
theorem fourier_swap75
    {P : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (ξ : ZMod (r ^ 2) × ZMod (q ^ 2)) :
    fourier ((P.image Prod.swap).image
        (embedH70 (q := r) (r := q))) (embedH70 ξ)
      = fourier (P.image (embedH70 (q := q) (r := r)))
        (embedH70 ξ.swap) := by
  unfold ReverseDirection.fourier
  rw [Finset.sum_image (fun u _ v _ h => embedH70_injective h),
    Finset.sum_image (fun u _ v _ h => Prod.swap_inj.mp h),
    Finset.sum_image (fun u _ v _ h => embedH70_injective h)]
  apply Finset.sum_congr rfl
  intro y _
  simp [embedH70, productChar, Prod.swap]
  ring

/-- **both-mismatch mixed 排除**（纸稿 §5）：
假设同 `bothLow75` 但两岸标记皆 `q` 轴 `{1}`、
`r` 轴 `{2}`。 -/
theorem mixed75 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {S Y : Finset (Red q r 2)} (hspec : IsSpectralPair S Y)
    (hScard : S.card = q * r) (hYcard : Y.card = q * r)
    (hprojS : (projH S).card = q * r)
    (hprojY : (projH Y).card = q * r)
    (hCMS : CM65 ((projH S).image embedH70))
    (hCMY : CM65 ((projH Y).image embedH70))
    (hselS0 : sel65 ((projH S).image embedH70) 0 = {1})
    (hselS1 : sel65 ((projH S).image embedH70) 1 = {2})
    (hselY0 : sel65 ((projH Y).image embedH70) 0 = {1})
    (hselY1 : sel65 ((projH Y).image embedH70) 1 = {2}) :
    False := by
  have hinjS := injOn_projH_of_card75 (by rw [hprojS, hScard])
  have hinjY := injOn_projH_of_card75 (by rw [hprojY, hYcard])
  obtain ⟨horthS, horthY⟩ := horth_of_spectral75 hspec hinjS hinjY
  obtain ⟨ptS, hptS_mem, hptS0, hptS1, -⟩ :=
    exists_pt75 hq hr hCMS hselS0 hselS1
  obtain ⟨ptY, hptY_mem, hptY0, hptY1, hptY_surj⟩ :=
    exists_pt75 hq hr hCMY hselY0 hselY1
  exact mixed_core75 hq hr hq2 hr2 hqr
    hptS_mem hptS0 hptS1 hptY_mem hptY0 hptY1 hptY_surj
    (fun x hx x' hx' hne => by
      simpa using cover75 hq hr hCMS hselS0 hselS1 hx hx' hne)
    (fun x hx x' hx' hne => by
      simpa using cover75 hq hr hCMY hselY0 hselY1 hx hx' hne)
    horthS horthY
    (fun v hv hzero => by
      have hmark := pure_marked_axis175 hr (k := 1)
        (by norm_num) (by norm_num) (by simpa using hv) hzero
      rw [hselY1] at hmark
      simp at hmark)
    (fun u hu hzero => by
      have hmark := pure_marked_axis075 hq (k := 2)
        (by norm_num) (by norm_num) hu hzero
      rw [hselS0] at hmark
      simp at hmark)

/-- **both-mismatch mixed 对称形排除**（纸稿 §5 对称）：
两岸标记皆 `q` 轴 `{2}`、`r` 轴 `{1}`，经 swap 数据
搬运复用 `mixed_core75`。 -/
theorem mixedSwap75 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {S Y : Finset (Red q r 2)} (hspec : IsSpectralPair S Y)
    (hScard : S.card = q * r) (hYcard : Y.card = q * r)
    (hprojS : (projH S).card = q * r)
    (hprojY : (projH Y).card = q * r)
    (hCMS : CM65 ((projH S).image embedH70))
    (hCMY : CM65 ((projH Y).image embedH70))
    (hselS0 : sel65 ((projH S).image embedH70) 0 = {2})
    (hselS1 : sel65 ((projH S).image embedH70) 1 = {1})
    (hselY0 : sel65 ((projH Y).image embedH70) 0 = {2})
    (hselY1 : sel65 ((projH Y).image embedH70) 1 = {1}) :
    False := by
  have hinjS := injOn_projH_of_card75 (by rw [hprojS, hScard])
  have hinjY := injOn_projH_of_card75 (by rw [hprojY, hYcard])
  obtain ⟨horthS, horthY⟩ := horth_of_spectral75 hspec hinjS hinjY
  obtain ⟨ptS, hptS_mem, hptS0, hptS1, -⟩ :=
    exists_pt75 hq hr hCMS hselS0 hselS1
  obtain ⟨ptY, hptY_mem, hptY0, hptY1, hptY_surj⟩ :=
    exists_pt75 hq hr hCMY hselY0 hselY1
  -- swap 数据：s := r（LOW），t := q（TOP）
  refine mixed_core75 (s := r) (t := q) hr hq hr2 hq2
    (Ne.symm hqr)
    (PS := (projH S).image Prod.swap)
    (PY := (projH Y).image Prod.swap)
    (τS := tagOf75 hinjS ∘ Prod.swap)
    (τY := tagOf75 hinjY ∘ Prod.swap)
    (ptS := fun i j => (ptS j i).swap)
    (ptY := fun i j => (ptY j i).swap)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j
    exact Finset.mem_image.mpr ⟨ptS j i, hptS_mem j i, rfl⟩
  · intro i j
    show digitAt65 1 (ptS j i).2 = i.val
    exact hptS1 j i
  · intro i j
    show digitAt65 2 (ptS j i).1 = j.val
    exact hptS0 j i
  · intro i j
    exact Finset.mem_image.mpr ⟨ptY j i, hptY_mem j i, rfl⟩
  · intro i j
    show digitAt65 1 (ptY j i).2 = i.val
    exact hptY1 j i
  · intro i j
    show digitAt65 2 (ptY j i).1 = j.val
    exact hptY0 j i
  · intro y hy
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, j, hij⟩ := hptY_surj y0 hy0
    exact ⟨j, i, by rw [hij]⟩
  · intro x hx x' hx' hne
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨x0', hx0', rfl⟩ := Finset.mem_image.mp hx'
    have hne0 : x0 ≠ x0' :=
      fun h => hne (by rw [h])
    rcases cover75 hq hr hCMS hselS0 hselS1 hx0 hx0' hne0 with
      hord | hord
    · right
      simpa using hord
    · left
      simpa using hord
  · intro x hx x' hx' hne
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨x0', hx0', rfl⟩ := Finset.mem_image.mp hx'
    have hne0 : x0 ≠ x0' :=
      fun h => hne (by rw [h])
    rcases cover75 hq hr hCMY hselY0 hselY1 hx0 hx0' hne0 with
      hord | hord
    · right
      simpa using hord
    · left
      simpa using hord
  · intro a ha a' ha' hne htag
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨a0', ha0', rfl⟩ := Finset.mem_image.mp ha'
    have hne0 : a0 ≠ a0' :=
      fun h => hne (by rw [h])
    have htag0 : tagOf75 hinjS a0 = tagOf75 hinjS a0' := htag
    rw [fourier_swap75]
    have hswap : (a0'.swap - a0.swap).swap = a0' - a0 := by
      apply Prod.ext <;> rfl
    rw [hswap]
    exact horthS a0 ha0 a0' ha0' hne0 htag0
  · intro a ha a' ha' hne htag
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨a0', ha0', rfl⟩ := Finset.mem_image.mp ha'
    have hne0 : a0 ≠ a0' :=
      fun h => hne (by rw [h])
    have htag0 : tagOf75 hinjY a0 = tagOf75 hinjY a0' := htag
    rw [fourier_swap75]
    have hswap : (a0'.swap - a0.swap).swap = a0' - a0 := by
      apply Prod.ext <;> rfl
    rw [hswap]
    exact horthY a0 ha0 a0' ha0' hne0 htag0
  · intro v hv hzero
    rw [fourier_swap75] at hzero
    have hmark := pure_marked_axis075 hq (k := 1)
      (by norm_num) (by norm_num) (by simpa using hv) hzero
    rw [hselY0] at hmark
    simp at hmark
  · intro u hu hzero
    rw [fourier_swap75] at hzero
    have hmark := pure_marked_axis175 hr (k := 2)
      (by norm_num) (by norm_num) hu hzero
    rw [hselS1] at hmark
    simp at hmark


/-! ## §5 回归例与验收

回归例真调用主定理：`q=3, r=5` 时 both LOW 与 mixed
数据包不存在（非 decide 绕过，逐项喂 actual 数据）。

组装 horOdd 所需 A5 输入（残余登记）：本线三形定理
假设即组装接口——协调/A5 须供给：(1) 投影 CM
`CM65 ((projH S).image embedH70)` 与 mate 侧同形；
(2) 两岸标记单点集形（`sel65 · 0/1 = {e}`，且
both-mismatch 时两岸相同；exactly-one-mismatch 排除
与标记存在性归 A5）；(3) `|S|=|Y|=qr` 与
`(projH ·).card = qr`。三形皆排除后 reflected profile
`f = 3 - e` 与 common compD68/OR68 组装归协调/A5。
本线无残余未证项、无新 supply Prop。 -/

theorem example75_bothLow :
    ¬ ∃ S Y : Finset (Red 3 5 2), IsSpectralPair S Y
      ∧ S.card = 3 * 5 ∧ Y.card = 3 * 5
      ∧ (projH S).card = 3 * 5 ∧ (projH Y).card = 3 * 5
      ∧ CM65 ((projH S).image embedH70)
      ∧ CM65 ((projH Y).image embedH70)
      ∧ sel65 ((projH S).image embedH70) 0 = {1}
      ∧ sel65 ((projH S).image embedH70) 1 = {1}
      ∧ sel65 ((projH Y).image embedH70) 0 = {1}
      ∧ sel65 ((projH Y).image embedH70) 1 = {1} := by
  rintro ⟨S, Y, hspec, hScard, hYcard, hprojS, hprojY,
    hCMS, hCMY, hselS0, hselS1, hselY0, hselY1⟩
  exact bothLow75 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hspec hScard hYcard hprojS
    hprojY hCMS hCMY hselS0 hselS1 hselY0 hselY1

theorem example75_mixed :
    ¬ ∃ S Y : Finset (Red 3 5 2), IsSpectralPair S Y
      ∧ S.card = 3 * 5 ∧ Y.card = 3 * 5
      ∧ (projH S).card = 3 * 5 ∧ (projH Y).card = 3 * 5
      ∧ CM65 ((projH S).image embedH70)
      ∧ CM65 ((projH Y).image embedH70)
      ∧ sel65 ((projH S).image embedH70) 0 = {2}
      ∧ sel65 ((projH S).image embedH70) 1 = {1}
      ∧ sel65 ((projH Y).image embedH70) 0 = {2}
      ∧ sel65 ((projH Y).image embedH70) 1 = {1} := by
  rintro ⟨S, Y, hspec, hScard, hYcard, hprojS, hprojY,
    hCMS, hCMY, hselS0, hselS1, hselY0, hselY1⟩
  exact mixedSwap75 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hspec hScard hYcard hprojS
    hprojY hCMS hCMY hselS0 hselS1 hselY0 hselY1

#check @bothLow75
#check @bothTop75
#check @mixed75
#check @mixedSwap75
#check @mixed_core75
#check @horth_of_spectral75
#check @example75_bothLow
#check @example75_mixed

#print axioms bothLow75
#print axioms bothTop75
#print axioms mixed75
#print axioms mixedSwap75
#print axioms mixed_core75
#print axioms example75_bothLow
#print axioms example75_mixed

end PaqBRC.SquareBatch75A6
