module

public import PaqBRC.SquareBatch10B

@[expose] public section

/-!
# 三平方支线第十一批 B 路：二元形状伙伴层级半闭合 + 型式/参数钉死

纸稿：`note-207.md` §B（两素数 reflection）、`note-202.md`
（r-once 结构）。分支图第十批 B 路剩余：单型坏对排除、
非形状 case 不存在性、`Odd/BinaryRemainingCore10` 本体。
已有文件不改，只新建本文件。

## 本批真证（无 sorry / 占位 / 改命题 / 加假设绕过）

1. **二元形状支伙伴层级半闭合（无条件）**：`BinQAt10/BinRAt10`
   中伙伴标记层级恰为未标记层级 `l₀/k₀` 时，坏对被伙伴标记
   本身排除：层级 1 标记迫使伙伴另一轴坐标 mod 素数两两不同
   （素数分圆系数相等 + 点数），层级 2 标记迫使坐标 mod 素数
   全部相同（相对分圆顶位系数相等 + 坐标单射 + 点数）。
   于是两支各只剩伙伴标记层级与未标记层级不同的剩余核心
   `SupportCore22ShapeBinQAt11/BinRAt11`，与 Core10 等价真证。
2. **形状 `(1,1)` 伙伴型式三分**：伙伴例外型式被点数 `qr≠3`
   排除；核心分裂为伙伴标记 `(1,1)/(1,0)/(0,1)` 三个子核心
   （后两支多带固定岸坐标单射），合取与 Core10 等价。
3. **非形状全满伙伴参数钉死**：伙伴一轴纯表全满时经交换岸
   support 点数公式得精确形状方程；由此 `10Bin3/01Bin3`
   全满支迫使奇素数 `=3`，`10Odd/01Odd` 全满支迫使乘子
   `m=r/m=q` 且伙伴另一标记数 `=1`，`11CaseQ/R`、`10Bin4/
   01Bin4` 全满支迫使伙伴另一标记数 `=1`。`Bin2/Bin3`
   型式支伙伴标记数精确化。
4. **Odd/Binary 投影单射数据**：`markCountTRed=0` 的固定岸
   迫使伙伴 `projRed` 单射（同横向坐标比较给 t 纯标记）；
   二元四特殊案（`markT` 双岸为 0）双岸投影单射 + 投影像
   点数精确；奇核心 `markT` 二分数据。

未证本体（不冒充）：形状 `(1,1)` 三子核心坏对排除、
二元支伙伴层级不同剩余核心、非形状 case 不存在性、
`Odd/BinaryRemainingCore10` 本体（note-202 结构 + 207 carry）。

含 2 真调用例：canonical `(2,5)` 六支新形（形状三分 +
二元剩余核心 + 非形状 case）⇒ 完整供给；奇 `(2,5,3)`
Core10 ⇒ 供给 + 投影单射数据；二元 `(3,5)` 五案 ⇒ 供给。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch11B

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch3C
open PaqBRC.SquareBatch4D
open PaqBRC.SquareBatch5B
open PaqBRC.SquareBatch6B
open PaqBRC.SquareBatch7B
open PaqBRC.SquareBatch8B
open PaqBRC.SquareBatch9B
open PaqBRC.SquareBatch10B
open PaqBRC.PrefixRankNorm

variable {q r t s : ℕ} [NeZero q] [NeZero r] [NeZero t] [NeZero s]

/-! ## 0. 坐标剩余类：层级 1 两两不同 / 层级 2 全部相同 -/

/-- 层级 1 纯零点 + 点数 `=r` ⇒ 坐标剩余类两两不同。
计数 `c a` 经素数分圆系数相等全等，和为 `r` 故各 `=1`。 -/
theorem residue_injOn_of_sum_zeta_eq_zero
    (hr : r.Prime) {ι : Type*} {S : Finset ι} {f : ι → ZMod (r ^ 2)}
    (hcard : S.card = r)
    (hz : ∑ i ∈ S, zeta r ^ (f i).val = 0) :
    Set.InjOn (fun i => (f i).val % r) (↑S : Set ι) := by
  classical
  set c : ℕ → ℕ := fun a =>
    (S.filter (fun i => (f i).val % r = a)).card with hc
  have hgroup : ∑ a ∈ range r,
      (ZMod.stdAddChar (1 : ZMod r)) ^ a * (c a : ℂ) = 0 := by
    have h1 : ∀ i ∈ S, zeta r ^ (f i).val =
        (ZMod.stdAddChar (1 : ZMod r)) ^ ((f i).val % r) := by
      intro i _
      have hstd : ZMod.stdAddChar (1 : ZMod r) = zeta r := by
        have h := stdChar_natCast (t := r) 1
        simpa using h
      rw [hstd]
      exact zeta_pow_modEq hr.ne_zero (Nat.mod_modEq (f i).val r).symm
    rw [← hz, sum_congr rfl h1,
      ← sum_fiberwise_of_maps_to (s := S) (t := range r)
        (g := fun i => (f i).val % r)
        (f := fun i => (ZMod.stdAddChar (1 : ZMod r)) ^
          ((f i).val % r))
        (fun i _ => mem_range.mpr (Nat.mod_lt _ hr.pos))]
    apply sum_congr rfl
    intro a _
    symm
    calc ∑ i ∈ S.filter (fun i => (f i).val % r = a),
          (ZMod.stdAddChar (1 : ZMod r)) ^ ((f i).val % r)
        = ∑ _i ∈ S.filter (fun i => (f i).val % r = a),
            (ZMod.stdAddChar (1 : ZMod r)) ^ a :=
          sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
      _ = c a • (ZMod.stdAddChar (1 : ZMod r)) ^ a := by
            rw [Finset.sum_const]
      _ = (ZMod.stdAddChar (1 : ZMod r)) ^ a * (c a : ℂ) := by
            rw [nsmul_eq_mul, mul_comm]
  have hceq : ∀ a < r, ∀ b < r, c a = c b := by
    intro a ha b hb
    have h := PaqBRC.SquareBranches.coeff_eq_of_prime_sum
      (p := r) (H := 1) hr (Nat.coprime_one_right r)
      (fun a => (c a : ℂ))
      (fun a _ => PaqBRC.SquareBranches.natCast_mem_adjoin (c a))
      1 hr.not_dvd_one (by simpa using hgroup) ha hb
    exact_mod_cast h
  have hsumc : ∑ a ∈ range r, c a = r := by
    have h := (Finset.card_eq_sum_card_fiberwise
      (s := S) (t := range r) (f := fun i => (f i).val % r)
      (fun i _ => mem_range.mpr (Nat.mod_lt _ hr.pos))).symm
    rw [hcard] at h
    exact h
  have hc1 : ∀ a < r, c a = 1 := by
    intro a ha
    have hconst : ∑ _a ∈ range r, c a = r := by
      have h : (∑ _a ∈ range r, c a) = ∑ b ∈ range r, c b :=
        sum_congr rfl (fun b hb => hceq a ha b (mem_range.mp hb))
      rw [h, hsumc]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hconst
    have hrpos : 0 < r := hr.pos
    apply Nat.mul_left_cancel hrpos
    rw [mul_one]
    exact hconst
  intro i hi j hj hij
  rw [Finset.mem_coe] at hi hj
  simp only [] at hij
  have ha : (f i).val % r < r := Nat.mod_lt _ hr.pos
  have hcard1 := hc1 _ ha
  rw [hc] at hcard1
  simp only [] at hcard1
  have hi' : i ∈ S.filter (fun x => (f x).val % r = (f i).val % r) :=
    mem_filter.mpr ⟨hi, rfl⟩
  have hj' : j ∈ S.filter (fun x => (f x).val % r = (f i).val % r) :=
    mem_filter.mpr ⟨hj, hij.symm⟩
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hcard1
  rw [ha₀] at hi' hj'
  exact (Finset.eq_of_mem_singleton hi').trans
    (Finset.eq_of_mem_singleton hj').symm

/-- 层级 2 纯零点 + 点数 `=r` + 坐标单射 ⇒ 坐标剩余类全部相同。
相对分圆顶位系数相等：每剩余类中各顶位计数全等，单射使计数
`0/1`，故每类全满或全空；点数 `r` 迫使恰一类全满。 -/
theorem residue_eq_of_sum_zeta_sq_eq_zero
    (hr : r.Prime) {ι : Type*} {S : Finset ι} {f : ι → ZMod (r ^ 2)}
    (hcard : S.card = r) (hinj : Set.InjOn f (↑S : Set ι))
    (hz : ∑ i ∈ S, zeta (r ^ 2) ^ (f i).val = 0) :
    ∀ i ∈ S, ∀ j ∈ S, (f i).val % r = (f j).val % r := by
  classical
  -- 顶位计数全等
  have hcount : ∀ a < r, ∀ b < r, ∀ b' < r,
      (S.filter (fun i => (f i).val = a + r * b)).card =
        (S.filter (fun i => (f i).val = a + r * b')).card := by
    intro a ha b hb b' hb'
    have h := PaqBRC.HeightSeparation.equal_top_digit_coefficients
      (I := S) r 1 1 hr (Nat.coprime_one_right r)
      (zeta (r ^ (1 + 1))) (zeta 1)
      (by simpa using zeta_primitive (pow_ne_zero 2 hr.ne_zero))
      (zeta_primitive one_ne_zero)
      (fun i : S => ⟨(f i.val).val, by
        have := ZMod.val_lt (f i.val)
        simpa using this⟩)
      (fun _ => 1)
      (by
        simp only [OneMemClass.coe_one, one_mul]
        rw [Finset.univ_eq_attach,
          Finset.sum_attach S (fun i => zeta (r ^ (1 + 1)) ^ (f i).val)]
        exact hz)
      a b b' (by simpa using ha) hb hb'
    -- 把子类型求和翻译回计数
    have htr : ∀ b'' : ℕ,
        (∑ i : S, if (f i.val).val = a + r ^ 1 * b'' then
            (1 : IntermediateField.adjoin ℚ ({zeta 1} : Set ℂ)) else 0) =
          ((S.filter (fun i => (f i).val = a + r * b'')).card :
            IntermediateField.adjoin ℚ ({zeta 1} : Set ℂ)) := by
      intro b''
      rw [Finset.sum_coe_sort S
        (fun i => if (f i).val = a + r ^ 1 * b'' then
          (1 : IntermediateField.adjoin ℚ ({zeta 1} : Set ℂ)) else 0)]
      rw [← Finset.sum_filter]
      simp only [pow_one]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [htr b, htr b'] at h
    exact_mod_cast h
  intro i hi j hj
  set a := (f i).val % r with ha
  set b := (f i).val / r with hb
  have ha_lt : a < r := Nat.mod_lt _ hr.pos
  have hval_i : (f i).val = a + r * b := by
    rw [ha, hb, Nat.mod_add_div]
  have hb_lt : b < r := by
    have hlt := ZMod.val_lt (f i)
    rw [hval_i] at hlt
    nlinarith [hr.pos]
  -- `(a,b)` 类计数恰 1
  have hcard_ab : (S.filter (fun x => (f x).val = a + r * b)).card
      = 1 := by
    apply Finset.card_eq_one.mpr
    refine ⟨i, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨hi, hval_i⟩, fun x hx => ?_⟩⟩
    rw [mem_filter] at hx
    apply hinj (Finset.mem_coe.mpr hx.1) (Finset.mem_coe.mpr hi)
    apply ZMod.val_injective (r ^ 2)
    rw [hx.2, hval_i]
  -- 每顶位 `b'` 类非空，取代表元
  have hex : ∀ b' < r, ∃ x ∈ S, (f x).val = a + r * b' := by
    intro b' hb'
    have hcard' : (S.filter (fun x => (f x).val = a + r * b')).card
        = 1 := by
      rw [← hcount a ha_lt b hb_lt b' hb']
      exact hcard_ab
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard']; norm_num)
    rw [mem_filter] at hx
    exact ⟨x, hx.1, hx.2⟩
  classical
  set J : ℕ → ι := fun b' =>
    if h : b' < r then Classical.choose (hex b' h) else i with hJ
  have hJS : ∀ b' < r, J b' ∈ S := by
    intro b' hb'
    rw [hJ]
    simp only [dif_pos hb']
    exact (Classical.choose_spec (hex b' hb')).1
  have hJval : ∀ b' < r, (f (J b')).val = a + r * b' := by
    intro b' hb'
    rw [hJ]
    simp only [dif_pos hb']
    exact (Classical.choose_spec (hex b' hb')).2
  have hJinj : Set.InjOn J (↑(range r) : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ hEq
    rw [Finset.mem_coe, mem_range] at hb₁ hb₂
    have h1 := hJval b₁ hb₁
    have h2 := hJval b₂ hb₂
    rw [hEq] at h1
    have : a + r * b₁ = a + r * b₂ := by rw [← h1, h2]
    have hrpos : 0 < r := hr.pos
    exact Nat.mul_left_cancel hrpos (Nat.add_left_cancel this)
  have himage_sub : (range r).image J ⊆ S := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨b', hb', rfl⟩ := hx
    exact hJS b' (mem_range.mp hb')
  have himage_card : ((range r).image J).card = r := by
    rw [Finset.card_image_of_injOn hJinj, Finset.card_range]
  have himage_eq : (range r).image J = S :=
    Finset.eq_of_subset_of_card_le himage_sub (by rw [himage_card, hcard])
  have hj_mem : j ∈ (range r).image J := by rw [himage_eq]; exact hj
  rw [mem_image] at hj_mem
  obtain ⟨b', hb', rfl⟩ := hj_mem
  have hb'lt : b' < r := mem_range.mp hb'
  rw [hJval b' hb'lt]
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt, ha]


/-! ## 1. 伙伴标记层级 = 未标记层级 ⇒ 无坏对（二元支半闭合） -/

/-- 剩余类相同 ⟺ 差的 `val` 被素数整除（经 `castHom`）。 -/
theorem residue_eq_iff_dvd_val_sub (hr : r.Prime)
    {y z : ZMod (r ^ 2)} :
    y.val % r = z.val % r ↔ r ∣ (y - z).val := by
  have hdiv : r ∣ r ^ 2 := ⟨r, by ring⟩
  have hφ : ∀ x : ZMod (r ^ 2),
      ZMod.castHom hdiv (ZMod r) x = (x.val : ZMod r) :=
    fun x => PaqBRC.CRTBridge.castHom_apply_val hdiv x
  constructor
  · intro h
    have heq : (y.val : ZMod r) = (z.val : ZMod r) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact h
    have hsub : ((y - z).val : ZMod r) = 0 := by
      rw [← hφ (y - z), map_sub, hφ y, hφ z, heq, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hsub
  · intro h
    have hsub : ((y - z).val : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr h
    have heq : (y.val : ZMod r) = (z.val : ZMod r) := by
      have hφsub : ZMod.castHom hdiv (ZMod r) (y - z) = 0 := by
        rw [hφ (y - z)]
        exact hsub
      rw [map_sub, hφ y, hφ z] at hφsub
      exact sub_eq_zero.mp hφsub
    rw [ZMod.natCast_eq_natCast_iff] at heq
    exact heq

/-- 差阶为素数 ⇒ 剩余类相同。 -/
theorem residue_eq_of_addOrderOf_eq_prime (hr : r.Prime)
    {y z : ZMod (r ^ 2)} (h : addOrderOf (y - z) = r) :
    y.val % r = z.val % r := by
  rw [residue_eq_iff_dvd_val_sub hr]
  have hsmul : r • (y - z) = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, h]
  have hcast : ((r * (y - z).val : ℕ) : ZMod (r ^ 2)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact hsmul
  have hdvd : r ^ 2 ∣ r * (y - z).val :=
    (ZMod.natCast_eq_zero_iff _ _).mp hcast
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  have hrpos : 0 < r := hr.pos
  have heq : r * (y - z).val = r * (r * k) := by rw [hk]; ring
  exact Nat.mul_left_cancel hrpos heq

/-- 差阶为素数平方 ⇒ 剩余类不同。 -/
theorem residue_ne_of_addOrderOf_eq_prime_sq (hr : r.Prime)
    {y z : ZMod (r ^ 2)} (h : addOrderOf (y - z) = r ^ 2) :
    y.val % r ≠ z.val % r := by
  intro hres
  rw [residue_eq_iff_dvd_val_sub hr] at hres
  have hsmul : r • (y - z) = 0 := by
    obtain ⟨k, hk⟩ := hres
    have hcast : ((r * (y - z).val : ℕ) : ZMod (r ^ 2)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      rw [hk]
      exact ⟨k, by ring⟩
    push_cast at hcast
    rw [ZMod.natCast_zmod_val, ← nsmul_eq_mul] at hcast
    exact hcast
  have hdvd : addOrderOf (y - z) ∣ r :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsmul
  rw [h] at hdvd
  have hr2 := hr.two_le
  have hle : r ^ 2 ≤ r := Nat.le_of_dvd hr.pos hdvd
  nlinarith

/-- `PureZeroR22 · 1` 的 zeta 和形式。 -/
theorem sum_zeta_snd_eq_zero_of_pureZeroR_one
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (h : PureZeroR22 Y₀ 1) :
    ∑ y ∈ Y₀, zeta r ^ y.2.val = 0 := by
  rw [PureZeroR22] at h
  rw [← h]
  apply sum_congr rfl
  intro y _
  rw [stdChar_natCast]
  simp

/-- `PureZeroR22 · 2` 的 zeta 和形式。 -/
theorem sum_zeta_sq_snd_eq_zero_of_pureZeroR_two
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (h : PureZeroR22 Y₀ 2) :
    ∑ y ∈ Y₀, zeta (r ^ 2) ^ y.2.val = 0 := by
  rw [PureZeroR22] at h
  rw [← h]
  apply sum_congr rfl
  intro y _
  rw [stdChar_natCast]

/-- `PureZeroQ22 · 1` 的 zeta 和形式（镜像）。 -/
theorem sum_zeta_fst_eq_zero_of_pureZeroQ_one
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (h : PureZeroQ22 Y₀ 1) :
    ∑ y ∈ Y₀, zeta q ^ y.1.val = 0 := by
  rw [PureZeroQ22] at h
  rw [← h]
  apply sum_congr rfl
  intro y _
  rw [stdChar_natCast]
  simp

/-- `PureZeroQ22 · 2` 的 zeta 和形式（镜像）。 -/
theorem sum_zeta_sq_fst_eq_zero_of_pureZeroQ_two
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (h : PureZeroQ22 Y₀ 2) :
    ∑ y ∈ Y₀, zeta (q ^ 2) ^ y.1.val = 0 := by
  rw [PureZeroQ22] at h
  rw [← h]
  apply sum_congr rfl
  intro y _
  rw [stdChar_natCast]

/-- **伙伴层级 1 标记 ⇒ 无 r 轴 1 型坏对**（点数 `=r`）。 -/
theorem not_badPairRAt_one_of_pureZeroR_one (hr : r.Prime)
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : Y₀.card = r) (hzero : PureZeroR22 Y₀ 1) :
    ¬ BadPairRAt Y₀ 1 := by
  rintro ⟨y, hy, z, hz, h1, -, hord⟩
  rw [pow_one] at hord
  have hres := residue_eq_of_addOrderOf_eq_prime hr hord
  have hinj := residue_injOn_of_sum_zeta_eq_zero hr hcard
    (sum_zeta_snd_eq_zero_of_pureZeroR_one hzero)
  exact h1 (congrArg Prod.fst
    (hinj (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz) hres))

/-- **伙伴层级 2 标记 ⇒ 无 r 轴 2 型坏对**（点数 `=r` + 次坐标单射）。 -/
theorem not_badPairRAt_two_of_pureZeroR_two (hr : r.Prime)
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : Y₀.card = r)
    (hinj : Set.InjOn Prod.snd (↑Y₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))))
    (hzero : PureZeroR22 Y₀ 2) :
    ¬ BadPairRAt Y₀ 2 := by
  rintro ⟨y, hy, z, hz, -, -, hord⟩
  exact residue_ne_of_addOrderOf_eq_prime_sq hr hord
    (residue_eq_of_sum_zeta_sq_eq_zero hr hcard hinj
      (sum_zeta_sq_snd_eq_zero_of_pureZeroR_two hzero) y hy z hz)

/-- **伙伴标记层级 `l₀` ⇒ 无 r 轴 `l₀` 型坏对**（统一版）。 -/
theorem not_badPairRAt_of_pureZeroR (hr : r.Prime)
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {l₀ : ℕ}
    (hl₁ : 1 ≤ l₀) (hl₂ : l₀ ≤ 2) (hcard : Y₀.card = r)
    (hinj : Set.InjOn Prod.snd (↑Y₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))))
    (hzero : PureZeroR22 Y₀ l₀) :
    ¬ BadPairRAt Y₀ l₀ := by
  interval_cases l₀
  · exact not_badPairRAt_one_of_pureZeroR_one hr hcard hzero
  · exact not_badPairRAt_two_of_pureZeroR_two hr hcard hinj hzero

/-- **伙伴层级 1 标记 ⇒ 无 q 轴 1 型坏对**（镜像，点数 `=q`）。 -/
theorem not_badPairQAt_one_of_pureZeroQ_one (hq : q.Prime)
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : Y₀.card = q) (hzero : PureZeroQ22 Y₀ 1) :
    ¬ BadPairQAt Y₀ 1 := by
  rintro ⟨y, hy, z, hz, -, h2, hord⟩
  rw [pow_one] at hord
  have hres := residue_eq_of_addOrderOf_eq_prime hq hord
  have hinj := residue_injOn_of_sum_zeta_eq_zero hq hcard
    (sum_zeta_fst_eq_zero_of_pureZeroQ_one hzero)
  exact h2 (congrArg Prod.snd
    (hinj (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz) hres))

/-- **伙伴层级 2 标记 ⇒ 无 q 轴 2 型坏对**（镜像）。 -/
theorem not_badPairQAt_two_of_pureZeroQ_two (hq : q.Prime)
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : Y₀.card = q)
    (hinj : Set.InjOn Prod.fst (↑Y₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))))
    (hzero : PureZeroQ22 Y₀ 2) :
    ¬ BadPairQAt Y₀ 2 := by
  rintro ⟨y, hy, z, hz, -, -, hord⟩
  exact residue_ne_of_addOrderOf_eq_prime_sq hq hord
    (residue_eq_of_sum_zeta_sq_eq_zero hq hcard hinj
      (sum_zeta_sq_fst_eq_zero_of_pureZeroQ_two hzero) y hy z hz)

/-- **伙伴标记层级 `k₀` ⇒ 无 q 轴 `k₀` 型坏对**（镜像统一版）。 -/
theorem not_badPairQAt_of_pureZeroQ (hq : q.Prime)
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {k₀ : ℕ}
    (hk₁ : 1 ≤ k₀) (hk₂ : k₀ ≤ 2) (hcard : Y₀.card = q)
    (hinj : Set.InjOn Prod.fst (↑Y₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))))
    (hzero : PureZeroQ22 Y₀ k₀) :
    ¬ BadPairQAt Y₀ k₀ := by
  interval_cases k₀
  · exact not_badPairQAt_one_of_pureZeroQ_one hq hcard hzero
  · exact not_badPairQAt_two_of_pureZeroQ_two hq hcard hinj hzero

/-! ### 二元支剩余核心（伙伴标记层级不同）与等价 -/

/-- **二元支 q=2 剩余核心**：Core10 多带伙伴标记层级不同
`¬PureZeroR22 Y₀ l₀`（相同支已无条件闭合）。 -/
def SupportCore22ShapeBinQAt11 (q r l₀ : ℕ)
    [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r → q = 2 → 1 ≤ l₀ → l₀ ≤ 2 →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        r ∣ X₀.card →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 0 → markCountR22 X₀ = 1 →
        X₀.card = r →
        ¬ PureZeroR22 X₀ l₀ →
        (∀ l, 1 ≤ l → l ≤ 2 → l ≠ l₀ → PureZeroR22 X₀ l) →
        markCountQ22 Y₀ = 0 → markCountR22 Y₀ ≤ 1 →
        MarkPattern22 q r Y₀ →
        Set.InjOn Prod.snd (↑Y₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) →
        Set.InjOn Prod.snd (↑X₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) →
        ¬ PureZeroR22 Y₀ l₀ →
        ¬ BadPairRAt Y₀ l₀

/-- **二元支 r=2 剩余核心**（镜像）。 -/
def SupportCore22ShapeBinRAt11 (q r k₀ : ℕ)
    [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r → r = 2 → 1 ≤ k₀ → k₀ ≤ 2 →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        q ∣ X₀.card →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 0 →
        X₀.card = q →
        ¬ PureZeroQ22 X₀ k₀ →
        (∀ k, 1 ≤ k → k ≤ 2 → k ≠ k₀ → PureZeroQ22 X₀ k) →
        markCountR22 Y₀ = 0 → markCountQ22 Y₀ ≤ 1 →
        MarkPattern22 q r Y₀ →
        Set.InjOn Prod.fst (↑Y₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) →
        Set.InjOn Prod.fst (↑X₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) →
        ¬ PureZeroQ22 Y₀ k₀ →
        ¬ BadPairQAt Y₀ k₀

/-- **二元支 q=2：Core10 ⟺ 伙伴层级不同剩余核心**。
伙伴标记层级 `=l₀` 支已无条件闭合（上一节）。 -/
theorem supportCore22ShapeBinQAt11_iff_at10 :
    (∀ l₀, SupportCore22ShapeBinQAt11 q r l₀) ↔
      ∀ l₀, SupportCore22ShapeBinQAt10 q r l₀ := by
  constructor
  · intro hcore l₀ hq hr hqr hq2 hl₁ hl₂ s _ hs hqs hrs X₀ Y₀ hX₀
      hpair hrN hle1 hle2 hfullQ hfullR ha hb hN hRnot hRother
      ha' hb' hpattern hinjY hinjX
    by_cases hzero : PureZeroR22 Y₀ l₀
    · exact not_badPairRAt_of_pureZeroR hr hl₁ hl₂
        (by rw [← hpair.card_eq, hN]) hinjY hzero
    · exact hcore l₀ hq hr hqr hq2 hl₁ hl₂ s hs hqs hrs X₀ Y₀ hX₀
        hpair hrN hle1 hle2 hfullQ hfullR ha hb hN hRnot hRother
        ha' hb' hpattern hinjY hinjX hzero
  · intro hcore l₀ hq hr hqr hq2 hl₁ hl₂ s _ hs hqs hrs X₀ Y₀ hX₀
      hpair hrN hle1 hle2 hfullQ hfullR ha hb hN hRnot hRother
      ha' hb' hpattern hinjY hinjX _
    exact hcore l₀ hq hr hqr hq2 hl₁ hl₂ s hs hqs hrs X₀ Y₀ hX₀
      hpair hrN hle1 hle2 hfullQ hfullR ha hb hN hRnot hRother
      ha' hb' hpattern hinjY hinjX

/-- **二元支 r=2：Core10 ⟺ 伙伴层级不同剩余核心**（镜像）。 -/
theorem supportCore22ShapeBinRAt11_iff_at10 :
    (∀ k₀, SupportCore22ShapeBinRAt11 q r k₀) ↔
      ∀ k₀, SupportCore22ShapeBinRAt10 q r k₀ := by
  constructor
  · intro hcore k₀ hq hr hqr hr2 hk₁ hk₂ s _ hs hqs hrs X₀ Y₀ hX₀
      hpair hqN hle1 hle2 hfullQ hfullR ha hb hN hQnot hQother
      hb' ha' hpattern hinjY hinjX
    by_cases hzero : PureZeroQ22 Y₀ k₀
    · exact not_badPairQAt_of_pureZeroQ hq hk₁ hk₂
        (by rw [← hpair.card_eq, hN]) hinjY hzero
    · exact hcore k₀ hq hr hqr hr2 hk₁ hk₂ s hs hqs hrs X₀ Y₀ hX₀
        hpair hqN hle1 hle2 hfullQ hfullR ha hb hN hQnot hQother
        hb' ha' hpattern hinjY hinjX hzero
  · intro hcore k₀ hq hr hqr hr2 hk₁ hk₂ s _ hs hqs hrs X₀ Y₀ hX₀
      hpair hqN hle1 hle2 hfullQ hfullR ha hb hN hQnot hQother
      hb' ha' hpattern hinjY hinjX _
    exact hcore k₀ hq hr hqr hr2 hk₁ hk₂ s hs hqs hrs X₀ Y₀ hX₀
      hpair hqN hle1 hle2 hfullQ hfullR ha hb hN hQnot hQother
      hb' ha' hpattern hinjY hinjX


/-! ## 2. 形状 `(1,1)` 伙伴型式三分（例外型式点数排除） -/

/-- 形状 `(1,1)` 伙伴型式三分：例外型式被 `Y₀.card = q*r ≠ 3`
排除，只剩 `(1,1)/(1,0)/(0,1)`。 -/
theorem partner_pattern_trichotomy_of_card_mul
    (hq : q.Prime) (hr : r.Prime)
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpattern : MarkPattern22 q r Y₀) (hcard : Y₀.card = q * r) :
    (markCountQ22 Y₀ = 1 ∧ markCountR22 Y₀ = 1) ∨
      (markCountQ22 Y₀ = 1 ∧ markCountR22 Y₀ = 0 ∧ r < q) ∨
      (markCountQ22 Y₀ = 0 ∧ markCountR22 Y₀ = 1 ∧ q < r) := by
  rcases hpattern with h | h | h | ⟨hq2, hr3, -, -, hcard3⟩ |
    ⟨hr2, hq3, -, -, hcard3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · rw [hcard, hq2, hr3] at hcard3
    norm_num at hcard3
  · rw [hcard, hr2, hq3] at hcard3
    norm_num at hcard3

/-- **形状 `(1,1)` 伙伴 `(1,1)` 子核心**。 -/
def SupportCore22Shape11Partner11 (q r k₀ l₀ : ℕ)
    [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r → 1 ≤ k₀ → k₀ ≤ 2 → 1 ≤ l₀ → l₀ ≤ 2 →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 1 →
        X₀.card = q * r →
        ¬ PureZeroQ22 X₀ k₀ → ¬ PureZeroR22 X₀ l₀ →
        (∀ k, 1 ≤ k → k ≤ 2 → k ≠ k₀ → PureZeroQ22 X₀ k) →
        (∀ l, 1 ≤ l → l ≤ 2 → l ≠ l₀ → PureZeroR22 X₀ l) →
        markCountQ22 Y₀ ≤ 1 → markCountR22 Y₀ ≤ 1 →
        MarkPattern22 q r Y₀ →
        markCountQ22 Y₀ = 1 ∧ markCountR22 Y₀ = 1 →
        ¬ BadPairAt Y₀ k₀ l₀

/-- **形状 `(1,1)` 伙伴 `(1,0)` 子核心**（多带固定岸首坐标单射）。 -/
def SupportCore22Shape11Partner10 (q r k₀ l₀ : ℕ)
    [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r → 1 ≤ k₀ → k₀ ≤ 2 → 1 ≤ l₀ → l₀ ≤ 2 →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 1 →
        X₀.card = q * r →
        ¬ PureZeroQ22 X₀ k₀ → ¬ PureZeroR22 X₀ l₀ →
        (∀ k, 1 ≤ k → k ≤ 2 → k ≠ k₀ → PureZeroQ22 X₀ k) →
        (∀ l, 1 ≤ l → l ≤ 2 → l ≠ l₀ → PureZeroR22 X₀ l) →
        markCountQ22 Y₀ ≤ 1 → markCountR22 Y₀ ≤ 1 →
        MarkPattern22 q r Y₀ →
        markCountQ22 Y₀ = 1 ∧ markCountR22 Y₀ = 0 ∧ r < q ∧
          Set.InjOn Prod.fst (↑X₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) →
        ¬ BadPairAt Y₀ k₀ l₀

/-- **形状 `(1,1)` 伙伴 `(0,1)` 子核心**（多带固定岸次坐标单射）。 -/
def SupportCore22Shape11Partner01 (q r k₀ l₀ : ℕ)
    [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r → 1 ≤ k₀ → k₀ ≤ 2 → 1 ≤ l₀ → l₀ ≤ 2 →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 1 →
        X₀.card = q * r →
        ¬ PureZeroQ22 X₀ k₀ → ¬ PureZeroR22 X₀ l₀ →
        (∀ k, 1 ≤ k → k ≤ 2 → k ≠ k₀ → PureZeroQ22 X₀ k) →
        (∀ l, 1 ≤ l → l ≤ 2 → l ≠ l₀ → PureZeroR22 X₀ l) →
        markCountQ22 Y₀ ≤ 1 → markCountR22 Y₀ ≤ 1 →
        MarkPattern22 q r Y₀ →
        markCountQ22 Y₀ = 0 ∧ markCountR22 Y₀ = 1 ∧ q < r ∧
          Set.InjOn Prod.snd (↑X₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) →
        ¬ BadPairAt Y₀ k₀ l₀

/-- **形状 `(1,1)`：Core10 ⟺ 伙伴型式三子核心合取**。
`(1,0)` 支多带固定岸首坐标单射（伙伴 r 标记数 0），
`(0,1)` 支多带固定岸次坐标单射，皆由原假设导出。 -/
theorem supportCore22Shape11_partner_iff_at10 :
    ((∀ k₀ l₀, SupportCore22Shape11Partner11 q r k₀ l₀) ∧
      (∀ k₀ l₀, SupportCore22Shape11Partner10 q r k₀ l₀) ∧
      (∀ k₀ l₀, SupportCore22Shape11Partner01 q r k₀ l₀)) ↔
      ∀ k₀ l₀, SupportCore22Shape11At10 q r k₀ l₀ := by
  constructor
  · rintro ⟨h11, h10, h01⟩ k₀ l₀ hq hr hqr hk₁ hk₂ hl₁ hl₂ s _ hs
      hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN
      hQnot hRnot hQother hRother ha' hb' hpattern
    have hcardY : Y₀.card = q * r := by rw [← hpair.card_eq, hN]
    rcases partner_pattern_trichotomy_of_card_mul hq hr hpattern
        hcardY with h | h | h
    · exact h11 k₀ l₀ hq hr hqr hk₁ hk₂ hl₁ hl₂ s hs hqs hrs X₀ Y₀
        hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN hQnot hRnot
        hQother hRother ha' hb' hpattern h
    · exact h10 k₀ l₀ hq hr hqr hk₁ hk₂ hl₁ hl₂ s hs hqs hrs X₀ Y₀
        hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN hQnot hRnot
        hQother hRother ha' hb' hpattern
        ⟨h.1, h.2.1, h.2.2,
          injOn_fst_of_markCountR22_eq_zero hr
            (spectralPair₂₂_symm hpair) h.2.1⟩
    · exact h01 k₀ l₀ hq hr hqr hk₁ hk₂ hl₁ hl₂ s hs hqs hrs X₀ Y₀
        hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN hQnot hRnot
        hQother hRother ha' hb' hpattern
        ⟨h.1, h.2.1, h.2.2,
          injOn_snd_of_markCountQ22_eq_zero hq
            (spectralPair₂₂_symm hpair) h.1⟩
  · intro hcore
    refine ⟨fun k₀ l₀ hq hr hqr hk₁ hk₂ hl₁ hl₂ s _ hs hqs hrs X₀ Y₀
        hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN hQnot hRnot
        hQother hRother ha' hb' hpattern _ =>
      hcore k₀ l₀ hq hr hqr hk₁ hk₂ hl₁ hl₂ s hs hqs hrs X₀ Y₀ hX₀
        hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN hQnot hRnot
        hQother hRother ha' hb' hpattern,
      fun k₀ l₀ hq hr hqr hk₁ hk₂ hl₁ hl₂ s _ hs hqs hrs X₀ Y₀
        hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN hQnot hRnot
        hQother hRother ha' hb' hpattern _ =>
      hcore k₀ l₀ hq hr hqr hk₁ hk₂ hl₁ hl₂ s hs hqs hrs X₀ Y₀ hX₀
        hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN hQnot hRnot
        hQother hRother ha' hb' hpattern,
      fun k₀ l₀ hq hr hqr hk₁ hk₂ hl₁ hl₂ s _ hs hqs hrs X₀ Y₀
        hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN hQnot hRnot
        hQother hRother ha' hb' hpattern _ =>
      hcore k₀ l₀ hq hr hqr hk₁ hk₂ hl₁ hl₂ s hs hqs hrs X₀ Y₀ hX₀
        hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN hQnot hRnot
        hQother hRother ha' hb' hpattern⟩


/-! ## 3. 非形状全满伙伴参数钉死 + 型式支标记精确化 -/

/-- 伙伴 q 轴纯表全满 ⇒ 精确形状方程 `|Y₀| = q²·r^(markR Y₀)`
（交换岸 support + 点数公式）。 -/
theorem card_eq_of_fullTableQ22_partner
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hY₀ : Y₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hfull : FullTableQ22 Y₀) :
    Y₀.card = q ^ 2 * r ^ markCountR22 Y₀ := by
  obtain ⟨s, hsge, hsprime⟩ := Nat.exists_infinite_primes (q + r + 1)
  letI : NeZero s := ⟨hsprime.ne_zero⟩
  have hsup := support₂_of_fullTableQ22 hq hr hsprime
    (spectralPair₂₂_symm hpair) hfull
  have hbad : NoMixedBadPair22 Y₀ X₀ :=
    (support₂_iff_noMixedBadPair22 hq hr hsprime
      (spectralPair₂₂_symm hpair)).mp hsup
  have hshape := supportShape22_of_noMixedBadPair hq hr hqr hY₀
    (spectralPair₂₂_symm hpair) hbad
  rw [SupportShape22, fullTableQ22_iff_markCount_eq_two.mp hfull]
    at hshape
  exact hshape

/-- 伙伴 r 轴纯表全满 ⇒ 精确形状方程（镜像）。 -/
theorem card_eq_of_fullTableR22_partner
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hY₀ : Y₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hfull : FullTableR22 Y₀) :
    Y₀.card = q ^ markCountQ22 Y₀ * r ^ 2 := by
  obtain ⟨s, hsge, hsprime⟩ := Nat.exists_infinite_primes (q + r + 1)
  letI : NeZero s := ⟨hsprime.ne_zero⟩
  have hsup := support₂_of_fullTableR22 hq hr hsprime
    (spectralPair₂₂_symm hpair) hfull
  have hbad : NoMixedBadPair22 Y₀ X₀ :=
    (support₂_iff_noMixedBadPair22 hq hr hsprime
      (spectralPair₂₂_symm hpair)).mp hsup
  have hshape := supportShape22_of_noMixedBadPair hq hr hqr hY₀
    (spectralPair₂₂_symm hpair) hbad
  rw [SupportShape22, fullTableR22_iff_markCount_eq_two.mp hfull]
    at hshape
  exact hshape

/-- `11CaseQ` 全满支钉死：`|Y₀|=q²r` + 伙伴 q 全满 ⇒
伙伴 r 标记数恰 1。 -/
theorem markCountR22_eq_one_of_fullQ_card
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hY₀ : Y₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hfull : FullTableQ22 Y₀) (hcard : Y₀.card = q ^ 2 * r) :
    markCountR22 Y₀ = 1 := by
  have hshape := card_eq_of_fullTableQ22_partner hq hr hqr hY₀ hpair
    hfull
  rw [hcard] at hshape
  have hb := markCountR22_le_two Y₀
  have hqpos : 0 < q ^ 2 := pow_pos hq.pos 2
  have heq : r = r ^ markCountR22 Y₀ :=
    Nat.mul_left_cancel hqpos hshape
  have hr2 := hr.two_le
  have hcases : markCountR22 Y₀ = 0 ∨ markCountR22 Y₀ = 1 ∨
      markCountR22 Y₀ = 2 := by omega
  rcases hcases with h | h | h
  · rw [h, pow_zero] at heq
    omega
  · exact h
  · rw [h] at heq
    nlinarith

/-- `11CaseR` 全满支钉死（镜像）。 -/
theorem markCountQ22_eq_one_of_fullR_card
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hY₀ : Y₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hfull : FullTableR22 Y₀) (hcard : Y₀.card = q * r ^ 2) :
    markCountQ22 Y₀ = 1 := by
  have hshape := card_eq_of_fullTableR22_partner hq hr hqr hY₀ hpair
    hfull
  rw [hcard] at hshape
  have ha := markCountQ22_le_two Y₀
  have hrpos : 0 < r ^ 2 := pow_pos hr.pos 2
  have heq : q = q ^ markCountQ22 Y₀ := by
    apply Nat.mul_right_cancel hrpos
    rw [← hshape]
  have hq2 := hq.two_le
  have hcases : markCountQ22 Y₀ = 0 ∨ markCountQ22 Y₀ = 1 ∨
      markCountQ22 Y₀ = 2 := by omega
  rcases hcases with h | h | h
  · rw [h, pow_zero] at heq
    omega
  · exact h
  · rw [h] at heq
    nlinarith

/-- `10Bin3` 全满支钉死：`|Y₀|=3q`、伙伴 r 标记数 0、q 全满
⇒ `q=3`。 -/
theorem q_eq_three_of_fullQ_card_three_mul
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hY₀ : Y₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hfull : FullTableQ22 Y₀) (hcard : Y₀.card = 3 * q)
    (hb : markCountR22 Y₀ = 0) :
    q = 3 := by
  have hshape := card_eq_of_fullTableQ22_partner hq hr hqr hY₀ hpair
    hfull
  rw [hcard, hb, pow_zero, mul_one] at hshape
  have hqpos : 0 < q := hq.pos
  have : q * 3 = q * q := by rw [pow_two] at hshape; omega
  exact (Nat.mul_left_cancel hqpos this).symm

/-- `01Bin3` 全满支钉死（镜像）：`|Y₀|=3r` ⇒ `r=3`。 -/
theorem r_eq_three_of_fullR_card_three_mul
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hY₀ : Y₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hfull : FullTableR22 Y₀) (hcard : Y₀.card = 3 * r)
    (ha : markCountQ22 Y₀ = 0) :
    r = 3 := by
  have hshape := card_eq_of_fullTableR22_partner hq hr hqr hY₀ hpair
    hfull
  rw [hcard, ha, pow_zero, one_mul] at hshape
  have hrpos : 0 < r := hr.pos
  have : r * 3 = r * r := by rw [pow_two] at hshape; omega
  exact (Nat.mul_left_cancel hrpos this).symm

/-- `10Odd` 全满支钉死：`|Y₀|=qrm`、伙伴 r 全满、伙伴 q 标记
`≤1`、`r<q` ⇒ `m=r` 且伙伴 q 标记数恰 1。 -/
theorem m_eq_r_of_fullR_card
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hrq : r < q)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {m : ℕ}
    (hY₀ : Y₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hfull : FullTableR22 Y₀) (hcard : Y₀.card = q * r * m)
    (ha : markCountQ22 Y₀ ≤ 1) :
    m = r ∧ markCountQ22 Y₀ = 1 := by
  have hshape := card_eq_of_fullTableR22_partner hq hr hqr hY₀ hpair
    hfull
  rw [hcard] at hshape
  interval_cases h : markCountQ22 Y₀
  · simp only [pow_zero, one_mul] at hshape
    exfalso
    have hqpos : 0 < q := hq.pos
    have hrpos : 0 < r := hr.pos
    have hmpos : 0 < m := by
      by_contra hm
      push Not at hm
      interval_cases m
      exact pow_ne_zero 2 hr.ne_zero hshape.symm
    have hle : q * r ≤ q * r * m :=
      Nat.le_mul_of_pos_right _ hmpos
    rw [hshape] at hle
    have : q ≤ r := by
      have h1 : r * q ≤ r * r := by
        have := hle
        nlinarith [hrpos, hqpos]
      exact Nat.le_of_mul_le_mul_left h1 hrpos
    omega
  · refine ⟨?_, rfl⟩
    simp only [pow_one] at hshape
    have hpos : 0 < q * r := Nat.mul_pos hq.pos hr.pos
    exact Nat.mul_left_cancel hpos (by rw [hshape]; ring)

/-- `01Odd` 全满支钉死（镜像）：`|Y₀|=qrm` ⇒ `m=q`。 -/
theorem m_eq_q_of_fullQ_card
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hqr' : q < r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {m : ℕ}
    (hY₀ : Y₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hfull : FullTableQ22 Y₀) (hcard : Y₀.card = q * r * m)
    (hb : markCountR22 Y₀ ≤ 1) :
    m = q ∧ markCountR22 Y₀ = 1 := by
  have hshape := card_eq_of_fullTableQ22_partner hq hr hqr hY₀ hpair
    hfull
  rw [hcard] at hshape
  interval_cases h : markCountR22 Y₀
  · simp only [pow_zero, mul_one] at hshape
    exfalso
    have hqpos : 0 < q := hq.pos
    have hrpos : 0 < r := hr.pos
    have hmpos : 0 < m := by
      by_contra hm
      push Not at hm
      interval_cases m
      exact pow_ne_zero 2 hq.ne_zero hshape.symm
    have hle : q * r ≤ q * r * m :=
      Nat.le_mul_of_pos_right _ hmpos
    rw [hshape] at hle
    have : r ≤ q := by
      have h1 : q * r ≤ q * q := by nlinarith [hrpos, hqpos]
      exact Nat.le_of_mul_le_mul_left h1 hqpos
    omega
  · refine ⟨?_, rfl⟩
    simp only [pow_one] at hshape
    have hpos : 0 < q * r := Nat.mul_pos hq.pos hr.pos
    exact Nat.mul_left_cancel hpos (by rw [hshape]; ring)

/-- `10Bin4` 全满支钉死：`r=2`、`|Y₀|=4q`、伙伴 r 全满、
伙伴 q 标记 `≤1` ⇒ 伙伴 q 标记数恰 1。 -/
theorem markCountQ22_eq_one_of_fullR_card_four_mul
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hr2 : r = 2)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hY₀ : Y₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hfull : FullTableR22 Y₀) (hcard : Y₀.card = 4 * q)
    (ha : markCountQ22 Y₀ ≤ 1) :
    markCountQ22 Y₀ = 1 := by
  have hshape := card_eq_of_fullTableR22_partner hq hr hqr hY₀ hpair
    hfull
  rw [hcard] at hshape
  have hr2' : r ^ 2 = 4 := by rw [hr2]; norm_num
  rw [hr2'] at hshape
  have hcases : markCountQ22 Y₀ = 0 ∨ markCountQ22 Y₀ = 1 := by omega
  rcases hcases with h | h
  · rw [h, pow_zero, one_mul] at hshape
    have hq2 := hq.two_le
    omega
  · exact h

/-- `01Bin4` 全满支钉死（镜像）。 -/
theorem markCountR22_eq_one_of_fullQ_card_four_mul
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hq2 : q = 2)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hY₀ : Y₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hfull : FullTableQ22 Y₀) (hcard : Y₀.card = 4 * r)
    (hb : markCountR22 Y₀ ≤ 1) :
    markCountR22 Y₀ = 1 := by
  have hshape := card_eq_of_fullTableQ22_partner hq hr hqr hY₀ hpair
    hfull
  rw [hcard] at hshape
  have hq2' : q ^ 2 = 4 := by rw [hq2]; norm_num
  rw [hq2'] at hshape
  have hcases : markCountR22 Y₀ = 0 ∨ markCountR22 Y₀ = 1 := by omega
  rcases hcases with h | h
  · rw [h, pow_zero, mul_one] at hshape
    have hr2 := hr.two_le
    omega
  · exact h

/-- `10Bin2` 型式支伙伴标记精确化：`r=2`、`|Y₀|=2q` ⇒
伙伴标记 `(1,1)` 或 `(1,0)`。 -/
theorem partner_marks_of_pattern10Bin2
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hr2 : r = 2)
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpattern : MarkPattern22 q r Y₀) (hcard : Y₀.card = 2 * q) :
    (markCountQ22 Y₀ = 1 ∧ markCountR22 Y₀ = 1) ∨
      (markCountQ22 Y₀ = 1 ∧ markCountR22 Y₀ = 0) := by
  rcases hpattern with h | h | h | ⟨hq2, hr3, -, -, -⟩ |
    ⟨-, hq3, -, -, hcard3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h.1, h.2.1⟩
  · exfalso
    have hq2 := hq.two_le
    omega
  · omega
  · rw [hcard, hq3] at hcard3
    norm_num at hcard3

/-- `01Bin2` 型式支伙伴标记精确化（镜像）。 -/
theorem partner_marks_of_pattern01Bin2
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hq2 : q = 2)
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpattern : MarkPattern22 q r Y₀) (hcard : Y₀.card = 2 * r) :
    (markCountQ22 Y₀ = 1 ∧ markCountR22 Y₀ = 1) ∨
      (markCountQ22 Y₀ = 0 ∧ markCountR22 Y₀ = 1) := by
  rcases hpattern with h | h | h | ⟨-, hr3, -, -, hcard3⟩ |
    ⟨hr2, hq3, -, -, -⟩
  · exact Or.inl h
  · exfalso
    have hr2 := hr.two_le
    omega
  · exact Or.inr ⟨h.1, h.2.1⟩
  · rw [hcard, hr3] at hcard3
    norm_num at hcard3
  · omega

/-- `10Bin3` 型式支伙伴标记精确化：`r=2`、`|Y₀|=3q`、
伙伴 r 标记数 0 ⇒ 伙伴标记恰 `(1,0)`。 -/
theorem partner_marks_of_pattern10Bin3
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hr2 : r = 2)
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpattern : MarkPattern22 q r Y₀) (hcard : Y₀.card = 3 * q)
    (hb : markCountR22 Y₀ = 0) :
    markCountQ22 Y₀ = 1 ∧ markCountR22 Y₀ = 0 := by
  rcases hpattern with h | h | h | ⟨hq2, hr3, -, -, -⟩ |
    ⟨-, hq3, -, -, hcard3⟩
  · omega
  · exact ⟨h.1, h.2.1⟩
  · omega
  · omega
  · rw [hcard, hq3] at hcard3
    norm_num at hcard3

/-- `01Bin3` 型式支伙伴标记精确化（镜像）。 -/
theorem partner_marks_of_pattern01Bin3
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hq2 : q = 2)
    {Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpattern : MarkPattern22 q r Y₀) (hcard : Y₀.card = 3 * r)
    (ha : markCountQ22 Y₀ = 0) :
    markCountQ22 Y₀ = 0 ∧ markCountR22 Y₀ = 1 := by
  rcases hpattern with h | h | h | ⟨-, hr3, -, -, hcard3⟩ |
    ⟨hr2, hq3, -, -, -⟩
  · omega
  · omega
  · exact ⟨h.1, h.2.1⟩
  · rw [hcard, hr3] at hcard3
    norm_num at hcard3
  · omega


/-! ## 4. Odd/Binary：t 标记数 0 ⇒ 伙伴横向投影单射 -/

/-- `markCountTRed = 0` 时无 t 层级纯标记。 -/
theorem not_pureMark_one_of_markCountTRed_eq_zero
    {X' : Finset (Red q r t)} (h : markCountTRed X' = 0) :
    ¬ PureMark (X'.image redToG) 1 := by
  intro hmark
  rw [markCountTRed, pureCount, Finset.card_eq_zero] at h
  have hmem : 1 ∈ pureMarks (X'.image redToG) 1 :=
    mem_pureMarks.mpr ⟨⟨le_rfl, le_rfl⟩, hmark⟩
  rw [h] at hmem
  exact Finset.notMem_empty 1 hmem

/-- **t 标记数 0 ⇒ 伙伴 `projRed` 单射**：同横向坐标的伙伴
比较差只在 t 轴，给出 t 纯标记，与标记数 0 矛盾。
这是 note-202 结构在 `markT=0` 支的投影数据。 -/
theorem projRed_injOn_of_markCountTRed_eq_zero
    (ht : t.Prime)
    {X' Y' : Finset (Red q r t)} (hs : IsSpectralPair X' Y')
    (h : markCountTRed X' = 0) :
    Set.InjOn projRed (↑Y' : Set (Red q r t)) := by
  intro y hy z hz hproj
  rw [Finset.mem_coe] at hy hz
  by_contra hne
  unfold projRed at hproj
  have h1 : y.1 = z.1 :=
    congrArg (fun p : ZMod (q ^ 2) × ZMod (r ^ 2) => p.1) hproj
  have h2 : y.2.1 = z.2.1 :=
    congrArg (fun p : ZMod (q ^ 2) × ZMod (r ^ 2) => p.2) hproj
  have ht_ne : y.2.2 ≠ z.2.2 :=
    fun hh => hne (Prod.ext h1 (Prod.ext h2 hh))
  -- 搬到 G 坐标：第三轴差阶为 t^1
  have hne' : redToG y ≠ redToG z :=
    fun hh => hne (redToG.injective hh)
  have h1' : (redToG y).1 = (redToG z).1 := h1
  have h2' : (redToG y).2.1 = (redToG z).2.1 := h2
  have ht_ne' : (redToG y).2.2 ≠ (redToG z).2.2 := by
    intro hh
    apply ht_ne
    have h3 : ZMod.ringEquivCongr (pow_one t).symm y.2.2 =
        ZMod.ringEquivCongr (pow_one t).symm z.2.2 := hh
    exact (ZMod.ringEquivCongr (pow_one t).symm).injective h3
  obtain ⟨k, hk1, hk2, hkord⟩ :=
    TwoPrimeV7.exists_order_pow_of_ne ht ht_ne'
  have hk : k = 1 := by omega
  subst hk
  exact not_pureMark_one_of_markCountTRed_eq_zero h
    (pureMark_of_same_H ht (spectralPair_image_redToG hs).symm
      (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
      hne' h1' h2' hk1 hk2 hkord)

/-- 二元四特殊案投影数据：`markT` 双岸为 0 ⇒ 双岸 `projRed`
单射且投影像点数等于原点数。 -/
theorem projRed_injOn_both_of_markCountTRed_eq_zero
    {X' Y' : Finset (Red q r 2)} (hs : IsSpectralPair X' Y')
    (hX : markCountTRed X' = 0) (hY : markCountTRed Y' = 0) :
    Set.InjOn projRed (↑X' : Set (Red q r 2)) ∧
      Set.InjOn projRed (↑Y' : Set (Red q r 2)) ∧
      (X'.image projRed).card = X'.card ∧
      (Y'.image projRed).card = Y'.card := by
  have hinjY := projRed_injOn_of_markCountTRed_eq_zero
    Nat.prime_two hs hX
  have hinjX := projRed_injOn_of_markCountTRed_eq_zero
    Nat.prime_two hs.symm hY
  exact ⟨hinjX, hinjY, Finset.card_image_of_injOn hinjX,
    Finset.card_image_of_injOn hinjY⟩

/-- 奇核心 `markT` 二分数据：固定岸 `markT=0` 时一切伙伴
投影单射；否则 `markT=1`（note-202 的 t-once 分支标记）。 -/
theorem odd_markT_cases
    (ht : t.Prime)
    {X' : Finset (Red q r t)} :
    (markCountTRed X' = 0 ∧
      ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
        Set.InjOn projRed (↑Y' : Set (Red q r t))) ∨
      markCountTRed X' = 1 := by
  have hc := markCountTRed_le_one X'
  have hcases : markCountTRed X' = 0 ∨ markCountTRed X' = 1 := by
    omega
  rcases hcases with h | h
  · exact Or.inl ⟨h, fun Y' hs =>
      projRed_injOn_of_markCountTRed_eq_zero ht hs h⟩
  · exact Or.inr h

/-! ## 5. 组装与含 2 真调用例 -/

/-- **canonical 六支新形组装**：形状伙伴型式三子核心 +
二元伙伴层级不同剩余核心 + 非形状 case 三支合取
⇒ 完整 canonical 供给。 -/
theorem twoPrimeCanonicalSupply22_of_six11
    (hshape : (∀ k₀ l₀, SupportCore22Shape11Partner11 q r k₀ l₀) ∧
      (∀ k₀ l₀, SupportCore22Shape11Partner10 q r k₀ l₀) ∧
      (∀ k₀ l₀, SupportCore22Shape11Partner01 q r k₀ l₀))
    (hbinQ : ∀ l₀, SupportCore22ShapeBinQAt11 q r l₀)
    (hbinR : ∀ k₀, SupportCore22ShapeBinRAt11 q r k₀)
    (hnoshape11 : SupportCore22NoShape11CaseQ q r ∧
      SupportCore22NoShape11CaseR q r ∧
      SupportCore22NoShape11CaseCoprime q r)
    (hnoshape10 : SupportCore22NoShape10CaseOdd q r ∧
      SupportCore22NoShape10CaseBin2 q r ∧
      SupportCore22NoShape10CaseBin3 q r ∧
      SupportCore22NoShape10CaseBin4 q r)
    (hnoshape01 : SupportCore22NoShape01CaseOdd q r ∧
      SupportCore22NoShape01CaseBin2 q r ∧
      SupportCore22NoShape01CaseBin3 q r ∧
      SupportCore22NoShape01CaseBin4 q r) :
    TwoPrimeCanonicalSupply22 q r :=
  twoPrimeCanonicalSupply22_of_six10
    (supportCore22Shape11_partner_iff_at10.mp hshape)
    (supportCore22ShapeBinQAt11_iff_at10.mp hbinQ)
    (supportCore22ShapeBinRAt11_iff_at10.mp hbinR)
    hnoshape11 hnoshape10 hnoshape01

/-- 例一（canonical 含 2，`(q,r)=(2,5)`）：六支新形真调用
完整供给；二元支伙伴层级 `=l₀` 时无坏对无条件。 -/
theorem example_canonical11_25 :
    ((((∀ k₀ l₀, SupportCore22Shape11Partner11 2 5 k₀ l₀) ∧
        (∀ k₀ l₀, SupportCore22Shape11Partner10 2 5 k₀ l₀) ∧
        (∀ k₀ l₀, SupportCore22Shape11Partner01 2 5 k₀ l₀)) ∧
      (∀ l₀, SupportCore22ShapeBinQAt11 2 5 l₀) ∧
      (∀ k₀, SupportCore22ShapeBinRAt11 2 5 k₀) ∧
      (SupportCore22NoShape11CaseQ 2 5 ∧
        SupportCore22NoShape11CaseR 2 5 ∧
        SupportCore22NoShape11CaseCoprime 2 5) ∧
      (SupportCore22NoShape10CaseOdd 2 5 ∧
        SupportCore22NoShape10CaseBin2 2 5 ∧
        SupportCore22NoShape10CaseBin3 2 5 ∧
        SupportCore22NoShape10CaseBin4 2 5) ∧
      (SupportCore22NoShape01CaseOdd 2 5 ∧
        SupportCore22NoShape01CaseBin2 2 5 ∧
        SupportCore22NoShape01CaseBin3 2 5 ∧
        SupportCore22NoShape01CaseBin4 2 5)) →
      TwoPrimeCanonicalSupply22 2 5) ∧
    (∀ Y₀ : Finset (ZMod (2 ^ 2) × ZMod (5 ^ 2)),
      Y₀.card = 5 →
      Set.InjOn Prod.snd (↑Y₀ : Set (ZMod (2 ^ 2) × ZMod (5 ^ 2))) →
      PureZeroR22 Y₀ 2 → ¬ BadPairRAt Y₀ 2) :=
  ⟨fun h => twoPrimeCanonicalSupply22_of_six11 h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2,
    fun Y₀ hcard hinj hzero =>
      not_badPairRAt_two_of_pureZeroR_two (by decide) hcard hinj
        hzero⟩

/-- 例二（奇含 2，`(q,r,t)=(2,5,3)`）：Core10 真调用供给，
且 `markT=0` 伙伴投影单射无条件。 -/
theorem example_odd11_253 :
    (OddRemainingCore10 2 5 3 → OddRemainingSupply' 2 5 3) ∧
    (∀ X' Y' : Finset (Red 2 5 3), IsSpectralPair X' Y' →
      markCountTRed X' = 0 →
      Set.InjOn projRed (↑Y' : Set (Red 2 5 3))) :=
  ⟨oddRemainingSupply'_of_core10,
    fun X' Y' hs h =>
      projRed_injOn_of_markCountTRed_eq_zero (by decide) hs h⟩

/-- 例三（二元，`(q,r)=(3,5)`）：Core10 五案真调用供给，
且双岸 `markT=0` 投影单射无条件。 -/
theorem example_binary11_35 :
    ((BinaryRemainingCore10Gen 3 5 ∧ BinaryRemainingCore10Q2 3 5 ∧
        BinaryRemainingCore10Q2R 3 5 ∧ BinaryRemainingCore10R2 3 5 ∧
        BinaryRemainingCore10QR2 3 5) →
      BinaryRemainingSupply' 3 5) ∧
    (∀ X' Y' : Finset (Red 3 5 2), IsSpectralPair X' Y' →
      markCountTRed X' = 0 → markCountTRed Y' = 0 →
      Set.InjOn projRed (↑X' : Set (Red 3 5 2)) ∧
        Set.InjOn projRed (↑Y' : Set (Red 3 5 2))) :=
  ⟨binaryRemainingSupply'_of_core10_five,
    fun X' Y' hs hX hY =>
      ⟨(projRed_injOn_both_of_markCountTRed_eq_zero hs hX hY).1,
        (projRed_injOn_both_of_markCountTRed_eq_zero hs hX hY).2.1⟩⟩

/-! ## 验收：签名与公理 -/

#check @residue_injOn_of_sum_zeta_eq_zero
#check @residue_eq_of_sum_zeta_sq_eq_zero
#check @not_badPairRAt_of_pureZeroR
#check @not_badPairQAt_of_pureZeroQ
#check @SupportCore22ShapeBinQAt11
#check @supportCore22ShapeBinQAt11_iff_at10
#check @supportCore22ShapeBinRAt11_iff_at10
#check @partner_pattern_trichotomy_of_card_mul
#check @supportCore22Shape11_partner_iff_at10
#check @card_eq_of_fullTableQ22_partner
#check @q_eq_three_of_fullQ_card_three_mul
#check @m_eq_r_of_fullR_card
#check @partner_marks_of_pattern10Bin3
#check @projRed_injOn_of_markCountTRed_eq_zero
#check @odd_markT_cases
#check @twoPrimeCanonicalSupply22_of_six11
#check @example_canonical11_25
#check @example_odd11_253
#check @example_binary11_35

#print axioms residue_injOn_of_sum_zeta_eq_zero
#print axioms residue_eq_of_sum_zeta_sq_eq_zero
#print axioms residue_eq_iff_dvd_val_sub
#print axioms not_badPairRAt_of_pureZeroR
#print axioms not_badPairQAt_of_pureZeroQ
#print axioms supportCore22ShapeBinQAt11_iff_at10
#print axioms supportCore22ShapeBinRAt11_iff_at10
#print axioms partner_pattern_trichotomy_of_card_mul
#print axioms supportCore22Shape11_partner_iff_at10
#print axioms card_eq_of_fullTableQ22_partner
#print axioms card_eq_of_fullTableR22_partner
#print axioms markCountR22_eq_one_of_fullQ_card
#print axioms q_eq_three_of_fullQ_card_three_mul
#print axioms m_eq_r_of_fullR_card
#print axioms m_eq_q_of_fullQ_card
#print axioms partner_marks_of_pattern10Bin2
#print axioms partner_marks_of_pattern10Bin3
#print axioms projRed_injOn_of_markCountTRed_eq_zero
#print axioms projRed_injOn_both_of_markCountTRed_eq_zero
#print axioms odd_markT_cases
#print axioms twoPrimeCanonicalSupply22_of_six11
#print axioms example_canonical11_25
#print axioms example_odd11_253
#print axioms example_binary11_35

end PaqBRC.SquareBatch11B
