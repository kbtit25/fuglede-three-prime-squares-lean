module

public import PaqBRC.SquareBatch65A1

@[expose] public section

/-!
# 三平方 batch66 项 A1：retained slice marks 等号真证

派单：batch66 A1（`batch66_2426df7.md`）。基线 batch65A1。

## 本文件真证

1. `dHatSlice65` 补集纯标记精确识别
   （`pureZero_dHatSlice65_{zero,one,two}_iff66`、
   `sel65_dHatSlice65_{zero,one,two}66`）：每轴
   `sel65 (dHatSlice65 X F0 F1 F2) i = (Icc 1 e \ sel65 X i) ∪ F_i`
   （物理层级；自由物理位 `β-1`，`β ∈ (Icc\sel)∪F`，
   axisBox 参数是反射集 `{e+1-β}`，经
   `axisFourier65_eq_zero_iff` 几何因子公式 + 频率
   `w = s^(e-k)`（阶 `s^k`）逐位核对）。
2. retained slice marks 等号（`sel65_slice65_eq66` +
   逐轴分量 `sel65_slice65_{zero,one,two}66`）：
   `sel65 (slice65 X F0 F1 F2 t0 t1 t2) i = sel65 X i \ F_i`
   （切片与 `dHatSlice65` 铺砌对的 T1 互补标记分割：
   纯标记至少落一岸 + 两岸 FiniteT1 基数乘积 = 群阶
   ⇒ 逐轴标记数恰分完 ⇒ 分割无重叠；不另加假设）。
3. B1 消费接口：retained digit tuple 双射
   （`retainedTuple66_bijective_slice`）、切片
   `lambda65`/`dBox65` 显式形（`lambda65_slice66_eq`、
   `dBox65_slice66_eq`）、普通切片补集分割包
   （`slice_retained_package66`）。

## 新定义与原定义对照

`retainedTuple66` 是 `selTuple65` 在保留层级
`sel65 X i \ F_i` 上的字面 digit 元组（`digitAt65`），
非新 supply；其余皆既有定义（`sel65/slice65/
dHatSlice65/lambda65/dBox65/CM65`，65A1）。

## 残余（精确登记，不宣称闭合）

三素数混合 mate OR（no-both-unmarked 混合 conductor）
仍为具名缺口，本文件不依赖它、不断言一般 mixed mate
OR；任意普通三素数 CM 集 all-unmarked mixed 零点为假
（派单警告），不误讲为 Fuglede 反例。顶层正向其余
供给（A2/B1/C 线）不在本线。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch66A1

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.ReverseT1
open PaqBRC.SquareBatch65A1

variable {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 `dHatSlice65` 补集纯标记精确识别

约定逐位核对：`dHatSlice65` 每轴 axisBox 参数集是反射集
`{e+1-β : β ∈ T}`，`T = (Icc 1 e \ sel) ∪ F`；自由
**物理** digit 在占位 `s^(e-(e+1-β)) = s^(β-1)`。
`PureZero D i k` 是频率 `w = s^(e-k) ∈ ZMod (s^e)`
（阶恰 `s^k`）处的纯 Fourier 和；`axisFourier65_eq_zero_iff`
说它为零 iff 某反射参数 `α ∈ {e+1-β}` 使
`addOrderOf w = s^(e+1-α)`，即 `s^k = s^β`，即 `k = β ∈ T`。
故补集纯标记集恰为 `T`（物理层级），无反射错位。 -/

/-- 纯频率 `s^(e-k) ∈ ZMod (s^e)` 的阶恰为 `s^k`
（`1 ≤ k ≤ e`）。 -/
theorem addOrderOf_pow_cast66 {s e k : ℕ} (hs : s.Prime)
    (_hk1 : 1 ≤ k) (hke : k ≤ e) :
    addOrderOf (((s ^ (e - k) : ℕ) : ZMod (s ^ e))) = s ^ k := by
  have : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  set w : ZMod (s ^ e) := ((s ^ (e - k) : ℕ) : ZMod (s ^ e)) with hw
  have hnsmul : ∀ j : ℕ, j • w = ((j * s ^ (e - k) : ℕ) : ZMod (s ^ e)) := by
    intro j
    rw [hw, nsmul_eq_mul]
    push_cast
    ring
  have hdvd : addOrderOf w ∣ s ^ k := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [hnsmul, ← pow_add, Nat.add_sub_cancel' hke]
    exact ZMod.natCast_self (s ^ e)
  obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow hs).mp hdvd
  have hkj : k ≤ j := by
    have h0 : s ^ j • w = 0 := by
      rw [← hjeq]
      exact addOrderOf_nsmul_eq_zero w
    rw [hnsmul, ← pow_add, ZMod.natCast_eq_zero_iff] at h0
    have hle := (Nat.pow_dvd_pow_iff_le_right hs.one_lt).mp h0
    omega
  rw [hjeq]
  congr 1
  omega

/-- **单轴纯和零点 iff**：反射 digitbox
`axisBox65 s e {e+1-β : β ∈ T}`（`T ⊆ Icc 1 e`）在纯层级
`k`（`1 ≤ k ≤ e`）的 Fourier 和为零 iff `k ∈ T`。
经 `axisFourier65_eq_zero_iff` 几何因子公式。 -/
theorem axisBox65_pureSum_eq_zero_iff66 {s e : ℕ} [NeZero s]
    (hs : s.Prime) {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 e)
    {k : ℕ} (hk1 : 1 ≤ k) (hke : k ≤ e) :
    (∑ x ∈ axisBox65 s e (T.image (fun β => e + 1 - β)),
        ZMod.stdAddChar ((x.val : ℕ) : ZMod (s ^ k))) = 0
      ↔ k ∈ T := by
  have : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  have : NeZero (s ^ k) := ⟨pow_ne_zero k hs.ne_zero⟩
  have hLbounds : ∀ α ∈ T.image (fun β => e + 1 - β),
      1 ≤ α ∧ α ≤ e := by
    intro α hα
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨hβ1, hβe⟩ := Finset.mem_Icc.mp (hT hβ)
    omega
  have hsum : (∑ x ∈ axisBox65 s e (T.image (fun β => e + 1 - β)),
        ZMod.stdAddChar ((x.val : ℕ) : ZMod (s ^ k)))
      = axisFourier65 s e (T.image (fun β => e + 1 - β))
          (((s ^ (e - k) : ℕ) : ZMod (s ^ e))) := by
    rw [axisFourier65]
    apply Finset.sum_congr rfl
    intro x _
    exact (stdAddChar_mul_pow_cast hke x).symm
  rw [hsum, axisFourier65_eq_zero_iff hs hLbounds,
    addOrderOf_pow_cast66 hs hk1 hke]
  constructor
  · rintro ⟨α, hα, hord⟩
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
    have hβe := (Finset.mem_Icc.mp (hT hβ)).2
    have hβ1 := (Finset.mem_Icc.mp (hT hβ)).1
    have hexp : e + 1 - (e + 1 - β) = β := by omega
    rw [hexp] at hord
    have hkj : k = β := Nat.pow_right_injective hs.two_le hord
    exact hkj ▸ hβ
  · intro hkT
    refine ⟨e + 1 - k, Finset.mem_image.mpr ⟨k, hkT, rfl⟩, ?_⟩
    congr 1
    omega

/-! ### 乘积集纯和分解（另两轴贡献非零基数因子） -/

theorem sum_product_fst66 {α β : Type*} (A : Finset α) (B : Finset β)
    (f : α → ℂ) :
    (∑ y ∈ A ×ˢ B, f y.1) = B.card * ∑ x ∈ A, f x := by
  rw [Finset.sum_product]
  simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

theorem sum_product_snd_fst66 {α β γ : Type*} (A : Finset α)
    (B : Finset β) (C : Finset γ) (f : β → ℂ) :
    (∑ y ∈ A ×ˢ (B ×ˢ C), f y.2.1)
      = (A.card * C.card : ℕ) * ∑ x ∈ B, f x := by
  rw [Finset.sum_product]
  simp only [sum_product_fst66]
  rw [Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

theorem sum_product_snd_snd66 {α β γ : Type*} (A : Finset α)
    (B : Finset β) (C : Finset γ) (f : γ → ℂ) :
    (∑ y ∈ A ×ˢ (B ×ˢ C), f y.2.2)
      = (A.card * B.card : ℕ) * ∑ x ∈ C, f x := by
  have hinner : ∀ B' : Finset β,
      (∑ z ∈ B' ×ˢ C, f z.2) = B'.card * ∑ x ∈ C, f x := by
    intro B'
    rw [Finset.sum_product_right]
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_product]
  simp only [hinner]
  rw [Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- `T_i = (Icc 1 e \ sel) ∪ F ⊆ Icc 1 e`（`F ⊆ sel`）。 -/
theorem sliceT66_subset_Icc {X : Finset (CRTBox.Crt p q r a b c)}
    {i : Fin 3} {F : Finset ℕ} (hF : F ⊆ sel65 X i) :
    (Finset.Icc 1 (CRTBox.axes a b c i) \ sel65 X i) ∪ F
      ⊆ Finset.Icc 1 (CRTBox.axes a b c i) := by
  intro β hβ
  rcases Finset.mem_union.mp hβ with hβ | hβ
  · exact (Finset.mem_sdiff.mp hβ).1
  · obtain ⟨h1, h2, -⟩ := mem_sel65.mp (hF hβ)
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩

/-- **`dHatSlice65` 第 0 轴纯标记 iff**：层级 `k ∈ [1,a]`
纯零 iff `k ∈ (Icc 1 a \ sel65 X 0) ∪ F0`。 -/
theorem pureZero_dHatSlice65_zero_iff66 (hp : p.Prime)
    {X : Finset (CRTBox.Crt p q r a b c)} {F0 F1 F2 : Finset ℕ}
    (hF0 : F0 ⊆ sel65 X 0) {k : ℕ} (hk1 : 1 ≤ k) (hka : k ≤ a) :
    CRTBox.PureZero (dHatSlice65 X F0 F1 F2) 0 k
      ↔ k ∈ (Finset.Icc 1 a \ sel65 X 0) ∪ F0 := by
  have hT : (Finset.Icc 1 a \ sel65 X 0) ∪ F0 ⊆ Finset.Icc 1 a :=
    sliceT66_subset_Icc hF0
  have hcard : ((axisBox65 q b
        (((Finset.Icc 1 b \ sel65 X 1) ∪ F1).image
          (fun β => b + 1 - β)) ×ˢ
      axisBox65 r c
        (((Finset.Icc 1 c \ sel65 X 2) ∪ F2).image
          (fun β => c + 1 - β))).card : ℂ) ≠ 0 := by
    have hpos : 0 < (axisBox65 q b
          (((Finset.Icc 1 b \ sel65 X 1) ∪ F1).image
            (fun β => b + 1 - β)) ×ˢ
        axisBox65 r c
          (((Finset.Icc 1 c \ sel65 X 2) ∪ F2).image
            (fun β => c + 1 - β))).card :=
      Finset.card_pos.mpr (Finset.Nonempty.product
        (axisBox65_nonempty (NeZero.pos q) b _)
        (axisBox65_nonempty (NeZero.pos r) c _))
    exact_mod_cast hpos.ne'
  rw [CRTBox.pureZero_iff]
  show (∑ y ∈ dHatSlice65 X F0 F1 F2,
      ZMod.stdAddChar ((y.1.val : ℕ) : ZMod (p ^ k))) = 0 ↔ _
  rw [dHatSlice65, sum_product_fst66 _ _
      (fun z : ZMod (p ^ a) =>
        ZMod.stdAddChar ((z.val : ℕ) : ZMod (p ^ k))), mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hcard
    · exact (axisBox65_pureSum_eq_zero_iff66 hp hT hk1 hka).mp h
  · intro hk
    exact Or.inr
      ((axisBox65_pureSum_eq_zero_iff66 hp hT hk1 hka).mpr hk)

/-- **`dHatSlice65` 第 1 轴纯标记 iff**。 -/
theorem pureZero_dHatSlice65_one_iff66 (hq : q.Prime)
    {X : Finset (CRTBox.Crt p q r a b c)} {F0 F1 F2 : Finset ℕ}
    (hF1 : F1 ⊆ sel65 X 1) {k : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ b) :
    CRTBox.PureZero (dHatSlice65 X F0 F1 F2) 1 k
      ↔ k ∈ (Finset.Icc 1 b \ sel65 X 1) ∪ F1 := by
  have hT : (Finset.Icc 1 b \ sel65 X 1) ∪ F1 ⊆ Finset.Icc 1 b :=
    sliceT66_subset_Icc hF1
  have hcard : (((axisBox65 p a
        (((Finset.Icc 1 a \ sel65 X 0) ∪ F0).image
          (fun β => a + 1 - β))).card
      * (axisBox65 r c
        (((Finset.Icc 1 c \ sel65 X 2) ∪ F2).image
          (fun β => c + 1 - β))).card : ℕ) : ℂ) ≠ 0 := by
    have hpos : 0 < (axisBox65 p a
          (((Finset.Icc 1 a \ sel65 X 0) ∪ F0).image
            (fun β => a + 1 - β))).card
        * (axisBox65 r c
          (((Finset.Icc 1 c \ sel65 X 2) ∪ F2).image
            (fun β => c + 1 - β))).card :=
      Nat.mul_pos
        (Finset.card_pos.mpr
          (axisBox65_nonempty (NeZero.pos p) a _))
        (Finset.card_pos.mpr
          (axisBox65_nonempty (NeZero.pos r) c _))
    exact_mod_cast hpos.ne'
  rw [CRTBox.pureZero_iff]
  show (∑ y ∈ dHatSlice65 X F0 F1 F2,
      ZMod.stdAddChar ((y.2.1.val : ℕ) : ZMod (q ^ k))) = 0 ↔ _
  rw [dHatSlice65, sum_product_snd_fst66 _ _ _
      (fun z : ZMod (q ^ b) =>
        ZMod.stdAddChar ((z.val : ℕ) : ZMod (q ^ k))), mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hcard
    · exact (axisBox65_pureSum_eq_zero_iff66 hq hT hk1 hkb).mp h
  · intro hk
    exact Or.inr
      ((axisBox65_pureSum_eq_zero_iff66 hq hT hk1 hkb).mpr hk)

/-- **`dHatSlice65` 第 2 轴纯标记 iff**。 -/
theorem pureZero_dHatSlice65_two_iff66 (hr : r.Prime)
    {X : Finset (CRTBox.Crt p q r a b c)} {F0 F1 F2 : Finset ℕ}
    (hF2 : F2 ⊆ sel65 X 2) {k : ℕ} (hk1 : 1 ≤ k) (hkc : k ≤ c) :
    CRTBox.PureZero (dHatSlice65 X F0 F1 F2) 2 k
      ↔ k ∈ (Finset.Icc 1 c \ sel65 X 2) ∪ F2 := by
  have hT : (Finset.Icc 1 c \ sel65 X 2) ∪ F2 ⊆ Finset.Icc 1 c :=
    sliceT66_subset_Icc hF2
  have hcard : (((axisBox65 p a
        (((Finset.Icc 1 a \ sel65 X 0) ∪ F0).image
          (fun β => a + 1 - β))).card
      * (axisBox65 q b
        (((Finset.Icc 1 b \ sel65 X 1) ∪ F1).image
          (fun β => b + 1 - β))).card : ℕ) : ℂ) ≠ 0 := by
    have hpos : 0 < (axisBox65 p a
          (((Finset.Icc 1 a \ sel65 X 0) ∪ F0).image
            (fun β => a + 1 - β))).card
        * (axisBox65 q b
          (((Finset.Icc 1 b \ sel65 X 1) ∪ F1).image
            (fun β => b + 1 - β))).card :=
      Nat.mul_pos
        (Finset.card_pos.mpr
          (axisBox65_nonempty (NeZero.pos p) a _))
        (Finset.card_pos.mpr
          (axisBox65_nonempty (NeZero.pos q) b _))
    exact_mod_cast hpos.ne'
  rw [CRTBox.pureZero_iff]
  show (∑ y ∈ dHatSlice65 X F0 F1 F2,
      ZMod.stdAddChar ((y.2.2.val : ℕ) : ZMod (r ^ k))) = 0 ↔ _
  rw [dHatSlice65, sum_product_snd_snd66 _ _ _
      (fun z : ZMod (r ^ c) =>
        ZMod.stdAddChar ((z.val : ℕ) : ZMod (r ^ k))), mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hcard
    · exact (axisBox65_pureSum_eq_zero_iff66 hr hT hk1 hkc).mp h
  · intro hk
    exact Or.inr
      ((axisBox65_pureSum_eq_zero_iff66 hr hT hk1 hkc).mpr hk)

/-- **`dHatSlice65` selected 集恰为 `T0`**（第 0 轴）。 -/
theorem sel65_dHatSlice65_zero66 (hp : p.Prime)
    {X : Finset (CRTBox.Crt p q r a b c)} {F0 F1 F2 : Finset ℕ}
    (hF0 : F0 ⊆ sel65 X 0) :
    sel65 (dHatSlice65 X F0 F1 F2) 0
      = (Finset.Icc 1 a \ sel65 X 0) ∪ F0 := by
  have hT : (Finset.Icc 1 a \ sel65 X 0) ∪ F0 ⊆ Finset.Icc 1 a :=
    sliceT66_subset_Icc hF0
  ext k
  rw [mem_sel65]
  constructor
  · rintro ⟨hk1, hka, hPure⟩
    exact (pureZero_dHatSlice65_zero_iff66 hp hF0 hk1 hka).mp hPure
  · intro hk
    obtain ⟨hk1, hka⟩ := Finset.mem_Icc.mp (hT hk)
    exact ⟨hk1, hka,
      (pureZero_dHatSlice65_zero_iff66 hp hF0 hk1 hka).mpr hk⟩

/-- **`dHatSlice65` selected 集恰为 `T1`**（第 1 轴）。 -/
theorem sel65_dHatSlice65_one66 (hq : q.Prime)
    {X : Finset (CRTBox.Crt p q r a b c)} {F0 F1 F2 : Finset ℕ}
    (hF1 : F1 ⊆ sel65 X 1) :
    sel65 (dHatSlice65 X F0 F1 F2) 1
      = (Finset.Icc 1 b \ sel65 X 1) ∪ F1 := by
  have hT : (Finset.Icc 1 b \ sel65 X 1) ∪ F1 ⊆ Finset.Icc 1 b :=
    sliceT66_subset_Icc hF1
  ext k
  rw [mem_sel65]
  constructor
  · rintro ⟨hk1, hkb, hPure⟩
    exact (pureZero_dHatSlice65_one_iff66 hq hF1 hk1 hkb).mp hPure
  · intro hk
    obtain ⟨hk1, hkb⟩ := Finset.mem_Icc.mp (hT hk)
    exact ⟨hk1, hkb,
      (pureZero_dHatSlice65_one_iff66 hq hF1 hk1 hkb).mpr hk⟩

/-- **`dHatSlice65` selected 集恰为 `T2`**（第 2 轴）。 -/
theorem sel65_dHatSlice65_two66 (hr : r.Prime)
    {X : Finset (CRTBox.Crt p q r a b c)} {F0 F1 F2 : Finset ℕ}
    (hF2 : F2 ⊆ sel65 X 2) :
    sel65 (dHatSlice65 X F0 F1 F2) 2
      = (Finset.Icc 1 c \ sel65 X 2) ∪ F2 := by
  have hT : (Finset.Icc 1 c \ sel65 X 2) ∪ F2 ⊆ Finset.Icc 1 c :=
    sliceT66_subset_Icc hF2
  ext k
  rw [mem_sel65]
  constructor
  · rintro ⟨hk1, hkc, hPure⟩
    exact (pureZero_dHatSlice65_two_iff66 hr hF2 hk1 hkc).mp hPure
  · intro hk
    obtain ⟨hk1, hkc⟩ := Finset.mem_Icc.mp (hT hk)
    exact ⟨hk1, hkc,
      (pureZero_dHatSlice65_two_iff66 hr hF2 hk1 hkc).mpr hk⟩

/-! ## §2 T1 互补标记分割 ⇒ retained marks 等号

切片 `S` 与补集 `D = dHatSlice65` 铺砌（65A1
`slice65_tilesWith`）。纯标记至少落一岸（铺砌对 Fourier
乘积分解，`exists_complement_pureZero_or` 的指定对版本）；
两岸皆 CM（`cm65_of_tiles`）故 FiniteT1 基数乘积 = 群阶，
而 `sel65 D i = T_i` 已精确识别（§1），于是逐轴
`#sel S i + #T_i ≥ e_i`（并集盖 `Icc`）且乘积恰为
`p^a q^b r^c`，迫使逐轴等号、分割无重叠，
`sel65 S i = Icc \ T_i = sel65 X i \ F_i`。
这是 `exists_complement_finiteT1` 的 T1 分割逻辑在指定
补集 `dHatSlice65` 上的实例化，不另加等号假设。 -/

/-- 铺砌对交换：`TilesWith S ↑D → TilesWith D ↑S`。 -/
theorem tilesWith_comm66 {G : Type*} [AddCommGroup G]
    {S D : Finset G} (h : SquareMissing.TilesWith S ↑D) :
    SquareMissing.TilesWith D ↑S := by
  intro z
  obtain ⟨a, ha, huniq⟩ := h z
  refine ⟨(⟨a.2.val, Finset.mem_coe.mp a.2.property⟩,
      ⟨a.1.val, Finset.mem_coe.mpr a.1.property⟩), ?_, ?_⟩
  · show a.2.val + a.1.val = z
    rw [add_comm]
    exact ha
  · intro b hb
    have hb' : b.1.val + b.2.val = z := hb
    have hEq := huniq (⟨b.2.val, Finset.mem_coe.mp b.2.property⟩,
      ⟨b.1.val, Finset.mem_coe.mpr b.1.property⟩)
      (by show b.2.val + b.1.val = z; rw [add_comm]; exact hb')
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun t => t.2.val) hEq
    · apply Subtype.ext
      exact congrArg (fun t => t.1.val) hEq

/-- 铺砌对求和双射（Finset 补集形）。 -/
theorem tilesWith_bijective66 {G : Type*} [AddCommGroup G]
    {S D : Finset G} (h : SquareMissing.TilesWith S ↑D) :
    Function.Bijective (fun a : S × D => a.1.val + a.2.val) := by
  constructor
  · intro a b hab
    obtain ⟨c, -, huniq⟩ := h (a.1.val + a.2.val)
    have ha := huniq (a.1, ⟨a.2.val, Finset.mem_coe.mpr a.2.property⟩) rfl
    have hb := huniq (b.1, ⟨b.2.val, Finset.mem_coe.mpr b.2.property⟩)
      hab.symm
    have h1 : a.1 = b.1 := by
      have := congrArg Prod.fst (ha.trans hb.symm)
      exact this
    have h2 : a.2 = b.2 := by
      apply Subtype.ext
      have := congrArg (fun t => t.2.val) (ha.trans hb.symm)
      exact this
    exact Prod.ext h1 h2
  · intro z
    obtain ⟨a, ha, -⟩ := h z
    exact ⟨(a.1, ⟨a.2.val, Finset.mem_coe.mp a.2.property⟩), ha⟩

/-- 铺砌对基数乘积 = 群阶（三轴 CRT 形）。 -/
theorem tilesWith_card_mul66 {S D : Finset (CRTBox.Crt p q r a b c)}
    (h : SquareMissing.TilesWith S ↑D) :
    S.card * D.card = p ^ a * q ^ b * r ^ c := by
  have hbij := tilesWith_bijective66 h
  have hcard : Fintype.card (S × D)
      = Fintype.card (CRTBox.Crt p q r a b c) :=
    Fintype.card_congr (Equiv.ofBijective _ hbij)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hcard
  rw [hcard]
  simp [CRTBox.Crt, Fintype.card_prod, ZMod.card, mul_assoc]

/-- 指定铺砌对的 Fourier 分裂：非零频率至少一岸为零。 -/
theorem fourier_eq_zero_or_of_tilesWith66
    {S D : Finset (CRTBox.Crt p q r a b c)}
    (h : SquareMissing.TilesWith S ↑D)
    {y : CRTBox.Crt p q r a b c} (hy : y ≠ 0) :
    fourier S y = 0 ∨ fourier D y = 0 := by
  have hbij := tilesWith_bijective66 h
  have hfact : fourier S y * fourier D y = 0 := by
    have hsum : fourier S y * fourier D y
        = ∑ z : CRTBox.Crt p q r a b c, productChar z y := by
      calc fourier S y * fourier D y
          = ∑ x ∈ S, ∑ d ∈ D, productChar (x + d) y := by
            unfold ReverseDirection.fourier
            rw [Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            apply Finset.sum_congr rfl
            intro d _
            exact (productChar_add_left x d y).symm
        _ = ∑ a : S × D, productChar (a.1.val + a.2.val) y := by
            rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort]
            apply Finset.sum_congr rfl
            intro x _
            rw [← Finset.sum_coe_sort]
        _ = ∑ z : CRTBox.Crt p q r a b c, productChar z y :=
            Equiv.sum_comp (Equiv.ofBijective _ hbij)
              (fun z => productChar z y)
    rw [hsum]
    exact sum_univ_productChar_eq_zero hy
  exact mul_eq_zero.mp hfact

theorem pow_cast_ne_zero66 {s e k : ℕ} (hs : s.Prime)
    (hk1 : 1 ≤ k) (hke : k ≤ e) :
    ((s ^ (e - k) : ℕ) : ZMod (s ^ e)) ≠ 0 := by
  intro hzero
  have hdvd : s ^ e ∣ s ^ (e - k) :=
    (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hlt : s ^ (e - k) < s ^ e :=
    pow_lt_pow_right₀ hs.one_lt (by omega)
  have hle : s ^ e ≤ s ^ (e - k) :=
    Nat.le_of_dvd (pow_pos hs.pos _) hdvd
  omega

/-- **指定铺砌对纯标记至少落一岸**（每轴每层级）：
`exists_complement_pureZero_or` 的指定补集版本。 -/
theorem pureZero_or_of_tilesWith66 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {S D : Finset (CRTBox.Crt p q r a b c)}
    (h : SquareMissing.TilesWith S ↑D) (i : Fin 3) (k : ℕ)
    (hk1 : 1 ≤ k) (hk : k ≤ CRTBox.axes a b c i) :
    CRTBox.PureZero S i k ∨ CRTBox.PureZero D i k := by
  fin_cases i
  · have hy : (((p ^ (a - k) : ℕ) : ZMod (p ^ a)), 0, 0)
        ≠ (0 : CRTBox.Crt p q r a b c) := by
      intro hy
      exact pow_cast_ne_zero66 hp hk1 hk (congrArg Prod.fst hy)
    have hfourier : ∀ Z : Finset (CRTBox.Crt p q r a b c),
        fourier Z (((p ^ (a - k) : ℕ) : ZMod (p ^ a)), 0, 0)
          = ∑ z ∈ Z, ZMod.stdAddChar ((z.1.val : ℕ) : ZMod (p ^ k)) := by
      intro Z
      apply Finset.sum_congr rfl
      intro z _
      simp only [productChar, mul_zero, AddChar.map_zero_eq_one, mul_one]
      exact stdAddChar_mul_pow_cast hk z.1
    rcases fourier_eq_zero_or_of_tilesWith66 h hy with hS | hD
    · left
      rw [CRTBox.pureZero_iff]
      exact (hfourier S).symm.trans hS
    · right
      rw [CRTBox.pureZero_iff]
      exact (hfourier D).symm.trans hD
  · have hy : ((0 : ZMod (p ^ a)), ((q ^ (b - k) : ℕ) : ZMod (q ^ b)), 0)
        ≠ (0 : CRTBox.Crt p q r a b c) := by
      intro hy
      exact pow_cast_ne_zero66 hq hk1 hk
        (congrArg (fun z => z.2.1) hy)
    have hfourier : ∀ Z : Finset (CRTBox.Crt p q r a b c),
        fourier Z ((0 : ZMod (p ^ a)),
            ((q ^ (b - k) : ℕ) : ZMod (q ^ b)), 0)
          = ∑ z ∈ Z,
            ZMod.stdAddChar ((z.2.1.val : ℕ) : ZMod (q ^ k)) := by
      intro Z
      apply Finset.sum_congr rfl
      intro z _
      simp only [productChar, mul_zero, AddChar.map_zero_eq_one,
        one_mul, mul_one]
      exact stdAddChar_mul_pow_cast hk z.2.1
    rcases fourier_eq_zero_or_of_tilesWith66 h hy with hS | hD
    · left
      rw [CRTBox.pureZero_iff]
      exact (hfourier S).symm.trans hS
    · right
      rw [CRTBox.pureZero_iff]
      exact (hfourier D).symm.trans hD
  · have hy : ((0 : ZMod (p ^ a)), (0 : ZMod (q ^ b)),
        ((r ^ (c - k) : ℕ) : ZMod (r ^ c)))
        ≠ (0 : CRTBox.Crt p q r a b c) := by
      intro hy
      exact pow_cast_ne_zero66 hr hk1 hk
        (congrArg (fun z => z.2.2) hy)
    have hfourier : ∀ Z : Finset (CRTBox.Crt p q r a b c),
        fourier Z ((0 : ZMod (p ^ a)), (0 : ZMod (q ^ b)),
            ((r ^ (c - k) : ℕ) : ZMod (r ^ c)))
          = ∑ z ∈ Z,
            ZMod.stdAddChar ((z.2.2.val : ℕ) : ZMod (r ^ k)) := by
      intro Z
      apply Finset.sum_congr rfl
      intro z _
      simp only [productChar, mul_zero, AddChar.map_zero_eq_one,
        one_mul]
      exact stdAddChar_mul_pow_cast hk z.2.2
    rcases fourier_eq_zero_or_of_tilesWith66 h hy with hS | hD
    · left
      rw [CRTBox.pureZero_iff]
      exact (hfourier S).symm.trans hS
    · right
      rw [CRTBox.pureZero_iff]
      exact (hfourier D).symm.trans hD

/-- 乘积指数恰分完：逐轴指数 ≥ 且乘积相等 ⇒ 逐轴等号
（底 ≥ 2）。 -/
theorem exponent_eq_of_prod_eq66 {p q r x0 x1 x2 a b c : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h0 : a ≤ x0) (h1 : b ≤ x1) (h2 : c ≤ x2)
    (h : p ^ x0 * q ^ x1 * r ^ x2 = p ^ a * q ^ b * r ^ c) :
    x0 = a ∧ x1 = b ∧ x2 = c := by
  have hle0 : p ^ a ≤ p ^ x0 := Nat.pow_le_pow_right (by omega) h0
  have hle1 : q ^ b ≤ q ^ x1 := Nat.pow_le_pow_right (by omega) h1
  have hle2 : r ^ c ≤ r ^ x2 := Nat.pow_le_pow_right (by omega) h2
  have hx0 : x0 = a := by
    by_contra hne
    have hlt : p ^ a < p ^ x0 :=
      pow_lt_pow_right₀ (by omega) (by omega)
    have hAB : p ^ a * q ^ b < p ^ x0 * q ^ x1 :=
      lt_of_lt_of_le
        (mul_lt_mul_of_pos_right hlt (pow_pos (by omega) b))
        (mul_le_mul_of_nonneg_left hle1 (Nat.zero_le _))
    have hABC : p ^ a * q ^ b * r ^ c < p ^ x0 * q ^ x1 * r ^ x2 :=
      lt_of_lt_of_le
        (mul_lt_mul_of_pos_right hAB (pow_pos (by omega) c))
        (mul_le_mul_of_nonneg_left hle2 (Nat.zero_le _))
    omega
  have hx1 : x1 = b := by
    by_contra hne
    have hlt : q ^ b < q ^ x1 :=
      pow_lt_pow_right₀ (by omega) (by omega)
    have hAB : p ^ a * q ^ b < p ^ x0 * q ^ x1 :=
      lt_of_lt_of_le
        (mul_lt_mul_of_pos_left hlt (pow_pos (by omega) a))
        (mul_le_mul_of_nonneg_right hle0 (Nat.zero_le _))
    have hABC : p ^ a * q ^ b * r ^ c < p ^ x0 * q ^ x1 * r ^ x2 :=
      lt_of_lt_of_le
        (mul_lt_mul_of_pos_right hAB (pow_pos (by omega) c))
        (mul_le_mul_of_nonneg_left hle2 (Nat.zero_le _))
    omega
  have hx2 : x2 = c := by
    by_contra hne
    have hlt : r ^ c < r ^ x2 :=
      pow_lt_pow_right₀ (by omega) (by omega)
    have hAB : p ^ a * q ^ b ≤ p ^ x0 * q ^ x1 :=
      Nat.mul_le_mul hle0 hle1
    have hABC : p ^ a * q ^ b * r ^ c < p ^ x0 * q ^ x1 * r ^ x2 :=
      lt_of_lt_of_le
        (mul_lt_mul_of_pos_left hlt
          (Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by omega) b)))
        (mul_le_mul_of_nonneg_right hAB (Nat.zero_le _))
    omega
  exact ⟨hx0, hx1, hx2⟩

/-- 有限集分割引理：`A ∪ T ⊇ Icc 1 e`、两者 ⊆ `Icc`、
基数和恰 `e`、`T = (Icc \ L) ∪ F`、`F ⊆ L ⊆ Icc`
⇒ `A = L \ F`。 -/
theorem eq_sdiff_of_union_card66 {e : ℕ} {A T L F : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 e) (hT : T ⊆ Finset.Icc 1 e)
    (hunion : Finset.Icc 1 e ⊆ A ∪ T)
    (hcard : A.card + T.card = e)
    (hTeq : T = (Finset.Icc 1 e \ L) ∪ F)
    (_hF : F ⊆ L) (hL : L ⊆ Finset.Icc 1 e) :
    A = L \ F := by
  have hunion' : A ∪ T = Finset.Icc 1 e :=
    Finset.Subset.antisymm (Finset.union_subset hA hT) hunion
  have hdisj : ∀ k ∈ A, k ∉ T := by
    have hsum := Finset.card_union_add_card_inter A T
    rw [hunion', Nat.card_Icc] at hsum
    have hinter : (A ∩ T).card = 0 := by omega
    intro k hkA hkT
    have hk : k ∈ A ∩ T := Finset.mem_inter.mpr ⟨hkA, hkT⟩
    rw [Finset.card_eq_zero.mp hinter] at hk
    simp at hk
  ext k
  constructor
  · intro hkA
    have hkIcc := hA hkA
    have hkT : k ∉ T := hdisj k hkA
    rw [hTeq] at hkT
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · by_contra hkL
      exact hkT (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hkIcc, hkL⟩))
    · intro hkF
      exact hkT (Finset.mem_union_right _ hkF)
  · intro hk
    obtain ⟨hkL, hkF⟩ := Finset.mem_sdiff.mp hk
    have hkIcc := hL hkL
    rcases Finset.mem_union.mp (hunion hkIcc) with hkA | hkT
    · exact hkA
    · exfalso
      rw [hTeq] at hkT
      rcases Finset.mem_union.mp hkT with hkT | hkT
      · exact (Finset.mem_sdiff.mp hkT).2 hkL
      · exact hkF hkT

/-- **retained slice marks 等号（主定理）**：actual CM `X`
固定 selected 子集 `F0 F1 F2` 标签的切片，其 selected 集
逐轴恰为保留层级 `sel65 X i \ F_i`。不另加假设；
`dHatSlice65` 纯标记识别（§1）+ T1 互补分割。 -/
theorem sel65_slice65_eq66 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (hCM : CM65 X)
    {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    sel65 (slice65 X F0 F1 F2 t0 t1 t2) 0 = sel65 X 0 \ F0
      ∧ sel65 (slice65 X F0 F1 F2 t0 t1 t2) 1 = sel65 X 1 \ F1
      ∧ sel65 (slice65 X F0 F1 F2 t0 t1 t2) 2 = sel65 X 2 \ F2 := by
  set S := slice65 X F0 F1 F2 t0 t1 t2 with hSdef
  set D := dHatSlice65 X F0 F1 F2 with hDdef
  have htiles : SquareMissing.TilesWith S ↑D :=
    slice65_tilesWith hp hq hr hCM hF0 hF1 hF2 t0 t1 t2
  have hTilesS : CRTBox.Tiles S := ⟨↑D, htiles⟩
  have hTilesD : CRTBox.Tiles D := ⟨↑S, tilesWith_comm66 htiles⟩
  have hCMS : CM65 S := cm65_of_tiles hp hq hr hpq hpr hqr hTilesS
  have hCMD : CM65 D := cm65_of_tiles hp hq hr hpq hpr hqr hTilesD
  have hselD0 : sel65 D 0 = (Finset.Icc 1 a \ sel65 X 0) ∪ F0 :=
    sel65_dHatSlice65_zero66 hp hF0
  have hselD1 : sel65 D 1 = (Finset.Icc 1 b \ sel65 X 1) ∪ F1 :=
    sel65_dHatSlice65_one66 hq hF1
  have hselD2 : sel65 D 2 = (Finset.Icc 1 c \ sel65 X 2) ∪ F2 :=
    sel65_dHatSlice65_two66 hr hF2
  -- 纯标记至少落一岸 ⇒ Icc ⊆ sel S ∪ T
  have hor := pureZero_or_of_tilesWith66 hp hq hr htiles
  have hunion0 : Finset.Icc 1 a
      ⊆ sel65 S 0 ∪ ((Finset.Icc 1 a \ sel65 X 0) ∪ F0) := by
    intro k hk
    obtain ⟨hk1, hka⟩ := Finset.mem_Icc.mp hk
    rcases hor 0 k hk1 hka with hS | hD
    · exact Finset.mem_union_left _
        (mem_sel65.mpr ⟨hk1, hka, hS⟩)
    · exact Finset.mem_union_right _
        (hselD0 ▸ mem_sel65.mpr ⟨hk1, hka, hD⟩)
  have hunion1 : Finset.Icc 1 b
      ⊆ sel65 S 1 ∪ ((Finset.Icc 1 b \ sel65 X 1) ∪ F1) := by
    intro k hk
    obtain ⟨hk1, hkb⟩ := Finset.mem_Icc.mp hk
    rcases hor 1 k hk1 hkb with hS | hD
    · exact Finset.mem_union_left _
        (mem_sel65.mpr ⟨hk1, hkb, hS⟩)
    · exact Finset.mem_union_right _
        (hselD1 ▸ mem_sel65.mpr ⟨hk1, hkb, hD⟩)
  have hunion2 : Finset.Icc 1 c
      ⊆ sel65 S 2 ∪ ((Finset.Icc 1 c \ sel65 X 2) ∪ F2) := by
    intro k hk
    obtain ⟨hk1, hkc⟩ := Finset.mem_Icc.mp hk
    rcases hor 2 k hk1 hkc with hS | hD
    · exact Finset.mem_union_left _
        (mem_sel65.mpr ⟨hk1, hkc, hS⟩)
    · exact Finset.mem_union_right _
        (hselD2 ▸ mem_sel65.mpr ⟨hk1, hkc, hD⟩)
  -- 逐轴基数下界
  have hge : ∀ (e : ℕ) (A T : Finset ℕ),
      Finset.Icc 1 e ⊆ A ∪ T → e ≤ A.card + T.card := by
    intro e A T hsub
    calc e = (Finset.Icc 1 e).card := by
          rw [Nat.card_Icc]; omega
      _ ≤ (A ∪ T).card := Finset.card_le_card hsub
      _ ≤ A.card + T.card := Finset.card_union_le A T
  have hge0 := hge a _ _ hunion0
  have hge1 := hge b _ _ hunion1
  have hge2 := hge c _ _ hunion2
  -- T1 基数乘积 = 群阶 ⇒ 逐轴指数恰分完
  have hcardS := card_eq_of_finiteT1_65 hCMS.1
  have hcardD := card_eq_of_finiteT1_65 hCMD.1
  rw [hselD0, hselD1, hselD2] at hcardD
  have hcardSD := tilesWith_card_mul66 htiles
  have hprod : p ^ ((sel65 S 0).card
        + ((Finset.Icc 1 a \ sel65 X 0) ∪ F0).card)
      * q ^ ((sel65 S 1).card
        + ((Finset.Icc 1 b \ sel65 X 1) ∪ F1).card)
      * r ^ ((sel65 S 2).card
        + ((Finset.Icc 1 c \ sel65 X 2) ∪ F2).card)
      = p ^ a * q ^ b * r ^ c := by
    have h : (p ^ (sel65 S 0).card * q ^ (sel65 S 1).card
          * r ^ (sel65 S 2).card)
        * (p ^ ((Finset.Icc 1 a \ sel65 X 0) ∪ F0).card
          * q ^ ((Finset.Icc 1 b \ sel65 X 1) ∪ F1).card
          * r ^ ((Finset.Icc 1 c \ sel65 X 2) ∪ F2).card)
        = p ^ a * q ^ b * r ^ c := by
      rw [← hcardS, ← hcardD]
      exact hcardSD
    calc p ^ ((sel65 S 0).card
            + ((Finset.Icc 1 a \ sel65 X 0) ∪ F0).card)
          * q ^ ((sel65 S 1).card
            + ((Finset.Icc 1 b \ sel65 X 1) ∪ F1).card)
          * r ^ ((sel65 S 2).card
            + ((Finset.Icc 1 c \ sel65 X 2) ∪ F2).card)
        = (p ^ (sel65 S 0).card * q ^ (sel65 S 1).card
            * r ^ (sel65 S 2).card)
          * (p ^ ((Finset.Icc 1 a \ sel65 X 0) ∪ F0).card
            * q ^ ((Finset.Icc 1 b \ sel65 X 1) ∪ F1).card
            * r ^ ((Finset.Icc 1 c \ sel65 X 2) ∪ F2).card) := by
          rw [pow_add, pow_add, pow_add]; ring
      _ = p ^ a * q ^ b * r ^ c := h
  obtain ⟨hexp0, hexp1, hexp2⟩ := exponent_eq_of_prod_eq66
    hp.two_le hq.two_le hr.two_le hge0 hge1 hge2 hprod
  -- 分割引理逐轴
  have hselSub : ∀ (Y : Finset (CRTBox.Crt p q r a b c)) (i : Fin 3),
      sel65 Y i ⊆ Finset.Icc 1 (CRTBox.axes a b c i) := by
    intro Y i k hk
    obtain ⟨hk1, hk2, -⟩ := mem_sel65.mp hk
    exact Finset.mem_Icc.mpr ⟨hk1, hk2⟩
  refine ⟨?_, ?_, ?_⟩
  · exact eq_sdiff_of_union_card66 (hselSub S 0)
      (sliceT66_subset_Icc hF0) hunion0 hexp0 rfl hF0 (hselSub X 0)
  · exact eq_sdiff_of_union_card66 (hselSub S 1)
      (sliceT66_subset_Icc hF1) hunion1 hexp1 rfl hF1 (hselSub X 1)
  · exact eq_sdiff_of_union_card66 (hselSub S 2)
      (sliceT66_subset_Icc hF2) hunion2 hexp2 rfl hF2 (hselSub X 2)

/-! ## §3 B1 消费接口

反射 selected tuple（保留层级 digit 元组双射）、切片
`lambda65`/`dBox65` 显式形、普通切片补集
（`slice65 ⊕ dHatSlice65`）标记分割包。B1 可直接调用
下列定理签名，不需再传 retained marks 等号假设。 -/

theorem sel65_subset_Icc66 (Y : Finset (CRTBox.Crt p q r a b c))
    (i : Fin 3) :
    sel65 Y i ⊆ Finset.Icc 1 (CRTBox.axes a b c i) := by
  intro k hk
  obtain ⟨hk1, hk2, -⟩ := mem_sel65.mp hk
  exact Finset.mem_Icc.mpr ⟨hk1, hk2⟩

/-- retained 等号第 0 轴（主定理分量）。 -/
theorem sel65_slice65_zero66 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (hCM : CM65 X)
    {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    sel65 (slice65 X F0 F1 F2 t0 t1 t2) 0 = sel65 X 0 \ F0 :=
  (sel65_slice65_eq66 hp hq hr hpq hpr hqr hCM hF0 hF1 hF2
    t0 t1 t2).1

/-- retained 等号第 1 轴（主定理分量）。 -/
theorem sel65_slice65_one66 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (hCM : CM65 X)
    {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    sel65 (slice65 X F0 F1 F2 t0 t1 t2) 1 = sel65 X 1 \ F1 :=
  (sel65_slice65_eq66 hp hq hr hpq hpr hqr hCM hF0 hF1 hF2
    t0 t1 t2).2.1

/-- retained 等号第 2 轴（主定理分量）。 -/
theorem sel65_slice65_two66 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (hCM : CM65 X)
    {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    sel65 (slice65 X F0 F1 F2 t0 t1 t2) 2 = sel65 X 2 \ F2 :=
  (sel65_slice65_eq66 hp hq hr hpq hpr hqr hCM hF0 hF1 hF2
    t0 t1 t2).2.2

/-- **retained digit tuple**：`x` 在保留层级
`sel65 X i \ F_i` 物理位的 digit 元组（`selTuple65`
在保留层级上的字面形）。 -/
noncomputable def retainedTuple66 (X : Finset (CRTBox.Crt p q r a b c))
    (F0 F1 F2 : Finset ℕ) (x : CRTBox.Crt p q r a b c) :
    (↥(sel65 X 0 \ F0) → Fin p) × (↥(sel65 X 1 \ F1) → Fin q)
      × (↥(sel65 X 2 \ F2) → Fin r) :=
  (fun α => ⟨digitAt65 α.val x.1, by
      unfold digitAt65; exact Nat.mod_lt _ (NeZero.pos p)⟩,
    fun β => ⟨digitAt65 β.val x.2.1, by
      unfold digitAt65; exact Nat.mod_lt _ (NeZero.pos q)⟩,
    fun γ => ⟨digitAt65 γ.val x.2.2, by
      unfold digitAt65; exact Nat.mod_lt _ (NeZero.pos r)⟩)

/-- **retained tuple 双射**：切片点 ↦ 保留层级 digit 元组
是双射（单射经切片 `selTuple65` 双射 + retained 等号，
满射经切片基数）。B1 直接消费形。 -/
theorem retainedTuple66_bijective_slice (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) {X : Finset (CRTBox.Crt p q r a b c)}
    (hCM : CM65 X) {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    Function.Bijective
      (fun x : (slice65 X F0 F1 F2 t0 t1 t2) =>
        retainedTuple66 X F0 F1 F2 x.val) := by
  classical
  obtain ⟨hsel0, hsel1, hsel2⟩ :=
    sel65_slice65_eq66 hp hq hr hpq hpr hqr hCM hF0 hF1 hF2 t0 t1 t2
  have hCMslice : CM65 (slice65 X F0 F1 F2 t0 t1 t2) :=
    slice65_cm hp hq hr hpq hpr hqr hCM hF0 hF1 hF2 t0 t1 t2
  have hinjTuple := (selTuple65_bijective hp hq hr hCMslice).injective
  have hinj : Function.Injective
      (fun x : (slice65 X F0 F1 F2 t0 t1 t2) =>
        retainedTuple66 X F0 F1 F2 x.val) := by
    intro x x' htuple
    apply hinjTuple
    change retainedTuple66 X F0 F1 F2 x.val
      = retainedTuple66 X F0 F1 F2 x'.val at htuple
    unfold retainedTuple66 at htuple
    show selTuple65 (slice65 X F0 F1 F2 t0 t1 t2) x.val
      = selTuple65 (slice65 X F0 F1 F2 t0 t1 t2) x'.val
    unfold selTuple65
    apply Prod.ext
    · funext α
      apply Fin.ext
      have hα : α.val ∈ sel65 X 0 \ F0 := hsel0 ▸ α.property
      have h1 := congrFun (congrArg Prod.fst htuple) ⟨α.val, hα⟩
      exact congrArg Fin.val h1
    · apply Prod.ext
      · funext β
        apply Fin.ext
        have hβ : β.val ∈ sel65 X 1 \ F1 := hsel1 ▸ β.property
        have h1 := congrFun (congrArg (fun t => t.2.1) htuple)
          ⟨β.val, hβ⟩
        exact congrArg Fin.val h1
      · funext γ
        apply Fin.ext
        have hγ : γ.val ∈ sel65 X 2 \ F2 := hsel2 ▸ γ.property
        have h1 := congrFun (congrArg (fun t => t.2.2) htuple)
          ⟨γ.val, hγ⟩
        exact congrArg Fin.val h1
  apply hinj.bijective_of_nat_card_le
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe,
    slice65_card hp hq hr hCM hF0 hF1 hF2 t0 t1 t2]
  simp [Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
    Fintype.card_fin, Finset.card_sdiff_of_subset hF0,
    Finset.card_sdiff_of_subset hF1,
    Finset.card_sdiff_of_subset hF2, mul_assoc]

/-- 切片 canonical 谱 `lambda65` 显式形：反射保留层级
digitbox。 -/
theorem lambda65_slice66_eq (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (hCM : CM65 X)
    {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    lambda65 (slice65 X F0 F1 F2 t0 t1 t2)
      = axisBox65 p a (sel65 X 0 \ F0)
        ×ˢ (axisBox65 q b (sel65 X 1 \ F1)
          ×ˢ axisBox65 r c (sel65 X 2 \ F2)) := by
  obtain ⟨h0, h1, h2⟩ :=
    sel65_slice65_eq66 hp hq hr hpq hpr hqr hCM hF0 hF1 hF2 t0 t1 t2
  unfold lambda65
  rw [h0, h1, h2]

theorem icc_sdiff_sdiff66 {e : ℕ} {L F : Finset ℕ}
    (hF : F ⊆ L) (hL : L ⊆ Finset.Icc 1 e) :
    Finset.Icc 1 e \ (L \ F) = (Finset.Icc 1 e \ L) ∪ F := by
  ext k
  simp only [Finset.mem_sdiff, Finset.mem_union]
  have h1 : k ∈ F → k ∈ L := fun h => hF h
  have h2 : k ∈ L → k ∈ Finset.Icc 1 e := fun h => hL h
  tauto

/-- 切片 complement digitbox `dBox65` 显式形：未选反射位
层级集恰 `T_i = (Icc \ sel) ∪ F`（与 `dHatSlice65` 的
反射参数集互为反射，勿混）。 -/
theorem dBox65_slice66_eq (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (hCM : CM65 X)
    {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    dBox65 (slice65 X F0 F1 F2 t0 t1 t2)
      = axisBox65 p a ((Finset.Icc 1 a \ sel65 X 0) ∪ F0)
        ×ˢ (axisBox65 q b ((Finset.Icc 1 b \ sel65 X 1) ∪ F1)
          ×ˢ axisBox65 r c ((Finset.Icc 1 c \ sel65 X 2) ∪ F2)) := by
  obtain ⟨h0, h1, h2⟩ :=
    sel65_slice65_eq66 hp hq hr hpq hpr hqr hCM hF0 hF1 hF2 t0 t1 t2
  have hL0 : sel65 X 0 ⊆ Finset.Icc 1 a := sel65_subset_Icc66 X 0
  have hL1 : sel65 X 1 ⊆ Finset.Icc 1 b := sel65_subset_Icc66 X 1
  have hL2 : sel65 X 2 ⊆ Finset.Icc 1 c := sel65_subset_Icc66 X 2
  unfold dBox65 unsel65
  show axisBox65 p a (Finset.Icc 1 a
        \ sel65 (slice65 X F0 F1 F2 t0 t1 t2) 0)
      ×ˢ (axisBox65 q b (Finset.Icc 1 b
          \ sel65 (slice65 X F0 F1 F2 t0 t1 t2) 1)
        ×ˢ axisBox65 r c (Finset.Icc 1 c
          \ sel65 (slice65 X F0 F1 F2 t0 t1 t2) 2)) = _
  rw [h0, h1, h2, icc_sdiff_sdiff66 hF0 hL0,
    icc_sdiff_sdiff66 hF1 hL1, icc_sdiff_sdiff66 hF2 hL2]

/-- 切片 canonical 谱是 actual 谱（反射保留 tuple 侧）。 -/
theorem isSpectralPair_lambda65_slice66 (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) {X : Finset (CRTBox.Crt p q r a b c)}
    (hCM : CM65 X) {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    IsSpectralPair (slice65 X F0 F1 F2 t0 t1 t2)
      (lambda65 (slice65 X F0 F1 F2 t0 t1 t2)) :=
  isSpectralPair_lambda65 hp hq hr
    (slice65_cm hp hq hr hpq hpr hqr hCM hF0 hF1 hF2 t0 t1 t2)

/-- 标记分割有限集形：`(L\F) ⊔ ((Icc\L)∪F) = Icc`。 -/
theorem sdiff_union_partition66 {e : ℕ} {L F : Finset ℕ}
    (hF : F ⊆ L) (hL : L ⊆ Finset.Icc 1 e) :
    (L \ F) ∪ ((Finset.Icc 1 e \ L) ∪ F) = Finset.Icc 1 e
      ∧ Disjoint (L \ F) ((Finset.Icc 1 e \ L) ∪ F) := by
  constructor
  · ext k
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have h1 : k ∈ F → k ∈ L := fun h => hF h
    have h2 : k ∈ L → k ∈ Finset.Icc 1 e := fun h => hL h
    tauto
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨hkL, hkF⟩ := Finset.mem_sdiff.mp hk1
    rcases Finset.mem_union.mp hk2 with hk2 | hk2
    · exact (Finset.mem_sdiff.mp hk2).2 hkL
    · exact hkF hk2

/-- **普通切片补集消费包（B1 接口）**：切片与
`dHatSlice65` 两岸 CM、铺砌对、逐轴 selected 集精确形
（切片 = 保留层级、补集 = `T_i`）且恰分完 `Icc`
（并 = Icc、无重叠）、retained tuple 双射、
`lambda65`/`dBox65` 切片显式形。全部真证，无供给假设。 -/
theorem slice_retained_package66 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (hCM : CM65 X)
    {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    CM65 (slice65 X F0 F1 F2 t0 t1 t2)
      ∧ CM65 (dHatSlice65 X F0 F1 F2)
      ∧ SquareMissing.TilesWith (slice65 X F0 F1 F2 t0 t1 t2)
          ↑(dHatSlice65 X F0 F1 F2)
      ∧ SquareMissing.TilesWith (dHatSlice65 X F0 F1 F2)
          ↑(slice65 X F0 F1 F2 t0 t1 t2)
      ∧ sel65 (slice65 X F0 F1 F2 t0 t1 t2) 0 = sel65 X 0 \ F0
      ∧ sel65 (slice65 X F0 F1 F2 t0 t1 t2) 1 = sel65 X 1 \ F1
      ∧ sel65 (slice65 X F0 F1 F2 t0 t1 t2) 2 = sel65 X 2 \ F2
      ∧ sel65 (dHatSlice65 X F0 F1 F2) 0
          = (Finset.Icc 1 a \ sel65 X 0) ∪ F0
      ∧ sel65 (dHatSlice65 X F0 F1 F2) 1
          = (Finset.Icc 1 b \ sel65 X 1) ∪ F1
      ∧ sel65 (dHatSlice65 X F0 F1 F2) 2
          = (Finset.Icc 1 c \ sel65 X 2) ∪ F2
      ∧ sel65 (slice65 X F0 F1 F2 t0 t1 t2) 0
          ∪ sel65 (dHatSlice65 X F0 F1 F2) 0 = Finset.Icc 1 a
      ∧ Disjoint (sel65 (slice65 X F0 F1 F2 t0 t1 t2) 0)
          (sel65 (dHatSlice65 X F0 F1 F2) 0)
      ∧ sel65 (slice65 X F0 F1 F2 t0 t1 t2) 1
          ∪ sel65 (dHatSlice65 X F0 F1 F2) 1 = Finset.Icc 1 b
      ∧ Disjoint (sel65 (slice65 X F0 F1 F2 t0 t1 t2) 1)
          (sel65 (dHatSlice65 X F0 F1 F2) 1)
      ∧ sel65 (slice65 X F0 F1 F2 t0 t1 t2) 2
          ∪ sel65 (dHatSlice65 X F0 F1 F2) 2 = Finset.Icc 1 c
      ∧ Disjoint (sel65 (slice65 X F0 F1 F2 t0 t1 t2) 2)
          (sel65 (dHatSlice65 X F0 F1 F2) 2)
      ∧ Function.Bijective
          (fun x : (slice65 X F0 F1 F2 t0 t1 t2) =>
            retainedTuple66 X F0 F1 F2 x.val)
      ∧ lambda65 (slice65 X F0 F1 F2 t0 t1 t2)
          = axisBox65 p a (sel65 X 0 \ F0)
            ×ˢ (axisBox65 q b (sel65 X 1 \ F1)
              ×ˢ axisBox65 r c (sel65 X 2 \ F2))
      ∧ dBox65 (slice65 X F0 F1 F2 t0 t1 t2)
          = axisBox65 p a ((Finset.Icc 1 a \ sel65 X 0) ∪ F0)
            ×ˢ (axisBox65 q b ((Finset.Icc 1 b \ sel65 X 1) ∪ F1)
              ×ˢ axisBox65 r c
                ((Finset.Icc 1 c \ sel65 X 2) ∪ F2)) := by
  obtain ⟨hsel0, hsel1, hsel2⟩ :=
    sel65_slice65_eq66 hp hq hr hpq hpr hqr hCM hF0 hF1 hF2 t0 t1 t2
  have hselD0 : sel65 (dHatSlice65 X F0 F1 F2) 0
      = (Finset.Icc 1 a \ sel65 X 0) ∪ F0 :=
    sel65_dHatSlice65_zero66 hp hF0
  have hselD1 : sel65 (dHatSlice65 X F0 F1 F2) 1
      = (Finset.Icc 1 b \ sel65 X 1) ∪ F1 :=
    sel65_dHatSlice65_one66 hq hF1
  have hselD2 : sel65 (dHatSlice65 X F0 F1 F2) 2
      = (Finset.Icc 1 c \ sel65 X 2) ∪ F2 :=
    sel65_dHatSlice65_two66 hr hF2
  have htiles := slice65_tilesWith hp hq hr hCM hF0 hF1 hF2 t0 t1 t2
  have hL0 : sel65 X 0 ⊆ Finset.Icc 1 a := sel65_subset_Icc66 X 0
  have hL1 : sel65 X 1 ⊆ Finset.Icc 1 b := sel65_subset_Icc66 X 1
  have hL2 : sel65 X 2 ⊆ Finset.Icc 1 c := sel65_subset_Icc66 X 2
  obtain ⟨hpart0, hdisj0⟩ := sdiff_union_partition66 hF0 hL0
  obtain ⟨hpart1, hdisj1⟩ := sdiff_union_partition66 hF1 hL1
  obtain ⟨hpart2, hdisj2⟩ := sdiff_union_partition66 hF2 hL2
  refine ⟨slice65_cm hp hq hr hpq hpr hqr hCM hF0 hF1 hF2 t0 t1 t2,
    cm65_of_tiles hp hq hr hpq hpr hqr
      ⟨↑(slice65 X F0 F1 F2 t0 t1 t2), tilesWith_comm66 htiles⟩,
    htiles, tilesWith_comm66 htiles, hsel0, hsel1, hsel2,
    hselD0, hselD1, hselD2, ?_, ?_, ?_, ?_, ?_, ?_,
    retainedTuple66_bijective_slice hp hq hr hpq hpr hqr hCM
      hF0 hF1 hF2 t0 t1 t2,
    lambda65_slice66_eq hp hq hr hpq hpr hqr hCM hF0 hF1 hF2
      t0 t1 t2,
    dBox65_slice66_eq hp hq hr hpq hpr hqr hCM hF0 hF1 hF2
      t0 t1 t2⟩
  · rw [hsel0, hselD0]; exact hpart0
  · rw [hsel0, hselD0]; exact hdisj0
  · rw [hsel1, hselD1]; exact hpart1
  · rw [hsel1, hselD1]; exact hdisj1
  · rw [hsel2, hselD2]; exact hpart2
  · rw [hsel2, hselD2]; exact hdisj2

/-! ## §4 回归例与验收 -/

/-- 真调用例：`Crt 2 3 5 2 2 2` 全集（CM 由铺砌真证），
`F = ∅` 切片 retained 等号 + retained tuple 双射 +
补集标记识别。 -/
theorem example66 :
    sel65 (slice65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2))
        ∅ ∅ ∅ (fun _ => (0 : Fin 2)) (fun _ => (0 : Fin 3))
        (fun _ => (0 : Fin 5))) 0
      = sel65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2)) 0 \ ∅
    ∧ Function.Bijective
        (fun x : (slice65
            (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2))
            ∅ ∅ ∅ (fun _ => (0 : Fin 2)) (fun _ => (0 : Fin 3))
            (fun _ => (0 : Fin 5))) =>
          retainedTuple66
            (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2))
            ∅ ∅ ∅ x.val)
    ∧ sel65 (dHatSlice65
        (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2)) ∅ ∅ ∅) 0
      = (Finset.Icc 1 2
          \ sel65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2)) 0)
        ∪ ∅ := by
  have hCM := cm65_of_tiles (p := 2) (q := 3) (r := 5)
    (a := 2) (b := 2) (c := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ReflectDigit.tiles_univ
  refine ⟨(sel65_slice65_eq66 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hCM (Finset.empty_subset _) (Finset.empty_subset _)
      (Finset.empty_subset _) _ _ _).1,
    retainedTuple66_bijective_slice (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hCM (Finset.empty_subset _) (Finset.empty_subset _)
      (Finset.empty_subset _) _ _ _,
    sel65_dHatSlice65_zero66 (by norm_num)
      (Finset.empty_subset _)⟩

/-- 真调用例（全固定）：`F_i = sel65 univ i` 时 retained
集逐轴为 `sel \ sel`，消费包真调用。 -/
theorem example66_full_fixed :
    sel65 (slice65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2))
        (sel65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2)) 0)
        (sel65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2)) 1)
        (sel65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2)) 2)
        (fun _ => (0 : Fin 2)) (fun _ => (0 : Fin 3))
        (fun _ => (0 : Fin 5))) 0
      = sel65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2)) 0
        \ sel65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2)) 0
    ∧ CM65 (dHatSlice65
        (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2))
        (sel65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2)) 0)
        (sel65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2)) 1)
        (sel65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 2 2 2)) 2)) := by
  have hCM := cm65_of_tiles (p := 2) (q := 3) (r := 5)
    (a := 2) (b := 2) (c := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ReflectDigit.tiles_univ
  have hpack := slice_retained_package66 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hCM (Finset.Subset.refl _)
    (Finset.Subset.refl _) (Finset.Subset.refl _)
    (fun _ => (0 : Fin 2)) (fun _ => (0 : Fin 3))
    (fun _ => (0 : Fin 5))
  exact ⟨hpack.2.2.2.2.1, hpack.2.1⟩

#check @axisBox65_pureSum_eq_zero_iff66
#check @pureZero_dHatSlice65_zero_iff66
#check @sel65_dHatSlice65_zero66
#check @pureZero_or_of_tilesWith66
#check @sel65_slice65_eq66
#check @retainedTuple66_bijective_slice
#check @lambda65_slice66_eq
#check @dBox65_slice66_eq
#check @slice_retained_package66
#check @example66

#print axioms axisBox65_pureSum_eq_zero_iff66
#print axioms pureZero_dHatSlice65_zero_iff66
#print axioms pureZero_dHatSlice65_one_iff66
#print axioms pureZero_dHatSlice65_two_iff66
#print axioms sel65_dHatSlice65_zero66
#print axioms sel65_dHatSlice65_one66
#print axioms sel65_dHatSlice65_two66
#print axioms pureZero_or_of_tilesWith66
#print axioms sel65_slice65_eq66
#print axioms sel65_slice65_zero66
#print axioms retainedTuple66_bijective_slice
#print axioms lambda65_slice66_eq
#print axioms dBox65_slice66_eq
#print axioms isSpectralPair_lambda65_slice66
#print axioms slice_retained_package66
#print axioms example66
#print axioms example66_full_fixed

end PaqBRC.SquareBatch66A1
