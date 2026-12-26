module

public import PaqBRC.CRTTiling
public import PaqBRC.SpectralPair

@[expose] public section

/-!
# 顶层阈值目标：声明层

本文件只形式化顶层目标的**声明**（note-172 §4 方向，见 `STATEMENT_MAP.md` §1），
外加若干可无条件证明的特化与门槛算术推论。

- `ThresholdSpectralTiling` 是一个 `Prop` 定义，**尚未证明**；本文件不声称它成立，
  也不含任何占位证明或新增公理。
- 群取 CRT 三轴乘积形式 `CRTBox.Crt p q r a b c`
  （即 `ZMod (p^a) × ZMod (q^b) × ZMod (r^c)`），与现有 `IsSpectralPair` /
  `CRTBox.Tiles` 的签名一致；字面循环群 `ZMod (p^a * q^b * r^c)` 的搬运层不在本文件内。
- 门槛原样保留为自然数严格不等式 `p^(a-1) * q^(b-1) < r`，不换更强版本。
- 铺砌 ⇒ 谱的反向（Łaba–Londner）只写成单独的 `Prop` 定义
  `ThresholdTilingSpectral` 并标注为未形式化公开依赖，绝不声称已证。
-/

namespace PaqBRC

/-- **顶层目标（未证明）。**

任意不同素数 `p < q < r`、正指数 `a b c`，若门槛
`p^(a-1) * q^(b-1) < r` 成立，则 CRT 三轴群
`ZMod (p^a) × ZMod (q^b) × ZMod (r^c)` 中任意非空真实谱对 `(X, Y)`
（任意点数，不预设整除性、纤维均匀、T1/T2）两边都能平移铺砌。
允许 `p = 2`。

`NeZero p` / `NeZero q` / `NeZero r` 以实例参数给出（素数假设蕴含之）；
`NeZero (p^a)` 等由 Mathlib 的 `NeZero.pow` 实例自动合成，
供 `IsSpectralPair` 与 `CRTBox.Tiles` 使用。 -/
def ThresholdSpectralTiling : Prop :=
  ∀ (p q r a b c : ℕ) [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    0 < a → 0 < b → 0 < c →
    p ^ (a - 1) * q ^ (b - 1) < r →
    ∀ X Y : Finset (CRTBox.Crt p q r a b c),
      X.Nonempty → Y.Nonempty → IsSpectralPair X Y →
      CRTBox.Tiles X ∧ CRTBox.Tiles Y

/-- **反向（未形式化公开依赖，未证明）。**

铺砌 ⇒ 谱是 Łaba–Londner Thm 1.2 的公开结果（见 `STATEMENT_MAP.md` §§1、4），
Mathlib 与本项目均无此定理。此处仅把同门槛下的反向写成单独的 `Prop` 占位，
以便将来引用时接口明确；本文件**不**声称它已证，形式细节（谱侧的选取方式等）
在真正接入该公开依赖时须与原文逐项核对。 -/
def ThresholdTilingSpectral : Prop :=
  ∀ (p q r a b c : ℕ) [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    0 < a → 0 < b → 0 < c →
    p ^ (a - 1) * q ^ (b - 1) < r →
    ∀ X : Finset (CRTBox.Crt p q r a b c),
      X.Nonempty → CRTBox.Tiles X →
      ∃ Y : Finset (CRTBox.Crt p q r a b c), Y.Nonempty ∧ IsSpectralPair X Y

/-! ## 由顶层声明推出的特化（真证明） -/

/-- `p = 2` 特化：二元轴分支的声明形式。 -/
theorem ThresholdSpectralTiling.two
    (h : ThresholdSpectralTiling)
    (q r a b c : ℕ) [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (h2q : 2 < q) (hqr : q < r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hthr : 2 ^ (a - 1) * q ^ (b - 1) < r)
    (X Y : Finset (CRTBox.Crt 2 q r a b c))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hs : IsSpectralPair X Y) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  have : NeZero (2 : ℕ) := ⟨two_ne_zero⟩
  exact h 2 q r a b c Nat.prime_two hq hr h2q hqr ha hb hc hthr X Y hX hY hs

/-- `a = 1` 特化：门槛化为 `q^(b-1) < r`。 -/
theorem ThresholdSpectralTiling.a_eq_one
    (h : ThresholdSpectralTiling)
    (p q r b c : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hb : 0 < b) (hc : 0 < c)
    (hthr : q ^ (b - 1) < r)
    (X Y : Finset (CRTBox.Crt p q r 1 b c))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hs : IsSpectralPair X Y) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y :=
  h p q r 1 b c hp hq hr hpq hqr one_pos hb hc (by simpa using hthr) X Y hX hY hs

/-- `b = 1` 特化：门槛化为 `p^(a-1) < r`。 -/
theorem ThresholdSpectralTiling.b_eq_one
    (h : ThresholdSpectralTiling)
    (p q r a c : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (ha : 0 < a) (hc : 0 < c)
    (hthr : p ^ (a - 1) < r)
    (X Y : Finset (CRTBox.Crt p q r a 1 c))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hs : IsSpectralPair X Y) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y :=
  h p q r a 1 c hp hq hr hpq hqr ha one_pos hc (by simpa using hthr) X Y hX hY hs

/-- `a = b = 1` 特化：门槛 `1 < r` 由 `r` 为素数自动成立，无需另设。 -/
theorem ThresholdSpectralTiling.a_b_eq_one
    (h : ThresholdSpectralTiling)
    (p q r c : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hc : 0 < c)
    (X Y : Finset (CRTBox.Crt p q r 1 1 c))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hs : IsSpectralPair X Y) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y :=
  h p q r 1 1 c hp hq hr hpq hqr one_pos one_pos hc
    (by simpa using hr.one_lt) X Y hX hY hs

/-- `Y` 非空是冗余假设：谱对等势，故只需 `X` 非空即可调用顶层声明。 -/
theorem ThresholdSpectralTiling.of_X_nonempty
    (h : ThresholdSpectralTiling)
    (p q r a b c : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hthr : p ^ (a - 1) * q ^ (b - 1) < r)
    (X Y : Finset (CRTBox.Crt p q r a b c))
    (hX : X.Nonempty) (hs : IsSpectralPair X Y) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  have hY : Y.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX
  exact h p q r a b c hp hq hr hpq hqr ha hb hc hthr X Y hX hY hs

/-! ## 门槛的纯自然数算术推论（真证明）

记 `K = p^a * q^b`、`T = p^(a-1) * q^(b-1)`，则 `K = (p*q) * T`。
注意 `K < r * (r - 1)` 在一般情形下**不成立**：
`p=3, q=5, r=7, a=1, b=2` 时门槛 `T = 5 < 7` 成立，
但 `K = 75 > 42 = r*(r-1)`。下文只在附加假设
（`a, b ≥ 2`，或 `p*q < r`）下证明该不等式。 -/

/-- 分解恒等式：`K = (p*q) * T`（`a, b ≥ 1`）。 -/
theorem threshold_K_eq {p q a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    p ^ a * q ^ b = (p * q) * (p ^ (a - 1) * q ^ (b - 1)) := by
  have hpa : p ^ a = p ^ (a - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel ha]
  have hqb : q ^ b = q ^ (b - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  rw [hpa, hqb]
  ring

/-- 门槛直接给出 `K < (p*q) * r`。 -/
theorem threshold_K_lt {p q r a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 0 < a) (hb : 0 < b)
    (hthr : p ^ (a - 1) * q ^ (b - 1) < r) :
    p ^ a * q ^ b < p * q * r := by
  rw [threshold_K_eq ha hb]
  exact mul_lt_mul_of_pos_left hthr (Nat.mul_pos hp.pos hq.pos)

/-- 若 `p*q ∣ M` 且 `M > 0`，则 `K < r * M`（纯自然数版 `r*M > K` 型推论）。 -/
theorem threshold_r_mul_gt_K_of_dvd {p q r a b M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 0 < a) (hb : 0 < b)
    (hthr : p ^ (a - 1) * q ^ (b - 1) < r)
    (hM : 0 < M) (hdvd : p * q ∣ M) :
    p ^ a * q ^ b < r * M := by
  have hle : p * q ≤ M := Nat.le_of_dvd hM hdvd
  calc p ^ a * q ^ b < p * q * r := threshold_K_lt hp hq ha hb hthr
    _ ≤ M * r := Nat.mul_le_mul hle le_rfl
    _ = r * M := Nat.mul_comm M r

/-- `a, b ≥ 2` 时门槛蕴含 `p * q < r`（因 `T ≥ p*q`）。 -/
theorem threshold_pq_lt_r_of_two_le {p q r a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hthr : p ^ (a - 1) * q ^ (b - 1) < r) :
    p * q < r := by
  have h1 : p ≤ p ^ (a - 1) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (a - 1) := pow_le_pow_right' hp.one_le (by omega)
  have h2 : q ≤ q ^ (b - 1) := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (b - 1) := pow_le_pow_right' hq.one_le (by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) hthr

/-- `a, b ≥ 2` 时 `K < r * (r - 1)`。 -/
theorem threshold_K_lt_r_mul_pred_of_two_le {p q r a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hthr : p ^ (a - 1) * q ^ (b - 1) < r) :
    p ^ a * q ^ b < r * (r - 1) := by
  have hpq : p * q < r := threshold_pq_lt_r_of_two_le hp hq ha hb hthr
  have hTpos : 0 < p ^ (a - 1) * q ^ (b - 1) :=
    Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  calc p ^ a * q ^ b = (p * q) * (p ^ (a - 1) * q ^ (b - 1)) :=
        threshold_K_eq (by omega) (by omega)
    _ < r * (p ^ (a - 1) * q ^ (b - 1)) :=
        mul_lt_mul_of_pos_right hpq hTpos
    _ ≤ r * (r - 1) := Nat.mul_le_mul le_rfl (by omega)

/-- 附加假设 `p * q < r` 时 `K < r * (r - 1)`（对任意正指数 `a, b`）。 -/
theorem threshold_K_lt_r_mul_pred_of_pq_lt_r {p q r a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 0 < a) (hb : 0 < b)
    (hthr : p ^ (a - 1) * q ^ (b - 1) < r) (hpq : p * q < r) :
    p ^ a * q ^ b < r * (r - 1) := by
  calc p ^ a * q ^ b < p * q * r := threshold_K_lt hp hq ha hb hthr
    _ ≤ (r - 1) * r := Nat.mul_le_mul (by omega) le_rfl
    _ = r * (r - 1) := Nat.mul_comm (r - 1) r

/-- 门槛对指数单调：指数变小（仍为正）时门槛保持。 -/
theorem threshold_mono_exponents {p q r a b a' b' : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (ha' : a' ≤ a) (hb' : b' ≤ b)
    (hthr : p ^ (a - 1) * q ^ (b - 1) < r) :
    p ^ (a' - 1) * q ^ (b' - 1) < r := by
  have h1 : p ^ (a' - 1) ≤ p ^ (a - 1) :=
    pow_le_pow_right' hp.one_le (by omega)
  have h2 : q ^ (b' - 1) ≤ q ^ (b - 1) :=
    pow_le_pow_right' hq.one_le (by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) hthr

#check ThresholdSpectralTiling
#check ThresholdTilingSpectral
#check ThresholdSpectralTiling.two
#check ThresholdSpectralTiling.a_eq_one
#check ThresholdSpectralTiling.b_eq_one
#check ThresholdSpectralTiling.a_b_eq_one
#check ThresholdSpectralTiling.of_X_nonempty
#check threshold_K_eq
#check threshold_K_lt
#check threshold_r_mul_gt_K_of_dvd
#check threshold_pq_lt_r_of_two_le
#check threshold_K_lt_r_mul_pred_of_two_le
#check threshold_K_lt_r_mul_pred_of_pq_lt_r
#check threshold_mono_exponents

#print axioms ThresholdSpectralTiling.two
#print axioms ThresholdSpectralTiling.a_eq_one
#print axioms ThresholdSpectralTiling.b_eq_one
#print axioms ThresholdSpectralTiling.a_b_eq_one
#print axioms ThresholdSpectralTiling.of_X_nonempty
#print axioms threshold_K_eq
#print axioms threshold_K_lt
#print axioms threshold_r_mul_gt_K_of_dvd
#print axioms threshold_pq_lt_r_of_two_le
#print axioms threshold_K_lt_r_mul_pred_of_two_le
#print axioms threshold_K_lt_r_mul_pred_of_pq_lt_r
#print axioms threshold_mono_exponents

end PaqBRC
