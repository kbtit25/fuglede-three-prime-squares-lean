module

public import PaqBRC.FourierDuality
public import PaqBRC.GraphTiling
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Tactic

@[expose] public section

/-!
# 三平方 batch45 项 45B：差型覆盖的真归约二分（接收器 + 两支接合）

对应派单 batch45 节 45B（对方 commit `f63339f`，基线 batch44
`fa6299d`）。环境：`p` 素数（多数引理只用 `NeZero p`）、指数
`1 ≤ a`，环境群字面三轴
`ZMod (p^a) × ZMod (q^b) × ZMod (r^c)`，横向
`H = ZMod (q^b) × ZMod (r^c)`。`X Y` 为字面集合，不替换、不改名。

## 明示输入（真证 / 仍输入分开登记）

* **仍输入 1（差型覆盖，不宣称所有 `X` 自动有）**：
  `Coverage45 X`：同一 pLOW 层（`p` 坐标 mod `p`）的不同 `X` 行
  之横向差型 `diffType45`，均被 `X` 的某个满 p-order 差
  （`FullOrderDiff45`，即差的 p 分量值不被 `p` 整除）以同一字面
  横向差型覆盖。本模块不证明任意 `X` 有此覆盖。
* **仍输入 2（45A 的 CRT/Galois 消失供给，未接）**：
  `hvanish`：对每个被覆盖差型 `d`，所有 p-原始频率
  `k`（`¬ p ∣ k.val`）上 `pFourier45 Y d k = 0`。接收器只消费
  此输入，不依赖未交付的 45A 签名。
* **仍输入 3（两素数 tile 端点）**：特殊支只把
  `GraphTiling.TilesWith (projH45 X) T` 作为端点输入并提升为
  原 `X` 以显式补集 `Set.univ ×ˢ T` 铺砌；不引「两素数谱必铺」
  本体，不宣称普通切片自动共享补集。

## 本模块真证

* **接收器** `fibreF45_top_invariant_of_vanish`：由 p 轴有限
  Fourier 反演（`ZMod.dft`/`ZMod.invDFT_apply`），消失输入 ⇒
  `F_d(z) = ∑_{y:(z,y)∈Y} χ_d(y)` 在 pTOP 平移
  `z ↦ z + p^(a-1)` 下不变。
* **跨层差自满阶** `fullOrderDiff45_of_coverage`：覆盖输入下，
  `X` 的每个不同行横向差型（跨 pLOW 层者差本身满 p-order，
  层内者由覆盖）都是满阶差型。
* **selector 二分**：`pick : Fin (p^(a-1)) → ZMod p` 给每个
  p-old 选一个物理 pTOP 数字，`selected45 Y pick` 为选中的
  `Y` 点。或每个 selector 非空（普通支），或有空 selector
  （特殊支）；空 selector 不作 rank。
* **普通支** `ordinary45_of_all_selected_nonempty`：同层行在
  任一 selector 上的行 Gram 是全 Gram 的 `1/p`（真实分组计数
  + `F_d` 不变性），故正交；有限平均（selector 的 `p` 个整体
  平移划分 `Y`、pLOW 层划分 `X`）得 `p ∣ |X|`、每层与每个
  selector 大小均为 `|X|/p`，组成实际小谱对
  `(lowLayer45 X b, selected45 Y pick)`；任一 selector 的全
  pTOP 原像 `periodicPreimage45 Y pick` 是原 `X` 的周期真谱
  （`IsSpectralPair X _`，pTOP 平移不变），`X` 本身不替换。
* **特殊支** `special45_of_selected_eq_empty`：空 selector ⇒
  每 p-old 有一物理数字空 ⇒ 对所有 `X` 差型 `F_d ≡ 0`；
  由此 `proj_H X` 单射、每个非空物理高度的真横向纤维至少
  `|X|` 点、`Y` 只有一个真实 p 坐标、删去全 p 轴得真横向
  谱对 `(projH45 X, transFibre45 Y z₀)`，并接 graph-over-tiling
  显式补集提升。
* **两支非空真例**：普通支 `ex45_ordinary`（`ZMod 2 × ZMod 1
  × ZMod 1` 全集，2 点）；特殊支 `ex45_special`（单点集，
  空 selector 真存在）。两例均真调用对应支定理。

## 边界

三平方/任意指数顶层未闭合，本模块不标过 Lean；不改旧定义、
根 import，不 commit/push，不公开。Terra 内核本项无真实消费点，
未迁移。
-/

namespace PaqBRC.SquareBatch45B

open Finset

variable {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]
  [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero (r ^ c)]

/-- 字面三轴点。 -/
abbrev Pt45 (p q r a b c : ℕ) :=
  ZMod (p ^ a) × ZMod (q ^ b) × ZMod (r ^ c)

/-- 横向地址 `H = C_(q^b) × C_(r^c)`。 -/
abbrev Trans45 (q r b c : ℕ) := ZMod (q ^ b) × ZMod (r ^ c)

/-- 横向字符 `χ_d(η)`。 -/
noncomputable def transChar45 (d η : Trans45 q r b c) : ℂ :=
  ZMod.stdAddChar (η.1 * d.1) * ZMod.stdAddChar (η.2 * d.2)

/-- 派单的 `F_d(z) = ∑_{y:(z,y)∈Y} χ_d(y)`。 -/
noncomputable def fibreF45 (Y : Finset (Pt45 p q r a b c))
    (d : Trans45 q r b c) (z : ZMod (p ^ a)) : ℂ :=
  ∑ η : Trans45 q r b c,
    if (z, η.1, η.2) ∈ Y then transChar45 d η else 0

/-- `F_d` 沿 p 轴的 Fourier 系数（符号同 `ZMod.dft`）。 -/
noncomputable def pFourier45 (Y : Finset (Pt45 p q r a b c))
    (d : Trans45 q r b c) (k : ZMod (p ^ a)) : ℂ :=
  ∑ z : ZMod (p ^ a), ZMod.stdAddChar (-(z * k)) * fibreF45 Y d z

/-- p 轴频率原始：值不被 `p` 整除（素数幂轴上即满阶）。 -/
def primFreq45 (p : ℕ) {a : ℕ} (k : ZMod (p ^ a)) : Prop :=
  ¬ p ∣ k.val

/-- pTOP 步长 `p^(a-1)`。 -/
def topStep45 (p a : ℕ) : ZMod (p ^ a) := ((p ^ (a - 1) : ℕ) : ZMod (p ^ a))

/-- p-old：坐标 mod `p^(a-1)` 的自然数代表。 -/
def oldOf45 (p a : ℕ) (z : ZMod (p ^ a)) : ℕ := z.val % p ^ (a - 1)

/-- 物理 pTOP 数字。 -/
def topDigit45 (p a : ℕ) (z : ZMod (p ^ a)) : ZMod p :=
  ((z.val / p ^ (a - 1) : ℕ) : ZMod p)

/-- pLOW 数字：p 坐标 mod `p`。 -/
def lowDigit45 (p a : ℕ) (z : ZMod (p ^ a)) : ZMod p :=
  ((z.val % p : ℕ) : ZMod p)

/-- old + TOP 数字的物理坐标。 -/
def grid45 (p a old : ℕ) (t : ZMod p) : ZMod (p ^ a) :=
  ((old + t.val * p ^ (a - 1) : ℕ) : ZMod (p ^ a))

/-- 横向差型。 -/
def diffType45 (x x' : Pt45 p q r a b c) : Trans45 q r b c :=
  (x'.2.1 - x.2.1, x'.2.2 - x.2.2)

/-- `d` 被 `X` 的某个满 p-order 差以字面横向差型 `d` 覆盖。 -/
def FullOrderDiff45 (X : Finset (Pt45 p q r a b c))
    (d : Trans45 q r b c) : Prop :=
  ∃ x ∈ X, ∃ x' ∈ X, ¬ p ∣ (x'.1 - x.1).val ∧ diffType45 x x' = d

/-- 差型覆盖输入：同 pLOW 层不同行的横向差型均被满阶差覆盖。
不宣称所有 `X` 自动满足。 -/
def Coverage45 (X : Finset (Pt45 p q r a b c)) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
    lowDigit45 p a x.1 = lowDigit45 p a x'.1 →
    FullOrderDiff45 X (diffType45 x x')

/-- p-old 的有限指标类型。 -/
abbrev Old45 (p a : ℕ) := Fin (p ^ (a - 1))

/-- 坐标的 p-old 指标。 -/
def oldFin45 (z : ZMod (p ^ a)) : Old45 p a :=
  ⟨oldOf45 p a z, Nat.mod_lt _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _)⟩

/-- selector 选中的 `Y` 点：每 old 取指定物理 TOP 数字。 -/
def selected45 (Y : Finset (Pt45 p q r a b c))
    (pick : Old45 p a → ZMod p) : Finset (Pt45 p q r a b c) :=
  Y.filter fun y => topDigit45 p a y.1 = pick (oldFin45 y.1)

/-- `X` 的 pLOW 层。 -/
def lowLayer45 (X : Finset (Pt45 p q r a b c)) (t : ZMod p) :
    Finset (Pt45 p q r a b c) :=
  X.filter fun x => lowDigit45 p a x.1 = t

/-- 横向投影 `proj_H X`。 -/
def projH45 (X : Finset (Pt45 p q r a b c)) : Finset (Trans45 q r b c) :=
  X.image fun x => (x.2.1, x.2.2)

/-- 物理高度 `z₀` 处的真横向纤维。 -/
def transFibre45 (Y : Finset (Pt45 p q r a b c)) (z₀ : ZMod (p ^ a)) :
    Finset (Trans45 q r b c) :=
  Finset.univ.filter fun η => (z₀, η.1, η.2) ∈ Y

/-- selector 的全 pTOP 原像：与选中点同 old、同横向地址的全部
物理点（每个 old 的全部 TOP 数字）。 -/
def periodicPreimage45 (Y : Finset (Pt45 p q r a b c))
    (pick : Old45 p a → ZMod p) : Finset (Pt45 p q r a b c) :=
  (selected45 Y pick).biUnion fun y₀ =>
    Finset.univ.image fun t : ZMod p =>
      (grid45 p a (oldOf45 p a y₀.1) t, y₀.2.1, y₀.2.2)

/-! ## 1. 字符与坐标基础引理 -/

theorem star_stdAddChar45 {n : ℕ} [NeZero n] (t : ZMod n) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, Complex.star_def, ← Complex.inv_eq_conj]
  simp [ZMod.stdAddChar_apply]

theorem star_std_mul_std45 {n : ℕ} [NeZero n] (u v : ZMod n) :
    star (ZMod.stdAddChar u) * ZMod.stdAddChar v
      = ZMod.stdAddChar (v - u) := by
  rw [star_stdAddChar45, ← AddChar.map_add_eq_mul]
  congr 1
  abel

theorem transChar45_norm (d η : Trans45 q r b c) :
    ‖transChar45 d η‖ = 1 := by
  simp [transChar45, ZMod.stdAddChar_apply, Circle.norm_coe]

theorem star_transChar45_mul (d d' η : Trans45 q r b c) :
    star (transChar45 d η) * transChar45 d' η
      = transChar45 (d' - d) η := by
  calc star (transChar45 d η) * transChar45 d' η
      = (star (ZMod.stdAddChar (η.1 * d.1))
          * ZMod.stdAddChar (η.1 * d'.1))
        * (star (ZMod.stdAddChar (η.2 * d.2))
          * ZMod.stdAddChar (η.2 * d'.2)) := by
        unfold transChar45; rw [star_mul]; ring
    _ = transChar45 (d' - d) η := by
        show _ = transChar45 (d'.1 - d.1, d'.2 - d.2) η
        unfold transChar45
        rw [star_std_mul_std45, star_std_mul_std45]
        congr 1 <;> congr 1 <;> ring

theorem transChar45_sub (x x' : Pt45 p q r a b c) (η : Trans45 q r b c) :
    transChar45 (diffType45 x x') η
      = star (transChar45 (x.2.1, x.2.2) η)
        * transChar45 (x'.2.1, x'.2.2) η := by
  exact (star_transChar45_mul (x.2.1, x.2.2) (x'.2.1, x'.2.2) η).symm

/-- 字面行 Gram 项的分解：p 相位 × 横向字符。 -/
theorem star_productChar_mul (x x' y : Pt45 p q r a b c) :
    star (productChar x y) * productChar x' y
      = ZMod.stdAddChar ((x'.1 - x.1) * y.1)
        * transChar45 (diffType45 x x') (y.2.1, y.2.2) := by
  calc star (productChar x y) * productChar x' y
      = (star (ZMod.stdAddChar (x.1 * y.1))
          * ZMod.stdAddChar (x'.1 * y.1))
        * ((star (ZMod.stdAddChar (x.2.1 * y.2.1))
            * ZMod.stdAddChar (x'.2.1 * y.2.1))
          * (star (ZMod.stdAddChar (x.2.2 * y.2.2))
            * ZMod.stdAddChar (x'.2.2 * y.2.2))) := by
        unfold productChar; rw [star_mul, star_mul]; ring
    _ = ZMod.stdAddChar ((x'.1 - x.1) * y.1)
        * transChar45 (diffType45 x x') (y.2.1, y.2.2) := by
        unfold transChar45 diffType45
        simp only [Prod.fst, Prod.snd]
        rw [star_std_mul_std45, star_std_mul_std45, star_std_mul_std45]
        congr 1
        · congr 1; ring
        · congr 1 <;> congr 1 <;> ring

theorem productChar_symm45 (x y : Pt45 p q r a b c) :
    productChar y x = productChar x y := by
  simp only [productChar, mul_comm]

theorem pow_eq_mul_top (ha : 1 ≤ a) : p ^ a = p ^ (a - 1) * p := by
  nth_rewrite 1 [← Nat.sub_add_cancel ha]
  rw [pow_succ]

theorem topDigit45_val_lt (hp : 0 < p) (ha : 1 ≤ a) (z : ZMod (p ^ a)) :
    z.val / p ^ (a - 1) < p := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos hp _)]
  have h : p * p ^ (a - 1) = p ^ a := by
    rw [mul_comm]; exact (pow_eq_mul_top (p := p) ha).symm
  rw [h]; exact ZMod.val_lt z

theorem grid45_val (hp : 0 < p) (ha : 1 ≤ a) {old : ℕ}
    (hold : old < p ^ (a - 1)) (t : ZMod p) :
    (grid45 p a old t).val = old + t.val * p ^ (a - 1) := by
  apply ZMod.val_natCast_of_lt
  have ht : t.val < p := ZMod.val_lt t
  have hM : 0 < p ^ (a - 1) := pow_pos hp _
  calc old + t.val * p ^ (a - 1)
      < p ^ (a - 1) + (p - 1) * p ^ (a - 1) := by
        apply Nat.add_lt_add_of_lt_of_le hold
        exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ht)
    _ = p ^ a := by
        rw [pow_eq_mul_top ha]
        cases p with
        | zero => simp at hp
        | succ n => simp [Nat.succ_mul]; ring

theorem oldOf45_grid45 (hp : 0 < p) (ha : 1 ≤ a) {old : ℕ}
    (hold : old < p ^ (a - 1)) (t : ZMod p) :
    oldOf45 p a (grid45 p a old t) = old := by
  unfold oldOf45
  rw [grid45_val hp ha hold, mul_comm t.val, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hold

theorem topDigit45_grid45 (hp : 0 < p) (ha : 1 ≤ a) {old : ℕ}
    (hold : old < p ^ (a - 1)) (t : ZMod p) :
    topDigit45 p a (grid45 p a old t) = t := by
  unfold topDigit45
  rw [grid45_val hp ha hold, mul_comm t.val,
    Nat.add_mul_div_left _ _ (pow_pos hp _),
    Nat.div_eq_of_lt hold, zero_add, ZMod.natCast_zmod_val]

theorem eq_grid45_old_topDigit (hp : 0 < p) (ha : 1 ≤ a)
    (z : ZMod (p ^ a)) :
    z = grid45 p a (oldOf45 p a z) (topDigit45 p a z) := by
  have hdig : (topDigit45 p a z).val = z.val / p ^ (a - 1) := by
    unfold topDigit45
    rw [ZMod.val_natCast_of_lt (topDigit45_val_lt hp ha z)]
  unfold grid45 oldOf45
  rw [hdig, mul_comm (z.val / p ^ (a - 1)), Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem grid45_eq_old_add (old : ℕ) (t : ZMod p) :
    grid45 p a old t
      = ((old : ℕ) : ZMod (p ^ a)) + t.val • topStep45 p a := by
  simp only [grid45, topStep45, Nat.cast_add, Nat.cast_mul, nsmul_eq_mul,
    mul_comm ((t.val : ℕ) : ZMod (p ^ a))]

theorem nsmul_topStep45_congr (ha : 1 ≤ a) {m n : ℕ} (h : m % p = n % p) :
    m • topStep45 p a = n • topStep45 p a := by
  unfold topStep45
  rw [nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  rw [ZMod.natCast_eq_natCast_iff]
  have hmod : m ≡ n [MOD p] := h
  have := hmod.mul_right' (p ^ (a - 1))
  rwa [mul_comm p (p ^ (a - 1)), ← pow_eq_mul_top (p := p) ha] at this


theorem grid45_add_topStep (ha : 1 ≤ a) (old : ℕ) (t : ZMod p) :
    grid45 p a old (t + 1) = grid45 p a old t + topStep45 p a := by
  rw [grid45_eq_old_add, grid45_eq_old_add]
  have hval : (t + 1).val % p = (t.val + 1) % p := by
    have hmod : (t + 1).val ≡ t.val + 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact hmod
  have hnsmul : (t + 1).val • topStep45 p a
      = t.val • topStep45 p a + topStep45 p a := by
    rw [nsmul_topStep45_congr ha hval, succ_nsmul]
  rw [hnsmul, add_assoc]

theorem oldOf45_add_topStep (hp : 0 < p) (ha : 1 ≤ a) (z : ZMod (p ^ a)) :
    oldOf45 p a (z + topStep45 p a) = oldOf45 p a z := by
  have hold : oldOf45 p a z < p ^ (a - 1) :=
    Nat.mod_lt _ (pow_pos hp _)
  conv_lhs => rw [eq_grid45_old_topDigit hp ha z]
  rw [← grid45_add_topStep ha, oldOf45_grid45 hp ha hold]

theorem topDigit45_add_topStep (hp : 0 < p) (ha : 1 ≤ a)
    (z : ZMod (p ^ a)) :
    topDigit45 p a (z + topStep45 p a) = topDigit45 p a z + 1 := by
  have hold : oldOf45 p a z < p ^ (a - 1) :=
    Nat.mod_lt _ (pow_pos hp _)
  conv_lhs => rw [eq_grid45_old_topDigit hp ha z]
  rw [← grid45_add_topStep ha, topDigit45_grid45 hp ha hold]

theorem oldFin45_grid45 (hp : 0 < p) (ha : 1 ≤ a) (i : Old45 p a)
    (t : ZMod p) : oldFin45 (grid45 p a i.val t) = i :=
  Fin.ext (oldOf45_grid45 hp ha i.isLt t)

/-- grid 坐标与 `(old, TOP 数字)` 的双射。 -/
def gridEquiv45 (hp : 0 < p) (ha : 1 ≤ a) :
    Old45 p a × ZMod p ≃ ZMod (p ^ a) where
  toFun it := grid45 p a it.1.val it.2
  invFun z := (oldFin45 z, topDigit45 p a z)
  left_inv it := Prod.ext (oldFin45_grid45 hp ha it.1 it.2)
    (topDigit45_grid45 hp ha it.1.isLt it.2)
  right_inv z := (eq_grid45_old_topDigit hp ha z).symm

theorem sum_grid45 (hp : 0 < p) (ha : 1 ≤ a) (f : ZMod (p ^ a) → ℂ) :
    ∑ z : ZMod (p ^ a), f z
      = ∑ i : Old45 p a, ∑ t : ZMod p, f (grid45 p a i.val t) := by
  calc ∑ z : ZMod (p ^ a), f z
      = ∑ it : Old45 p a × ZMod p, f (grid45 p a it.1.val it.2) :=
        (Fintype.sum_equiv (gridEquiv45 (p := p) (a := a) hp ha)
          (fun it => f (grid45 p a it.1.val it.2)) f
          (fun _ => rfl)).symm
    _ = ∑ i : Old45 p a, ∑ t : ZMod p, f (grid45 p a i.val t) :=
        Fintype.sum_prod_type _

theorem castHom_eq_lowDigit45 (ha : 1 ≤ a) (z : ZMod (p ^ a)) :
    ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt ha)) (ZMod p) z
      = lowDigit45 p a z := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  simp [lowDigit45, ZMod.natCast_mod]

theorem not_dvd_sub_val_of_low_ne (ha : 1 ≤ a) {u v : ZMod (p ^ a)}
    (h : lowDigit45 p a u ≠ lowDigit45 p a v) :
    ¬ p ∣ (v - u).val := by
  intro hdvd
  apply h
  have hcast : ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt ha))
      (ZMod p) (v - u) = 0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (v - u)]
    simp only [map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [map_sub, castHom_eq_lowDigit45 ha, castHom_eq_lowDigit45 ha,
    sub_eq_zero] at hcast
  exact hcast.symm

theorem dvd_val_of_low_eq (ha : 1 ≤ a) {u v : ZMod (p ^ a)}
    (h : lowDigit45 p a u = lowDigit45 p a v) :
    p ∣ (v - u).val := by
  have hcast : ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt ha))
      (ZMod p) (v - u) = 0 := by
    rw [map_sub, castHom_eq_lowDigit45 ha, castHom_eq_lowDigit45 ha, h,
      sub_self]
  have h2 : ((v - u).val : ZMod p) = 0 := by
    have := hcast
    conv_lhs at this => rw [← ZMod.natCast_zmod_val (v - u)]
    simpa using this
  exact (ZMod.natCast_eq_zero_iff _ _).mp h2

theorem mul_topStep45_eq_zero_of_dvd (ha : 1 ≤ a) {Δ : ZMod (p ^ a)}
    (h : p ∣ Δ.val) : Δ * topStep45 p a = 0 := by
  obtain ⟨k, hk⟩ := h
  unfold topStep45
  conv_lhs => rw [← ZMod.natCast_zmod_val Δ]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  refine ⟨k, ?_⟩
  rw [hk, pow_eq_mul_top ha]
  ring

/-! ## 2. 接收器：原始频率消失 ⇒ `F_d` pTOP 不变 -/

theorem fibreF45_eq_inv_sum (Y : Finset (Pt45 p q r a b c))
    (d : Trans45 q r b c) (z : ZMod (p ^ a)) :
    fibreF45 Y d z
      = (((p ^ a : ℕ) : ℂ))⁻¹
        * ∑ k : ZMod (p ^ a),
            ZMod.stdAddChar (k * z) * pFourier45 Y d k := by
  have hdft : ∀ k : ZMod (p ^ a),
      ZMod.dft (fibreF45 Y d) k = pFourier45 Y d k := by
    intro k
    rw [ZMod.dft_apply]
    unfold pFourier45
    apply Finset.sum_congr rfl
    intro z' _
    rw [smul_eq_mul]
  have h := congrFun (LinearEquiv.symm_apply_apply
    (ZMod.dft (N := p ^ a)) (fibreF45 Y d)) z
  rw [ZMod.invDFT_apply] at h
  simp only [smul_eq_mul] at h
  rw [Finset.sum_congr rfl (fun k _ => by rw [hdft k])] at h
  exact h.symm

/-- **接收器**：输入「每个被覆盖差型 `d` 的全部 p-原始频率
消失」中单个 `d` 的消失，由 p 轴有限 Fourier 反演得 `F_d`
在 pTOP 平移下不变。 -/
theorem fibreF45_top_invariant_of_vanish (ha : 1 ≤ a)
    {Y : Finset (Pt45 p q r a b c)} {d : Trans45 q r b c}
    (hvan : ∀ k : ZMod (p ^ a), primFreq45 p k → pFourier45 Y d k = 0)
    (z : ZMod (p ^ a)) :
    fibreF45 Y d (z + topStep45 p a) = fibreF45 Y d z := by
  rw [fibreF45_eq_inv_sum, fibreF45_eq_inv_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : primFreq45 p k
  · rw [hvan k hk, mul_zero, mul_zero]
  · have hdvd : p ∣ k.val := not_not.mp hk
    have harg : k * (z + topStep45 p a) = k * z := by
      rw [mul_add, mul_topStep45_eq_zero_of_dvd ha hdvd, add_zero]
    rw [harg]

theorem fibreF45_add_nsmul_topStep {Y : Finset (Pt45 p q r a b c)}
    {d : Trans45 q r b c}
    (hinv : ∀ z, fibreF45 Y d (z + topStep45 p a) = fibreF45 Y d z)
    (z : ZMod (p ^ a)) (n : ℕ) :
    fibreF45 Y d (z + n • topStep45 p a) = fibreF45 Y d z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, hinv, ih]

theorem fibreF45_grid45_eq_of_invariant (ha : 1 ≤ a)
    {Y : Finset (Pt45 p q r a b c)} {d : Trans45 q r b c}
    (hinv : ∀ z, fibreF45 Y d (z + topStep45 p a) = fibreF45 Y d z)
    (old : ℕ) (t t' : ZMod p) :
    fibreF45 Y d (grid45 p a old t) = fibreF45 Y d (grid45 p a old t') := by
  have h1 : fibreF45 Y d (grid45 p a old t)
      = fibreF45 Y d (((old : ℕ) : ZMod (p ^ a))) := by
    rw [grid45_eq_old_add]
    exact fibreF45_add_nsmul_topStep hinv _ _
  have h2 : fibreF45 Y d (grid45 p a old t')
      = fibreF45 Y d (((old : ℕ) : ZMod (p ^ a))) := by
    rw [grid45_eq_old_add]
    exact fibreF45_add_nsmul_topStep hinv _ _
  rw [h1, h2]

/-! ## 3. 覆盖：跨层差自满阶，层内差由覆盖输入 -/

theorem fullOrderDiff45_of_low_ne {X : Finset (Pt45 p q r a b c)}
    (ha : 1 ≤ a) {x x' : Pt45 p q r a b c} (hx : x ∈ X) (hx' : x' ∈ X)
    (h : lowDigit45 p a x.1 ≠ lowDigit45 p a x'.1) :
    FullOrderDiff45 X (diffType45 x x') :=
  ⟨x, hx, x', hx', not_dvd_sub_val_of_low_ne ha h, rfl⟩

theorem fullOrderDiff45_of_coverage {X : Finset (Pt45 p q r a b c)}
    (ha : 1 ≤ a) (hcov : Coverage45 X)
    {x x' : Pt45 p q r a b c} (hx : x ∈ X) (hx' : x' ∈ X)
    (hne : x ≠ x') :
    FullOrderDiff45 X (diffType45 x x') := by
  by_cases hlow : lowDigit45 p a x.1 = lowDigit45 p a x'.1
  · exact hcov x hx x' hx' hne hlow
  · exact fullOrderDiff45_of_low_ne ha hx hx' hlow

/-- 消失输入的统一形态：对每个被覆盖差型，全部 p-原始频率
消失（45A 供给，本模块不证）。 -/
def VanishSupply45 (X Y : Finset (Pt45 p q r a b c)) : Prop :=
  ∀ d : Trans45 q r b c, FullOrderDiff45 X d →
    ∀ k : ZMod (p ^ a), primFreq45 p k → pFourier45 Y d k = 0

theorem fibreF45_invariant_of_coverage_vanish (ha : 1 ≤ a)
    {X Y : Finset (Pt45 p q r a b c)} (hcov : Coverage45 X)
    (hvan : VanishSupply45 X Y)
    {x x' : Pt45 p q r a b c} (hx : x ∈ X) (hx' : x' ∈ X)
    (hne : x ≠ x') (z : ZMod (p ^ a)) :
    fibreF45 Y (diffType45 x x') (z + topStep45 p a)
      = fibreF45 Y (diffType45 x x') z :=
  fibreF45_top_invariant_of_vanish ha
    (hvan _ (fullOrderDiff45_of_coverage ha hcov hx hx' hne)) z

/-! ## 4. 空 selector ⇒ `F_d ≡ 0`（对所有差型） -/

theorem selected45_eq_empty_iff {Y : Finset (Pt45 p q r a b c)}
    {pick : Old45 p a → ZMod p} :
    selected45 Y pick = ∅
      ↔ ∀ y ∈ Y, topDigit45 p a y.1 ≠ pick (oldFin45 y.1) := by
  exact Finset.filter_eq_empty_iff

theorem fibreF45_eq_zero_of_selected_empty (hp : 0 < p) (ha : 1 ≤ a)
    {Y : Finset (Pt45 p q r a b c)} {d : Trans45 q r b c}
    (hinv : ∀ z, fibreF45 Y d (z + topStep45 p a) = fibreF45 Y d z)
    {pick : Old45 p a → ZMod p} (hempty : selected45 Y pick = ∅)
    (z : ZMod (p ^ a)) :
    fibreF45 Y d z = 0 := by
  have hFz : fibreF45 Y d z
      = fibreF45 Y d (grid45 p a (oldOf45 p a z) (pick (oldFin45 z))) := by
    conv_lhs => rw [eq_grid45_old_topDigit hp ha z]
    exact fibreF45_grid45_eq_of_invariant ha hinv _ _ _
  rw [hFz]
  unfold fibreF45
  apply Finset.sum_eq_zero
  intro η _
  by_cases hmem : (grid45 p a (oldOf45 p a z) (pick (oldFin45 z)),
      η.1, η.2) ∈ Y
  · exfalso
    have hold : oldOf45 p a z < p ^ (a - 1) :=
      Nat.mod_lt _ (pow_pos hp _)
    have hne := (selected45_eq_empty_iff.mp hempty) _ hmem
    apply hne
    show topDigit45 p a (grid45 p a (oldOf45 p a z) (pick (oldFin45 z)))
      = pick (oldFin45 (grid45 p a (oldOf45 p a z) (pick (oldFin45 z))))
    rw [topDigit45_grid45 hp ha hold]
    congr 1
    exact Fin.ext (oldOf45_grid45 hp ha hold _).symm
  · simp [hmem]

theorem fibreF45_eq_zero_of_coverage_vanish_empty (hp : 0 < p)
    (ha : 1 ≤ a) {X Y : Finset (Pt45 p q r a b c)}
    (hcov : Coverage45 X) (hvan : VanishSupply45 X Y)
    {pick : Old45 p a → ZMod p} (hempty : selected45 Y pick = ∅)
    {x x' : Pt45 p q r a b c} (hx : x ∈ X) (hx' : x' ∈ X)
    (hne : x ≠ x') (z : ZMod (p ^ a)) :
    fibreF45 Y (diffType45 x x') z = 0 :=
  fibreF45_eq_zero_of_selected_empty hp ha
    (fun z' => fibreF45_invariant_of_coverage_vanish ha hcov hvan
      hx hx' hne z') hempty z

/-! ## 5. 正交向量计数界（真实计数工具） -/

theorem card_le_of_orthogonal45 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℂ)
    (horth : ∀ i j, i ≠ j → ∑ k, star (v i k) * v j k = 0)
    (hnorm : ∀ i, ∑ k, star (v i k) * v i k ≠ 0) :
    Fintype.card ι ≤ Fintype.card κ := by
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h := congrArg (fun w : κ → ℂ => ∑ k, star (v i k) * w k) hg
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    have hsum : ∑ k, star (v i k) * (∑ j ∈ s, g j • v j) k
        = ∑ j ∈ s, g j * (∑ k, star (v i k) * v j k) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsum] at h
    have hsingle : ∑ j ∈ s, g j * (∑ k, star (v i k) * v j k)
        = g i * (∑ k, star (v i k) * v i k) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [horth i j (Ne.symm hji), mul_zero]
      · intro hi'
        exact absurd hi hi'
    rw [hsingle] at h
    exact (mul_eq_zero.mp h).resolve_right (hnorm i)
  have hle := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card] at hle


/-! ## 6. selector 分组求和与行 Gram 的 `1/p` 恒等式 -/

theorem selected45_sum_eq (hp : 0 < p) (ha : 1 ≤ a)
    (Y : Finset (Pt45 p q r a b c)) (pick : Old45 p a → ZMod p)
    (d : Trans45 q r b c) (g : Old45 p a → ℂ) :
    ∑ y ∈ selected45 Y pick,
        g (oldFin45 y.1) * transChar45 d (y.2.1, y.2.2)
      = ∑ i : Old45 p a,
          g i * fibreF45 Y d (grid45 p a i.val (pick i)) := by
  have hRHS : ∑ i : Old45 p a,
        g i * fibreF45 Y d (grid45 p a i.val (pick i))
      = ∑ it ∈ (Finset.univ ×ˢ Finset.univ).filter
            (fun it : Old45 p a × Trans45 q r b c =>
              (grid45 p a it.1.val (pick it.1), it.2.1, it.2.2) ∈ Y),
          g it.1 * transChar45 d it.2 := by
    rw [Finset.sum_filter, Finset.sum_product Finset.univ Finset.univ
      (fun it : Old45 p a × Trans45 q r b c =>
        if (grid45 p a it.1.val (pick it.1), it.2.1, it.2.2) ∈ Y
        then g it.1 * transChar45 d it.2 else 0)]
    apply Finset.sum_congr rfl
    intro i _
    unfold fibreF45
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro η _
    by_cases hmem : (grid45 p a i.val (pick i), η.1, η.2) ∈ Y <;>
      simp [hmem]
  rw [hRHS]
  apply Finset.sum_bij'
    (fun (y : Pt45 p q r a b c) (_ : y ∈ selected45 Y pick) =>
      (oldFin45 y.1, (y.2.1, y.2.2)))
    (fun (it : Old45 p a × Trans45 q r b c)
        (_ : it ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun it : Old45 p a × Trans45 q r b c =>
            (grid45 p a it.1.val (pick it.1), it.2.1, it.2.2) ∈ Y)) =>
      (grid45 p a it.1.val (pick it.1), it.2.1, it.2.2))
  · intro y hy
    have hy' : y ∈ Y ∧ topDigit45 p a y.1 = pick (oldFin45 y.1) :=
      Finset.mem_filter.mp hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      ?_⟩
    have hy1 : y.1 = grid45 p a (oldOf45 p a y.1) (pick (oldFin45 y.1)) := by
      conv_lhs => rw [eq_grid45_old_topDigit hp ha y.1]
      rw [hy'.2]
    show (grid45 p a (oldOf45 p a y.1) (pick (oldFin45 y.1)),
      y.2.1, y.2.2) ∈ Y
    rw [← hy1]
    exact hy'.1
  · intro it hit
    rw [Finset.mem_filter] at hit
    refine Finset.mem_filter.mpr ⟨hit.2, ?_⟩
    show topDigit45 p a (grid45 p a it.1.val (pick it.1))
      = pick (oldFin45 (grid45 p a it.1.val (pick it.1)))
    rw [topDigit45_grid45 hp ha it.1.isLt, oldFin45_grid45 hp ha]
  · intro y hy
    have hy' : y ∈ Y ∧ topDigit45 p a y.1 = pick (oldFin45 y.1) :=
      Finset.mem_filter.mp hy
    apply Prod.ext
    · show grid45 p a (oldFin45 y.1).val (pick (oldFin45 y.1)) = y.1
      nth_rewrite 3 [eq_grid45_old_topDigit hp ha y.1]
      show grid45 p a (oldOf45 p a y.1) (pick (oldFin45 y.1))
        = grid45 p a (oldOf45 p a y.1) (topDigit45 p a y.1)
      rw [hy'.2]
    · rfl
  · intro it _
    apply Prod.ext
    · exact oldFin45_grid45 hp ha it.1 (pick it.1)
    · rfl
  · intro y _
    rfl

theorem sum_Y_eq_sum_height45 (Y : Finset (Pt45 p q r a b c))
    (w : ZMod (p ^ a) → Trans45 q r b c → ℂ) :
    ∑ y ∈ Y, w y.1 (y.2.1, y.2.2)
      = ∑ z : ZMod (p ^ a), ∑ η : Trans45 q r b c,
          (if (z, η.1, η.2) ∈ Y then w z η else 0) := by
  have hRHS : (∑ z : ZMod (p ^ a), ∑ η : Trans45 q r b c,
        if (z, η.1, η.2) ∈ Y then w z η else 0)
      = ∑ it ∈ (Finset.univ ×ˢ Finset.univ).filter
            (fun it : ZMod (p ^ a) × Trans45 q r b c =>
              (it.1, it.2.1, it.2.2) ∈ Y),
          w it.1 it.2 := by
    rw [Finset.sum_filter, Finset.sum_product Finset.univ Finset.univ
      (fun it : ZMod (p ^ a) × Trans45 q r b c =>
        if (it.1, it.2.1, it.2.2) ∈ Y then w it.1 it.2 else 0)]
  rw [hRHS]
  apply Finset.sum_bij'
    (fun (y : Pt45 p q r a b c) (_ : y ∈ Y) => (y.1, (y.2.1, y.2.2)))
    (fun (it : ZMod (p ^ a) × Trans45 q r b c)
        (_ : it ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun it : ZMod (p ^ a) × Trans45 q r b c =>
            (it.1, it.2.1, it.2.2) ∈ Y)) =>
      (it.1, it.2.1, it.2.2))
  · intro y hy
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      hy⟩
  · intro it hit
    exact (Finset.mem_filter.mp hit).2
  · intro y _
    rfl
  · intro it _
    rfl
  · intro y _
    rfl

theorem std_mul_grid45_of_dvd (ha : 1 ≤ a) {Δ : ZMod (p ^ a)}
    (hΔ : p ∣ Δ.val) (old : ℕ) (t : ZMod p) :
    ZMod.stdAddChar (Δ * grid45 p a old t)
      = ZMod.stdAddChar (Δ * ((old : ℕ) : ZMod (p ^ a))) := by
  congr 1
  rw [grid45_eq_old_add, mul_add]
  have h0 : Δ * (t.val • topStep45 p a) = 0 := by
    rw [nsmul_eq_mul, ← mul_assoc, mul_comm Δ ((t.val : ℕ) : ZMod (p ^ a)),
      mul_assoc, mul_topStep45_eq_zero_of_dvd ha hΔ, mul_zero]
  rw [h0, add_zero]

/-- 真实计数恒等式：selector 上的加权和乘 `p` 等于全 `Y`
加权和（`F_d` 不变 + 相位与 TOP 数字无关）。 -/
theorem p_mul_selected45_sum_eq (hp : 0 < p) (ha : 1 ≤ a)
    {Y : Finset (Pt45 p q r a b c)} {d : Trans45 q r b c}
    (hinv : ∀ z, fibreF45 Y d (z + topStep45 p a) = fibreF45 Y d z)
    {Δ : ZMod (p ^ a)} (hΔ : p ∣ Δ.val)
    (pick : Old45 p a → ZMod p) :
    (p : ℂ) * (∑ y ∈ selected45 Y pick,
        ZMod.stdAddChar (Δ * y.1) * transChar45 d (y.2.1, y.2.2))
      = ∑ y ∈ Y, ZMod.stdAddChar (Δ * y.1)
          * transChar45 d (y.2.1, y.2.2) := by
  have hsel : ∑ y ∈ selected45 Y pick,
        ZMod.stdAddChar (Δ * y.1) * transChar45 d (y.2.1, y.2.2)
      = ∑ i : Old45 p a,
          ZMod.stdAddChar (Δ * ((i.val : ℕ) : ZMod (p ^ a)))
            * fibreF45 Y d (grid45 p a i.val 0) := by
    have h := selected45_sum_eq hp ha Y pick d
      (fun i => ZMod.stdAddChar (Δ * grid45 p a i.val (pick i)))
    calc ∑ y ∈ selected45 Y pick,
          ZMod.stdAddChar (Δ * y.1) * transChar45 d (y.2.1, y.2.2)
        = ∑ i : Old45 p a,
            ZMod.stdAddChar (Δ * grid45 p a i.val (pick i))
              * fibreF45 Y d (grid45 p a i.val (pick i)) := by
          rw [← h]
          apply Finset.sum_congr rfl
          intro y hy
          have hy' : y ∈ Y ∧ topDigit45 p a y.1 = pick (oldFin45 y.1) :=
            Finset.mem_filter.mp hy
          have hy1 : y.1
              = grid45 p a (oldFin45 y.1).val (pick (oldFin45 y.1)) := by
            nth_rewrite 1 [eq_grid45_old_topDigit hp ha y.1]
            show grid45 p a (oldOf45 p a y.1) (topDigit45 p a y.1)
              = grid45 p a (oldOf45 p a y.1) (pick (oldFin45 y.1))
            rw [hy'.2]
          conv_lhs => rw [hy1]
      _ = ∑ i : Old45 p a,
            ZMod.stdAddChar (Δ * ((i.val : ℕ) : ZMod (p ^ a)))
              * fibreF45 Y d (grid45 p a i.val 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [std_mul_grid45_of_dvd ha hΔ,
            fibreF45_grid45_eq_of_invariant ha hinv i.val (pick i) 0]
  have hfull : ∑ y ∈ Y, ZMod.stdAddChar (Δ * y.1)
        * transChar45 d (y.2.1, y.2.2)
      = ∑ i : Old45 p a, (p : ℂ) *
          (ZMod.stdAddChar (Δ * ((i.val : ℕ) : ZMod (p ^ a)))
            * fibreF45 Y d (grid45 p a i.val 0)) := by
    rw [sum_Y_eq_sum_height45 Y
      (fun z η => ZMod.stdAddChar (Δ * z) * transChar45 d η)]
    have hterm : ∀ z : ZMod (p ^ a),
        (∑ η : Trans45 q r b c,
          if (z, η.1, η.2) ∈ Y
          then ZMod.stdAddChar (Δ * z) * transChar45 d η else 0)
        = ZMod.stdAddChar (Δ * z) * fibreF45 Y d z := by
      intro z
      unfold fibreF45
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro η _
      by_cases hmem : (z, η.1, η.2) ∈ Y <;> simp [hmem]
    rw [Finset.sum_congr rfl (fun z _ => hterm z), sum_grid45 hp ha]
    apply Finset.sum_congr rfl
    intro i _
    have hconst : ∀ t : ZMod p,
        ZMod.stdAddChar (Δ * grid45 p a i.val t)
          * fibreF45 Y d (grid45 p a i.val t)
        = ZMod.stdAddChar (Δ * ((i.val : ℕ) : ZMod (p ^ a)))
          * fibreF45 Y d (grid45 p a i.val 0) := by
      intro t
      rw [std_mul_grid45_of_dvd ha hΔ,
        fibreF45_grid45_eq_of_invariant ha hinv i.val t 0]
    rw [Finset.sum_congr rfl (fun t _ => hconst t), Finset.sum_const,
      Finset.card_univ, ZMod.card p, nsmul_eq_mul]
  rw [hsel, hfull, Finset.mul_sum]

theorem gram_selected45_eq_zero (hp : 0 < p) (ha : 1 ≤ a)
    {X Y : Finset (Pt45 p q r a b c)} (hs : IsSpectralPair X Y)
    (hcov : Coverage45 X) (hvan : VanishSupply45 X Y)
    {x x' : Pt45 p q r a b c} (hx : x ∈ X) (hx' : x' ∈ X)
    (hne : x ≠ x') (hlow : lowDigit45 p a x.1 = lowDigit45 p a x'.1)
    (pick : Old45 p a → ZMod p) :
    ∑ y ∈ selected45 Y pick,
      star (productChar x y) * productChar x' y = 0 := by
  have hterm : ∀ y : Pt45 p q r a b c,
      star (productChar x y) * productChar x' y
        = ZMod.stdAddChar ((x'.1 - x.1) * y.1)
          * transChar45 (diffType45 x x') (y.2.1, y.2.2) :=
    fun y => star_productChar_mul x x' y
  have hfull : ∑ y ∈ Y, star (productChar x y) * productChar x' y = 0 := by
    have h := hs.symm.orthogonal x hx x' hx' hne
    unfold Selector.gram at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro y _
    rw [productChar_symm45 y x, productChar_symm45 y x']
  have hmul := p_mul_selected45_sum_eq hp ha
    (fun z => fibreF45_invariant_of_coverage_vanish ha hcov hvan
      hx hx' hne z)
    (dvd_val_of_low_eq ha hlow) pick
  rw [Finset.sum_congr rfl (fun y _ => hterm y)] at hfull ⊢
  rw [hfull] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left
    (by exact_mod_cast hp.ne')

theorem gram_selected45_self (x : Pt45 p q r a b c)
    (S : Finset (Pt45 p q r a b c)) :
    ∑ y ∈ S, star (productChar x y) * productChar x y = S.card := by
  have hterm : ∀ y ∈ S, star (productChar x y) * productChar x y = 1 := by
    intro y _
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, productChar_norm]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem lowLayer45_card_le_selected45 (hp : 0 < p) (ha : 1 ≤ a)
    {X Y : Finset (Pt45 p q r a b c)} (hs : IsSpectralPair X Y)
    (hcov : Coverage45 X) (hvan : VanishSupply45 X Y)
    (b : ZMod p) (pick : Old45 p a → ZMod p)
    (hne : (selected45 Y pick).Nonempty) :
    (lowLayer45 X b).card ≤ (selected45 Y pick).card := by
  have hle := card_le_of_orthogonal45
    (fun x : lowLayer45 X b => fun y : selected45 Y pick =>
      productChar x.val y.val)
    (fun x x' hxx' => by
      rw [Finset.sum_coe_sort (selected45 Y pick)
        (fun y => star (productChar x.val y) * productChar x'.val y)]
      apply gram_selected45_eq_zero hp ha hs hcov hvan
        (Finset.mem_filter.mp x.property).1
        (Finset.mem_filter.mp x'.property).1
        (fun h => hxx' (Subtype.ext h))
        (by rw [(Finset.mem_filter.mp x.property).2,
          (Finset.mem_filter.mp x'.property).2])
        pick)
    (fun x => by
      rw [Finset.sum_coe_sort (selected45 Y pick)
        (fun y => star (productChar x.val y) * productChar x.val y),
        gram_selected45_self]
      exact_mod_cast (Finset.card_pos.mpr hne).ne')
  simpa [Fintype.card_coe] using hle

/-! ## 7. 有限平均计数 -/

theorem sum_lowLayer45_card (X : Finset (Pt45 p q r a b c)) :
    ∑ b : ZMod p, (lowLayer45 X b).card = X.card := by
  have h : ∀ b : ZMod p, (lowLayer45 X b).card
      = ∑ x ∈ X, if lowDigit45 p a x.1 = b then 1 else 0 := by
    intro b
    unfold lowLayer45
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl (fun b _ => h b), Finset.sum_comm]
  simp

theorem sum_selected45_shift_card (Y : Finset (Pt45 p q r a b c))
    (pick : Old45 p a → ZMod p) :
    ∑ t : ZMod p, (selected45 Y (fun i => pick i + t)).card = Y.card := by
  have h : ∀ t : ZMod p, (selected45 Y (fun i => pick i + t)).card
      = ∑ y ∈ Y,
          if topDigit45 p a y.1 = pick (oldFin45 y.1) + t then 1 else 0 := by
    intro t
    unfold selected45
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl (fun t _ => h t), Finset.sum_comm]
  rw [Finset.sum_congr rfl (g := fun _ : Pt45 p q r a b c => 1) ?_]
  · simp
  · intro y _
    calc (∑ t : ZMod p,
          if topDigit45 p a y.1 = pick (oldFin45 y.1) + t then 1 else 0)
        = (if topDigit45 p a y.1
            = pick (oldFin45 y.1)
              + (topDigit45 p a y.1 - pick (oldFin45 y.1))
          then 1 else 0) := by
          apply Finset.sum_eq_single
          · intro t _ ht
            rw [if_neg]
            intro heq
            apply ht
            rw [heq]
            abel
          · simp
      _ = 1 := by simp


theorem eq_of_forall_le_sum_eq45 {ι : Type*} [Fintype ι]
    (f : ι → ℕ) (C : ℕ) (hle : ∀ i, f i ≤ C)
    (hsum : ∑ i, f i = Fintype.card ι * C) :
    ∀ i, f i = C := by
  intro i
  by_contra hi
  have hlt : ∑ j, f j < ∑ _j : ι, C :=
    Finset.sum_lt_sum (fun j _ => hle j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hi⟩
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum] at hlt
  exact lt_irrefl _ hlt

/-- **普通支计数与小谱对**：每个 selector 非空时，真实计数与
有限平均（selector 整体平移划分 `Y`、pLOW 层划分 `X`）给出
`p ∣ |X|`、每层与每个 selector 大小均为 `|X|/p`，并组成
实际小谱对 `(lowLayer45 X b, selected45 Y pick)`。 -/
theorem ordinary45_counting_small_pair (hp : p.Prime) (ha : 1 ≤ a)
    {X Y : Finset (Pt45 p q r a b c)} (hs : IsSpectralPair X Y)
    (hcov : Coverage45 X) (hvan : VanishSupply45 X Y)
    (hord : ∀ pick : Old45 p a → ZMod p,
      (selected45 Y pick).Nonempty) :
    p ∣ X.card
      ∧ (∀ b : ZMod p, p * (lowLayer45 X b).card = X.card)
      ∧ (∀ pick : Old45 p a → ZMod p,
          p * (selected45 Y pick).card = X.card)
      ∧ (∀ (b : ZMod p) (pick : Old45 p a → ZMod p),
          IsSpectralTable productChar (lowLayer45 X b)
            (selected45 Y pick)) := by
  have hbound : ∀ (b : ZMod p) (pick : Old45 p a → ZMod p),
      (lowLayer45 X b).card ≤ (selected45 Y pick).card :=
    fun b pick => lowLayer45_card_le_selected45 hp.pos ha hs hcov hvan
      b pick (hord pick)
  have hlayer_le : ∀ b : ZMod p, p * (lowLayer45 X b).card ≤ X.card := by
    intro b
    have hsum : ∑ t : ZMod p, (lowLayer45 X b).card
        ≤ ∑ t : ZMod p,
            (selected45 Y (fun _ => (0 : ZMod p) + t)).card :=
      Finset.sum_le_sum fun t _ => hbound b _
    rw [Finset.sum_const, Finset.card_univ, ZMod.card p, smul_eq_mul,
      sum_selected45_shift_card, ← hs.card_eq] at hsum
    exact hsum
  have hlayer_eq : ∀ b : ZMod p,
      p * (lowLayer45 X b).card = X.card := by
    apply eq_of_forall_le_sum_eq45 (fun b => p * (lowLayer45 X b).card)
      X.card hlayer_le
    rw [← Finset.mul_sum, sum_lowLayer45_card, ZMod.card p]
  have hsel_eq : ∀ pick : Old45 p a → ZMod p,
      p * (selected45 Y pick).card = X.card := by
    intro pick
    have hge : ∀ t : ZMod p,
        X.card ≤ p * (selected45 Y (fun i => pick i + t)).card := by
      intro t
      rw [← hlayer_eq 0]
      exact Nat.mul_le_mul_left p (hbound 0 _)
    have hsum : ∑ t : ZMod p,
          p * (selected45 Y (fun i => pick i + t)).card
        = Fintype.card (ZMod p) * X.card := by
      rw [← Finset.mul_sum, sum_selected45_shift_card, ← hs.card_eq,
        ZMod.card p]
    have hle : ∀ t : ZMod p,
        p * (selected45 Y (fun i => pick i + t)).card ≤ X.card := by
      -- 由下界与总和相等，用同一引理的对偶形式经取负改写为
      -- 直接反证：若某项大于 `X.card`，总和严格大于。
      intro t
      by_contra ht
      push_neg at ht
      have hlt : ∑ _t : ZMod p, X.card
          < ∑ t : ZMod p,
              p * (selected45 Y (fun i => pick i + t)).card :=
        Finset.sum_lt_sum (fun t _ => hge t)
          ⟨t, Finset.mem_univ t, ht⟩
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum] at hlt
      exact lt_irrefl _ hlt
    have h0 := eq_of_forall_le_sum_eq45
      (fun t => p * (selected45 Y (fun i => pick i + t)).card)
      X.card hle hsum 0
    simpa using h0
  refine ⟨⟨(lowLayer45 X 0).card, (hlayer_eq 0).symm⟩, hlayer_eq,
    hsel_eq, ?_⟩
  intro b pick
  have hcard : (selected45 Y pick).card = (lowLayer45 X b).card :=
    Nat.eq_of_mul_eq_mul_left hp.pos
      ((hsel_eq pick).trans (hlayer_eq b).symm)
  have hsmall : IsSpectralTable (fun y x => productChar x y)
      (selected45 Y pick) (lowLayer45 X b) := by
    refine ⟨hcard, ?_⟩
    intro x hx x' hx' hne
    unfold Selector.gram
    exact gram_selected45_eq_zero hp.pos ha hs hcov hvan
      (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx').1 hne
      (by rw [(Finset.mem_filter.mp hx).2,
        (Finset.mem_filter.mp hx').2]) pick
  have htrans := hsmall.transpose (fun y _ x _ => productChar_norm x y)
  exact htrans


/-! ## 8. selector 的全 pTOP 原像：周期真谱 -/

theorem eq_of_oldOf_snd_selected45 (hp : 0 < p) (ha : 1 ≤ a)
    {Y : Finset (Pt45 p q r a b c)} {pick : Old45 p a → ZMod p}
    {y₀ y₀' : Pt45 p q r a b c}
    (hy₀ : y₀ ∈ selected45 Y pick) (hy₀' : y₀' ∈ selected45 Y pick)
    (hold : oldOf45 p a y₀.1 = oldOf45 p a y₀'.1)
    (hsnd : y₀.2 = y₀'.2) : y₀ = y₀' := by
  have h1 : y₀ ∈ Y ∧ topDigit45 p a y₀.1 = pick (oldFin45 y₀.1) :=
    Finset.mem_filter.mp hy₀
  have h2 : y₀' ∈ Y ∧ topDigit45 p a y₀'.1 = pick (oldFin45 y₀'.1) :=
    Finset.mem_filter.mp hy₀'
  have holdfin : oldFin45 y₀.1 = oldFin45 y₀'.1 := Fin.ext hold
  apply Prod.ext
  · calc y₀.1 = grid45 p a (oldOf45 p a y₀.1) (pick (oldFin45 y₀.1)) := by
          nth_rewrite 1 [eq_grid45_old_topDigit hp ha y₀.1]
          show grid45 p a (oldOf45 p a y₀.1) (topDigit45 p a y₀.1)
            = grid45 p a (oldOf45 p a y₀.1) (pick (oldFin45 y₀.1))
          rw [h1.2]
      _ = grid45 p a (oldOf45 p a y₀'.1) (pick (oldFin45 y₀'.1)) := by
          rw [hold, holdfin]
      _ = y₀'.1 := by
          nth_rewrite 3 [eq_grid45_old_topDigit hp ha y₀'.1]
          show grid45 p a (oldOf45 p a y₀'.1) (pick (oldFin45 y₀'.1))
            = grid45 p a (oldOf45 p a y₀'.1) (topDigit45 p a y₀'.1)
          rw [h2.2]
  · exact hsnd

theorem periodicPreimage45_disjoint (hp : 0 < p) (ha : 1 ≤ a)
    (Y : Finset (Pt45 p q r a b c)) (pick : Old45 p a → ZMod p) :
    ∀ y₀ ∈ selected45 Y pick, ∀ y₀' ∈ selected45 Y pick, y₀ ≠ y₀' →
      Disjoint
        (Finset.univ.image fun t : ZMod p =>
          (grid45 p a (oldOf45 p a y₀.1) t, y₀.2.1, y₀.2.2))
        (Finset.univ.image fun t : ZMod p =>
          (grid45 p a (oldOf45 p a y₀'.1) t, y₀'.2.1, y₀'.2.2)) := by
  intro y₀ hy₀ y₀' hy₀' hne
  rw [Finset.disjoint_left]
  intro pt hpt hpt'
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hpt
  obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp hpt'
  apply hne
  have hold : oldOf45 p a y₀.1 = oldOf45 p a y₀'.1 := by
    have e1 : oldOf45 p a pt.1 = oldOf45 p a y₀.1 := by
      rw [← ht]
      exact oldOf45_grid45 hp ha (Nat.mod_lt _ (pow_pos hp _)) t
    have e2 : oldOf45 p a pt.1 = oldOf45 p a y₀'.1 := by
      rw [← ht']
      exact oldOf45_grid45 hp ha (Nat.mod_lt _ (pow_pos hp _)) t'
    rw [← e1, e2]
  have hsnd : y₀.2 = y₀'.2 := by
    have e1 : pt.2 = y₀.2 := by rw [← ht]
    have e2 : pt.2 = y₀'.2 := by rw [← ht']
    rw [← e1, e2]
  exact eq_of_oldOf_snd_selected45 hp ha hy₀ hy₀' hold hsnd

theorem periodicPreimage45_card (hp : 0 < p) (ha : 1 ≤ a)
    (Y : Finset (Pt45 p q r a b c)) (pick : Old45 p a → ZMod p) :
    (periodicPreimage45 Y pick).card
      = p * (selected45 Y pick).card := by
  unfold periodicPreimage45
  rw [Finset.card_biUnion (periodicPreimage45_disjoint hp ha Y pick)]
  rw [Finset.sum_congr rfl (g := fun _ : Pt45 p q r a b c => p) ?_]
  · simp [Finset.sum_const, mul_comm]
  · intro y₀ _
    rw [Finset.card_image_of_injective]
    · simp [ZMod.card p]
    · intro t t' htt'
      have h := congrArg (fun pt : Pt45 p q r a b c =>
        topDigit45 p a pt.1) htt'
      have hold : oldOf45 p a y₀.1 < p ^ (a - 1) :=
        Nat.mod_lt _ (pow_pos hp _)
      rw [topDigit45_grid45 hp ha hold,
        topDigit45_grid45 hp ha hold] at h
      exact h

theorem sum_periodicPreimage45 (hp : 0 < p) (ha : 1 ≤ a)
    (Y : Finset (Pt45 p q r a b c)) (pick : Old45 p a → ZMod p)
    (w : Pt45 p q r a b c → ℂ) :
    ∑ z ∈ periodicPreimage45 Y pick, w z
      = ∑ y₀ ∈ selected45 Y pick, ∑ t : ZMod p,
          w (grid45 p a (oldOf45 p a y₀.1) t, y₀.2.1, y₀.2.2) := by
  unfold periodicPreimage45
  rw [Finset.sum_biUnion (periodicPreimage45_disjoint hp ha Y pick)]
  apply Finset.sum_congr rfl
  intro y₀ _
  rw [Finset.sum_image]
  intro t _ t' _ htt'
  have h := congrArg (fun pt : Pt45 p q r a b c =>
    topDigit45 p a pt.1) htt'
  have hold : oldOf45 p a y₀.1 < p ^ (a - 1) :=
    Nat.mod_lt _ (pow_pos hp _)
  simp only [] at h
  rw [topDigit45_grid45 hp ha hold,
    topDigit45_grid45 hp ha hold] at h
  exact h

theorem mem_periodicPreimage45_iff (hp : 0 < p) (ha : 1 ≤ a)
    {Y : Finset (Pt45 p q r a b c)} {pick : Old45 p a → ZMod p}
    {z : Pt45 p q r a b c} :
    z ∈ periodicPreimage45 Y pick
      ↔ ∃ y₀ ∈ selected45 Y pick,
          oldOf45 p a z.1 = oldOf45 p a y₀.1 ∧ z.2 = y₀.2 := by
  constructor
  · intro hz
    unfold periodicPreimage45 at hz
    obtain ⟨y₀, hy₀, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hz
    refine ⟨y₀, hy₀, ?_, ?_⟩
    · rw [← ht]
      exact oldOf45_grid45 hp ha (Nat.mod_lt _ (pow_pos hp _)) t
    · rw [← ht]
  · rintro ⟨y₀, hy₀, hold, hsnd⟩
    unfold periodicPreimage45
    rw [Finset.mem_biUnion]
    refine ⟨y₀, hy₀, Finset.mem_image.mpr
      ⟨topDigit45 p a z.1, Finset.mem_univ _, ?_⟩⟩
    apply Prod.ext
    · show grid45 p a (oldOf45 p a y₀.1) (topDigit45 p a z.1) = z.1
      rw [← hold]
      exact (eq_grid45_old_topDigit hp ha z.1).symm
    · show (y₀.2.1, y₀.2.2) = z.2
      rw [← hsnd]

theorem periodicPreimage45_periodic (hp : 0 < p) (ha : 1 ≤ a)
    (Y : Finset (Pt45 p q r a b c)) (pick : Old45 p a → ZMod p)
    (z : Pt45 p q r a b c) :
    z ∈ periodicPreimage45 Y pick
      ↔ z + (topStep45 p a, 0, 0) ∈ periodicPreimage45 Y pick := by
  rw [mem_periodicPreimage45_iff hp ha, mem_periodicPreimage45_iff hp ha]
  constructor
  · rintro ⟨y₀, hy₀, hold, hsnd⟩
    refine ⟨y₀, hy₀, ?_, ?_⟩
    · show oldOf45 p a (z.1 + topStep45 p a) = oldOf45 p a y₀.1
      rw [oldOf45_add_topStep hp ha, hold]
    · show (z + (topStep45 p a, 0, 0)).2 = y₀.2
      simp [hsnd]
  · rintro ⟨y₀, hy₀, hold, hsnd⟩
    refine ⟨y₀, hy₀, ?_, ?_⟩
    · have h : oldOf45 p a (z.1 + topStep45 p a) = oldOf45 p a y₀.1 :=
        hold
      rw [oldOf45_add_topStep hp ha] at h
      exact h
    · have h : (z + (topStep45 p a, 0, 0)).2 = y₀.2 := hsnd
      exact Prod.ext (by simpa using congrArg Prod.fst h)
        (by simpa using congrArg Prod.snd h)

theorem lowDigit45_eq_zero_iff (ha : 1 ≤ a) (Δ : ZMod (p ^ a)) :
    lowDigit45 p a Δ = 0 ↔ p ∣ Δ.val := by
  unfold lowDigit45
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero,
    Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]

theorem low_eq_of_dvd_sub_val45 (ha : 1 ≤ a)
    {u v : ZMod (p ^ a)} (h : p ∣ (v - u).val) :
    lowDigit45 p a u = lowDigit45 p a v := by
  by_contra hne
  exact not_dvd_sub_val_of_low_ne ha hne h

theorem std_mul_nsmul_topStep45_eq (hp : 0 < p) (ha : 1 ≤ a)
    (Δ : ZMod (p ^ a)) (t : ZMod p) :
    ZMod.stdAddChar (Δ * (t.val • topStep45 p a))
      = ZMod.stdAddChar (lowDigit45 p a Δ * t) := by
  have hL : Δ * (t.val • topStep45 p a)
      = ((Δ.val * t.val * p ^ (a - 1) : ℕ) : ZMod (p ^ a)) := by
    unfold topStep45
    rw [nsmul_eq_mul, ← Nat.cast_mul]
    conv_lhs => rw [← ZMod.natCast_zmod_val Δ]
    rw [← Nat.cast_mul]
    congr 1
    ring
  have hR : lowDigit45 p a Δ * t
      = ((Δ.val * t.val : ℕ) : ZMod p) := by
    calc lowDigit45 p a Δ * t
        = ((Δ.val % p * t.val : ℕ) : ZMod p) := by
          show ((Δ.val % p : ℕ) : ZMod p) * t = _
          conv_lhs => rw [← ZMod.natCast_zmod_val t]
          rw [← Nat.cast_mul]
      _ = ((Δ.val * t.val : ℕ) : ZMod p) := by
          rw [← ZMod.natCast_mod (Δ.val % p * t.val) p,
            ← ZMod.natCast_mod (Δ.val * t.val) p]
          congr 1
          simp only [Nat.mul_mod, Nat.mod_mod]
  have e1 : ((Δ.val * t.val * p ^ (a - 1) : ℕ) : ZMod (p ^ a))
      = (((Δ.val * t.val * p ^ (a - 1) : ℕ) : ℤ) : ZMod (p ^ a)) := by
    push_cast
    ring
  have e2 : ((Δ.val * t.val : ℕ) : ZMod p)
      = (((Δ.val * t.val : ℕ) : ℤ) : ZMod p) := by
    push_cast
    ring
  rw [hL, hR, e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hpa : (p : ℂ) ^ a = (p : ℂ) ^ (a - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel ha]
    rw [pow_succ]
  push_cast
  rw [hpa]
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [hpC, pow_ne_zero _ hpC]

theorem sum_std_lowDigit_mul45 (c : ZMod p) :
    ∑ t : ZMod p, ZMod.stdAddChar (c * t)
      = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · rw [if_pos hc]
    simp [hc, ZMod.card p]
  · rw [if_neg hc]
    let ψ : AddChar (ZMod p) ℂ :=
      { toFun := fun t => ZMod.stdAddChar (c * t)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := by
          intro x y
          rw [mul_add, AddChar.map_add_eq_mul] }
    have hψ : ψ ≠ 1 := by
      intro h
      apply hc
      have h1 : ψ 1 = (1 : AddChar (ZMod p) ℂ) 1 := by rw [h]
      simp only [ψ, AddChar.coe_mk, mul_one, AddChar.one_apply] at h1
      have h2 : ZMod.stdAddChar c = ZMod.stdAddChar (0 : ZMod p) := by
        rw [h1, AddChar.map_zero_eq_one]
      exact ZMod.injective_stdAddChar h2
    have hsum := AddChar.sum_eq_zero_of_ne_one hψ
    exact hsum


/-- 任一 selector 的全 pTOP 原像是原 `X` 的周期真谱
（不替换 `X` 本身）。 -/
theorem periodicPreimage45_spectral (hp : p.Prime) (ha : 1 ≤ a)
    {X Y : Finset (Pt45 p q r a b c)} (hs : IsSpectralPair X Y)
    (hcov : Coverage45 X) (hvan : VanishSupply45 X Y)
    (pick : Old45 p a → ZMod p)
    (hselcard : p * (selected45 Y pick).card = X.card) :
    IsSpectralPair X (periodicPreimage45 Y pick)
      ∧ (∀ z, z ∈ periodicPreimage45 Y pick
          ↔ z + (topStep45 p a, 0, 0) ∈ periodicPreimage45 Y pick)
      ∧ (periodicPreimage45 Y pick).card = X.card := by
  have hcard : (periodicPreimage45 Y pick).card = X.card := by
    rw [periodicPreimage45_card hp.pos ha, hselcard]
  have hpair : IsSpectralPair (periodicPreimage45 Y pick) X := by
    refine ⟨hcard, ?_⟩
    intro x hx x' hx' hne
    unfold Selector.gram
    have hterm : ∀ z : Pt45 p q r a b c,
        star (productChar z x) * productChar z x'
          = star (productChar x z) * productChar x' z := by
      intro z
      rw [productChar_symm45 z x, productChar_symm45 z x']
    rw [Finset.sum_congr rfl (fun z _ => hterm z),
      sum_periodicPreimage45 hp.pos ha Y pick
        (fun z => star (productChar x z) * productChar x' z)]
    have hgroup : ∀ y₀ ∈ selected45 Y pick,
        (∑ t : ZMod p,
          star (productChar x
              (grid45 p a (oldOf45 p a y₀.1) t, y₀.2.1, y₀.2.2))
            * productChar x'
              (grid45 p a (oldOf45 p a y₀.1) t, y₀.2.1, y₀.2.2))
        = (transChar45 (diffType45 x x') (y₀.2.1, y₀.2.2)
            * ZMod.stdAddChar
                ((x'.1 - x.1) * ((oldOf45 p a y₀.1 : ℕ) : ZMod (p ^ a))))
          * ∑ t : ZMod p,
              ZMod.stdAddChar (lowDigit45 p a (x'.1 - x.1) * t) := by
      intro y₀ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [star_productChar_mul]
      have hphase : ZMod.stdAddChar
            ((x'.1 - x.1) * grid45 p a (oldOf45 p a y₀.1) t)
          = ZMod.stdAddChar
              ((x'.1 - x.1) * ((oldOf45 p a y₀.1 : ℕ) : ZMod (p ^ a)))
            * ZMod.stdAddChar (lowDigit45 p a (x'.1 - x.1) * t) := by
        rw [grid45_eq_old_add, mul_add, AddChar.map_add_eq_mul,
          std_mul_nsmul_topStep45_eq hp.pos ha]
      rw [hphase]
      ring
    rw [Finset.sum_congr rfl hgroup]
    by_cases hlow : lowDigit45 p a x.1 = lowDigit45 p a x'.1
    · have hdvd : p ∣ (x'.1 - x.1).val := dvd_val_of_low_eq ha hlow
      have hlow0 : lowDigit45 p a (x'.1 - x.1) = 0 :=
        (lowDigit45_eq_zero_iff ha _).mpr hdvd
      rw [Finset.sum_congr rfl (g := fun y₀ : Pt45 p q r a b c =>
        (p : ℂ) * (ZMod.stdAddChar ((x'.1 - x.1) * y₀.1)
          * transChar45 (diffType45 x x') (y₀.2.1, y₀.2.2))) ?_]
      · rw [← Finset.mul_sum]
        have hgram : ∑ y₀ ∈ selected45 Y pick,
              ZMod.stdAddChar ((x'.1 - x.1) * y₀.1)
                * transChar45 (diffType45 x x') (y₀.2.1, y₀.2.2)
            = ∑ y₀ ∈ selected45 Y pick,
                star (productChar x y₀) * productChar x' y₀ :=
          Finset.sum_congr rfl fun y₀ _ =>
            (star_productChar_mul x x' y₀).symm
        rw [hgram, gram_selected45_eq_zero hp.pos ha hs hcov hvan
          hx hx' hne hlow pick, mul_zero]
      · intro y₀ hy₀
        rw [sum_std_lowDigit_mul45, if_pos hlow0]
        have hy₀' : y₀ ∈ Y ∧ topDigit45 p a y₀.1 = pick (oldFin45 y₀.1) :=
          Finset.mem_filter.mp hy₀
        have hy1 : y₀.1
            = grid45 p a (oldOf45 p a y₀.1) (pick (oldFin45 y₀.1)) := by
          nth_rewrite 1 [eq_grid45_old_topDigit hp.pos ha y₀.1]
          show grid45 p a (oldOf45 p a y₀.1) (topDigit45 p a y₀.1)
            = grid45 p a (oldOf45 p a y₀.1) (pick (oldFin45 y₀.1))
          rw [hy₀'.2]
        have hphase : ZMod.stdAddChar ((x'.1 - x.1) * y₀.1)
            = ZMod.stdAddChar
                ((x'.1 - x.1)
                  * ((oldOf45 p a y₀.1 : ℕ) : ZMod (p ^ a))) := by
          conv_lhs => rw [hy1]
          exact std_mul_grid45_of_dvd ha hdvd _ _
        rw [hphase]
        ring
    · have hlow0 : lowDigit45 p a (x'.1 - x.1) ≠ 0 := by
        intro h0
        apply hlow
        exact low_eq_of_dvd_sub_val45 ha
          ((lowDigit45_eq_zero_iff ha _).mp h0)
      apply Finset.sum_eq_zero
      intro y₀ _
      rw [sum_std_lowDigit_mul45, if_neg hlow0, mul_zero]
  exact ⟨hpair.symm, fun z => periodicPreimage45_periodic hp.pos ha Y pick z,
    hcard⟩

/-- **普通支完整结论**：计数、小谱对与周期真谱。 -/
theorem ordinary45_of_all_selected_nonempty (hp : p.Prime) (ha : 1 ≤ a)
    {X Y : Finset (Pt45 p q r a b c)} (hs : IsSpectralPair X Y)
    (hcov : Coverage45 X) (hvan : VanishSupply45 X Y)
    (hord : ∀ pick : Old45 p a → ZMod p,
      (selected45 Y pick).Nonempty) :
    p ∣ X.card
      ∧ (∀ b : ZMod p, p * (lowLayer45 X b).card = X.card)
      ∧ (∀ pick : Old45 p a → ZMod p,
          p * (selected45 Y pick).card = X.card)
      ∧ (∀ (b : ZMod p) (pick : Old45 p a → ZMod p),
          IsSpectralTable productChar (lowLayer45 X b)
            (selected45 Y pick))
      ∧ (∀ pick : Old45 p a → ZMod p,
          IsSpectralPair X (periodicPreimage45 Y pick)
            ∧ (∀ z, z ∈ periodicPreimage45 Y pick
                ↔ z + (topStep45 p a, 0, 0)
                  ∈ periodicPreimage45 Y pick)
            ∧ (periodicPreimage45 Y pick).card = X.card) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    ordinary45_counting_small_pair hp ha hs hcov hvan hord
  exact ⟨h1, h2, h3, h4, fun pick =>
    periodicPreimage45_spectral hp ha hs hcov hvan pick (h3 pick)⟩


/-! ## 9. 特殊支：空 selector 的后果 -/

theorem fibreF45_zero_eq_card (Y : Finset (Pt45 p q r a b c))
    (z : ZMod (p ^ a)) :
    fibreF45 Y (0, 0) z = (transFibre45 Y z).card := by
  unfold fibreF45 transFibre45
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro η _
  by_cases hmem : (z, η.1, η.2) ∈ Y <;> simp [hmem, transChar45]

theorem projH45_injOn_of_empty (hp : 0 < p) (ha : 1 ≤ a)
    {X Y : Finset (Pt45 p q r a b c)} (hs : IsSpectralPair X Y)
    (hcov : Coverage45 X) (hvan : VanishSupply45 X Y)
    {pick : Old45 p a → ZMod p} (hempty : selected45 Y pick = ∅) :
    Set.InjOn (fun x : Pt45 p q r a b c => (x.2.1, x.2.2)) X := by
  intro x hx x' hx' hproj
  by_contra hne
  have hdiff : diffType45 x x' = (0, 0) := by
    have h1 : x.2.1 = x'.2.1 := congrArg Prod.fst hproj
    have h2 : x.2.2 = x'.2.2 := congrArg Prod.snd hproj
    ext <;> simp [diffType45, h1, h2]
  have hF : ∀ z, fibreF45 Y (0, 0) z = 0 := by
    intro z
    rw [← hdiff]
    exact fibreF45_eq_zero_of_coverage_vanish_empty hp ha hcov hvan
      hempty hx hx' hne z
  have hYempty : Y = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    have hcard := hF y.1
    rw [fibreF45_zero_eq_card] at hcard
    have hpos : 0 < (transFibre45 Y y.1).card := by
      apply Finset.card_pos.mpr
      exact ⟨(y.2.1, y.2.2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hy⟩⟩
    exact absurd hcard (by exact_mod_cast hpos.ne')
  rw [hYempty] at hs
  have hcard0 : X.card = 0 := by simpa using hs.card_eq
  rw [Finset.card_eq_zero] at hcard0
  rw [hcard0] at hx
  exact absurd hx (Finset.notMem_empty x)

theorem card_le_transFibre45_of_empty (hp : 0 < p) (ha : 1 ≤ a)
    {X Y : Finset (Pt45 p q r a b c)}
    (hcov : Coverage45 X) (hvan : VanishSupply45 X Y)
    {pick : Old45 p a → ZMod p} (hempty : selected45 Y pick = ∅)
    (z₀ : ZMod (p ^ a)) (hne : (transFibre45 Y z₀).Nonempty) :
    X.card ≤ (transFibre45 Y z₀).card := by
  have hle := card_le_of_orthogonal45
    (fun x : X => fun η : transFibre45 Y z₀ =>
      transChar45 (x.val.2.1, x.val.2.2) η.val)
    (fun x x' hxx' => by
      rw [Finset.sum_coe_sort (transFibre45 Y z₀)
        (fun η => star (transChar45 (x.val.2.1, x.val.2.2) η)
          * transChar45 (x'.val.2.1, x'.val.2.2) η)]
      have hsum : ∑ η ∈ transFibre45 Y z₀,
            star (transChar45 (x.val.2.1, x.val.2.2) η)
              * transChar45 (x'.val.2.1, x'.val.2.2) η
          = fibreF45 Y (diffType45 x.val x'.val) z₀ := by
        unfold fibreF45 transFibre45
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro η _
        by_cases hmem : (z₀, η.1, η.2) ∈ Y
        · rw [if_pos hmem, if_pos hmem, transChar45_sub x.val x'.val η]
        · rw [if_neg hmem, if_neg hmem]
      rw [hsum]
      exact fibreF45_eq_zero_of_coverage_vanish_empty hp ha hcov hvan
        hempty x.property x'.property
        (fun h => hxx' (Subtype.ext h)) z₀)
    (fun x => by
      rw [Finset.sum_coe_sort (transFibre45 Y z₀)
        (fun η => star (transChar45 (x.val.2.1, x.val.2.2) η)
          * transChar45 (x.val.2.1, x.val.2.2) η)]
      have hterm : ∀ η ∈ transFibre45 Y z₀,
          star (transChar45 (x.val.2.1, x.val.2.2) η)
            * transChar45 (x.val.2.1, x.val.2.2) η = 1 := by
        intro η _
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, transChar45_norm]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      exact_mod_cast (Finset.card_pos.mpr hne).ne')
  simpa [Fintype.card_coe] using hle

theorem transFibre45_card_eq_of_empty (hp : 0 < p) (ha : 1 ≤ a)
    {X Y : Finset (Pt45 p q r a b c)} (hs : IsSpectralPair X Y)
    (hcov : Coverage45 X) (hvan : VanishSupply45 X Y)
    {pick : Old45 p a → ZMod p} (hempty : selected45 Y pick = ∅)
    {z₀ : ZMod (p ^ a)} (hz₀ : ∃ y ∈ Y, y.1 = z₀) :
    (transFibre45 Y z₀).card = Y.card
      ∧ ∀ y' ∈ Y, y'.1 = z₀ := by
  obtain ⟨y, hy, rfl⟩ := hz₀
  have hne : (transFibre45 Y y.1).Nonempty :=
    ⟨(y.2.1, y.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  have hbound := card_le_transFibre45_of_empty hp ha hcov hvan hempty
    y.1 hne
  rw [hs.card_eq] at hbound
  set A := (transFibre45 Y y.1).image
    (fun η : Trans45 q r b c => (y.1, η.1, η.2)) with hA
  have hsub : A ⊆ Y := by
    intro pt hpt
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hpt
    exact (Finset.mem_filter.mp hη).2
  have hcardA : A.card = (transFibre45 Y y.1).card := by
    rw [hA, Finset.card_image_of_injective]
    intro η η' h
    exact Prod.ext (congrArg (fun pt : Pt45 p q r a b c => pt.2.1) h)
      (congrArg (fun pt : Pt45 p q r a b c => pt.2.2) h)
  have hcardle : Y.card ≤ A.card := by rw [hcardA]; exact hbound
  have hAY : A = Y := Finset.eq_of_subset_of_card_le hsub hcardle
  refine ⟨le_antisymm (by rw [← hcardA]; exact Finset.card_le_card hsub)
    hbound, ?_⟩
  intro y' hy'
  have hy'A : y' ∈ A := hAY.symm ▸ hy'
  obtain ⟨η, _, hη⟩ := Finset.mem_image.mp hy'A
  rw [← hη]

theorem transSpectral_of_empty (hp : 0 < p) (ha : 1 ≤ a)
    {X Y : Finset (Pt45 p q r a b c)} (hs : IsSpectralPair X Y)
    (hcov : Coverage45 X) (hvan : VanishSupply45 X Y)
    {pick : Old45 p a → ZMod p} (hempty : selected45 Y pick = ∅)
    {z₀ : ZMod (p ^ a)} (hz₀ : ∃ y ∈ Y, y.1 = z₀) :
    IsSpectralTable (fun h η => transChar45 η h)
      (projH45 X) (transFibre45 Y z₀) := by
  have hinj := projH45_injOn_of_empty hp ha hs hcov hvan hempty
  have hfibre := (transFibre45_card_eq_of_empty hp ha hs hcov hvan
    hempty hz₀).1
  refine ⟨?_, ?_⟩
  · unfold projH45
    rw [Finset.card_image_of_injOn hinj, hs.card_eq, hfibre]
  · intro η hη η' hη' hne
    unfold Selector.gram projH45
    rw [Finset.sum_image hinj]
    have hterm : ∀ x : Pt45 p q r a b c,
        star (transChar45 η (x.2.1, x.2.2))
          * transChar45 η' (x.2.1, x.2.2)
        = star (productChar x (z₀, η.1, η.2))
          * productChar x (z₀, η'.1, η'.2) := by
      intro x
      unfold productChar transChar45
      have hself : star (ZMod.stdAddChar (x.1 * z₀))
          * ZMod.stdAddChar (x.1 * z₀) = 1 := by
        rw [star_std_mul_std45, sub_self, AddChar.map_zero_eq_one]
      calc star (ZMod.stdAddChar (x.2.1 * η.1)
              * ZMod.stdAddChar (x.2.2 * η.2))
            * (ZMod.stdAddChar (x.2.1 * η'.1)
              * ZMod.stdAddChar (x.2.2 * η'.2))
          = (star (ZMod.stdAddChar (x.1 * z₀))
              * ZMod.stdAddChar (x.1 * z₀))
            * (star (ZMod.stdAddChar (x.2.1 * η.1)
                * ZMod.stdAddChar (x.2.2 * η.2))
              * (ZMod.stdAddChar (x.2.1 * η'.1)
                * ZMod.stdAddChar (x.2.2 * η'.2))) := by
            rw [hself, one_mul]
        _ = star (ZMod.stdAddChar (x.1 * z₀)
              * ZMod.stdAddChar (x.2.1 * η.1)
              * ZMod.stdAddChar (x.2.2 * η.2))
            * (ZMod.stdAddChar (x.1 * z₀)
              * ZMod.stdAddChar (x.2.1 * η'.1)
              * ZMod.stdAddChar (x.2.2 * η'.2)) := by
            simp only [star_mul]
            ring
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    exact hs.orthogonal _ (Finset.mem_filter.mp hη).2
      _ (Finset.mem_filter.mp hη').2
      (fun h => hne (Prod.ext
        (congrArg (fun pt : Pt45 p q r a b c => pt.2.1) h)
        (congrArg (fun pt : Pt45 p q r a b c => pt.2.2) h)))

/-- graph-over-tiling 显式补集提升：横向投影以 `T` 铺砌
（两素数 tile 端点输入）⇒ 原 `X` 以 `Set.univ ×ˢ T` 铺砌。 -/
theorem tilesWith_lift_of_projH45 {X : Finset (Pt45 p q r a b c)}
    (hinj : Set.InjOn (fun x : Pt45 p q r a b c => (x.2.1, x.2.2)) X)
    {T : Set (Trans45 q r b c)}
    (hT : GraphTiling.TilesWith (projH45 X) T) :
    GraphTiling.TilesWith X (Set.univ ×ˢ T) := by
  intro z
  obtain ⟨⟨h, τ⟩, hsum, huniq⟩ := hT z.2
  obtain ⟨x, hx, hxproj⟩ : ∃ x ∈ X, (x.2.1, x.2.2) = h.val := by
    have hh : h.val ∈ projH45 X := h.property
    unfold projH45 at hh
    obtain ⟨x, hx, hxx⟩ := Finset.mem_image.mp hh
    exact ⟨x, hx, hxx⟩
  refine ⟨(⟨x, hx⟩, ⟨(z.1 - x.1, τ.val), by
    exact ⟨Set.mem_univ _, τ.property⟩⟩), ?_, ?_⟩
  · apply Prod.ext
    · show x.1 + (z.1 - x.1) = z.1
      abel
    · show (x.2.1, x.2.2) + τ.val = z.2
      rw [hxproj]
      exact hsum
  · rintro ⟨x', t'⟩ ht'
    have ht'2 : t'.val.2 ∈ T := t'.property.2
    have hpair : (⟨(x'.val.2.1, x'.val.2.2), by
          unfold projH45
          exact Finset.mem_image.mpr ⟨x'.val, x'.property, rfl⟩⟩,
        ⟨t'.val.2, ht'2⟩) = (h, τ) := by
      apply huniq
      show (x'.val.2.1, x'.val.2.2) + t'.val.2 = z.2
      have h2 := congrArg Prod.snd ht'
      simpa using h2
    have hproj : (x'.val.2.1, x'.val.2.2) = h.val :=
      congrArg (fun pr : projH45 X × T => pr.1.val) hpair
    have hτ : t'.val.2 = τ.val :=
      congrArg (fun pr : projH45 X × T => pr.2.val) hpair
    have hx'x : x'.val = x :=
      hinj x'.property hx (by
        show (x'.val.2.1, x'.val.2.2) = (x.2.1, x.2.2)
        rw [hproj, hxproj])
    apply Prod.ext
    · exact Subtype.ext hx'x
    · apply Subtype.ext
      apply Prod.ext
      · show t'.val.1 = z.1 - x.1
        have h1 := congrArg Prod.fst ht'
        simp only [Prod.fst_add] at h1
        rw [hx'x] at h1
        rw [← h1]
        abel
      · exact hτ

/-- **特殊支完整结论**：空 selector（不作 rank）下 `proj_H X`
单射、非空高度纤维至少 `|X|` 点、`Y` 单一真实 p 坐标、
删全 p 轴的真横向谱对、graph-over-tiling 显式补集提升。 -/
theorem special45_of_selected_eq_empty (hp : p.Prime) (ha : 1 ≤ a)
    {X Y : Finset (Pt45 p q r a b c)} (hs : IsSpectralPair X Y)
    (hcov : Coverage45 X) (hvan : VanishSupply45 X Y)
    {pick : Old45 p a → ZMod p} (hempty : selected45 Y pick = ∅) :
    Set.InjOn (fun x : Pt45 p q r a b c => (x.2.1, x.2.2)) X
      ∧ (∀ z₀ : ZMod (p ^ a), (transFibre45 Y z₀).Nonempty →
          X.card ≤ (transFibre45 Y z₀).card)
      ∧ (∀ y ∈ Y, ∀ y' ∈ Y, y.1 = y'.1)
      ∧ (∀ z₀ : ZMod (p ^ a), (∃ y ∈ Y, y.1 = z₀) →
          IsSpectralTable (fun h η => transChar45 η h)
            (projH45 X) (transFibre45 Y z₀))
      ∧ (∀ T : Set (Trans45 q r b c),
          GraphTiling.TilesWith (projH45 X) T →
          GraphTiling.TilesWith X (Set.univ ×ˢ T)) := by
  have hinj := projH45_injOn_of_empty hp.pos ha hs hcov hvan hempty
  refine ⟨hinj,
    fun z₀ hne => card_le_transFibre45_of_empty hp.pos ha hcov hvan
      hempty z₀ hne, ?_,
    fun z₀ hz₀ => transSpectral_of_empty hp.pos ha hs hcov hvan
      hempty hz₀,
    fun T hT => tilesWith_lift_of_projH45 hinj hT⟩
  intro y hy y' hy'
  exact ((transFibre45_card_eq_of_empty hp.pos ha hs hcov hvan hempty
    ⟨y, hy, rfl⟩).2 y' hy').symm

/-- 普通支结论的打包形态。 -/
def OrdinaryConclusion45 (p q r a b c : ℕ)
    [NeZero p] [NeZero q] [NeZero r]
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X Y : Finset (Pt45 p q r a b c)) : Prop :=
  p ∣ X.card
    ∧ (∀ b : ZMod p, p * (lowLayer45 X b).card = X.card)
    ∧ (∀ pick : Old45 p a → ZMod p,
        p * (selected45 Y pick).card = X.card)
    ∧ (∀ (b : ZMod p) (pick : Old45 p a → ZMod p),
        IsSpectralTable productChar (lowLayer45 X b)
          (selected45 Y pick))
    ∧ (∀ pick : Old45 p a → ZMod p,
        IsSpectralPair X (periodicPreimage45 Y pick)
          ∧ (∀ z, z ∈ periodicPreimage45 Y pick
              ↔ z + (topStep45 p a, 0, 0) ∈ periodicPreimage45 Y pick)
          ∧ (periodicPreimage45 Y pick).card = X.card)

/-- 特殊支结论的打包形态。 -/
def SpecialConclusion45 (p q r a b c : ℕ)
    [NeZero p] [NeZero q] [NeZero r]
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X Y : Finset (Pt45 p q r a b c)) : Prop :=
  Set.InjOn (fun x : Pt45 p q r a b c => (x.2.1, x.2.2)) X
    ∧ (∀ z₀ : ZMod (p ^ a), (transFibre45 Y z₀).Nonempty →
        X.card ≤ (transFibre45 Y z₀).card)
    ∧ (∀ y ∈ Y, ∀ y' ∈ Y, y.1 = y'.1)
    ∧ (∀ z₀ : ZMod (p ^ a), (∃ y ∈ Y, y.1 = z₀) →
        IsSpectralTable (fun h η => transChar45 η h)
          (projH45 X) (transFibre45 Y z₀))
    ∧ (∀ T : Set (Trans45 q r b c),
        GraphTiling.TilesWith (projH45 X) T →
        GraphTiling.TilesWith X (Set.univ ×ˢ T))

/-- **差型覆盖真归约二分**：覆盖与消失供给为明示输入
（不宣称所有 `X` 有覆盖）；或普通支，或特殊支。 -/
theorem dichotomy45 (hp : p.Prime) (ha : 1 ≤ a)
    {X Y : Finset (Pt45 p q r a b c)} (hs : IsSpectralPair X Y)
    (hcov : Coverage45 X) (hvan : VanishSupply45 X Y) :
    OrdinaryConclusion45 p q r a b c X Y
      ∨ SpecialConclusion45 p q r a b c X Y := by
  by_cases hord : ∀ pick : Old45 p a → ZMod p,
      (selected45 Y pick).Nonempty
  · exact Or.inl (ordinary45_of_all_selected_nonempty hp ha hs hcov
      hvan hord)
  · push Not at hord
    obtain ⟨pick, hpick⟩ := hord
    exact Or.inr (special45_of_selected_eq_empty hp ha hs hcov hvan
      hpick)


/-! ## 10. 两支非空真例 -/

theorem ex45_lowDigit_two (z : ZMod (2 ^ 1)) :
    lowDigit45 2 1 z = z := by
  unfold lowDigit45
  have hz : z.val < 2 := ZMod.val_lt z
  rw [Nat.mod_eq_of_lt hz]
  exact ZMod.natCast_zmod_val z

theorem ex45_eq_zero_one (u : ZMod (1 ^ 1)) : u = 0 := by
  have h : u.val < 1 := ZMod.val_lt u
  have h0 : u.val = 0 := by omega
  rw [← ZMod.natCast_zmod_val u, h0]
  simp

theorem ex45_spectral_univ :
    IsSpectralPair (Finset.univ : Finset (Pt45 2 1 1 1 1 1))
      Finset.univ := by
  refine ⟨rfl, ?_⟩
  intro y _ z _ hne
  have hy1 : y.1 ≠ z.1 := by
    intro h
    apply hne
    apply Prod.ext h
    apply Prod.ext <;> exact (ex45_eq_zero_one _).trans (ex45_eq_zero_one _).symm
  unfold Selector.gram
  have hsum : ∑ x ∈ (Finset.univ : Finset (Pt45 2 1 1 1 1 1)),
        star (productChar x y) * productChar x z
      = ∑ t : ZMod 2, ZMod.stdAddChar ((z.1 - y.1) * t) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_prod_type]
    have huniv : (Finset.univ : Finset (ZMod (1 ^ 1))) = {0} := by
      decide
    rw [huniv, Finset.sum_singleton, Finset.sum_singleton,
      productChar_symm45 y (t, 0, 0), productChar_symm45 z (t, 0, 0),
      star_productChar_mul]
    simp [transChar45]
  rw [hsum, sum_std_lowDigit_mul45,
    if_neg (sub_ne_zero.mpr (Ne.symm hy1))]

theorem ex45_coverage_univ :
    Coverage45 (Finset.univ : Finset (Pt45 2 1 1 1 1 1)) := by
  intro x _ x' _ hne hlow
  exfalso
  apply hne
  rw [ex45_lowDigit_two, ex45_lowDigit_two] at hlow
  apply Prod.ext hlow
  apply Prod.ext <;> exact (ex45_eq_zero_one _).trans (ex45_eq_zero_one _).symm

theorem ex45_vanish_univ :
    VanishSupply45 (Finset.univ : Finset (Pt45 2 1 1 1 1 1))
      Finset.univ := by
  intro d _ k hk
  have hk0 : k ≠ 0 := by
    intro h
    apply hk
    rw [h]
    exact dvd_zero 2
  unfold pFourier45
  have hfibre : ∀ z : ZMod (2 ^ 1),
      fibreF45 (Finset.univ : Finset (Pt45 2 1 1 1 1 1)) d z = 1 := by
    intro z
    unfold fibreF45
    rw [Fintype.sum_prod_type]
    simp [transChar45, ex45_eq_zero_one]
  rw [Finset.sum_congr rfl (g := fun z : ZMod (2 ^ 1) =>
    ZMod.stdAddChar ((-k) * z)) ?_]
  · have h := sum_std_lowDigit_mul45 (p := 2) (c := -k)
    rw [if_neg (neg_ne_zero.mpr hk0)] at h
    exact h
  · intro z _
    rw [hfibre z, mul_one]
    congr 1
    ring

theorem ex45_all_selected_nonempty :
    ∀ pick : Old45 2 1 → ZMod 2,
      (selected45 (Finset.univ : Finset (Pt45 2 1 1 1 1 1))
        pick).Nonempty := by
  intro pick
  refine ⟨(grid45 2 1 0 (pick 0), 0, 0), ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  show topDigit45 2 1 (grid45 2 1 0 (pick 0))
    = pick (oldFin45 (grid45 2 1 0 (pick 0)))
  rw [topDigit45_grid45 (by norm_num) (by norm_num) (by norm_num)]
  congr 1
  apply Fin.ext
  have hlt := (oldFin45 (grid45 2 1 0 (pick 0))).isLt
  norm_num at hlt
  show (0 : ℕ) = (oldFin45 (grid45 2 1 0 (pick 0))).val
  omega

/-- 普通支非空真例：2 点全集，每 selector 非空，真调用
普通支与二分定理。 -/
theorem ex45_ordinary :
    (Finset.univ : Finset (Pt45 2 1 1 1 1 1)).card = 2
      ∧ OrdinaryConclusion45 2 1 1 1 1 1 Finset.univ Finset.univ
      ∧ (OrdinaryConclusion45 2 1 1 1 1 1 Finset.univ Finset.univ
          ∨ SpecialConclusion45 2 1 1 1 1 1 Finset.univ
            Finset.univ) := by
  refine ⟨by decide,
    ordinary45_of_all_selected_nonempty (by norm_num) (by norm_num)
      ex45_spectral_univ ex45_coverage_univ ex45_vanish_univ
      ex45_all_selected_nonempty,
    dichotomy45 (by norm_num) (by norm_num) ex45_spectral_univ
      ex45_coverage_univ ex45_vanish_univ⟩

theorem ex45_spectral_singleton :
    IsSpectralPair ({(0, 0, 0)} : Finset (Pt45 2 1 1 1 1 1))
      {(0, 0, 0)} := by
  refine ⟨rfl, ?_⟩
  intro y hy z hz hne
  rw [Finset.mem_singleton] at hy hz
  exact absurd (hy.trans hz.symm) hne

theorem ex45_coverage_singleton :
    Coverage45 ({(0, 0, 0)} : Finset (Pt45 2 1 1 1 1 1)) := by
  intro x hx x' hx' hne _
  rw [Finset.mem_singleton] at hx hx'
  exact absurd (hx.trans hx'.symm) hne

theorem ex45_vanish_singleton :
    VanishSupply45 ({(0, 0, 0)} : Finset (Pt45 2 1 1 1 1 1))
      {(0, 0, 0)} := by
  intro d hd
  obtain ⟨x, hx, x', hx', hfull, _⟩ := hd
  rw [Finset.mem_singleton] at hx hx'
  exfalso
  apply hfull
  rw [hx, hx']
  exact dvd_zero 2

theorem ex45_selected_empty :
    selected45 ({(0, 0, 0)} : Finset (Pt45 2 1 1 1 1 1))
        (fun _ => 1) = ∅ := by
  decide

/-- 特殊支非空真例：单点集，空 selector 真存在，真调用
特殊支与二分定理。 -/
theorem ex45_special :
    ({(0, 0, 0)} : Finset (Pt45 2 1 1 1 1 1)).card = 1
      ∧ SpecialConclusion45 2 1 1 1 1 1 {(0, 0, 0)} {(0, 0, 0)}
      ∧ (OrdinaryConclusion45 2 1 1 1 1 1 {(0, 0, 0)} {(0, 0, 0)}
          ∨ SpecialConclusion45 2 1 1 1 1 1 {(0, 0, 0)}
            {(0, 0, 0)}) := by
  refine ⟨by decide,
    special45_of_selected_eq_empty (by norm_num) (by norm_num)
      ex45_spectral_singleton ex45_coverage_singleton
      ex45_vanish_singleton ex45_selected_empty,
    dichotomy45 (by norm_num) (by norm_num) ex45_spectral_singleton
      ex45_coverage_singleton ex45_vanish_singleton⟩


#check @fibreF45_top_invariant_of_vanish
#check @fullOrderDiff45_of_coverage
#check @fibreF45_eq_zero_of_coverage_vanish_empty
#check @p_mul_selected45_sum_eq
#check @gram_selected45_eq_zero
#check @ordinary45_counting_small_pair
#check @periodicPreimage45_spectral
#check @ordinary45_of_all_selected_nonempty
#check @projH45_injOn_of_empty
#check @card_le_transFibre45_of_empty
#check @transSpectral_of_empty
#check @tilesWith_lift_of_projH45
#check @special45_of_selected_eq_empty
#check @dichotomy45
#check @ex45_ordinary
#check @ex45_special

#print axioms fibreF45_top_invariant_of_vanish
#print axioms fullOrderDiff45_of_coverage
#print axioms fibreF45_eq_zero_of_coverage_vanish_empty
#print axioms p_mul_selected45_sum_eq
#print axioms gram_selected45_eq_zero
#print axioms ordinary45_counting_small_pair
#print axioms periodicPreimage45_spectral
#print axioms ordinary45_of_all_selected_nonempty
#print axioms projH45_injOn_of_empty
#print axioms card_le_transFibre45_of_empty
#print axioms transSpectral_of_empty
#print axioms tilesWith_lift_of_projH45
#print axioms special45_of_selected_eq_empty
#print axioms dichotomy45
#print axioms ex45_ordinary
#print axioms ex45_special

end PaqBRC.SquareBatch45B
