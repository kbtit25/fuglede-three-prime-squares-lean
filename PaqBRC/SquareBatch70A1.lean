module

public import PaqBRC.SquareBatch65A1
public import PaqBRC.SquareBatch67A2

@[expose] public section

/-!
# 三平方 batch70 项 A1：两素数 CM no-both-unmarked 零定理

派单 batch70 A1（最高优先），原稿
`coordination/papers/two-primary-CM-no-both-unmarked.md`
自包含证明 steps 1–5（step 6 mate 共补集归 B1，本文件只
给差阶 consumer 入口）。两素数含 2、任意指数、任意交错
selected marks。

## 形式化路线（消费既有机器，不重造）

群取既有三轴 CRT 盒的第三轴指数 `0` 退化：
`CRTBox.Crt p q r a b 0 = ZMod (p^a) × ZMod (q^b) × ZMod 1`，
即真两素数群 `C_{p^a} × C_{q^b}`（`p q` 不同素数、含 2，
`r` 为哑素数、指数 0，`sel65 X 2 = ∅`）。原稿 step 1–2
（CM T1/T2 → canonical digitbox `D`、unit rotations、
first-difference OR、selected tuple 双射）已由 65A1 真证：
`CM65`（= `FiniteT1 ∧ FiniteT2'`）、`tilesWith_dHat65_self`
（未选物理位 digitbox 铺 `X`）、`self_cover65`（两不同点
首差于某轴 selected 物理位，阶为反射层级）、
`selTuple65_bijective`、`slice65_card`。本文件补原稿
step 3–5 的两素数本体：

* §1 抽象有限计数核（原稿 step 5 的 divisibility 引擎，
  与轴无关，两次实例化互换两轴）：固定一轴 through-prefix
  的点集 `E`、另一轴 through-prefix 在每个 complete
  selected-word fiber 上常值、fiber 基数 `0` 或 `q^V`、
  同 lower prefix 的 child 计数一致 ⇒ `q^(V+1) ∣ |E|`。
* §2 Fourier 桥（原稿 step 3）：`MixedZero70 X i j`
  （存在分量阶恰 `p^i`、`q^j` 的频率 `ξ` 使
  `fourier X ξ = 0`，`fourier` 沿 ReverseDirection 原义）
  ⇒ through-prefix 计数表 `F` 在一切 primitive 频率消失
  （67A2 `prim_vanish_of_seed67` Galois/CRT 种子提升）
  ⇒ 同 lower-prefix 对的 rectangle contrast 为零
  （66A2 `contrast_of_prim_vanish66` relative primitive
  分离）。`ξ` 分量分解 `ξ.1 = p^(a-i)·u0`（`p ∤ u0`）
  由 `ZMod.addOrderOf_coe` 真证，非假设。
* §3 主定理 `no_both_unmarked70`：`CM65 X`、`
  1 ≤ i ≤ a`、`1 ≤ j ≤ b`、`i ∉ sel65 X 0`、
  `j ∉ sel65 X 1` ⇒ `¬ MixedZero70 X i j`。
  证法即原稿 step 4–5：固定 lower selected words 的
  切片 `E`（`|E| = p^U q^V`，`U/V` 为 `i/j` 之上
  selected 计数）；`E` 两点 through-`i`/through-`j`
  prefix 至少一轴相同（`self_cover65` + lower selected
  digit 固定 + `i/j` 未选）；rook（65A2 `rook_line65`）
  给一轴 prefix 全固定；§1 核 + contrast 一致性给
  `q^(V+1) ∣ |E|` 或 `p^(U+1) ∣ |E|`，与
  `|E| = p^U q^V`、`p ≠ q` 矛盾。
* §4 mate 差阶 consumer：真谱 mate 两不同点之差不能
  两分量阶皆 unmarked（原稿 step 6 的差阶入口；
  reflected digitbox 共补集组装归 B1，不在此冒充）。
* §5 回归例真调用主定理与 consumer。

## 定义对照

`CM65/sel65/digitAt65/slice65/self_cover65` 沿 65A1 原义
未改；`fourier/productChar/IsSpectralPair` 沿
ReverseDirection/SpectralPair 原义；`contrast_of_prim_vanish66`
沿 66A2、`prim_vanish_of_seed67` 沿 67A2、`rook_line65`
沿 65A2 原义。本文件新定义仅 `MixedZero70`（混合阶
Fourier 零的显式存在形，非 supply 打包）与
`pref70`（through-prefix 字面投影）；无新 supply Prop，
无未核实全局假设。不扩三素数 no-both（为假）：第三轴
指数恒 `0`。顶层三平方正向仍 conditional，不标双向全过；
反向无条件（batch62 起）未重做。
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch70A1

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch65A2
open PaqBRC.SquareBatch66A2
open PaqBRC.SquareBatch67A2

/-! ## §1 抽象有限计数核（原稿 step 5 divisibility 引擎） -/

/-- **固定一轴 prefix ⇒ 另一轴多一个素数幂整除**：
`E` 中每点第一轴 through-prefix 恒为 `A0`（故计数只看
第二轴 prefix `PB`）；`PB` 在每个 `word` fiber 上常值；
每个 `word` fiber 基数 `0` 或 `q^V`；同 lower prefix
（模 `q^j'`）的 `PB` child 计数一致。则
`q^(V+1) ∣ |E|`：每个 child 计数是 `q^V` 的倍数
（fiber 并），每个 lower-prefix 组有 `q` 个等计数 child。 -/
theorem dvd_succ_of_fixed70 {ι σ : Type*} [DecidableEq ι]
    [DecidableEq σ] [Fintype σ]
    {q j' V : ℕ} (hq : 0 < q)
    (E : Finset ι) (PB : ι → Fin (q ^ (j' + 1)))
    (word : ι → σ)
    (hword : ∀ x ∈ E, ∀ y ∈ E, word x = word y → PB x = PB y)
    (hfiber : ∀ s : σ, (E.filter (fun x => word x = s)).card = 0
      ∨ (E.filter (fun x => word x = s)).card = q ^ V)
    (huniform : ∀ B B' : Fin (q ^ (j' + 1)),
      B.val % q ^ j' = B'.val % q ^ j' →
      (E.filter (fun x => PB x = B)).card
        = (E.filter (fun x => PB x = B')).card) :
    q ^ (V + 1) ∣ E.card := by
  classical
  -- 每个 child 计数被 q^V 整除：按 word fiber 分解
  have hdvd : ∀ B : Fin (q ^ (j' + 1)),
      q ^ V ∣ (E.filter (fun x => PB x = B)).card := by
    intro B
    rw [Finset.card_eq_sum_card_fiberwise
      (f := word) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (word x))]
    apply Finset.dvd_sum
    intro s _
    by_cases hne : ((E.filter (fun x => PB x = B)).filter
        (fun x => word x = s)).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      simp only [Finset.mem_filter] at hx0
      have heq : (E.filter (fun x => PB x = B)).filter
            (fun x => word x = s)
          = E.filter (fun x => word x = s) := by
        ext y
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hyE, -⟩, hyw⟩
          exact ⟨hyE, hyw⟩
        · rintro ⟨hyE, hyw⟩
          refine ⟨⟨hyE, ?_⟩, hyw⟩
          have := hword y hyE x0 hx0.1.1 (hyw.trans hx0.2.symm)
          rw [this, hx0.1.2]
      rw [heq]
      rcases hfiber s with h0 | hV
      · have hmem : x0 ∈ E.filter (fun x => word x = s) :=
          Finset.mem_filter.mpr ⟨hx0.1.1, hx0.2⟩
        have hpos := Finset.card_pos.mpr ⟨x0, hmem⟩
        omega
      · rw [hV]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  -- 按 PB 分解，再按 lower prefix 分组
  have hcard : E.card
      = ∑ B : Fin (q ^ (j' + 1)),
          (E.filter (fun x => PB x = B)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun x _ => Finset.mem_univ (PB x))
  rw [hcard, ← Finset.sum_fiberwise_of_maps_to
    (g := fun B : Fin (q ^ (j' + 1)) =>
      (⟨B.val % q ^ j', Nat.mod_lt _ (pow_pos hq j')⟩ :
        Fin (q ^ j')))
    (t := Finset.univ) (fun B _ => Finset.mem_univ _)]
  apply Finset.dvd_sum
  intro h _
  -- 组内 q 个 child、计数全等
  have hBh : (⟨h.val, lt_of_lt_of_le h.isLt
        (pow_le_pow_right₀ hq (Nat.le_succ j'))⟩ :
        Fin (q ^ (j' + 1))).val % q ^ j' = h.val :=
    Nat.mod_eq_of_lt h.isLt
  have hgroupcard : (Finset.univ.filter
        (fun B : Fin (q ^ (j' + 1)) =>
          (⟨B.val % q ^ j', Nat.mod_lt _ (pow_pos hq j')⟩ :
            Fin (q ^ j')) = h)).card = q := by
    have hfilter : (Finset.univ.filter
          (fun B : Fin (q ^ (j' + 1)) =>
            (⟨B.val % q ^ j', Nat.mod_lt _ (pow_pos hq j')⟩ :
              Fin (q ^ j')) = h))
        = Finset.univ.filter
          (fun B : Fin (q ^ (j' + 1)) => B.val % q ^ j' = h.val) := by
      apply Finset.filter_congr
      intro B _
      exact Fin.ext_iff
    rw [hfilter]
    refine Eq.trans (b := (Finset.univ : Finset (Fin q)).card) ?_ (by
      rw [Finset.card_univ, Fintype.card_fin])
    apply Finset.card_bij'
      (t := (Finset.univ : Finset (Fin q)))
      (i := fun B _ => (⟨B.val / q ^ j', by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hq j')]
        calc B.val < q ^ (j' + 1) := B.isLt
          _ = q * q ^ j' := by rw [pow_succ']⟩ : Fin q))
      (j := fun t _ => (⟨h.val + t.val * q ^ j', by
        calc h.val + t.val * q ^ j'
            < q ^ j' + t.val * q ^ j' :=
              Nat.add_lt_add_right h.isLt _
          _ = (t.val + 1) * q ^ j' := by ring
          _ ≤ q * q ^ j' :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt t.isLt)
          _ = q ^ (j' + 1) := by rw [pow_succ']⟩ :
        Fin (q ^ (j' + 1))))
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      apply Fin.ext
      show h.val + B.val / q ^ j' * q ^ j' = B.val
      rw [← hB, mul_comm (B.val / q ^ j') (q ^ j'),
        Nat.mod_add_div]
    · intro t _
      apply Fin.ext
      show (h.val + t.val * q ^ j') / q ^ j' = t.val
      rw [mul_comm t.val (q ^ j'),
        Nat.add_mul_div_left _ _ (pow_pos hq j'),
        Nat.div_eq_of_lt h.isLt, zero_add]
    · intro B _
      exact Finset.mem_univ _
    · intro t _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      show (h.val + t.val * q ^ j') % q ^ j' = h.val
      rw [mul_comm t.val (q ^ j'), Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h.isLt]
  have hsum : (∑ B ∈ Finset.univ.filter
        (fun B : Fin (q ^ (j' + 1)) =>
          (⟨B.val % q ^ j', Nat.mod_lt _ (pow_pos hq j')⟩ :
            Fin (q ^ j')) = h),
        (E.filter (fun x => PB x = B)).card)
      = q * (E.filter (fun x => PB x =
          (⟨h.val, lt_of_lt_of_le h.isLt
            (pow_le_pow_right₀ hq (Nat.le_succ j'))⟩ :
            Fin (q ^ (j' + 1))))).card := by
    rw [Finset.sum_eq_card_nsmul (fun B hB => ?_), hgroupcard,
      smul_eq_mul]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    apply huniform
    rw [hBh]
    exact congrArg Fin.val hB
  rw [hsum, pow_succ']
  exact Nat.mul_dvd_mul_left q (hdvd _)


/-! ## §2 Fourier 桥：混合零 ⇒ through-prefix 表 contrast（原稿 step 3） -/

section FourierBridge70

variable {p q r a b : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-- **混合阶 Fourier 零**：存在频率 `ξ`，两分量阶恰
`p^i`、`q^j`，且 `fourier X ξ = 0`（`fourier` 沿
ReverseDirection 原义，第三轴指数 `0`）。原稿
「A vanishes at a mixed order `q^i r^j`」的显式存在形。 -/
def MixedZero70 (X : Finset (CRTBox.Crt p q r a b 0))
    (i j : ℕ) : Prop :=
  ∃ ξ : CRTBox.Crt p q r a b 0,
    addOrderOf ξ.1 = p ^ i ∧ addOrderOf ξ.2.1 = q ^ j
      ∧ fourier X ξ = 0

/-- through-`i` literal prefix：`x.val % s^i : Fin (s^i)`。 -/
def pref70 {s : ℕ} [NeZero s] (i : ℕ) {e : ℕ}
    (x : ZMod (s ^ e)) : Fin (s ^ i) :=
  ⟨x.val % s ^ i, Nat.mod_lt _ (pow_pos (NeZero.pos s) i)⟩

theorem pref70_val {s : ℕ} [NeZero s] (i : ℕ) {e : ℕ}
    (x : ZMod (s ^ e)) : (pref70 i x).val = x.val % s ^ i :=
  rfl

/-- through-prefix 计数表：`X` 中 through-`(i'+1)` /
through-`(j'+1)` prefix 恰为 `(A, B)` 的点数。 -/
def count70 (X : Finset (CRTBox.Crt p q r a b 0)) (i' j' : ℕ)
    (A : Fin (p ^ (i' + 1))) (B : Fin (q ^ (j' + 1))) : ℕ :=
  (X.filter (fun x => pref70 (i' + 1) x.1 = A
    ∧ pref70 (j' + 1) x.2.1 = B)).card

/-- 阶恰 `s^i`（`1 ≤ i ≤ e`）的频率分量分解：
`ξ = s^(e-i) · u`，`s ∤ u`（actual CRT unit 形）。 -/
lemma exists_unit_of_addOrderOf70 {s e i : ℕ} [NeZero s]
    (hs : s.Prime) (hi1 : 1 ≤ i) (hi : i ≤ e)
    {ξ : ZMod (s ^ e)} (hξ : addOrderOf ξ = s ^ i) :
    ∃ u : ℕ, ¬ s ∣ u
      ∧ ξ = ((s ^ (e - i) * u : ℕ) : ZMod (s ^ e)) := by
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  have hξeq : ξ = (ξ.val : ZMod (s ^ e)) :=
    (ZMod.natCast_zmod_val ξ).symm
  have hord : s ^ e / (s ^ e).gcd ξ.val = s ^ i := by
    calc s ^ e / (s ^ e).gcd ξ.val
        = addOrderOf ((ξ.val : ℕ) : ZMod (s ^ e)) :=
          (ZMod.addOrderOf_coe ξ.val
            (pow_ne_zero e hs.ne_zero)).symm
      _ = addOrderOf ξ := congrArg addOrderOf hξeq.symm
      _ = s ^ i := hξ
  have hgcd : (s ^ e).gcd ξ.val = s ^ (e - i) := by
    have h1 := Nat.div_div_self (Nat.gcd_dvd_left (s ^ e) ξ.val)
      (pow_ne_zero e hs.ne_zero)
    rw [hord, Nat.pow_div hi hs.pos] at h1
    exact h1.symm
  obtain ⟨u, hu⟩ : (s ^ e).gcd ξ.val ∣ ξ.val :=
    Nat.gcd_dvd_right _ _
  rw [hgcd] at hu
  refine ⟨u, ?_, by rw [hξeq, hu]⟩
  intro hsu
  obtain ⟨u', rfl⟩ := hsu
  have hdvd : s ^ (e - i + 1) ∣ (s ^ e).gcd ξ.val := by
    apply Nat.dvd_gcd
    · exact pow_dvd_pow s (by omega)
    · rw [hu, pow_succ]
      exact ⟨u', by ring⟩
  rw [hgcd] at hdvd
  have := (Nat.pow_dvd_pow_iff_le_right hs.one_lt).mp hdvd
  omega

/-- `stdAddChar (1 : ZMod (s^e)) ^ s^(e-i)` 是本原
`s^i` 次根（`i ≤ e`）。 -/
lemma isPrimitiveRoot_stdAddChar_pow70 {s e i : ℕ} [NeZero s]
    (hs : s.Prime) (hi : i ≤ e) :
    IsPrimitiveRoot
      (ZMod.stdAddChar (1 : ZMod (s ^ e)) ^ s ^ (e - i))
      (s ^ i) := by
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  have hζ := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder
    (1 : ZMod (s ^ e))
  rw [ZMod.addOrderOf_one] at hζ
  apply hζ.pow (pow_pos hs.pos e)
  rw [← pow_add, Nat.sub_add_cancel hi]

/-- 频率分量 `s^(e-i)·u` 的 character 求值只依赖
through-`i` prefix：`stdAddChar (x · s^(e-i)u)
= ζ^(u · (x.val % s^i))`，`ζ` 为上引理本原根。 -/
lemma stdAddChar_mul_cast70 {s e i : ℕ} [NeZero s]
    (hs : s.Prime) (hi : i ≤ e) (x : ZMod (s ^ e)) (u : ℕ) :
    ZMod.stdAddChar (x * ((s ^ (e - i) * u : ℕ) : ZMod (s ^ e)))
      = (ZMod.stdAddChar (1 : ZMod (s ^ e)) ^ s ^ (e - i))
          ^ (u * (x.val % s ^ i)) := by
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  have hζ : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod (s ^ e)))
      (s ^ e) := by
    have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder
      (1 : ZMod (s ^ e))
    rwa [ZMod.addOrderOf_one] at h
  have hcast : ∀ n : ℕ,
      ZMod.stdAddChar ((n : ℕ) : ZMod (s ^ e))
        = (ZMod.stdAddChar (1 : ZMod (s ^ e))) ^ n := by
    intro n
    have hn : ((n : ℕ) : ZMod (s ^ e)) = n • (1 : ZMod (s ^ e)) := by
      rw [nsmul_eq_mul, mul_one]
    rw [hn, AddChar.map_nsmul_eq_pow]
  have hprod : x * ((s ^ (e - i) * u : ℕ) : ZMod (s ^ e))
      = ((x.val * (s ^ (e - i) * u) : ℕ) : ZMod (s ^ e)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [← Nat.cast_mul]
  have hexp : x.val * (s ^ (e - i) * u)
      = s ^ (e - i) * (u * (x.val % s ^ i))
        + s ^ e * (u * (x.val / s ^ i)) := by
    have h1 : x.val = x.val % s ^ i + s ^ i * (x.val / s ^ i) :=
      (Nat.mod_add_div x.val (s ^ i)).symm
    have hse : s ^ e = s ^ (e - i) * s ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    calc x.val * (s ^ (e - i) * u)
        = (x.val % s ^ i + s ^ i * (x.val / s ^ i))
            * (s ^ (e - i) * u) := by
          conv_lhs => rw [h1]
      _ = s ^ (e - i) * (u * (x.val % s ^ i))
            + s ^ e * (u * (x.val / s ^ i)) := by
          have h2 : s ^ e * (u * (x.val / s ^ i))
              = (s ^ (e - i) * s ^ i) * (u * (x.val / s ^ i)) :=
            congrArg (· * (u * (x.val / s ^ i))) hse
          rw [h2]; ring
  rw [hprod, hcast, hexp, pow_add,
    pow_mul _ (s ^ e) (u * (x.val / s ^ i)), hζ.pow_eq_one,
    one_pow, mul_one, ← pow_mul]

/-- 按两投影分组求和（计数表 Fourier 和的分组形）。 -/
lemma sum_group70 {ι α β : Type*} [DecidableEq α]
    [DecidableEq β] [Fintype α] [Fintype β]
    (X : Finset ι) (f : ι → α) (g : ι → β) (φ : α → β → ℂ) :
    ∑ x ∈ X, φ (f x) (g x)
      = ∑ A, ∑ B,
          ((X.filter (fun x => f x = A ∧ g x = B)).card : ℂ)
            * φ A B := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun x => (f x, g x)) (t := Finset.univ)
    (fun x _ => Finset.mem_univ (f x, g x)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  have hfilter : X.filter (fun x => (f x, g x) = (A, B))
      = X.filter (fun x => f x = A ∧ g x = B) := by
    apply Finset.filter_congr
    intro x _
    exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
      fun h => Prod.ext h.1 h.2⟩
  rw [hfilter, Finset.sum_congr rfl (g := fun _ => φ A B)
    (fun x hx => by
      simp only [Finset.mem_filter] at hx
      rw [hx.2.1, hx.2.2]),
    Finset.sum_const, nsmul_eq_mul]

/-- **原稿 step 3**：混合零 `MixedZero70 X (i'+1) (j'+1)`
⇒ through-prefix 计数表 `count70` 对同 lower-prefix
（模 `p^i'` / `q^j'`）的任意两行两列 rectangle
contrast 为零。证法：`ξ` 分量 unit 分解给出种子频率
消失，67A2 Galois/CRT 提升到一切 primitive 频率，
66A2 relative primitive 分离给 contrast。 -/
theorem contrast_of_mixedZero70 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {X : Finset (CRTBox.Crt p q r a b 0)}
    {i' j' : ℕ} (hia : i' + 1 ≤ a) (hjb : j' + 1 ≤ b)
    (h : MixedZero70 X (i' + 1) (j' + 1)) :
    ∀ A A' : Fin (p ^ (i' + 1)), ∀ B B' : Fin (q ^ (j' + 1)),
      A.val % p ^ i' = A'.val % p ^ i' →
      B.val % q ^ j' = B'.val % q ^ j' →
      count70 X i' j' A B + count70 X i' j' A' B'
        = count70 X i' j' A B' + count70 X i' j' A' B := by
  classical
  obtain ⟨ξ, hξ1, hξ2, hfour⟩ := h
  obtain ⟨u0, hu0, hξ1eq⟩ :=
    exists_unit_of_addOrderOf70 hp (Nat.le_add_left 1 i') hia hξ1
  obtain ⟨v0, hv0, hξ2eq⟩ :=
    exists_unit_of_addOrderOf70 hq (Nat.le_add_left 1 j') hjb hξ2
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod (p ^ a))
    ^ p ^ (a - (i' + 1)) with hζdef
  set η : ℂ := ZMod.stdAddChar (1 : ZMod (q ^ b))
    ^ q ^ (b - (j' + 1)) with hηdef
  have hζ : IsPrimitiveRoot ζ (p ^ (i' + 1)) :=
    isPrimitiveRoot_stdAddChar_pow70 hp hia
  have hη : IsPrimitiveRoot η (q ^ (j' + 1)) :=
    isPrimitiveRoot_stdAddChar_pow70 hq hjb
  -- 种子频率消失：fourier 和按 through-prefix 分组
  have hseed : ∑ A, ∑ B, (count70 X i' j' A B : ℂ)
        * ζ ^ (u0 * A.val) * η ^ (v0 * B.val) = 0 := by
    have hterm : ∀ x : CRTBox.Crt p q r a b 0,
        productChar x ξ
          = ζ ^ (u0 * (pref70 (i' + 1) x.1).val)
            * η ^ (v0 * (pref70 (j' + 1) x.2.1).val) := by
      intro x
      unfold productChar
      have hthird : ZMod.stdAddChar (x.2.2 * ξ.2.2) = 1 := by
        haveI : NeZero (r ^ 0) := ⟨by simp⟩
        have h0 : x.2.2 * ξ.2.2 = 0 := by
          apply ZMod.val_injective
          have hlt := ZMod.val_lt (x.2.2 * ξ.2.2)
          have hlt0 := ZMod.val_lt (0 : ZMod (r ^ 0))
          simp only [pow_zero] at hlt hlt0
          omega
        rw [h0, AddChar.map_zero_eq_one]
      rw [hthird, mul_one, hξ1eq, hξ2eq,
        stdAddChar_mul_cast70 hp hia x.1 u0,
        stdAddChar_mul_cast70 hq hjb x.2.1 v0]
      rfl
    have hfour' : ∑ x ∈ X, ζ ^ (u0 * (pref70 (i' + 1) x.1).val)
          * η ^ (v0 * (pref70 (j' + 1) x.2.1).val) = 0 := by
      rw [← hfour]
      unfold PaqBRC.ReverseDirection.fourier
      exact Finset.sum_congr rfl (fun x _ => (hterm x).symm)
    rw [sum_group70 X (fun x => pref70 (i' + 1) x.1)
      (fun x => pref70 (j' + 1) x.2.1)
      (fun A B => ζ ^ (u0 * A.val) * η ^ (v0 * B.val))] at hfour'
    rw [← hfour']
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro B _
    unfold count70
    ring
  -- Galois/CRT 种子提升到一切 primitive 频率
  have hw := prim_vanish_of_seed67 hp hq hpq
    ({⟨i', Nat.lt_succ_self i'⟩} : Finset (Fin (i' + 1)))
    ({⟨j', Nat.lt_succ_self j'⟩} : Finset (Fin (j' + 1)))
    (count70 X i' j') hζ hη (by
      intro k hk l hl
      rw [Finset.mem_singleton] at hk hl
      subst hk; subst hl
      refine ⟨⟨u0 % p ^ (i' + 1),
          Nat.mod_lt _ (pow_pos hp.pos _)⟩,
        ⟨v0 % q ^ (j' + 1), Nat.mod_lt _ (pow_pos hq.pos _)⟩,
        ?_, ?_, ?_⟩
      · intro hdvd
        apply hu0
        obtain ⟨c, hc⟩ := hdvd
        obtain ⟨d, hd⟩ : p ∣ p ^ (i' + 1) * (u0 / p ^ (i' + 1)) :=
          Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero i')) _
        have hc' : u0 % p ^ (i' + 1) = p * c := hc
        have h2 := Nat.mod_add_div u0 (p ^ (i' + 1))
        generalize hM : p ^ (i' + 1) * (u0 / p ^ (i' + 1)) = M
          at hd h2
        have hpc : p * (c + d) = p * c + p * d := by ring
        generalize p * c = C at hc' hpc
        exact ⟨c + d, by omega⟩
      · intro hdvd
        apply hv0
        obtain ⟨c, hc⟩ := hdvd
        obtain ⟨d, hd⟩ : q ∣ q ^ (j' + 1) * (v0 / q ^ (j' + 1)) :=
          Dvd.dvd.mul_right (dvd_pow_self q (Nat.succ_ne_zero j')) _
        have hc' : v0 % q ^ (j' + 1) = q * c := hc
        have h2 := Nat.mod_add_div v0 (q ^ (j' + 1))
        generalize hM : q ^ (j' + 1) * (v0 / q ^ (j' + 1)) = M
          at hd h2
        have hpc : q * (c + d) = q * c + q * d := by ring
        generalize q * c = C at hc' hpc
        exact ⟨c + d, by omega⟩
      · have he1 : i' + 1 - i' - 1 = 0 := by omega
        have he2 : j' + 1 - j' - 1 = 0 := by omega
        rw [he1, he2]
        simp only [pow_zero, mul_one]
        rw [← hseed]
        apply Finset.sum_congr rfl
        intro A _
        apply Finset.sum_congr rfl
        intro B _
        congr 1
        · congr 1
          apply pow_modEq67 hζ.pow_eq_one
          exact (Nat.mod_modEq u0 _).mul_right A.val
        · apply pow_modEq67 hη.pow_eq_one
          exact (Nat.mod_modEq v0 _).mul_right B.val)
  have hw' : ∀ u : Fin (p ^ (i' + 1)), ∀ v : Fin (q ^ (j' + 1)),
      ¬ p ∣ u.val → ¬ q ∣ v.val →
      ∑ A, ∑ B, (count70 X i' j' A B : ℂ)
        * ζ ^ (u.val * A.val) * η ^ (v.val * B.val) = 0 := by
    intro u v hu hv
    have h1 := hw ⟨i', Nat.lt_succ_self i'⟩
      (Finset.mem_singleton_self _) ⟨j', Nat.lt_succ_self j'⟩
      (Finset.mem_singleton_self _) u v hu hv
    have he1 : i' + 1 - i' - 1 = 0 := by omega
    have he2 : j' + 1 - j' - 1 = 0 := by omega
    rw [he1, he2] at h1
    simpa only [pow_zero, mul_one] using h1
  intro A A' B B' ha hb
  have hcontrast := contrast_of_prim_vanish66 hp hq hζ hη
    (fun A B => (count70 X i' j' A B : ℂ)) hw' ha hb
  have hC : (count70 X i' j' A B : ℂ)
        + (count70 X i' j' A' B' : ℂ)
      = (count70 X i' j' A B' : ℂ)
        + (count70 X i' j' A' B : ℂ) := by
    linear_combination hcontrast
  exact_mod_cast hC

end FourierBridge70


/-! ## §3 主定理：no-both-unmarked（原稿 step 4–5） -/

section Main70

variable {p q r a b : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-- digit 在深度 `α ≤ i'` 由 through-`i'` prefix 决定
（66A2 `digit_eq_of_mod66` 的 `digitAt65` 形）。 -/
lemma digitAt65_eq_of_mod70 {s e α i' : ℕ} [NeZero s]
    (hs : 0 < s) (hα1 : 1 ≤ α) (hαi : α ≤ i')
    {x y : ZMod (s ^ e)} (h : x.val % s ^ i' = y.val % s ^ i') :
    digitAt65 α x = digitAt65 α y := by
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e (NeZero.ne s)⟩
  have hα : x.val % s ^ α = y.val % s ^ α := by
    rw [← Nat.mod_mod_of_dvd x.val (pow_dvd_pow s hαi),
      ← Nat.mod_mod_of_dvd y.val (pow_dvd_pow s hαi), h]
  have hdig := digit_eq_of_mod66 hs (α - 1)
    (x := (⟨x.val, ZMod.val_lt x⟩ : Fin (s ^ e)))
    (y := (⟨y.val, ZMod.val_lt y⟩ : Fin (s ^ e))) (by
      rw [Nat.sub_add_cancel hα1]; exact hα)
  simpa [digitAt65, digit66_val] using congrArg Fin.val hdig

/-- 差阶为反射层级 `s^(e+1-α)`、`α > i'+1` ⇒
through-`(i'+1)` prefix 相同（首差在 `i'+1` 之上）。 -/
lemma pref_eq_of_addOrderOf70 {s e α i' : ℕ} [NeZero s]
    (hs : s.Prime) (hαe : α ≤ e) (hiα : i' + 1 < α)
    {x y : ZMod (s ^ e)}
    (h : addOrderOf (y - x) = s ^ (e + 1 - α)) :
    pref70 (i' + 1) x = pref70 (i' + 1) y := by
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  have hle : i' + 1 ≤ e := by omega
  have hnsmul : s ^ (e - (i' + 1)) • (y - x) = 0 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    rw [h]
    exact pow_dvd_pow s (by omega)
  have hcast0 : ((s ^ (e - (i' + 1)) * (y - x).val : ℕ) :
      ZMod (s ^ e)) = 0 := by
    have h1 := hnsmul
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (y - x),
      ← Nat.cast_mul] at h1
    exact h1
  have hdvd : s ^ e ∣ s ^ (e - (i' + 1)) * (y - x).val :=
    (ZMod.natCast_eq_zero_iff _ _).mp hcast0
  have hdvd' : s ^ (i' + 1) ∣ (y - x).val := by
    have hse : s ^ e = s ^ (e - (i' + 1)) * s ^ (i' + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h2 : s ^ (e - (i' + 1)) * s ^ (i' + 1)
        ∣ s ^ (e - (i' + 1)) * (y - x).val := by
      rwa [← hse]
    exact (Nat.mul_dvd_mul_iff_left
      (pow_pos hs.pos _)).mp h2
  haveI : NeZero (s ^ (i' + 1)) :=
    ⟨pow_ne_zero _ hs.ne_zero⟩
  set φ := ZMod.castHom (pow_dvd_pow s hle)
    (ZMod (s ^ (i' + 1))) with hφ
  have hφ0 : φ (y - x) = 0 := by
    rw [hφ, CRTBridge.castHom_apply_val]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd'
  have hφxy : φ y = φ x := by
    have hsub : φ (y - x) = φ y - φ x := map_sub φ y x
    rw [hφ0] at hsub
    exact sub_eq_zero.mp hsub.symm
  apply Fin.ext
  show x.val % s ^ (i' + 1) = y.val % s ^ (i' + 1)
  have hx : (φ x).val = x.val % s ^ (i' + 1) := by
    rw [hφ, CRTBridge.castHom_apply_val, ZMod.val_natCast]
  have hy : (φ y).val = y.val % s ^ (i' + 1) := by
    rw [hφ, CRTBridge.castHom_apply_val, ZMod.val_natCast]
  rw [← hx, ← hy, hφxy]

/-- 同 lower prefix 的另一 child 存在（`s ≥ 2`，
原稿 step 5 的空行）。 -/
lemma exists_ne_same_lower70 {s i' : ℕ} (hs : 2 ≤ s)
    (A0 : Fin (s ^ (i' + 1))) :
    ∃ A1 : Fin (s ^ (i' + 1)), A1 ≠ A0
      ∧ A1.val % s ^ i' = A0.val % s ^ i' := by
  have hm : 0 < s ^ i' := pow_pos (by omega) _
  have h1 : A0.val % s ^ i' < s ^ i' := Nat.mod_lt _ hm
  have h2 : (A0.val / s ^ i' + 1) % s < s :=
    Nat.mod_lt _ (by omega)
  have hd : A0.val / s ^ i' < s := by
    rw [Nat.div_lt_iff_lt_mul hm]
    calc A0.val < s ^ (i' + 1) := A0.isLt
      _ = s * s ^ i' := by rw [pow_succ']
  refine ⟨⟨A0.val % s ^ i'
      + ((A0.val / s ^ i' + 1) % s) * s ^ i', ?_⟩, ?_, ?_⟩
  · calc A0.val % s ^ i'
          + ((A0.val / s ^ i' + 1) % s) * s ^ i'
        < s ^ i' + ((A0.val / s ^ i' + 1) % s) * s ^ i' :=
          Nat.add_lt_add_right h1 _
      _ ≤ s ^ i' + (s - 1) * s ^ i' :=
          Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (Nat.le_pred_of_lt h2)) _
      _ = s ^ (i' + 1) := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
          rw [pow_succ', show 2 + t - 1 = t + 1 by omega]
          ring
  · intro hEq
    have hval := congrArg Fin.val hEq
    have hdiv : (A0.val % s ^ i'
          + ((A0.val / s ^ i' + 1) % s) * s ^ i') / s ^ i'
        = (A0.val / s ^ i' + 1) % s := by
      rw [mul_comm (((A0.val / s ^ i' + 1) % s)) (s ^ i'),
        Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h1,
        zero_add]
    have hval' : A0.val % s ^ i'
        + ((A0.val / s ^ i' + 1) % s) * s ^ i' = A0.val := hval
    rw [hval'] at hdiv
    by_cases hcase : A0.val / s ^ i' + 1 < s
    · rw [Nat.mod_eq_of_lt hcase] at hdiv
      omega
    · have heq : A0.val / s ^ i' + 1 = s := by omega
      have hmod0 : (A0.val / s ^ i' + 1) % s = 0 := by
        rw [heq, Nat.mod_self]
      rw [hmod0] at hdiv
      omega
  · show (A0.val % s ^ i'
        + ((A0.val / s ^ i' + 1) % s) * s ^ i') % s ^ i'
      = A0.val % s ^ i'
    rw [mul_comm (((A0.val / s ^ i' + 1) % s)) (s ^ i'),
      Nat.add_mul_mod_self_left, Nat.mod_mod]


/-- **两素数 CM no-both-unmarked 零定理**（原稿 step 1–5）：
`X ⊆ C_{p^a} × C_{q^b}`（第三轴指数 `0`）满足 actual
CM（65A1 `CM65` = T1+T2'，任意交错 selected marks
`sel65 X 0 / sel65 X 1`，含素数 2、任意指数），则 `X`
在任何两分量阶皆 unmarked 的混合阶 `p^i q^j`
（`1 ≤ i ≤ a`、`1 ≤ j ≤ b`、`i ∉ sel65 X 0`、
`j ∉ sel65 X 1`）处不消失。 -/
theorem no_both_unmarked70 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b 0)} (hCM : CM65 X)
    {i j : ℕ} (hi1 : 1 ≤ i) (hia : i ≤ a) (hj1 : 1 ≤ j)
    (hjb : j ≤ b) (hiS : i ∉ sel65 X 0) (hjS : j ∉ sel65 X 1) :
    ¬ MixedZero70 X i j := by
  classical
  obtain ⟨i', rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j', rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro hzero
  have hcontrast := contrast_of_mixedZero70 hp hq hpq hia hjb hzero
  set L0 := (sel65 X 0).filter (fun α => α ≤ i') with hL0def
  set L1 := (sel65 X 1).filter (fun β => β ≤ j') with hL1def
  set U := ((sel65 X 0).filter (fun α => i' + 1 < α)).card
    with hUdef
  set V := ((sel65 X 1).filter (fun β => j' + 1 < β)).card
    with hVdef
  have hsel2 : sel65 X 2 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro γ hγ
    have hb := sel65_bounds X 2 γ hγ
    simp [CRTBox.axes] at hb
    omega
  have hU' : (sel65 X 0).card - L0.card = U := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := sel65 X 0) (fun α => α ≤ i')
    have hfilter : (sel65 X 0).filter (fun α => ¬ α ≤ i')
        = (sel65 X 0).filter (fun α => i' + 1 < α) := by
      apply Finset.filter_congr
      intro α hα
      constructor
      · intro hle
        by_contra hlt
        push Not at hlt
        have hαeq : α = i' + 1 := by omega
        exact hiS (by show i' + 1 ∈ sel65 X 0; rw [← hαeq]; exact hα)
      · intro hlt hle
        omega
    rw [hfilter] at hpart
    have hpart' : L0.card + U = (sel65 X 0).card := hpart
    omega
  have hV' : (sel65 X 1).card - L1.card = V := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := sel65 X 1) (fun β => β ≤ j')
    have hfilter : (sel65 X 1).filter (fun β => ¬ β ≤ j')
        = (sel65 X 1).filter (fun β => j' + 1 < β) := by
      apply Finset.filter_congr
      intro β hβ
      constructor
      · intro hle
        by_contra hlt
        push Not at hlt
        have hβeq : β = j' + 1 := by omega
        exact hjS (by show j' + 1 ∈ sel65 X 1; rw [← hβeq]; exact hβ)
      · intro hlt hle
        omega
    rw [hfilter] at hpart
    have hpart' : L1.card + V = (sel65 X 1).card := hpart
    omega
  set α0 : L0 → Fin p := fun _ => ⟨0, hp.pos⟩ with hα0def
  set β0 : L1 → Fin q := fun _ => ⟨0, hq.pos⟩ with hβ0def
  set t2 : (∅ : Finset ℕ) → Fin r :=
    fun γ => (Finset.notMem_empty γ.val γ.property).elim
    with ht2def
  set E := slice65 X L0 L1 ∅ α0 β0 t2 with hEdef
  have hEcard : E.card = p ^ U * q ^ V := by
    have h := slice65_card hp hq hr hCM (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) (Finset.empty_subset _) α0 β0 t2
    rw [hsel2] at h
    simp only [Finset.card_empty, Nat.sub_zero, pow_zero,
      mul_one] at h
    rw [hU', hV'] at h
    exact h
  obtain ⟨x0, hx0E⟩ : E.Nonempty :=
    Finset.card_pos.mp (by rw [hEcard]; exact Nat.mul_pos (pow_pos hp.pos U) (pow_pos hq.pos V))
  have hEmem : ∀ x : CRTBox.Crt p q r a b 0, x ∈ E ↔ x ∈ X
      ∧ (∀ α : L0, digitAt65 α.val x.1 = 0)
      ∧ (∀ β : L1, digitAt65 β.val x.2.1 = 0) := by
    intro x
    constructor
    · intro hx
      have hx' : x ∈ slice65 X L0 L1 ∅ α0 β0 t2 := hx
      rw [slice65, Finset.mem_filter] at hx'
      exact ⟨hx'.1, fun α => hx'.2.1 α, fun β => hx'.2.2.1 β⟩
    · rintro ⟨hxX, hα, hβ⟩
      show x ∈ slice65 X L0 L1 ∅ α0 β0 t2
      rw [slice65, Finset.mem_filter]
      exact ⟨hxX, hα, hβ,
        fun γ => (Finset.notMem_empty γ.val γ.property).elim⟩
  have hS0bounds : ∀ α ∈ sel65 X 0, 1 ≤ α ∧ α ≤ a := by
    intro α hα
    have h := sel65_bounds X 0 α hα
    simpa [CRTBox.axes] using h
  have hS1bounds : ∀ β ∈ sel65 X 1, 1 ≤ β ∧ β ≤ b := by
    intro β hβ
    have h := sel65_bounds X 1 β hβ
    simpa [CRTBox.axes] using h
  -- 原稿 step 4：E 两点 through-prefix 至少一轴相同
  have hpair : ∀ x ∈ E, ∀ y ∈ E,
      pref70 (i' + 1) x.1 = pref70 (i' + 1) y.1
        ∨ pref70 (j' + 1) x.2.1 = pref70 (j' + 1) y.2.1 := by
    intro x hx y hy
    by_cases hxy : x = y
    · exact Or.inl (by rw [hxy])
    · obtain ⟨hxX, hxα, hxβ⟩ := (hEmem x).mp hx
      obtain ⟨hyX, hyα, hyβ⟩ := (hEmem y).mp hy
      rcases self_cover65 hp hq hr hCM hxX hyX hxy with
        ⟨α, hαS, hord⟩ | ⟨β, hβS, hord⟩ | ⟨γ, hγS, -⟩
      · left
        have hαgt : i' + 1 < α := by
          by_contra hle
          push Not at hle
          have hαne : α ≠ i' + 1 := fun h => hiS (by show i' + 1 ∈ sel65 X 0; rw [← h]; exact hαS)
          have hαL : α ∈ L0 :=
            Finset.mem_filter.mpr ⟨hαS, by omega⟩
          have hdig :=
            digitAt65_ne_of_order hp (hS0bounds α hαS) hord
          apply hdig
          rw [hxα ⟨α, hαL⟩, hyα ⟨α, hαL⟩]
        exact pref_eq_of_addOrderOf70 hp (hS0bounds α hαS).2
          hαgt hord
      · right
        have hβgt : j' + 1 < β := by
          by_contra hle
          push Not at hle
          have hβne : β ≠ j' + 1 := fun h => hjS (by show j' + 1 ∈ sel65 X 1; rw [← h]; exact hβS)
          have hβL : β ∈ L1 :=
            Finset.mem_filter.mpr ⟨hβS, by omega⟩
          have hdig :=
            digitAt65_ne_of_order hq (hS1bounds β hβS) hord
          apply hdig
          rw [hxβ ⟨β, hβL⟩, hyβ ⟨β, hβL⟩]
        exact pref_eq_of_addOrderOf70 hq (hS1bounds β hβS).2
          hβgt hord
      · rw [hsel2] at hγS
        exact absurd hγS (Finset.notMem_empty γ)
  have hrook := rook_line65
    (a := fun x : E => pref70 (i' + 1) x.val.1)
    (b := fun x : E => pref70 (j' + 1) x.val.2.1)
    (fun x y => hpair x.val x.property y.val y.property)
  rcases hrook with hfixP | hfixQ
  · -- p 轴 through-prefix 全固定 ⇒ q^(V+1) ∣ |E|，矛盾
    set A0 := pref70 (i' + 1) x0.1 with hA0def
    have hPA : ∀ x ∈ E, pref70 (i' + 1) x.1 = A0 :=
      fun x hx => hfixP ⟨x, hx⟩ ⟨x0, hx0E⟩
    obtain ⟨A1, hA1ne, hA1lower⟩ :=
      exists_ne_same_lower70 hp.two_le A0
    have hdvd : q ^ (V + 1) ∣ E.card := by
      apply dvd_succ_of_fixed70 hq.pos E
        (fun x => pref70 (j' + 1) x.2.1)
        (fun x => (selTuple65 X x).1)
      · -- complete p selected word 相同 ⇒ q through-prefix 相同
        intro x hx y hy hword
        by_cases hxy : x = y
        · rw [hxy]
        · obtain ⟨hxX, hxα, hxβ⟩ := (hEmem x).mp hx
          obtain ⟨hyX, hyα, hyβ⟩ := (hEmem y).mp hy
          rcases self_cover65 hp hq hr hCM hxX hyX hxy with
            ⟨α, hαS, hord⟩ | ⟨β, hβS, hord⟩ | ⟨γ, hγS, -⟩
          · exfalso
            have hdig :=
              digitAt65_ne_of_order hp (hS0bounds α hαS) hord
            apply hdig
            exact congrArg Fin.val (congrFun hword ⟨α, hαS⟩)
          · have hβgt : j' + 1 < β := by
              by_contra hle
              push Not at hle
              have hβne : β ≠ j' + 1 := fun h => hjS (by show j' + 1 ∈ sel65 X 1; rw [← h]; exact hβS)
              have hβL : β ∈ L1 :=
                Finset.mem_filter.mpr ⟨hβS, by omega⟩
              have hdig :=
                digitAt65_ne_of_order hq (hS1bounds β hβS) hord
              apply hdig
              rw [hxβ ⟨β, hβL⟩, hyβ ⟨β, hβL⟩]
            exact pref_eq_of_addOrderOf70 hq (hS1bounds β hβS).2
              hβgt hord
          · rw [hsel2] at hγS
            exact absurd hγS (Finset.notMem_empty γ)
      · -- word fiber 基数 0 或 q^V
        intro σ
        by_cases hext : ∀ α : L0,
            σ ⟨α.val, Finset.filter_subset _ _ α.property⟩
              = ⟨0, hp.pos⟩
        · right
          have hfilter : E.filter (fun x => (selTuple65 X x).1 = σ)
              = slice65 X (sel65 X 0) L1 ∅ σ β0 t2 := by
            ext x
            constructor
            · intro hx
              rw [Finset.mem_filter] at hx
              obtain ⟨hxX, hxα, hxβ⟩ := (hEmem x).mp hx.1
              show x ∈ slice65 X (sel65 X 0) L1 ∅ σ β0 t2
              rw [slice65, Finset.mem_filter]
              refine ⟨hxX, fun α => ?_, fun β => hxβ β,
                fun γ =>
                  (Finset.notMem_empty γ.val γ.property).elim⟩
              exact congrArg Fin.val (congrFun hx.2 α)
            · intro hx
              have hx' : x ∈ slice65 X (sel65 X 0) L1 ∅ σ β0 t2 :=
                hx
              rw [slice65, Finset.mem_filter] at hx'
              rw [Finset.mem_filter]
              constructor
              · apply (hEmem x).mpr
                refine ⟨hx'.1, fun α => ?_, fun β => hx'.2.2.1 β⟩
                have h1 := hx'.2.1
                  ⟨α.val, Finset.filter_subset _ _ α.property⟩
                rw [hext α] at h1
                exact h1
              · funext α
                apply Fin.ext
                show digitAt65 α.val x.1 = (σ α).val
                exact hx'.2.1 α
          rw [hfilter]
          have h := slice65_card hp hq hr hCM (Finset.Subset.refl _)
            (Finset.filter_subset _ _) (Finset.empty_subset _)
            σ β0 t2
          rw [hsel2] at h
          simp only [Finset.card_empty, pow_zero,
            mul_one, Nat.sub_self, one_mul] at h
          rw [h]
          exact congrArg (q ^ ·) hV'
        · left
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hxE hword
          apply hext
          intro α
          obtain ⟨hxX, hxα, hxβ⟩ := (hEmem x).mp hxE
          have h1 := congrFun hword
            ⟨α.val, Finset.filter_subset _ _ α.property⟩
          apply Fin.ext
          show (σ ⟨α.val,
            Finset.filter_subset _ _ α.property⟩).val = 0
          rw [← congrArg Fin.val h1]
          exact hxα α
      · -- 同 lower q-prefix 的 child 计数一致（contrast + 空行）
        intro B B' hBB'
        by_cases hocc : ∃ y ∈ E,
            (pref70 (j' + 1) y.2.1).val % q ^ j' = B.val % q ^ j'
        · obtain ⟨y, hyE, hyB⟩ := hocc
          have hkey : ∀ B'' : Fin (q ^ (j' + 1)),
              B''.val % q ^ j' = B.val % q ^ j' →
              (E.filter (fun x => pref70 (j' + 1) x.2.1 = B'')).card
                  = count70 X i' j' A0 B''
                ∧ count70 X i' j' A1 B'' = 0 := by
            intro B'' hB''
            have hdigitβ : ∀ x : CRTBox.Crt p q r a b 0,
                pref70 (j' + 1) x.2.1 = B'' →
                ∀ β : L1, digitAt65 β.val x.2.1 = 0 := by
              intro x hxB β
              have hmod : x.2.1.val % q ^ j'
                  = y.2.1.val % q ^ j' := by
                have h1 : x.2.1.val % q ^ (j' + 1) = B''.val :=
                  congrArg Fin.val hxB
                have h2 : y.2.1.val % q ^ j' = B.val % q ^ j' := by
                  rw [← hyB, pref70_val,
                    Nat.mod_mod_of_dvd _
                      (pow_dvd_pow q (Nat.le_succ j'))]
                rw [← Nat.mod_mod_of_dvd x.2.1.val
                    (pow_dvd_pow q (Nat.le_succ j')),
                  h1, hB'', ← h2]
              rw [digitAt65_eq_of_mod70 hq.pos
                (hS1bounds β.val
                  (Finset.filter_subset _ _ β.property)).1
                (Finset.mem_filter.mp β.property).2 hmod]
              exact ((hEmem y).mp hyE).2.2 β
            have hdigitα : ∀ x : CRTBox.Crt p q r a b 0,
                x.1.val % p ^ i' = x0.1.val % p ^ i' →
                ∀ α : L0, digitAt65 α.val x.1 = 0 := by
              intro x hmod α
              rw [digitAt65_eq_of_mod70 hp.pos
                (hS0bounds α.val
                  (Finset.filter_subset _ _ α.property)).1
                (Finset.mem_filter.mp α.property).2 hmod]
              exact ((hEmem x0).mp hx0E).2.1 α
            constructor
            · unfold count70
              congr 1
              ext x
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hxE, hxB⟩
                exact ⟨((hEmem x).mp hxE).1, hPA x hxE, hxB⟩
              · rintro ⟨hxX, hxA, hxB⟩
                refine ⟨?_, hxB⟩
                apply (hEmem x).mpr
                refine ⟨hxX, hdigitα x ?_, hdigitβ x hxB⟩
                have h1 : x.1.val % p ^ (i' + 1) = A0.val :=
                  congrArg Fin.val hxA
                have h2 : x0.1.val % p ^ (i' + 1) = A0.val := rfl
                rw [← Nat.mod_mod_of_dvd x.1.val
                    (pow_dvd_pow p (Nat.le_succ i')),
                  ← Nat.mod_mod_of_dvd x0.1.val
                    (pow_dvd_pow p (Nat.le_succ i')), h1, h2]
            · unfold count70
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x hxX ⟨hxA, hxB⟩
              have hxE : x ∈ E := by
                apply (hEmem x).mpr
                refine ⟨hxX, hdigitα x ?_, hdigitβ x hxB⟩
                have h1 : x.1.val % p ^ (i' + 1) = A1.val :=
                  congrArg Fin.val hxA
                have h2 : x0.1.val % p ^ (i' + 1) = A0.val := rfl
                rw [← Nat.mod_mod_of_dvd x.1.val
                    (pow_dvd_pow p (Nat.le_succ i')),
                  ← Nat.mod_mod_of_dvd x0.1.val
                    (pow_dvd_pow p (Nat.le_succ i')),
                  h1, h2, hA1lower]
              have hAx := hPA x hxE
              rw [hxA] at hAx
              exact hA1ne hAx
          have h1 := hkey B rfl
          have h2 := hkey B' hBB'.symm
          rw [h1.1, h2.1]
          have hcon := hcontrast A0 A1 B B' hA1lower.symm hBB'
          omega
        · push Not at hocc
          have hz : ∀ B'' : Fin (q ^ (j' + 1)),
              B''.val % q ^ j' = B.val % q ^ j' →
              (E.filter
                (fun x => pref70 (j' + 1) x.2.1 = B'')).card
                = 0 := by
            intro B'' hB''
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hxE hxB
            apply hocc x hxE
            rw [hxB, hB'']
          rw [hz B rfl, hz B' hBB'.symm]
    rw [hEcard] at hdvd
    have hq_dvd : q ∣ p ^ U := by
      obtain ⟨k, hk⟩ := hdvd
      have h1 : p ^ U * q ^ V = (q * k) * q ^ V := by
        rw [hk, pow_succ']; ring
      have h2 : p ^ U = q * k :=
        Nat.mul_right_cancel (pow_pos hq.pos V) h1
      exact ⟨k, h2⟩
    have hqp : q ∣ p := hq.dvd_of_dvd_pow hq_dvd
    have hqpeq : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    exact hpq hqpeq.symm
  · -- q 轴 through-prefix 全固定 ⇒ p^(U+1) ∣ |E|，矛盾
    set B0 := pref70 (j' + 1) x0.2.1 with hB0def
    have hPB : ∀ x ∈ E, pref70 (j' + 1) x.2.1 = B0 :=
      fun x hx => hfixQ ⟨x, hx⟩ ⟨x0, hx0E⟩
    obtain ⟨B1, hB1ne, hB1lower⟩ :=
      exists_ne_same_lower70 hq.two_le B0
    have hdvd : p ^ (U + 1) ∣ E.card := by
      apply dvd_succ_of_fixed70 hp.pos E
        (fun x => pref70 (i' + 1) x.1)
        (fun x => (selTuple65 X x).2.1)
      · -- complete q selected word 相同 ⇒ p through-prefix 相同
        intro x hx y hy hword
        by_cases hxy : x = y
        · rw [hxy]
        · obtain ⟨hxX, hxα, hxβ⟩ := (hEmem x).mp hx
          obtain ⟨hyX, hyα, hyβ⟩ := (hEmem y).mp hy
          rcases self_cover65 hp hq hr hCM hxX hyX hxy with
            ⟨α, hαS, hord⟩ | ⟨β, hβS, hord⟩ | ⟨γ, hγS, -⟩
          · have hαgt : i' + 1 < α := by
              by_contra hle
              push Not at hle
              have hαne : α ≠ i' + 1 := by
                intro h
                apply hiS
                show i' + 1 ∈ sel65 X 0
                rw [← h]
                exact hαS
              have hαL : α ∈ L0 :=
                Finset.mem_filter.mpr ⟨hαS, by omega⟩
              have hdig :=
                digitAt65_ne_of_order hp (hS0bounds α hαS) hord
              apply hdig
              rw [hxα ⟨α, hαL⟩, hyα ⟨α, hαL⟩]
            exact pref_eq_of_addOrderOf70 hp (hS0bounds α hαS).2
              hαgt hord
          · exfalso
            have hdig :=
              digitAt65_ne_of_order hq (hS1bounds β hβS) hord
            apply hdig
            exact congrArg Fin.val (congrFun hword ⟨β, hβS⟩)
          · rw [hsel2] at hγS
            exact absurd hγS (Finset.notMem_empty γ)
      · -- word fiber 基数 0 或 p^U
        intro σ
        by_cases hext : ∀ β : L1,
            σ ⟨β.val, Finset.filter_subset _ _ β.property⟩
              = ⟨0, hq.pos⟩
        · right
          have hfilter :
              E.filter (fun x => (selTuple65 X x).2.1 = σ)
                = slice65 X L0 (sel65 X 1) ∅ α0 σ t2 := by
            ext x
            constructor
            · intro hx
              rw [Finset.mem_filter] at hx
              obtain ⟨hxX, hxα, hxβ⟩ := (hEmem x).mp hx.1
              show x ∈ slice65 X L0 (sel65 X 1) ∅ α0 σ t2
              rw [slice65, Finset.mem_filter]
              refine ⟨hxX, fun α => hxα α, fun β => ?_,
                fun γ =>
                  (Finset.notMem_empty γ.val γ.property).elim⟩
              exact congrArg Fin.val (congrFun hx.2 β)
            · intro hx
              have hx' : x ∈ slice65 X L0 (sel65 X 1) ∅ α0 σ t2 :=
                hx
              rw [slice65, Finset.mem_filter] at hx'
              rw [Finset.mem_filter]
              constructor
              · apply (hEmem x).mpr
                refine ⟨hx'.1, fun α => hx'.2.1 α, fun β => ?_⟩
                have h1 := hx'.2.2.1
                  ⟨β.val, Finset.filter_subset _ _ β.property⟩
                rw [hext β] at h1
                exact h1
              · funext β
                apply Fin.ext
                show digitAt65 β.val x.2.1 = (σ β).val
                exact hx'.2.2.1 β
          rw [hfilter]
          have h := slice65_card hp hq hr hCM
            (Finset.filter_subset _ _) (Finset.Subset.refl _)
            (Finset.empty_subset _) α0 σ t2
          rw [hsel2] at h
          simp only [Finset.card_empty, pow_zero,
            mul_one, Nat.sub_self] at h
          rw [h, hU']
        · left
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hxE hword
          apply hext
          intro β
          obtain ⟨hxX, hxα, hxβ⟩ := (hEmem x).mp hxE
          have h1 := congrFun hword
            ⟨β.val, Finset.filter_subset _ _ β.property⟩
          apply Fin.ext
          show (σ ⟨β.val,
            Finset.filter_subset _ _ β.property⟩).val = 0
          rw [← congrArg Fin.val h1]
          exact hxβ β
      · -- 同 lower p-prefix 的 child 计数一致（contrast + 空行）
        intro A A' hAA'
        by_cases hocc : ∃ y ∈ E,
            (pref70 (i' + 1) y.1).val % p ^ i' = A.val % p ^ i'
        · obtain ⟨y, hyE, hyA⟩ := hocc
          have hkey : ∀ A'' : Fin (p ^ (i' + 1)),
              A''.val % p ^ i' = A.val % p ^ i' →
              (E.filter (fun x => pref70 (i' + 1) x.1 = A'')).card
                  = count70 X i' j' A'' B0
                ∧ count70 X i' j' A'' B1 = 0 := by
            intro A'' hA''
            have hdigitα : ∀ x : CRTBox.Crt p q r a b 0,
                pref70 (i' + 1) x.1 = A'' →
                ∀ α : L0, digitAt65 α.val x.1 = 0 := by
              intro x hxA α
              have hmod : x.1.val % p ^ i'
                  = y.1.val % p ^ i' := by
                have h1 : x.1.val % p ^ (i' + 1) = A''.val :=
                  congrArg Fin.val hxA
                have h2 : y.1.val % p ^ i' = A.val % p ^ i' := by
                  rw [← hyA, pref70_val,
                    Nat.mod_mod_of_dvd _
                      (pow_dvd_pow p (Nat.le_succ i'))]
                rw [← Nat.mod_mod_of_dvd x.1.val
                    (pow_dvd_pow p (Nat.le_succ i')),
                  h1, hA'', ← h2]
              rw [digitAt65_eq_of_mod70 hp.pos
                (hS0bounds α.val
                  (Finset.filter_subset _ _ α.property)).1
                (Finset.mem_filter.mp α.property).2 hmod]
              exact ((hEmem y).mp hyE).2.1 α
            have hdigitβ : ∀ x : CRTBox.Crt p q r a b 0,
                x.2.1.val % q ^ j' = x0.2.1.val % q ^ j' →
                ∀ β : L1, digitAt65 β.val x.2.1 = 0 := by
              intro x hmod β
              rw [digitAt65_eq_of_mod70 hq.pos
                (hS1bounds β.val
                  (Finset.filter_subset _ _ β.property)).1
                (Finset.mem_filter.mp β.property).2 hmod]
              exact ((hEmem x0).mp hx0E).2.2 β
            constructor
            · unfold count70
              congr 1
              ext x
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hxE, hxA⟩
                exact ⟨((hEmem x).mp hxE).1, hxA, hPB x hxE⟩
              · rintro ⟨hxX, hxA, hxB⟩
                refine ⟨?_, hxA⟩
                apply (hEmem x).mpr
                refine ⟨hxX, hdigitα x hxA, hdigitβ x ?_⟩
                have h1 : x.2.1.val % q ^ (j' + 1) = B0.val :=
                  congrArg Fin.val hxB
                have h2 : x0.2.1.val % q ^ (j' + 1) = B0.val := rfl
                rw [← Nat.mod_mod_of_dvd x.2.1.val
                    (pow_dvd_pow q (Nat.le_succ j')),
                  ← Nat.mod_mod_of_dvd x0.2.1.val
                    (pow_dvd_pow q (Nat.le_succ j')), h1, h2]
            · unfold count70
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x hxX ⟨hxA, hxB⟩
              have hxE : x ∈ E := by
                apply (hEmem x).mpr
                refine ⟨hxX, hdigitα x hxA, hdigitβ x ?_⟩
                have h1 : x.2.1.val % q ^ (j' + 1) = B1.val :=
                  congrArg Fin.val hxB
                have h2 : x0.2.1.val % q ^ (j' + 1) = B0.val := rfl
                rw [← Nat.mod_mod_of_dvd x.2.1.val
                    (pow_dvd_pow q (Nat.le_succ j')),
                  ← Nat.mod_mod_of_dvd x0.2.1.val
                    (pow_dvd_pow q (Nat.le_succ j')),
                  h1, h2, hB1lower]
              have hBx := hPB x hxE
              rw [hxB] at hBx
              exact hB1ne hBx
          have h1 := hkey A rfl
          have h2 := hkey A' hAA'.symm
          rw [h1.1, h2.1]
          have hcon := hcontrast A A' B0 B1 hAA' hB1lower.symm
          omega
        · push Not at hocc
          have hz : ∀ A'' : Fin (p ^ (i' + 1)),
              A''.val % p ^ i' = A.val % p ^ i' →
              (E.filter
                (fun x => pref70 (i' + 1) x.1 = A'')).card
                = 0 := by
            intro A'' hA''
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hxE hxA
            apply hocc x hxE
            rw [hxA, hA'']
          rw [hz A rfl, hz A' hAA'.symm]
    rw [hEcard] at hdvd
    have hp_dvd : p ∣ q ^ V := by
      obtain ⟨k, hk⟩ := hdvd
      have h1 : q ^ V * p ^ U = (p * k) * p ^ U := by
        rw [mul_comm (q ^ V) (p ^ U), hk, pow_succ']; ring
      have h2 : q ^ V = p * k :=
        Nat.mul_right_cancel (pow_pos hp.pos U) h1
      exact ⟨k, h2⟩
    have hpq' : p ∣ q := hp.dvd_of_dvd_pow hp_dvd
    have hpqeq : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq'
    exact hpq hpqeq


/-- **mate 差阶 consumer**（原稿 step 6 入口）：`B` 是
CM 源 `X` 的真谱 mate，则 `B` 两不同点之差不能两分量
阶皆 unmarked（差是 `X` 的 Fourier 零点，正交性）。
reflected digitbox 共补集组装归 B1。 -/
theorem mate_diff_not_both_unmarked70 (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) {X B : Finset (CRTBox.Crt p q r a b 0)}
    (hCM : CM65 X) (hspec : IsSpectralPair X B)
    {y y' : CRTBox.Crt p q r a b 0} (hy : y ∈ B) (hy' : y' ∈ B)
    (hne : y ≠ y') {i j : ℕ} (hi1 : 1 ≤ i) (hia : i ≤ a)
    (hj1 : 1 ≤ j) (hjb : j ≤ b) (hiS : i ∉ sel65 X 0)
    (hjS : j ∉ sel65 X 1) :
    ¬ (addOrderOf (y' - y).1 = p ^ i
      ∧ addOrderOf (y' - y).2.1 = q ^ j) := by
  rintro ⟨h1, h2⟩
  apply no_both_unmarked70 hp hq hr hpq hpr hqr hCM hi1 hia hj1
    hjb hiS hjS
  refine ⟨y' - y, h1, h2, ?_⟩
  have horth := hspec.orthogonal y hy y' hy' hne
  rw [gram_eq_fourier] at horth
  exact horth

end Main70

/-! ## §5 回归例与验收 -/

/-- 真调用例：`Crt 2 3 5 2 2 0` 全集铺砌的补集 `D`
（65A1 `exists_complement_cm65`，`|D| = 1` 故 selected
两轴皆空）真调用主定理得 `¬ MixedZero70 D 1 1`，且
`lambda65 D` 真谱 mate 差阶 consumer 真调用。非空、
非 decide 绕过。 -/
theorem example70 :
    ∃ D : Finset (CRTBox.Crt 2 3 5 2 2 0),
      CM65 D ∧ D.Nonempty ∧ ¬ MixedZero70 D 1 1
        ∧ ∀ y ∈ lambda65 D, ∀ y' ∈ lambda65 D, y ≠ y' →
            ¬ (addOrderOf (y' - y).1 = 2 ^ 1
              ∧ addOrderOf (y' - y).2.1 = 3 ^ 1) := by
  classical
  have hCMuniv : CM65 (Finset.univ :
      Finset (CRTBox.Crt 2 3 5 2 2 0)) :=
    cm65_of_tiles (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      ReflectDigit.tiles_univ
  obtain ⟨D, hDtiles, hcard, -, hCMD, -, -⟩ :=
    exists_complement_cm65 (p := 2) (q := 3) (r := 5)
      (a := 2) (b := 2) (c := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ReflectDigit.tiles_univ
  have hDcard : D.card = 1 := by
    have huniv : (Finset.univ :
        Finset (CRTBox.Crt 2 3 5 2 2 0)).card = 36 := by
      simp [CRTBox.Crt, Fintype.card_prod, ZMod.card]
    rw [huniv] at hcard
    omega
  have hsel0 : sel65 D 0 = ∅ := by
    have hT1 := card_eq_of_finiteT1_65 hCMD.1
    rw [hDcard] at hT1
    by_contra hne
    obtain ⟨α, hα⟩ := Finset.nonempty_of_ne_empty hne
    have h2ge : 2 ≤ 2 ^ (sel65 D 0).card := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (sel65 D 0).card :=
            Nat.pow_le_pow_right (by norm_num)
              (Finset.card_pos.mpr ⟨α, hα⟩)
    have hAB : 2 * 1 ≤ 2 ^ (sel65 D 0).card
        * 3 ^ (sel65 D 1).card :=
      Nat.mul_le_mul h2ge
        (pow_pos (show 0 < 3 by norm_num) (sel65 D 1).card)
    have hABC : 2 * 1 ≤ (2 ^ (sel65 D 0).card
        * 3 ^ (sel65 D 1).card) * 5 ^ (sel65 D 2).card :=
      le_trans hAB (Nat.le_mul_of_pos_right _
        (pow_pos (show 0 < 5 by norm_num) (sel65 D 2).card))
    omega
  have hsel1 : sel65 D 1 = ∅ := by
    have hT1 := card_eq_of_finiteT1_65 hCMD.1
    rw [hDcard] at hT1
    by_contra hne
    obtain ⟨β, hβ⟩ := Finset.nonempty_of_ne_empty hne
    have h3ge : 3 ≤ 3 ^ (sel65 D 1).card := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (sel65 D 1).card :=
            Nat.pow_le_pow_right (by norm_num)
              (Finset.card_pos.mpr ⟨β, hβ⟩)
    have hAB : 3 ≤ 2 ^ (sel65 D 0).card
        * 3 ^ (sel65 D 1).card :=
      le_trans h3ge (Nat.le_mul_of_pos_left _
        (pow_pos (show 0 < 2 by norm_num) (sel65 D 0).card))
    have hABC : 3 ≤ (2 ^ (sel65 D 0).card
        * 3 ^ (sel65 D 1).card) * 5 ^ (sel65 D 2).card :=
      le_trans hAB (Nat.le_mul_of_pos_right _
        (pow_pos (show 0 < 5 by norm_num) (sel65 D 2).card))
    omega
  refine ⟨D, hCMD, Finset.card_pos.mp (by rw [hDcard]; norm_num),
    no_both_unmarked70 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hCMD
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hsel0]; exact Finset.notMem_empty 1)
      (by rw [hsel1]; exact Finset.notMem_empty 1),
    fun y hy y' hy' hne =>
      mate_diff_not_both_unmarked70 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hCMD
        (isSpectralPair_lambda65 (by norm_num) (by norm_num)
          (by norm_num) hCMD)
        hy hy' hne (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
        (by rw [hsel0]; exact Finset.notMem_empty 1)
        (by rw [hsel1]; exact Finset.notMem_empty 1)⟩

#check @dvd_succ_of_fixed70
#check @contrast_of_mixedZero70
#check @no_both_unmarked70
#check @mate_diff_not_both_unmarked70
#check @example70

#print axioms dvd_succ_of_fixed70
#print axioms contrast_of_mixedZero70
#print axioms no_both_unmarked70
#print axioms mate_diff_not_both_unmarked70
#print axioms example70

end PaqBRC.SquareBatch70A1
