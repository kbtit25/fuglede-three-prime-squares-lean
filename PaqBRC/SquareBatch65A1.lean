module

public import PaqBRC.SquareBatch64A1
public import PaqBRC.SquareBatch62C2
public import PaqBRC.FourierDuality

@[expose] public section

/-!
# 三平方 batch65 项 65A1：actual general CM selected tuple and T1

派单：batch65（`coordination/MUSE.md` 第 4210 行起）A1
（priority blocker of 64A1），基线 batch64。三轴任意指数
（含指数 0 退化两/一轴、含素数 2），不加门槛/排序。

## 本文件真证

1. **actual mark / selected tuple / T1 / CM**（§1）：
   `sel65 X i = pureLevels X i`（深度 `e=1..轴指数`、
   `PureZero` 即 mask 在本原 `素数^e` conductor 处为零）。
   铺砌 ⇒ CM 无条件（`cm65_of_tiles`）：(T1)
   `|X| = p^(#sel₀) q^(#sel₁) r^(#sel₂)`（每 conductor
   至少一侧 mark + `Φ_{s^e}(1)=s` 估值界 + 计数恰分完，
   ReverseT1 本体），(T2') 经 62C2
   `tilingT2_60_unconditional62` + mask 桥。双岸 CM +
   selected 恰分完、无重叠（`exists_complement_cm65`）；
   #marks 恰为基数逐素数估值、无其他素因子。
2. **canonical reflected digitbox 谱 Λ 与补 D**（§2）：
   `lambda65`（反射 selected 位自由）是 actual 谱
   （`isSpectralPair_lambda65`，pair 差导体全 marked、
   T2' 正交、T1 等势）；`lambda65 ⊕ dBox65` 铺砌
   （未选反射位 digitbox，64A1 差集分离引擎）。
3. **对偶正交**（§3）：digitbox Fourier = 几何和乘积，
   零 iff 某 selected 深度 `α` 使频率阶为反射层级
   `s^(e+1-α)`（`axisFourier65_eq_zero_iff`）。
4. **SELF-cover + selected tuple 双射 + D_H**（§4）：
   CM 两点首差于某轴 selected 物理位（`self_cover65`，
   行正交 + 对偶零点刻画）；selected tuple 映射双射
   （`selTuple65_bijective`）；未选物理位 digitbox
   `dHat65` 铺 `X` 及一切 reflected-cover 集
   （`tilesWith_dHat65_of_cover`）。
5. **selected 切片**（§4）：固定 selected 标签切片基数
   `∏ s^(#sel-#F)`（tuple fiber）、同 `dHatSlice65`
   铺每切片（`slice65_tilesWith`）、切片 CM
   （`slice65_cm`，62C2 桥）。
6. **mate common complement**（§5）：mate-cover
   （差阶某轴 selected 层级）+ T1 基数 ⇒ 同一
   `dBox65` 铺一切 mate，不需 mate 的 (T2)
   （`tilesWith_dBox65_mate_of_cover`）；谱 mate 纯单轴
   差 cover 无条件（`mateCover65_pure`，纯 conductor
   必 marked）。

## 新定义与原定义对照

`sel65` 字面即 `ReverseDirection.pureLevels`；`CM65`
= `FiniteT1 ∧ FiniteT2'`（修正版，非旧空真 `FiniteT2`），
由铺砌真证、非 supply 打包；`lambda65/dBox65` 是
`exists_spectralPair_of_finiteT1_finiteT2'` 内埋 digitbox
的显式暴露（反射位占位 `s^(e-α)`）；`dHat65` 自由位是
未选**物理**位（占位 `s^(β-1)`，`β∉sel`），与
`dBox65`（未选反射位，mate 共补集）不同，勿混；
`ReflectedCover65/MateCover65` 是 cover 性质的陈述形，
结论定理以其为显式假设、未打包成 supply。

## 残余（精确登记，不宣称闭合）

1. **no-both-unmarked 混合 conductor**（mate-cover 的
   剩余部分）：谱 mate 两点差在 ≥2 轴非零、且每轴
   conductor 层级皆 unmarked 时不可能——纸面论证为
   固定 earlier selected tuple、later tuple 直方图
   Cartesian 乘积、本原混合零经全部 Galois 指数
   Fourier 反演得每字面 lower predecessor 对处 TOP
   child contrast 为零、分组本原和分解 + 互素计数
   矛盾（64A1 §2 有限对比收尾已备）。exact failed
   implication：`IsSpectralPair X B → MateCover65 X B`
   的混合情形（纯单轴情形已真证）。在此之前不标
   「一切 mate 共补集无条件」。
2. **切片 retained marks 识别**：`sel65 (slice) i
   = sel65 X i \ F_i` 未证（切片 CM 与基数已证）；
   纸面步为 `dHatSlice65` 的 PureZero 恰为
   `(Icc\sel)∪F` + 指定补集 selected 恰分完。
3. 顶层正向仍条件（Odd23/220/221/25∣m 等不在本线）；
   反向 `square_reverse_62` 与六点共补集已无条件、
   未重做。STOP Bell/Uyar special endpoints（派单）。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch65A1

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.ReverseT1
open PaqBRC.ReverseT2
open PaqBRC.SquareBatch64A1

variable {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 actual selected tuple 与 CM（T1+T2'）

selected tuple 就是实际纯 mark 集 `pureLevels X i`
（深度 `e = 1..轴指数`、`PureZero X i e`，即 mask 在本原
`素数^e` conductor 处消失；与一元 mask 的等价是 ReverseT2
mask 桥第 2 条）。CM 谓词只打包已证的 (T1) 与修正版 (T2')，
不是新 supply：铺砌 ⇒ CM 在下面无条件真证，(T2) 侧真实
消费 62C2 `tilingT2_60_unconditional62`。 -/

/-- actual selected tuple：第 `i` 轴的纯 mark 深度集。 -/
noncomputable def sel65 (X : Finset (CRTBox.Crt p q r a b c))
    (i : Fin 3) : Finset ℕ :=
  pureLevels X i

theorem mem_sel65 {X : Finset (CRTBox.Crt p q r a b c)}
    {i : Fin 3} {e : ℕ} :
    e ∈ sel65 X i ↔
      1 ≤ e ∧ e ≤ CRTBox.axes a b c i ∧ CRTBox.PureZero X i e :=
  mem_pureLevels

/-- actual CM：(T1) 基数恒等式 ∧ 修正版 (T2')。任意指数，
含 2，不加门槛/排序。 -/
def CM65 (X : Finset (CRTBox.Crt p q r a b c)) : Prop :=
  FiniteT1 X ∧ FiniteT2' X

/-- (T1) 的显式三轴形：`|X| = p^(#sel₀) q^(#sel₁) r^(#sel₂)`。 -/
theorem card_eq_of_finiteT1_65
    {X : Finset (CRTBox.Crt p q r a b c)} (h : FiniteT1 X) :
    X.card = p ^ (sel65 X 0).card * q ^ (sel65 X 1).card
      * r ^ (sel65 X 2).card := by
  rw [h, Fin.prod_univ_three]
  simp [sel65, CRTBox.axes, mul_assoc]

/-- selected 计数不超过轴指数（`sel ⊆ Icc 1 指数`）。 -/
theorem sel65_card_le (X : Finset (CRTBox.Crt p q r a b c))
    (i : Fin 3) : (sel65 X i).card ≤ CRTBox.axes a b c i := by
  have hsub : sel65 X i ⊆ Finset.Icc 1 (CRTBox.axes a b c i) := by
    intro e he
    obtain ⟨h1, h2, -⟩ := mem_sel65.mp he
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  calc (sel65 X i).card
      ≤ (Finset.Icc 1 (CRTBox.axes a b c i)).card :=
        Finset.card_le_card hsub
    _ = CRTBox.axes a b c i := by
        rw [Nat.card_Icc]; omega

/-- **铺砌 ⇒ (T2') 无条件**（任意指数）：CRT 铺砌经
`tiles_cyclicRep_iff` 化为循环铺砌，取 Finset 补集，
62C2 无条件 (T2) 给 `PolyT2Spec52 (mask cyclicRep)`，
52C 特化为 `MaskT2Three`，mask 桥第 5 条化回 `FiniteT2'`。 -/
theorem finiteT2'_of_tiles65
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)}
    (h : CRTBox.Tiles X) : FiniteT2' X := by
  classical
  have hcyc : ReflectDigit.Tiles
      (cyclicRep hp hq hr hpq hpr hqr X) :=
    (tiles_cyclicRep_iff hp hq hr hpq hpr hqr X).mp h
  obtain ⟨B, hB⟩ := ReverseV7.exists_tilesPair_of_tiles hcyc
  have hN : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  have hpoly := (SquareBatch62C2.tilingT2_60_unconditional62
    (p ^ a * q ^ b * r ^ c) hN _ B hB).1
  have hmask : MaskT2Three p q r
      (cyclicRep hp hq hr hpq hpr hqr X) :=
    SquareBatch52C.maskT2Three_of_polyT2Spec52 hp hq hr hpq hpr hqr
      hpoly
  exact (maskT2Three_cyclicRep_iff_finiteT2' hp hq hr hpq hpr hqr
    h).mp hmask

/-- **铺砌 ⇒ actual CM 无条件**（任意指数三轴）：(T1) 是
ReverseT1 `finiteT1_of_tiles`（每 conductor 至少一侧 mark +
`Φ_{s^e}(1)=s` 估值界 + 计数恰分完），(T2') 见上。
这把 smallpack/普通 tile 接到 CM，不再有 receiver 供给。 -/
theorem cm65_of_tiles
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)}
    (h : CRTBox.Tiles X) : CM65 X :=
  ⟨finiteT1_of_tiles hp hq hr hpq hpr hqr h,
    finiteT2'_of_tiles65 hp hq hr hpq hpr hqr h⟩

/-- **双岸 CM + selected tuple 恰分完**：铺砌 `X` 有补集 `D`，
两岸皆 CM、基数乘积 = 群阶、每轴每深度 `1 ≤ e ≤ 指数`
的纯 mark 恰落在一岸（无重叠、无遗漏），故逐轴
`#sel X i + #sel D i = 轴指数`。 -/
theorem exists_complement_cm65
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)}
    (h : CRTBox.Tiles X) :
    ∃ D : Finset (CRTBox.Crt p q r a b c),
      CRTBox.Tiles D ∧ X.card * D.card = p ^ a * q ^ b * r ^ c ∧
        CM65 X ∧ CM65 D ∧
        (∀ (i : Fin 3) (e : ℕ), 1 ≤ e → e ≤ CRTBox.axes a b c i →
          (CRTBox.PureZero X i e ∧ ¬ CRTBox.PureZero D i e) ∨
            (¬ CRTBox.PureZero X i e ∧ CRTBox.PureZero D i e)) ∧
        ∀ i : Fin 3, (sel65 X i).card + (sel65 D i).card
          = CRTBox.axes a b c i := by
  obtain ⟨D, hD, hcard, hT1X, hT1D, hsplit⟩ :=
    exists_complement_finiteT1 hp hq hr hpq hpr hqr h
  refine ⟨D, hD, hcard, cm65_of_tiles hp hq hr hpq hpr hqr h,
    cm65_of_tiles hp hq hr hpq hpr hqr hD, hsplit, ?_⟩
  intro i
  have hunion : sel65 X i ∪ sel65 D i
      = Finset.Icc 1 (CRTBox.axes a b c i) := by
    apply Finset.Subset.antisymm
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨h1, h2, -⟩ := mem_sel65.mp he
        exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      · obtain ⟨h1, h2, -⟩ := mem_sel65.mp he
        exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    · intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp he
      rcases hsplit i e h1 h2 with ⟨hX, -⟩ | ⟨-, hD'⟩
      · exact Finset.mem_union_left _
          (mem_sel65.mpr ⟨h1, h2, hX⟩)
      · exact Finset.mem_union_right _
          (mem_sel65.mpr ⟨h1, h2, hD'⟩)
  have hdisj : Disjoint (sel65 X i) (sel65 D i) := by
    rw [Finset.disjoint_left]
    intro e heX heD
    obtain ⟨h1, h2, hX⟩ := mem_sel65.mp heX
    obtain ⟨-, -, hD'⟩ := mem_sel65.mp heD
    rcases hsplit i e h1 h2 with ⟨-, hn⟩ | ⟨hn, -⟩
    · exact hn hD'
    · exact hn hX
  have hcard' := Finset.card_union_of_disjoint hdisj
  rw [hunion, Nat.card_Icc] at hcard'
  omega

/-- (T1) 估值恰性（p 轴）：`p^(#sel₀) ∣ |X|` 且
`p^(#sel₀+1) ∤ |X|`——#marks 恰为基数的 p 进估值，
无其他 p 因子。q/r 轴同理（见下两条）。 -/
theorem pow_sel65_dvd_card_and_not_succ_fst
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (h : FiniteT1 X) :
    p ^ (sel65 X 0).card ∣ X.card ∧
      ¬ p ^ ((sel65 X 0).card + 1) ∣ X.card := by
  rw [card_eq_of_finiteT1_65 h]
  constructor
  · exact ⟨q ^ (sel65 X 1).card * r ^ (sel65 X 2).card, by ring⟩
  · intro hdvd
    have hcop : Nat.Coprime (p ^ ((sel65 X 0).card + 1))
        (q ^ (sel65 X 1).card * r ^ (sel65 X 2).card) :=
      Nat.Coprime.mul_right
        (((Nat.coprime_primes hp hq).mpr hpq).pow _ _)
        (((Nat.coprime_primes hp hr).mpr hpr).pow _ _)
    have hdvd' : p ^ ((sel65 X 0).card + 1)
        ∣ p ^ (sel65 X 0).card := by
      apply hcop.dvd_of_dvd_mul_right
      convert hdvd using 1
      ring
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd'
    omega

theorem pow_sel65_dvd_card_and_not_succ_snd
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (h : FiniteT1 X) :
    q ^ (sel65 X 1).card ∣ X.card ∧
      ¬ q ^ ((sel65 X 1).card + 1) ∣ X.card := by
  rw [card_eq_of_finiteT1_65 h]
  constructor
  · exact ⟨p ^ (sel65 X 0).card * r ^ (sel65 X 2).card, by ring⟩
  · intro hdvd
    have hcop : Nat.Coprime (q ^ ((sel65 X 1).card + 1))
        (p ^ (sel65 X 0).card * r ^ (sel65 X 2).card) :=
      Nat.Coprime.mul_right
        (((Nat.coprime_primes hq hp).mpr (Ne.symm hpq)).pow _ _)
        (((Nat.coprime_primes hq hr).mpr hqr).pow _ _)
    have hdvd' : q ^ ((sel65 X 1).card + 1)
        ∣ q ^ (sel65 X 1).card := by
      apply hcop.dvd_of_dvd_mul_right
      convert hdvd using 1
      ring
    have hle := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hdvd'
    omega

theorem pow_sel65_dvd_card_and_not_succ_thd
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (h : FiniteT1 X) :
    r ^ (sel65 X 2).card ∣ X.card ∧
      ¬ r ^ ((sel65 X 2).card + 1) ∣ X.card := by
  rw [card_eq_of_finiteT1_65 h]
  constructor
  · exact ⟨p ^ (sel65 X 0).card * q ^ (sel65 X 1).card, by ring⟩
  · intro hdvd
    have hcop : Nat.Coprime (r ^ ((sel65 X 2).card + 1))
        (p ^ (sel65 X 0).card * q ^ (sel65 X 1).card) :=
      Nat.Coprime.mul_right
        (((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)).pow _ _)
        (((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)).pow _ _)
    have hdvd' : r ^ ((sel65 X 2).card + 1)
        ∣ r ^ (sel65 X 2).card := by
      apply hcop.dvd_of_dvd_mul_right
      convert hdvd using 1
      ring
    have hle := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp hdvd'
    omega

/-- (T1) 无其他素因子：素数 `ℓ ∣ |X|` ⇒ `ℓ ∈ {p, q, r}`。 -/
theorem prime_dvd_card_mem65
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X : Finset (CRTBox.Crt p q r a b c)} (h : FiniteT1 X)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ X.card) :
    ℓ = p ∨ ℓ = q ∨ ℓ = r := by
  rw [card_eq_of_finiteT1_65 h] at hdvd
  rcases (Nat.Prime.dvd_mul hℓ).mp hdvd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hℓ).mp h1 with h2 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp (hℓ.dvd_of_dvd_pow h2)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp (hℓ.dvd_of_dvd_pow h1)))

/-! ## §2 canonical spectrum digitbox Λ 与 complement digitbox D

Λ 的自由 digit 在反射 selected 位 `a+1-e`（即坐标
`∑_{e∈sel} ε_e p^(a-e)`，`ε_e ∈ [0,p)`），其余位为零；
D 的自由 digit 在未选反射位。两者的差在每轴上的阶恰为
`素数^α`、`α = 0` 或 `α` 在对应 selected/unselected 集
（`digitSum_sub_addOrderOf`），故差集分离 + 基数（64A1
引擎）给 Λ⊕D 铺砌；CM 的 (T2') 把 Λ 的差导体送到
Fourier 零点，(T1) 给基数，Λ 是 actual 谱。 -/

/-- 单轴 digitbox：自由 digit 在反射位 `e-α`（`α ∈ L`）。 -/
def axisBox65 (s e : ℕ) (L : Finset ℕ) : Finset (ZMod (s ^ e)) :=
  Finset.univ.image (fun ε : L → Fin s => digitSum e ε)

theorem mem_axisBox65 {s e : ℕ} {L : Finset ℕ}
    {x : ZMod (s ^ e)} :
    x ∈ axisBox65 s e L ↔ ∃ ε : L → Fin s, digitSum e ε = x := by
  simp [axisBox65]

theorem axisBox65_card {s e : ℕ} {L : Finset ℕ} (hs : s.Prime)
    (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e) :
    (axisBox65 s e L).card = s ^ L.card := by
  rw [axisBox65, Finset.card_image_of_injective _
    (digitSum_injective hs hL), Finset.card_univ]
  simp [Fintype.card_pi, Finset.prod_const, Fintype.card_fin]

theorem axisBox65_nonempty {s : ℕ} (hs : 0 < s) (e : ℕ)
    (L : Finset ℕ) : (axisBox65 s e L).Nonempty := by
  haveI : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  exact Finset.Nonempty.image Finset.univ_nonempty _

/-- digitbox 差的阶：`α = 0` 或 `α ∈ L`。 -/
theorem axisBox65_sub_addOrderOf {s e : ℕ} {L : Finset ℕ}
    (hs : s.Prime) (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e)
    {x y : ZMod (s ^ e)} (hx : x ∈ axisBox65 s e L)
    (hy : y ∈ axisBox65 s e L) :
    ∃ α : ℕ, (α = 0 ∨ α ∈ L) ∧ addOrderOf (x - y) = s ^ α := by
  obtain ⟨ε, rfl⟩ := mem_axisBox65.mp hx
  obtain ⟨δ, rfl⟩ := mem_axisBox65.mp hy
  exact digitSum_sub_addOrderOf hs hL ε δ

/-- selected 与 unselected digitbox 差集分离：差的阶层级
不能同时在 `L` 与其补（或为 0 与正层级）。 -/
theorem axisBox65_sep {s e : ℕ} {L : Finset ℕ} (hs : s.Prime)
    (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e)
    {x x' d d' : ZMod (s ^ e)}
    (hx : x ∈ axisBox65 s e L) (hx' : x' ∈ axisBox65 s e L)
    (hd : d ∈ axisBox65 s e (Finset.Icc 1 e \ L))
    (hd' : d' ∈ axisBox65 s e (Finset.Icc 1 e \ L))
    (h : x + d = x' + d') : x = x' ∧ d = d' := by
  have hLc : ∀ α ∈ Finset.Icc 1 e \ L, 1 ≤ α ∧ α ≤ e := by
    intro α hα
    exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hα).1
  have hdiff : x - x' = d' - d := by
    linear_combination h
  by_cases hxx : x = x'
  · refine ⟨hxx, ?_⟩
    rw [hxx] at h
    exact add_left_cancel h
  · exfalso
    obtain ⟨α, hα, hordα⟩ := axisBox65_sub_addOrderOf hs hL hx hx'
    obtain ⟨β, hβ, hordβ⟩ := axisBox65_sub_addOrderOf hs hLc hd' hd
    rw [hdiff, hordβ] at hordα
    have hαβ : α = β := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_lt_pow_right₀ hs.one_lt hlt
        omega
      · have := pow_lt_pow_right₀ hs.one_lt hgt
        omega
    subst hαβ
    rcases hα with rfl | hαL
    · -- α = 0 ⇒ x = x'，矛盾
      rw [pow_zero] at hordβ
      have : d' - d = 0 :=
        AddMonoid.addOrderOf_eq_one_iff.mp hordβ
      have hdd : d' = d := sub_eq_zero.mp this
      rw [hdd] at h
      exact hxx (add_right_cancel h)
    · rcases hβ with rfl | hβmem
      · exact absurd (hL 0 hαL).1 (by omega)
      · exact (Finset.mem_sdiff.mp hβmem).2 hαL

/-- 单轴 digitbox 互补铺砌：`box L ⊕ box (Icc 1 e \ L)`
铺砌 `ZMod (s^e)`（64A1 差集分离引擎真调用）。 -/
theorem axisBox65_tilesWith {s e : ℕ} {L : Finset ℕ}
    (hs : s.Prime) (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e) :
    SquareMissing.TilesWith (axisBox65 s e L)
      ↑(axisBox65 s e (Finset.Icc 1 e \ L)) := by
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  have hLc : ∀ α ∈ Finset.Icc 1 e \ L, 1 ≤ α ∧ α ≤ e := by
    intro α hα
    exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hα).1
  have hsub : L ⊆ Finset.Icc 1 e := by
    intro α hα
    exact Finset.mem_Icc.mpr (hL α hα)
  have hcardLc : (Finset.Icc 1 e \ L).card = e - L.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc]
    omega
  apply tilesWith_of_diffSep64
  · rw [axisBox65_card hs hL, axisBox65_card hs hLc, hcardLc,
      ← pow_add, ZMod.card]
    congr 1
    have hle : L.card ≤ e := by
      calc L.card ≤ (Finset.Icc 1 e).card :=
            Finset.card_le_card hsub
        _ = e := by rw [Nat.card_Icc]; omega
    omega
  · intro x hx x' hx' d hd d' hd' h
    exact axisBox65_sep hs hL hx hx' hd hd' h

/-- unselected 深度集（D 的自由反射位）。 -/
noncomputable def unsel65 (X : Finset (CRTBox.Crt p q r a b c))
    (i : Fin 3) : Finset ℕ :=
  Finset.Icc 1 (CRTBox.axes a b c i) \ sel65 X i

theorem sel65_bounds (X : Finset (CRTBox.Crt p q r a b c))
    (i : Fin 3) :
    ∀ α ∈ sel65 X i, 1 ≤ α ∧ α ≤ CRTBox.axes a b c i := by
  intro α hα
  obtain ⟨h1, h2, -⟩ := mem_sel65.mp hα
  exact ⟨h1, h2⟩

theorem unsel65_card (X : Finset (CRTBox.Crt p q r a b c))
    (i : Fin 3) :
    (unsel65 X i).card
      = CRTBox.axes a b c i - (sel65 X i).card := by
  have hsub : sel65 X i ⊆ Finset.Icc 1 (CRTBox.axes a b c i) := by
    intro α hα
    exact Finset.mem_Icc.mpr (sel65_bounds X i α hα)
  rw [unsel65, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc]
  omega

/-- canonical spectrum digitbox Λ：三轴 selected digitbox 乘积。 -/
noncomputable def lambda65 (X : Finset (CRTBox.Crt p q r a b c)) :
    Finset (CRTBox.Crt p q r a b c) :=
  axisBox65 p a (sel65 X 0) ×ˢ
    (axisBox65 q b (sel65 X 1) ×ˢ axisBox65 r c (sel65 X 2))

/-- complement digitbox D：三轴 unselected digitbox 乘积，
自由 digit 在未选物理反射位。 -/
noncomputable def dBox65 (X : Finset (CRTBox.Crt p q r a b c)) :
    Finset (CRTBox.Crt p q r a b c) :=
  axisBox65 p a (unsel65 X 0) ×ˢ
    (axisBox65 q b (unsel65 X 1) ×ˢ axisBox65 r c (unsel65 X 2))

theorem lambda65_card (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (X : Finset (CRTBox.Crt p q r a b c)) :
    (lambda65 X).card = p ^ (sel65 X 0).card
      * q ^ (sel65 X 1).card * r ^ (sel65 X 2).card := by
  have h0 : ∀ α ∈ sel65 X 0, 1 ≤ α ∧ α ≤ a := by
    intro α hα
    have := sel65_bounds X 0 α hα
    simpa [CRTBox.axes] using this
  have h1 : ∀ α ∈ sel65 X 1, 1 ≤ α ∧ α ≤ b := by
    intro α hα
    have := sel65_bounds X 1 α hα
    simpa [CRTBox.axes] using this
  have h2 : ∀ α ∈ sel65 X 2, 1 ≤ α ∧ α ≤ c := by
    intro α hα
    have := sel65_bounds X 2 α hα
    simpa [CRTBox.axes] using this
  simp [lambda65, Finset.card_product, axisBox65_card hp h0,
    axisBox65_card hq h1, axisBox65_card hr h2, mul_assoc]

theorem dBox65_card (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (X : Finset (CRTBox.Crt p q r a b c)) :
    (dBox65 X).card = p ^ (a - (sel65 X 0).card)
      * q ^ (b - (sel65 X 1).card) * r ^ (c - (sel65 X 2).card) := by
  have h0 : ∀ α ∈ unsel65 X 0, 1 ≤ α ∧ α ≤ a := by
    intro α hα
    have hmem := Finset.mem_sdiff.mp hα
    have := Finset.mem_Icc.mp hmem.1
    simpa [CRTBox.axes] using this
  have h1 : ∀ α ∈ unsel65 X 1, 1 ≤ α ∧ α ≤ b := by
    intro α hα
    have hmem := Finset.mem_sdiff.mp hα
    have := Finset.mem_Icc.mp hmem.1
    simpa [CRTBox.axes] using this
  have h2 : ∀ α ∈ unsel65 X 2, 1 ≤ α ∧ α ≤ c := by
    intro α hα
    have hmem := Finset.mem_sdiff.mp hα
    have := Finset.mem_Icc.mp hmem.1
    simpa [CRTBox.axes] using this
  have hc0 : (unsel65 X 0).card = a - (sel65 X 0).card := by
    have := unsel65_card X 0
    simpa [CRTBox.axes] using this
  have hc1 : (unsel65 X 1).card = b - (sel65 X 1).card := by
    have := unsel65_card X 1
    simpa [CRTBox.axes] using this
  have hc2 : (unsel65 X 2).card = c - (sel65 X 2).card := by
    have := unsel65_card X 2
    simpa [CRTBox.axes] using this
  simp [dBox65, Finset.card_product, axisBox65_card hp h0,
    axisBox65_card hq h1, axisBox65_card hr h2, hc0, hc1, hc2,
    mul_assoc]

theorem lambda65_nonempty (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (X : Finset (CRTBox.Crt p q r a b c)) :
    (lambda65 X).Nonempty := by
  obtain ⟨x, hx⟩ := axisBox65_nonempty hp.pos a (sel65 X 0)
  obtain ⟨y, hy⟩ := axisBox65_nonempty hq.pos b (sel65 X 1)
  obtain ⟨z, hz⟩ := axisBox65_nonempty hr.pos c (sel65 X 2)
  exact ⟨(x, y, z), by simp [lambda65, hx, hy, hz]⟩

/-- Λ 差的导体层级：每轴 `α = 0` 或 `α ∈ sel`，阶为素数^α。
pair differences first differ at reflected selected slots 的
阶形式。 -/
theorem lambda65_sub_levels (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (X : Finset (CRTBox.Crt p q r a b c))
    {y z : CRTBox.Crt p q r a b c}
    (hy : y ∈ lambda65 X) (hz : z ∈ lambda65 X) :
    ∃ α β γ : ℕ,
      (α = 0 ∨ α ∈ sel65 X 0) ∧ (β = 0 ∨ β ∈ sel65 X 1) ∧
        (γ = 0 ∨ γ ∈ sel65 X 2) ∧
        addOrderOf (y.1 - z.1) = p ^ α ∧
        addOrderOf (y.2.1 - z.2.1) = q ^ β ∧
        addOrderOf (y.2.2 - z.2.2) = r ^ γ := by
  have h0 : ∀ α ∈ sel65 X 0, 1 ≤ α ∧ α ≤ a := by
    intro α hα
    have := sel65_bounds X 0 α hα
    simpa [CRTBox.axes] using this
  have h1 : ∀ α ∈ sel65 X 1, 1 ≤ α ∧ α ≤ b := by
    intro α hα
    have := sel65_bounds X 1 α hα
    simpa [CRTBox.axes] using this
  have h2 : ∀ α ∈ sel65 X 2, 1 ≤ α ∧ α ≤ c := by
    intro α hα
    have := sel65_bounds X 2 α hα
    simpa [CRTBox.axes] using this
  simp only [lambda65, Finset.mem_product] at hy hz
  obtain ⟨α, hα, hordα⟩ :=
    axisBox65_sub_addOrderOf hp h0 hy.1 hz.1
  obtain ⟨β, hβ, hordβ⟩ :=
    axisBox65_sub_addOrderOf hq h1 hy.2.1 hz.2.1
  obtain ⟨γ, hγ, hordγ⟩ :=
    axisBox65_sub_addOrderOf hr h2 hy.2.2 hz.2.2
  exact ⟨α, β, γ, hα, hβ, hγ, hordα, hordβ, hordγ⟩

/-- **CM ⇒ Λ 是 actual 谱**：(T1) 给 `|X| = |Λ|`，
Λ 差的非平凡导体层级全在 selected 集即纯 mark，
(T2') 给正交。任意指数。 -/
theorem isSpectralPair_lambda65 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (CRTBox.Crt p q r a b c)}
    (hCM : CM65 X) : IsSpectralPair X (lambda65 X) := by
  rw [isSpectralPair_iff_fourier]
  constructor
  · rw [card_eq_of_finiteT1_65 hCM.1, lambda65_card hp hq hr]
  · intro y hy z hz hyz
    obtain ⟨α, β, γ, hα, hβ, hγ, hordα, hordβ, hordγ⟩ :=
      lambda65_sub_levels hp hq hr X hz hy
    have hαle : α ≤ a := by
      rcases hα with rfl | hαmem
      · exact Nat.zero_le a
      · exact (sel65_bounds X 0 α hαmem).2
    have hβle : β ≤ b := by
      rcases hβ with rfl | hβmem
      · exact Nat.zero_le b
      · have := (sel65_bounds X 1 β hβmem).2
        simpa [CRTBox.axes] using this
    have hγle : γ ≤ c := by
      rcases hγ with rfl | hγmem
      · exact Nat.zero_le c
      · have := (sel65_bounds X 2 γ hγmem).2
        simpa [CRTBox.axes] using this
    have hαpure : α = 0 ∨ CRTBox.PureZero X 0 α := by
      rcases hα with rfl | hαmem
      · exact Or.inl rfl
      · exact Or.inr (mem_sel65.mp hαmem).2.2
    have hβpure : β = 0 ∨ CRTBox.PureZero X 1 β := by
      rcases hβ with rfl | hβmem
      · exact Or.inl rfl
      · exact Or.inr (mem_sel65.mp hβmem).2.2
    have hγpure : γ = 0 ∨ CRTBox.PureZero X 2 γ := by
      rcases hγ with rfl | hγmem
      · exact Or.inl rfl
      · exact Or.inr (mem_sel65.mp hγmem).2.2
    have hpos : 0 < α + β + γ := by
      by_contra hcon
      push Not at hcon
      have hα0 : α = 0 := by omega
      have hβ0 : β = 0 := by omega
      have hγ0 : γ = 0 := by omega
      subst hα0; subst hβ0; subst hγ0
      simp only [pow_zero] at hordα hordβ hordγ
      have e1 : z.1 = y.1 := sub_eq_zero.mp
        (AddMonoid.addOrderOf_eq_one_iff.mp hordα)
      have e2 : z.2.1 = y.2.1 := sub_eq_zero.mp
        (AddMonoid.addOrderOf_eq_one_iff.mp hordβ)
      have e3 : z.2.2 = y.2.2 := sub_eq_zero.mp
        (AddMonoid.addOrderOf_eq_one_iff.mp hordγ)
      exact hyz (Prod.ext e1.symm (Prod.ext e2.symm e3.symm))
    have hfourier := hCM.2 α β γ hαle hβle hγle hαpure hβpure
      hγpure hpos (z - y)
    apply hfourier
    · show addOrderOf (z - y).1 = p ^ α
      simpa using hordα
    · show addOrderOf (z - y).2.1 = q ^ β
      simpa using hordβ
    · show addOrderOf (z - y).2.2 = r ^ γ
      simpa using hordγ

/-- **Λ ⊕ D 铺砌**（selected/unselected digitbox 互补）：
逐轴差集分离 + 基数乘积 = 群阶，64A1 引擎。 -/
theorem lambda65_tilesWith_dBox65 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (X : Finset (CRTBox.Crt p q r a b c)) :
    SquareMissing.TilesWith (lambda65 X) ↑(dBox65 X) := by
  classical
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne_zero⟩
  have h0 : ∀ α ∈ sel65 X 0, 1 ≤ α ∧ α ≤ a := by
    intro α hα
    have := sel65_bounds X 0 α hα
    simpa [CRTBox.axes] using this
  have h1 : ∀ α ∈ sel65 X 1, 1 ≤ α ∧ α ≤ b := by
    intro α hα
    have := sel65_bounds X 1 α hα
    simpa [CRTBox.axes] using this
  have h2 : ∀ α ∈ sel65 X 2, 1 ≤ α ∧ α ≤ c := by
    intro α hα
    have := sel65_bounds X 2 α hα
    simpa [CRTBox.axes] using this
  apply tilesWith_of_diffSep64
  · rw [lambda65_card hp hq hr, dBox65_card hp hq hr]
    have hle0 : (sel65 X 0).card ≤ a := by
      have := sel65_card_le X 0
      simpa [CRTBox.axes] using this
    have hle1 : (sel65 X 1).card ≤ b := by
      have := sel65_card_le X 1
      simpa [CRTBox.axes] using this
    have hle2 : (sel65 X 2).card ≤ c := by
      have := sel65_card_le X 2
      simpa [CRTBox.axes] using this
    have hcardG : Fintype.card (CRTBox.Crt p q r a b c)
        = p ^ a * q ^ b * r ^ c := by
      simp [CRTBox.Crt, Fintype.card_prod, ZMod.card, mul_assoc]
    rw [hcardG]
    have e0 : p ^ (sel65 X 0).card * p ^ (a - (sel65 X 0).card)
        = p ^ a := by
      rw [← pow_add, Nat.add_sub_cancel' hle0]
    have e1 : q ^ (sel65 X 1).card * q ^ (b - (sel65 X 1).card)
        = q ^ b := by
      rw [← pow_add, Nat.add_sub_cancel' hle1]
    have e2 : r ^ (sel65 X 2).card * r ^ (c - (sel65 X 2).card)
        = r ^ c := by
      rw [← pow_add, Nat.add_sub_cancel' hle2]
    calc p ^ (sel65 X 0).card * q ^ (sel65 X 1).card
          * r ^ (sel65 X 2).card
          * (p ^ (a - (sel65 X 0).card)
            * q ^ (b - (sel65 X 1).card)
            * r ^ (c - (sel65 X 2).card))
        = (p ^ (sel65 X 0).card * p ^ (a - (sel65 X 0).card))
          * (q ^ (sel65 X 1).card * q ^ (b - (sel65 X 1).card))
          * (r ^ (sel65 X 2).card * r ^ (c - (sel65 X 2).card)) := by
          ring
      _ = p ^ a * q ^ b * r ^ c := by rw [e0, e1, e2]
  · intro x hx x' hx' d hd d' hd' h
    simp only [lambda65, Finset.mem_product] at hx hx'
    simp only [dBox65, Finset.mem_product] at hd hd'
    have hcoord1 : x.1 + d.1 = x'.1 + d'.1 :=
      congrArg Prod.fst h
    have hcoord2 : x.2.1 + d.2.1 = x'.2.1 + d'.2.1 :=
      congrArg (fun z => z.2.1) h
    have hcoord3 : x.2.2 + d.2.2 = x'.2.2 + d'.2.2 :=
      congrArg (fun z => z.2.2) h
    have hunsel0 : unsel65 X 0 = Finset.Icc 1 a \ sel65 X 0 := rfl
    have hunsel1 : unsel65 X 1 = Finset.Icc 1 b \ sel65 X 1 := rfl
    have hunsel2 : unsel65 X 2 = Finset.Icc 1 c \ sel65 X 2 := rfl
    rw [hunsel0] at hd hd'
    obtain ⟨ex1, ed1⟩ := axisBox65_sep hp h0 hx.1 hx'.1 hd.1 hd'.1
      hcoord1
    rw [hunsel1] at hd hd'
    obtain ⟨ex2, ed2⟩ := axisBox65_sep hq h1 hx.2.1 hx'.2.1
      hd.2.1 hd'.2.1 hcoord2
    rw [hunsel2] at hd hd'
    obtain ⟨ex3, ed3⟩ := axisBox65_sep hr h2 hx.2.2 hx'.2.2
      hd.2.2 hd'.2.2 hcoord3
    exact ⟨Prod.ext ex1 (Prod.ext ex2 ex3),
      Prod.ext ed1 (Prod.ext ed2 ed3)⟩

/-! ## §3 dual orthogonality：digitbox Fourier 分解与零点刻画

单轴 digitbox 的 Fourier 和是几何和乘积
`∏_{α∈L} ∑_{t<s} ω_α^t`，`ω_α = ζ^(s^(e-α))`；
该因子为零 iff `addOrderOf w = s^(e+1-α)`（反射层级：
几何 p-和在反射位为零 iff 差的估值层级恰为 `e+1-α`）。
三轴乘积给出 Λ/D 的 Fourier 零点 iff 某轴层级反射落入
selected/unselected 集——mate 的 SELF-cover 与 digitbox
自身 CM（§4）都由此推出。 -/

/-- 单轴 Fourier 和（未归一化）。 -/
noncomputable def axisFourier65 (s e : ℕ) [NeZero (s ^ e)]
    (L : Finset ℕ) (w : ZMod (s ^ e)) : ℂ :=
  ∑ x ∈ axisBox65 s e L, ZMod.stdAddChar (x * w)

/-- **几何和乘积分解**：digitbox mask 是乘积几何和。 -/
theorem axisFourier65_eq_prod {s e : ℕ} [NeZero (s ^ e)]
    {L : Finset ℕ}
    (hs : s.Prime) (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e)
    (w : ZMod (s ^ e)) :
    axisFourier65 s e L w
      = ∏ α : L, ∑ t : Fin s,
          ((ZMod.stdAddChar w) ^ (s ^ (e - α.val))) ^ (t.val) := by
  classical
  have hterm : ∀ ε : L → Fin s,
      ZMod.stdAddChar (digitSum e ε * w)
        = ∏ α : L,
            ((ZMod.stdAddChar w) ^ (s ^ (e - α.val)))
              ^ ((ε α).val) := by
    intro ε
    have h1 : digitSum e ε * w = (digitNat e ε) • w := by
      show ((digitNat e ε : ℕ) : ZMod (s ^ e)) * w = _
      rw [nsmul_eq_mul]
    rw [h1, AddChar.map_nsmul_eq_pow]
    unfold digitNat
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro α _
    rw [← pow_mul, mul_comm ((ε α).val) (s ^ (e - α.val)), pow_mul]
  rw [axisFourier65, axisBox65,
    Finset.sum_image (fun ε _ δ _ h =>
      digitSum_injective hs hL h)]
  rw [Finset.sum_congr rfl (fun ε _ => hterm ε)]
  exact (Fintype.prod_sum
    (fun (α : L) (t : Fin s) =>
      ((ZMod.stdAddChar w) ^ (s ^ (e - α.val))) ^ (t.val))).symm

/-- 单个几何因子为零 iff 频率阶恰为反射层级 `s^(e+1-α)`。 -/
theorem geom_factor_eq_zero_iff65 {s e α : ℕ} [NeZero (s ^ e)]
    (hs : s.Prime)
    (hα : 1 ≤ α ∧ α ≤ e) (w : ZMod (s ^ e)) :
    (∑ t : Fin s, ((ZMod.stdAddChar w) ^ (s ^ (e - α))) ^ (t.val))
        = 0
      ↔ addOrderOf w = s ^ (e + 1 - α) := by
  classical
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  set ζ : ℂ := ZMod.stdAddChar w with hζdef
  set ω : ℂ := ζ ^ (s ^ (e - α)) with hωdef
  have hsum_range : (∑ t : Fin s, ω ^ (t.val))
      = ∑ t ∈ Finset.range s, ω ^ t :=
    Fin.sum_univ_eq_sum_range (fun t => ω ^ t) s
  -- 频率阶是 s 的幂
  obtain ⟨β, hβle, hord⟩ : ∃ β ≤ e, addOrderOf w = s ^ β := by
    have hdvd : addOrderOf w ∣ s ^ e := by
      have h : addOrderOf w ∣ Fintype.card (ZMod (s ^ e)) :=
        addOrderOf_dvd_card
      rwa [ZMod.card] at h
    obtain ⟨β, hβle, hβeq⟩ := (Nat.dvd_prime_pow hs).mp hdvd
    exact ⟨β, hβle, hβeq⟩
  have hζprim : IsPrimitiveRoot ζ (s ^ β) := by
    have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder w
    rwa [hord] at h
  have hω_eq_one : ω = 1 ↔ β ≤ e - α := by
    rw [hωdef, hζprim.pow_eq_one_iff_dvd]
    constructor
    · intro hdvd
      exact (Nat.pow_dvd_pow_iff_le_right hs.one_lt).mp hdvd
    · intro hle
      exact pow_dvd_pow s hle
  have hωs_eq_one : ω ^ s = 1 ↔ β ≤ e - α + 1 := by
    have hωs : ω ^ s = ζ ^ (s ^ (e - α + 1)) := by
      rw [hωdef, ← pow_mul, pow_succ]
    rw [hωs, hζprim.pow_eq_one_iff_dvd]
    constructor
    · intro hdvd
      exact (Nat.pow_dvd_pow_iff_le_right hs.one_lt).mp hdvd
    · intro hle
      exact pow_dvd_pow s hle
  have hsum_zero : (∑ t : Fin s, ω ^ (t.val)) = 0
      ↔ ω ^ s = 1 ∧ ω ≠ 1 := by
    constructor
    · intro hsum
      have hgeom := geom_sum_mul ω s
      rw [← hsum_range, hsum, zero_mul] at hgeom
      refine ⟨sub_eq_zero.mp hgeom.symm, ?_⟩
      intro hω1
      rw [hω1] at hsum
      simp at hsum
      exact hs.ne_zero (by exact_mod_cast hsum)
    · rintro ⟨hωs, hω1⟩
      have hgeom := geom_sum_mul ω s
      rw [hωs] at hgeom
      simp only [sub_self] at hgeom
      rcases mul_eq_zero.mp hgeom with h1 | h1
      · rwa [hsum_range]
      · exact absurd (by linear_combination h1 : ω = 1) hω1
  rw [hsum_zero, hωs_eq_one]
  constructor
  · rintro ⟨hβ1, hω1⟩
    have hβ2 : ¬ β ≤ e - α := fun hle => hω1 (hω_eq_one.mpr hle)
    have hβeq : β = e + 1 - α := by omega
    rw [hord, hβeq]
  · intro hord'
    have hβeq : β = e + 1 - α := by
      have heq : s ^ β = s ^ (e + 1 - α) := by
        rw [← hord, hord']
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_lt_pow_right₀ hs.one_lt hlt
        omega
      · have := pow_lt_pow_right₀ hs.one_lt hgt
        omega
    refine ⟨by omega, ?_⟩
    intro hω1
    have := hω_eq_one.mp hω1
    omega

/-- **单轴 dual 零点刻画**：digitbox Fourier 为零 iff
某 selected 深度 `α ∈ L` 使频率阶为反射层级 `s^(e+1-α)`。 -/
theorem axisFourier65_eq_zero_iff {s e : ℕ} [NeZero (s ^ e)]
    {L : Finset ℕ}
    (hs : s.Prime) (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e)
    (w : ZMod (s ^ e)) :
    axisFourier65 s e L w = 0
      ↔ ∃ α ∈ L, addOrderOf w = s ^ (e + 1 - α) := by
  rw [axisFourier65_eq_prod hs hL, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨α, -, hα0⟩
    exact ⟨α.val, α.property,
      (geom_factor_eq_zero_iff65 hs (hL α.val α.property) w).mp hα0⟩
  · rintro ⟨α, hαL, hord⟩
    exact ⟨⟨α, hαL⟩, Finset.mem_univ _,
      (geom_factor_eq_zero_iff65 hs (hL α hαL) w).mpr hord⟩

/-- 频率为零时 axisFourier = digitbox 基数（非零）。 -/
theorem axisFourier65_zero {s e : ℕ} [NeZero (s ^ e)]
    {L : Finset ℕ}
    (hs : s.Prime) (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e) :
    axisFourier65 s e L 0 = s ^ L.card := by
  rw [axisFourier65]
  simp [axisBox65_card hs hL]

/-! ## §4 SELF-cover、selected tuple 双射、D_H 共补集

对偶正交：`Λ` 是 `X` 的谱 ⇒ 行正交
`∑_{λ∈Λ} χ(x'-x, λ) = 0`（`IsSpectralPair.symm`）；
左端按轴分解为 digitbox 几何和乘积（§3），为零 iff
某轴差的阶为反射 selected 层级 `s^(e+1-α)`、`α ∈ sel`
——即两点首差于该轴 selected 物理位 `α-1`（SELF-cover）。
由此 selected tuple 单射、基数相等给双射；未选物理位
digitbox `D_H` 以差集分离 + 基数铺 `X` 及一切满足
reflected-cover 的 mate。 -/

/-- Λ 的 Fourier 和按轴分解为三轴 digitbox Fourier 乘积。 -/
theorem fourier_lambda65_eq_prod (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (X : Finset (CRTBox.Crt p q r a b c))
    (d : CRTBox.Crt p q r a b c) :
    fourier (lambda65 X) d
      = axisFourier65 p a (sel65 X 0) d.1
        * axisFourier65 q b (sel65 X 1) d.2.1
        * axisFourier65 r c (sel65 X 2) d.2.2 := by
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne_zero⟩
  unfold ReverseDirection.fourier lambda65 axisFourier65
  calc (∑ z ∈ axisBox65 p a (sel65 X 0) ×ˢ
          (axisBox65 q b (sel65 X 1) ×ˢ axisBox65 r c (sel65 X 2)),
        productChar z d)
      = ∑ x ∈ axisBox65 p a (sel65 X 0),
          ∑ y ∈ axisBox65 q b (sel65 X 1),
            ∑ z ∈ axisBox65 r c (sel65 X 2),
              productChar (x, y, z) d := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_product]
    _ = ∑ x ∈ axisBox65 p a (sel65 X 0),
          ∑ y ∈ axisBox65 q b (sel65 X 1),
            ∑ z ∈ axisBox65 r c (sel65 X 2),
              ZMod.stdAddChar (x * d.1) * ZMod.stdAddChar (y * d.2.1)
                * ZMod.stdAddChar (z * d.2.2) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro z _
        simp only [productChar]
    _ = (∑ x ∈ axisBox65 p a (sel65 X 0), ZMod.stdAddChar (x * d.1))
          * (∑ y ∈ axisBox65 q b (sel65 X 1),
              ZMod.stdAddChar (y * d.2.1))
          * (∑ z ∈ axisBox65 r c (sel65 X 2),
              ZMod.stdAddChar (z * d.2.2)) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.sum_mul]

/-- **SELF-cover**：actual CM `X` 的任意两不同点首差于
某轴 selected 物理位：该轴差的阶为反射层级
`s^(e+1-α)`、`α ∈ sel`（等价地估值层级恰 `α-1`）。
任意指数三轴。 -/
theorem self_cover65 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X : Finset (CRTBox.Crt p q r a b c)} (hCM : CM65 X)
    {x x' : CRTBox.Crt p q r a b c} (hx : x ∈ X) (hx' : x' ∈ X)
    (hne : x ≠ x') :
    (∃ α ∈ sel65 X 0, addOrderOf (x'.1 - x.1) = p ^ (a + 1 - α))
      ∨ (∃ β ∈ sel65 X 1, addOrderOf (x'.2.1 - x.2.1)
          = q ^ (b + 1 - β))
      ∨ (∃ γ ∈ sel65 X 2, addOrderOf (x'.2.2 - x.2.2)
          = r ^ (c + 1 - γ)) := by
  have hspec := isSpectralPair_lambda65 hp hq hr hCM
  have hrow : fourier (lambda65 X) (x' - x) = 0 := by
    have h := hspec.symm.orthogonal x hx x' hx' hne
    rwa [gram_eq_fourier] at h
  rw [fourier_lambda65_eq_prod hp hq hr] at hrow
  have h0 : ∀ α ∈ sel65 X 0, 1 ≤ α ∧ α ≤ a := by
    intro α hα
    have := sel65_bounds X 0 α hα
    simpa [CRTBox.axes] using this
  have h1 : ∀ α ∈ sel65 X 1, 1 ≤ α ∧ α ≤ b := by
    intro α hα
    have := sel65_bounds X 1 α hα
    simpa [CRTBox.axes] using this
  have h2 : ∀ α ∈ sel65 X 2, 1 ≤ α ∧ α ≤ c := by
    intro α hα
    have := sel65_bounds X 2 α hα
    simpa [CRTBox.axes] using this
  have hd1 : (x' - x).1 = x'.1 - x.1 := rfl
  have hd2 : (x' - x).2.1 = x'.2.1 - x.2.1 := rfl
  have hd3 : (x' - x).2.2 = x'.2.2 - x.2.2 := rfl
  rw [hd1, hd2, hd3] at hrow
  rcases mul_eq_zero.mp hrow with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl ((axisFourier65_eq_zero_iff hp h0 _).mp h)
    · exact Or.inr (Or.inl ((axisFourier65_eq_zero_iff hq h1 _).mp h))
  · exact Or.inr (Or.inr ((axisFourier65_eq_zero_iff hr h2 _).mp h))

/-- reflected-cover 性质：`B` 两点差首差于某轴 selected
物理位（阶为反射层级）。`X` 自身由 SELF-cover 满足；
mate `B` 满足此即 no-both-unmarked 的结论形。 -/
def ReflectedCover65 (X B : Finset (CRTBox.Crt p q r a b c)) :
    Prop :=
  ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
    (∃ α ∈ sel65 X 0, addOrderOf (x'.1 - x.1) = p ^ (a + 1 - α))
      ∨ (∃ β ∈ sel65 X 1, addOrderOf (x'.2.1 - x.2.1)
          = q ^ (b + 1 - β))
      ∨ (∃ γ ∈ sel65 X 2, addOrderOf (x'.2.2 - x.2.2)
          = r ^ (c + 1 - γ))

theorem reflectedCover65_self (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (CRTBox.Crt p q r a b c)}
    (hCM : CM65 X) : ReflectedCover65 X X :=
  fun x hx x' hx' hne => self_cover65 hp hq hr hCM hx hx' hne

/-- **common complement digitbox `D_H`**：自由 digit 在
未选物理位 `β-1`（`β ∉ sel`），即 axisBox 参数集为
反射未选集 `{e+1-β : β ∈ unsel}`；selected 物理位为零。
与 `dBox65`（Λ 的补，未选反射位）不同，勿混。 -/
noncomputable def dHat65 (X : Finset (CRTBox.Crt p q r a b c)) :
    Finset (CRTBox.Crt p q r a b c) :=
  axisBox65 p a ((unsel65 X 0).image (fun β => a + 1 - β)) ×ˢ
    (axisBox65 q b ((unsel65 X 1).image (fun β => b + 1 - β)) ×ˢ
      axisBox65 r c ((unsel65 X 2).image (fun β => c + 1 - β)))

theorem dHat65_card (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (X : Finset (CRTBox.Crt p q r a b c)) :
    (dHat65 X).card = p ^ (a - (sel65 X 0).card)
      * q ^ (b - (sel65 X 1).card) * r ^ (c - (sel65 X 2).card) := by
  have haxis : ∀ (s e : ℕ) (hs : s.Prime) (L : Finset ℕ)
      (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e),
      (axisBox65 s e ((Finset.Icc 1 e \ L).image
        (fun β => e + 1 - β))).card = s ^ (e - L.card) := by
    intro s e hs L hL
    have hsub : L ⊆ Finset.Icc 1 e :=
      fun α hα => Finset.mem_Icc.mpr (hL α hα)
    have himgcard : ((Finset.Icc 1 e \ L).image
        (fun β => e + 1 - β)).card = e - L.card := by
      rw [Finset.card_image_of_injOn, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hsub, Nat.card_Icc]
      · omega
      · intro β hβ β' hβ' h
        have hβe := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hβ).1).2
        have hβ'e := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hβ').1).2
        simp only at h
        omega
    have himgbounds : ∀ γ ∈ (Finset.Icc 1 e \ L).image
        (fun β => e + 1 - β), 1 ≤ γ ∧ γ ≤ e := by
      intro γ hγ
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨hβ1, hβe⟩ := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hβ).1
      omega
    rw [axisBox65_card hs himgbounds, himgcard]
  have h0 : ∀ α ∈ sel65 X 0, 1 ≤ α ∧ α ≤ a := by
    intro α hα
    have := sel65_bounds X 0 α hα
    simpa [CRTBox.axes] using this
  have h1 : ∀ α ∈ sel65 X 1, 1 ≤ α ∧ α ≤ b := by
    intro α hα
    have := sel65_bounds X 1 α hα
    simpa [CRTBox.axes] using this
  have h2 : ∀ α ∈ sel65 X 2, 1 ≤ α ∧ α ≤ c := by
    intro α hα
    have := sel65_bounds X 2 α hα
    simpa [CRTBox.axes] using this
  have hu0 : unsel65 X 0 = Finset.Icc 1 a \ sel65 X 0 := rfl
  have hu1 : unsel65 X 1 = Finset.Icc 1 b \ sel65 X 1 := rfl
  have hu2 : unsel65 X 2 = Finset.Icc 1 c \ sel65 X 2 := rfl
  simp only [dHat65, Finset.card_product, hu0, hu1, hu2,
    haxis p a hp _ h0, haxis q b hq _ h1, haxis r c hr _ h2,
    mul_assoc]

/-- 单轴分离：差阶为反射 selected 层级与 `D_H` 单轴
digitbox 差阶不相容。 -/
theorem axisBox65_refl_sep {s e : ℕ} {L : Finset ℕ} (hs : s.Prime)
    (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e)
    {x x' d d' : ZMod (s ^ e)}
    (hd : d ∈ axisBox65 s e
      ((Finset.Icc 1 e \ L).image (fun β => e + 1 - β)))
    (hd' : d' ∈ axisBox65 s e
      ((Finset.Icc 1 e \ L).image (fun β => e + 1 - β)))
    {α : ℕ} (hα : α ∈ L)
    (hord : addOrderOf (x' - x) = s ^ (e + 1 - α))
    (h : x + d = x' + d') : False := by
  have himgbounds : ∀ γ ∈ (Finset.Icc 1 e \ L).image
      (fun β => e + 1 - β), 1 ≤ γ ∧ γ ≤ e := by
    intro γ hγ
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨hβ1, hβe⟩ := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hβ).1
    omega
  obtain ⟨γ, hγ, hordγ⟩ :=
    axisBox65_sub_addOrderOf hs himgbounds hd hd'
  have hdiff : d - d' = x' - x := by linear_combination h
  rw [hdiff, hord] at hordγ
  have hαe := (hL α hα).2
  have hγeq : γ = e + 1 - α := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_pow_right₀ hs.one_lt hlt
      omega
    · have := pow_lt_pow_right₀ hs.one_lt hgt
      omega
  rcases hγ with rfl | hγmem
  · omega
  · obtain ⟨β, hβ, hβeq⟩ := Finset.mem_image.mp hγmem
    have hβe := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hβ).1).2
    have hβα : β = α := by omega
    exact (Finset.mem_sdiff.mp hβ).2 (hβα ▸ hα)

/-- **cover + 基数 ⇒ `D_H` 铺砌**：`B` 满足 reflected-cover
且 `|B| = p^(#sel₀) q^(#sel₁) r^(#sel₂)`（T1 基数）⇒
同一 `D_H` 铺砌 `B`（差集分离 + 基数，64A1 引擎）。
不需 `B` 的 (T2)。 -/
theorem tilesWith_dHat65_of_cover (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X B : Finset (CRTBox.Crt p q r a b c)}
    (hcardB : B.card = p ^ (sel65 X 0).card
      * q ^ (sel65 X 1).card * r ^ (sel65 X 2).card)
    (hcover : ReflectedCover65 X B) :
    SquareMissing.TilesWith B ↑(dHat65 X) := by
  classical
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne_zero⟩
  have h0 : ∀ α ∈ sel65 X 0, 1 ≤ α ∧ α ≤ a := by
    intro α hα
    have := sel65_bounds X 0 α hα
    simpa [CRTBox.axes] using this
  have h1 : ∀ α ∈ sel65 X 1, 1 ≤ α ∧ α ≤ b := by
    intro α hα
    have := sel65_bounds X 1 α hα
    simpa [CRTBox.axes] using this
  have h2 : ∀ α ∈ sel65 X 2, 1 ≤ α ∧ α ≤ c := by
    intro α hα
    have := sel65_bounds X 2 α hα
    simpa [CRTBox.axes] using this
  apply tilesWith_of_diffSep64
  · rw [hcardB, dHat65_card hp hq hr]
    have hle0 : (sel65 X 0).card ≤ a := by
      have := sel65_card_le X 0
      simpa [CRTBox.axes] using this
    have hle1 : (sel65 X 1).card ≤ b := by
      have := sel65_card_le X 1
      simpa [CRTBox.axes] using this
    have hle2 : (sel65 X 2).card ≤ c := by
      have := sel65_card_le X 2
      simpa [CRTBox.axes] using this
    have hcardG : Fintype.card (CRTBox.Crt p q r a b c)
        = p ^ a * q ^ b * r ^ c := by
      simp [CRTBox.Crt, Fintype.card_prod, ZMod.card, mul_assoc]
    rw [hcardG]
    have e0 : p ^ (sel65 X 0).card * p ^ (a - (sel65 X 0).card)
        = p ^ a := by
      rw [← pow_add, Nat.add_sub_cancel' hle0]
    have e1 : q ^ (sel65 X 1).card * q ^ (b - (sel65 X 1).card)
        = q ^ b := by
      rw [← pow_add, Nat.add_sub_cancel' hle1]
    have e2 : r ^ (sel65 X 2).card * r ^ (c - (sel65 X 2).card)
        = r ^ c := by
      rw [← pow_add, Nat.add_sub_cancel' hle2]
    calc p ^ (sel65 X 0).card * q ^ (sel65 X 1).card
          * r ^ (sel65 X 2).card
          * (p ^ (a - (sel65 X 0).card)
            * q ^ (b - (sel65 X 1).card)
            * r ^ (c - (sel65 X 2).card))
        = (p ^ (sel65 X 0).card * p ^ (a - (sel65 X 0).card))
          * (q ^ (sel65 X 1).card * q ^ (b - (sel65 X 1).card))
          * (r ^ (sel65 X 2).card * r ^ (c - (sel65 X 2).card)) := by
          ring
      _ = p ^ a * q ^ b * r ^ c := by rw [e0, e1, e2]
  · intro x hx x' hx' d hd d' hd' h
    by_cases hxx : x = x'
    · refine ⟨hxx, ?_⟩
      rw [hxx] at h
      exact add_left_cancel h
    · exfalso
      simp only [dHat65, Finset.mem_product] at hd hd'
      have hu0 : unsel65 X 0 = Finset.Icc 1 a \ sel65 X 0 := rfl
      have hu1 : unsel65 X 1 = Finset.Icc 1 b \ sel65 X 1 := rfl
      have hu2 : unsel65 X 2 = Finset.Icc 1 c \ sel65 X 2 := rfl
      rcases hcover x hx x' hx' hxx with
        ⟨α, hα, hord⟩ | ⟨β, hβ, hord⟩ | ⟨γ, hγ, hord⟩
      · exact axisBox65_refl_sep hp h0 (hu0 ▸ hd.1) (hu0 ▸ hd'.1)
          hα hord (congrArg Prod.fst h)
      · exact axisBox65_refl_sep hq h1 (hu1 ▸ hd.2.1) (hu1 ▸ hd'.2.1)
          hβ hord (congrArg (fun z => z.2.1) h)
      · exact axisBox65_refl_sep hr h2 (hu2 ▸ hd.2.2) (hu2 ▸ hd'.2.2)
          hγ hord (congrArg (fun z => z.2.2) h)

/-- **`D_H` 铺砌 `X` 自身**（SELF-cover + T1 基数）。 -/
theorem tilesWith_dHat65_self (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (CRTBox.Crt p q r a b c)}
    (hCM : CM65 X) :
    SquareMissing.TilesWith X ↑(dHat65 X) :=
  tilesWith_dHat65_of_cover hp hq hr
    (card_eq_of_finiteT1_65 hCM.1)
    (reflectedCover65_self hp hq hr hCM)

/-! ### selected tuple 双射 -/

/-- 物理 digit：`x ∈ ZMod (s^e)` 在深度 `α`（占位
`s^(α-1)`）的 digit。 -/
def digitAt65 {s e : ℕ} (α : ℕ) (x : ZMod (s ^ e)) : ℕ :=
  x.val / s ^ (α - 1) % s

/-- 差阶为反射层级 `s^(e+1-α)` ⇒ 深度 `α` digit 不同
（首差于 selected 物理位 `α-1` 的 digit 形式）。 -/
theorem digitAt65_ne_of_order {s e α : ℕ} (hs : s.Prime)
    (hα : 1 ≤ α ∧ α ≤ e) {x x' : ZMod (s ^ e)}
    (hord : addOrderOf (x' - x) = s ^ (e + 1 - α)) :
    digitAt65 α x ≠ digitAt65 α x' := by
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  set w : ZMod (s ^ e) := x' - x with hw
  have hnsmul : ∀ k : ℕ, k • w = 0 ↔ s ^ e ∣ k * w.val := by
    intro k
    have h1 : k • w = ((k * w.val : ℕ) : ZMod (s ^ e)) := by
      rw [nsmul_eq_mul]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h1, ZMod.natCast_eq_zero_iff]
  have htop : s ^ (e + 1 - α) • w = 0 := by
    rw [← hord]
    exact addOrderOf_nsmul_eq_zero w
  have hlow : ¬ s ^ (e - α) • w = 0 := by
    intro h0
    have hdvd : addOrderOf w ∣ s ^ (e - α) :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
    rw [hord] at hdvd
    have hle := (Nat.pow_dvd_pow_iff_le_right hs.one_lt).mp hdvd
    omega
  have hdvd1 : s ^ (α - 1) ∣ w.val := by
    have h := (hnsmul _).mp htop
    have heq : s ^ e = s ^ (e + 1 - α) * s ^ (α - 1) := by
      rw [← pow_add]
      congr 1
      omega
    obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    apply Nat.mul_left_cancel (pow_pos hs.pos (e + 1 - α))
    rw [ht, heq]
    ring
  have hndvd : ¬ s ^ α ∣ w.val := by
    intro hdvdα
    apply hlow
    rw [hnsmul]
    obtain ⟨t, ht⟩ := hdvdα
    refine ⟨t, ?_⟩
    rw [ht, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hα.2]
  intro hdigit
  apply hndvd
  -- digit 相等 + `s^(α-1) ∣ w.val` ⇒ `x ≡ x' [MOD s^α]`
  -- ⇒ `s^α ∣ w.val`，矛盾。
  have hcong : x'.val ≡ x.val + w.val [MOD s ^ e] := by
    have hcast : ((x'.val : ℕ) : ZMod (s ^ e))
        = ((x.val + w.val : ℕ) : ZMod (s ^ e)) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      show x' = x + w
      rw [hw]
      abel
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hcongα : x'.val ≡ x.val + w.val [MOD s ^ α] :=
    hcong.of_dvd (pow_dvd_pow s hα.2)
  have hcongα1 : x'.val ≡ x.val [MOD s ^ (α - 1)] := by
    have h1 : x'.val ≡ x.val + w.val [MOD s ^ (α - 1)] :=
      hcong.of_dvd (pow_dvd_pow s (by omega : α - 1 ≤ e))
    have h2 : x.val + w.val ≡ x.val [MOD s ^ (α - 1)] := by
      rw [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd1,
        add_zero, Nat.mod_mod]
    exact h1.trans h2
  -- 由 mod `s^(α-1)` 相等与 digit 相等得 mod `s^α` 相等
  have hmodα : x'.val ≡ x.val [MOD s ^ α] := by
    set u : ℕ := s ^ (α - 1) with hu
    have hu_pos : 0 < u := pow_pos hs.pos _
    have hαeq : s ^ α = u * s := by
      show s ^ α = s ^ (α - 1) * s
      nth_rewrite 1 [show α = (α - 1) + 1 by omega]
      rw [pow_succ]
    rw [hαeq, Nat.ModEq]
    have hdecomp : ∀ A : ℕ, A % (u * s)
        = u * (A / u % s) + A % u := by
      intro A
      have h1 : A = u * (A / u) + A % u :=
        (Nat.div_add_mod A u).symm
      have h2 : A / u = s * (A / u / s) + A / u % s :=
        (Nat.div_add_mod (A / u) s).symm
      have hlt : u * (A / u % s) + A % u < u * s := by
        have hd : A / u % s < s := Nat.mod_lt _ hs.pos
        have hr : A % u < u := Nat.mod_lt _ hu_pos
        have hle : u * (A / u % s) ≤ u * (s - 1) :=
          Nat.mul_le_mul_left u (Nat.le_pred_of_lt hd)
        have h3 : u * (s - 1) + u = u * s := by
          rw [Nat.mul_sub, mul_one]
          exact Nat.sub_add_cancel (by
            simpa using Nat.mul_le_mul_left u hs.pos)
        omega
      have heqA : A = (u * (A / u % s) + A % u)
          + (u * s) * (A / u / s) := by
        linear_combination h1 + u * h2
      nth_rewrite 1 [heqA]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hdecomp, hdecomp]
    have hdigit' : x.val / u % s = x'.val / u % s := hdigit
    have hmod' : x'.val % u = x.val % u := hcongα1
    rw [hdigit', hmod']
  have hw0 : w.val ≡ 0 [MOD s ^ α] := by
    have h1 : x.val + w.val ≡ x.val + 0 [MOD s ^ α] := by
      simpa using hcongα.symm.trans hmodα
    exact Nat.ModEq.add_left_cancel' x.val h1
  exact Nat.dvd_of_mod_eq_zero hw0

/-- **selected tuple**：`x` 在三轴 selected 物理位的
digit 元组。 -/
noncomputable def selTuple65 (X : Finset (CRTBox.Crt p q r a b c))
    (x : CRTBox.Crt p q r a b c) :
    (sel65 X 0 → Fin p) × (sel65 X 1 → Fin q)
      × (sel65 X 2 → Fin r) :=
  (fun α => ⟨digitAt65 α.val x.1, by
      unfold digitAt65; exact Nat.mod_lt _ (NeZero.pos p)⟩,
    fun β => ⟨digitAt65 β.val x.2.1, by
      unfold digitAt65; exact Nat.mod_lt _ (NeZero.pos q)⟩,
    fun γ => ⟨digitAt65 γ.val x.2.2, by
      unfold digitAt65; exact Nat.mod_lt _ (NeZero.pos r)⟩)

/-- **selected tuple 双射**：actual CM `X` 的 selected
tuple 映射 `X → ∏ sel digit` 是双射（SELF-cover 给
单射、T1 基数给等势）。 -/
theorem selTuple65_bijective (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (CRTBox.Crt p q r a b c)}
    (hCM : CM65 X) :
    Function.Bijective
      (fun x : X => selTuple65 X x.val) := by
  classical
  have hinj : Function.Injective (fun x : X => selTuple65 X x.val) := by
    intro x x' htuple
    change selTuple65 X x.val = selTuple65 X x'.val at htuple
    unfold selTuple65 at htuple
    by_contra hne
    have hne' : x.val ≠ x'.val :=
      fun h => hne (Subtype.ext h)
    rcases self_cover65 hp hq hr hCM x.property x'.property hne' with
      ⟨α, hα, hord⟩ | ⟨β, hβ, hord⟩ | ⟨γ, hγ, hord⟩
    · have hαb : 1 ≤ α ∧ α ≤ a := by
        have := sel65_bounds X 0 α hα
        simpa [CRTBox.axes] using this
      have hdigit := digitAt65_ne_of_order hp hαb hord
      apply hdigit
      have h1 := congrFun (congrArg Prod.fst htuple) ⟨α, hα⟩
      exact congrArg Fin.val h1
    · have hβb : 1 ≤ β ∧ β ≤ b := by
        have := sel65_bounds X 1 β hβ
        simpa [CRTBox.axes] using this
      have hdigit := digitAt65_ne_of_order hq hβb hord
      apply hdigit
      have h1 := congrFun (congrArg (fun t => t.2.1) htuple) ⟨β, hβ⟩
      exact congrArg Fin.val h1
    · have hγb : 1 ≤ γ ∧ γ ≤ c := by
        have := sel65_bounds X 2 γ hγ
        simpa [CRTBox.axes] using this
      have hdigit := digitAt65_ne_of_order hr hγb hord
      apply hdigit
      have h1 := congrFun (congrArg (fun t => t.2.2) htuple) ⟨γ, hγ⟩
      exact congrArg Fin.val h1
  apply hinj.bijective_of_nat_card_le
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, card_eq_of_finiteT1_65 hCM.1]
  simp [Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
    Fintype.card_fin, mul_assoc]

/-! ### selected 切片 -/

/-- digit 元组 fiber 基数：固定 `F ⊆ L` 上标签的
`L → Fin s` 元组有 `s^(#L-#F)` 个。 -/
theorem card_pi_agree65 {ι : Type*} [DecidableEq ι]
    {L F : Finset ι} (hF : F ⊆ L) (s : ℕ) (t : F → Fin s) :
    (Finset.univ.filter
      (fun f : L → Fin s => ∀ α : F, f ⟨α.val, hF α.property⟩
        = t α)).card = s ^ (L.card - F.card) := by
  classical
  calc (Finset.univ.filter
        (fun f : L → Fin s => ∀ α : F, f ⟨α.val, hF α.property⟩
          = t α)).card
      = (Finset.univ : Finset (↥(L \ F) → Fin s)).card := by
        apply Finset.card_bij'
          (fun f _ => fun α : ↥(L \ F) => f ⟨α.val,
            (Finset.mem_sdiff.mp α.property).1⟩)
          (fun g _ => fun α : L =>
            if h : α.val ∈ F then t ⟨α.val, h⟩
            else g ⟨α.val, Finset.mem_sdiff.mpr ⟨α.property, h⟩⟩)
        · intro f _
          exact Finset.mem_univ _
        · intro g _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun α => ?_⟩
          simp only [dif_pos α.property]
        · intro f hf
          rw [Finset.mem_filter] at hf
          funext α
          by_cases h : α.val ∈ F
          · simp only [dif_pos h]
            exact (hf.2 ⟨α.val, h⟩).symm
          · simp only [dif_neg h]
        · intro g _
          funext α
          simp only [dif_neg (Finset.mem_sdiff.mp α.property).2]
    _ = s ^ (L.card - F.card) := by
        rw [Finset.card_univ]
        simp [Fintype.card_pi, Finset.prod_const, Fintype.card_fin,
          Finset.card_sdiff_of_subset hF]

/-- **selected 切片**：固定三轴 selected 子集 `F₀ F₁ F₂`
上的 digit 标签的 `X` 子集。 -/
noncomputable def slice65 (X : Finset (CRTBox.Crt p q r a b c))
    (F0 F1 F2 : Finset ℕ) (t0 : F0 → Fin p) (t1 : F1 → Fin q)
    (t2 : F2 → Fin r) : Finset (CRTBox.Crt p q r a b c) :=
  X.filter (fun x =>
    (∀ α : F0, digitAt65 α.val x.1 = (t0 α).val)
      ∧ (∀ β : F1, digitAt65 β.val x.2.1 = (t1 β).val)
      ∧ (∀ γ : F2, digitAt65 γ.val x.2.2 = (t2 γ).val))

/-- 切片基数：`p^(#sel₀-#F₀) q^(#sel₁-#F₁) r^(#sel₂-#F₂)`
（tuple 双射 fiber 计数）。 -/
theorem slice65_card (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X : Finset (CRTBox.Crt p q r a b c)} (hCM : CM65 X)
    {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    (slice65 X F0 F1 F2 t0 t1 t2).card
      = p ^ ((sel65 X 0).card - F0.card)
        * q ^ ((sel65 X 1).card - F1.card)
        * r ^ ((sel65 X 2).card - F2.card) := by
  classical
  have hbij := selTuple65_bijective hp hq hr hCM
  -- slice 与 tuple fiber 等势
  have hcard : (slice65 X F0 F1 F2 t0 t1 t2).card
      = (Finset.univ.filter
          (fun t : (sel65 X 0 → Fin p) × (sel65 X 1 → Fin q)
              × (sel65 X 2 → Fin r) =>
            (∀ α : F0, t.1 ⟨α.val, hF0 α.property⟩ = t0 α)
              ∧ (∀ β : F1, t.2.1 ⟨β.val, hF1 β.property⟩ = t1 β)
              ∧ (∀ γ : F2, t.2.2 ⟨γ.val, hF2 γ.property⟩
                  = t2 γ))).card := by
    calc (slice65 X F0 F1 F2 t0 t1 t2).card
        = ∑ x : X, if (∀ α : F0, digitAt65 α.val x.val.1 = (t0 α).val)
            ∧ (∀ β : F1, digitAt65 β.val x.val.2.1 = (t1 β).val)
            ∧ (∀ γ : F2, digitAt65 γ.val x.val.2.2 = (t2 γ).val)
          then 1 else 0 := by
          rw [slice65, Finset.card_filter, ← Finset.sum_coe_sort]
      _ = ∑ t : (sel65 X 0 → Fin p) × (sel65 X 1 → Fin q)
            × (sel65 X 2 → Fin r),
          if (∀ α : F0, t.1 ⟨α.val, hF0 α.property⟩ = t0 α)
              ∧ (∀ β : F1, t.2.1 ⟨β.val, hF1 β.property⟩ = t1 β)
              ∧ (∀ γ : F2, t.2.2 ⟨γ.val, hF2 γ.property⟩ = t2 γ)
            then 1 else 0 := by
          rw [← Equiv.sum_comp (Equiv.ofBijective _ hbij)
            (fun t => if (∀ α : F0, t.1 ⟨α.val, hF0 α.property⟩ = t0 α)
              ∧ (∀ β : F1, t.2.1 ⟨β.val, hF1 β.property⟩ = t1 β)
              ∧ (∀ γ : F2, t.2.2 ⟨γ.val, hF2 γ.property⟩ = t2 γ)
            then 1 else 0)]
          apply Finset.sum_congr rfl
          intro x _
          have hQ : ((∀ α : F0,
                  (selTuple65 X x.val).1 ⟨α.val, hF0 α.property⟩
                    = t0 α)
                ∧ (∀ β : F1,
                  (selTuple65 X x.val).2.1 ⟨β.val, hF1 β.property⟩
                    = t1 β)
                ∧ (∀ γ : F2,
                  (selTuple65 X x.val).2.2 ⟨γ.val, hF2 γ.property⟩
                    = t2 γ))
              ↔ (∀ α : F0, digitAt65 α.val x.val.1 = (t0 α).val)
                ∧ (∀ β : F1, digitAt65 β.val x.val.2.1 = (t1 β).val)
                ∧ (∀ γ : F2, digitAt65 γ.val x.val.2.2
                    = (t2 γ).val) := by
            unfold selTuple65
            simp only [Fin.val_mk]
            constructor
            · rintro ⟨h1, h2, h3⟩
              refine ⟨fun α => congrArg Fin.val (h1 α),
                fun β => congrArg Fin.val (h2 β),
                fun γ => congrArg Fin.val (h3 γ)⟩
            · rintro ⟨h1, h2, h3⟩
              refine ⟨fun α => Fin.ext (h1 α),
                fun β => Fin.ext (h2 β),
                fun γ => Fin.ext (h3 γ)⟩
          simp only [Equiv.ofBijective_apply, ← hQ]
      _ = (Finset.univ.filter
            (fun t : (sel65 X 0 → Fin p) × (sel65 X 1 → Fin q)
                × (sel65 X 2 → Fin r) =>
              (∀ α : F0, t.1 ⟨α.val, hF0 α.property⟩ = t0 α)
                ∧ (∀ β : F1, t.2.1 ⟨β.val, hF1 β.property⟩ = t1 β)
                ∧ (∀ γ : F2, t.2.2 ⟨γ.val, hF2 γ.property⟩
                    = t2 γ))).card := by
          rw [Finset.card_filter]
  rw [hcard]
  have hprod : (Finset.univ.filter
        (fun t : (sel65 X 0 → Fin p) × (sel65 X 1 → Fin q)
            × (sel65 X 2 → Fin r) =>
          (∀ α : F0, t.1 ⟨α.val, hF0 α.property⟩ = t0 α)
            ∧ (∀ β : F1, t.2.1 ⟨β.val, hF1 β.property⟩ = t1 β)
            ∧ (∀ γ : F2, t.2.2 ⟨γ.val, hF2 γ.property⟩ = t2 γ)))
      = (Finset.univ.filter
          (fun f : sel65 X 0 → Fin p =>
            ∀ α : F0, f ⟨α.val, hF0 α.property⟩ = t0 α)) ×ˢ
        ((Finset.univ.filter
          (fun f : sel65 X 1 → Fin q =>
            ∀ β : F1, f ⟨β.val, hF1 β.property⟩ = t1 β)) ×ˢ
        (Finset.univ.filter
          (fun f : sel65 X 2 → Fin r =>
            ∀ γ : F2, f ⟨γ.val, hF2 γ.property⟩ = t2 γ))) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, and_assoc]
  rw [hprod, Finset.card_product, Finset.card_product,
    card_pi_agree65 hF0 p t0, card_pi_agree65 hF1 q t1,
    card_pi_agree65 hF2 r t2, mul_assoc]

/-- 单轴分离（一般版）：`α ∉ T ⊆ Icc 1 e` 时差阶
`s^(e+1-α)` 与反射 `T` digitbox 差阶不相容。 -/
theorem axisBox65_refl_sep_of_not_mem {s e : ℕ} {T : Finset ℕ}
    (hs : s.Prime) (hT : T ⊆ Finset.Icc 1 e)
    {x x' d d' : ZMod (s ^ e)}
    (hd : d ∈ axisBox65 s e (T.image (fun β => e + 1 - β)))
    (hd' : d' ∈ axisBox65 s e (T.image (fun β => e + 1 - β)))
    {α : ℕ} (hα : 1 ≤ α ∧ α ≤ e) (hαT : α ∉ T)
    (hord : addOrderOf (x' - x) = s ^ (e + 1 - α))
    (h : x + d = x' + d') : False := by
  have himgbounds : ∀ γ ∈ T.image (fun β => e + 1 - β),
      1 ≤ γ ∧ γ ≤ e := by
    intro γ hγ
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨hβ1, hβe⟩ := Finset.mem_Icc.mp (hT hβ)
    omega
  obtain ⟨γ, hγ, hordγ⟩ :=
    axisBox65_sub_addOrderOf hs himgbounds hd hd'
  have hdiff : d - d' = x' - x := by linear_combination h
  rw [hdiff, hord] at hordγ
  have hγeq : γ = e + 1 - α := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_pow_right₀ hs.one_lt hlt
      omega
    · have := pow_lt_pow_right₀ hs.one_lt hgt
      omega
  rcases hγ with rfl | hγmem
  · omega
  · obtain ⟨β, hβ, hβeq⟩ := Finset.mem_image.mp hγmem
    have hβe := (Finset.mem_Icc.mp (hT hβ)).2
    have hβα : β = α := by omega
    exact hαT (hβα ▸ hβ)

/-- 切片共补集 digitbox：自由物理位为未选位 ∪ 固定
selected 位。 -/
noncomputable def dHatSlice65 (X : Finset (CRTBox.Crt p q r a b c))
    (F0 F1 F2 : Finset ℕ) : Finset (CRTBox.Crt p q r a b c) :=
  axisBox65 p a (((Finset.Icc 1 a \ sel65 X 0) ∪ F0).image
      (fun β => a + 1 - β)) ×ˢ
    (axisBox65 q b (((Finset.Icc 1 b \ sel65 X 1) ∪ F1).image
        (fun β => b + 1 - β)) ×ˢ
      axisBox65 r c (((Finset.Icc 1 c \ sel65 X 2) ∪ F2).image
        (fun β => c + 1 - β)))

theorem dHatSlice65_card (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X : Finset (CRTBox.Crt p q r a b c)}
    {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2) :
    (dHatSlice65 X F0 F1 F2).card
      = p ^ (a - (sel65 X 0).card + F0.card)
        * q ^ (b - (sel65 X 1).card + F1.card)
        * r ^ (c - (sel65 X 2).card + F2.card) := by
  have haxis : ∀ (s e : ℕ) (hs : s.Prime) (L F : Finset ℕ)
      (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e) (hF : F ⊆ L),
      (axisBox65 s e (((Finset.Icc 1 e \ L) ∪ F).image
        (fun β => e + 1 - β))).card
        = s ^ (e - L.card + F.card) := by
    intro s e hs L F hL hF
    have hsub : L ⊆ Finset.Icc 1 e :=
      fun α hα => Finset.mem_Icc.mpr (hL α hα)
    have hTsub : (Finset.Icc 1 e \ L) ∪ F ⊆ Finset.Icc 1 e := by
      intro β hβ
      rcases Finset.mem_union.mp hβ with hβ | hβ
      · exact (Finset.mem_sdiff.mp hβ).1
      · exact hsub (hF hβ)
    have hTcard : ((Finset.Icc 1 e \ L) ∪ F).card
        = e - L.card + F.card := by
      rw [Finset.card_union_of_disjoint]
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
          Nat.card_Icc]
        have hle : L.card ≤ e := by
          calc L.card ≤ (Finset.Icc 1 e).card :=
                Finset.card_le_card hsub
            _ = e := by rw [Nat.card_Icc]; omega
        omega
      · rw [Finset.disjoint_left]
        intro β hβ hβF
        exact (Finset.mem_sdiff.mp hβ).2 (hF hβF)
    have himgcard : (((Finset.Icc 1 e \ L) ∪ F).image
        (fun β => e + 1 - β)).card = e - L.card + F.card := by
      rw [Finset.card_image_of_injOn, hTcard]
      intro β hβ β' hβ' h
      have hβe := (Finset.mem_Icc.mp (hTsub hβ)).2
      have hβ'e := (Finset.mem_Icc.mp (hTsub hβ')).2
      simp only at h
      omega
    have himgbounds : ∀ γ ∈ ((Finset.Icc 1 e \ L) ∪ F).image
        (fun β => e + 1 - β), 1 ≤ γ ∧ γ ≤ e := by
      intro γ hγ
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨hβ1, hβe⟩ := Finset.mem_Icc.mp (hTsub hβ)
      omega
    rw [axisBox65_card hs himgbounds, himgcard]
  have h0 : ∀ α ∈ sel65 X 0, 1 ≤ α ∧ α ≤ a := by
    intro α hα
    have := sel65_bounds X 0 α hα
    simpa [CRTBox.axes] using this
  have h1 : ∀ α ∈ sel65 X 1, 1 ≤ α ∧ α ≤ b := by
    intro α hα
    have := sel65_bounds X 1 α hα
    simpa [CRTBox.axes] using this
  have h2 : ∀ α ∈ sel65 X 2, 1 ≤ α ∧ α ≤ c := by
    intro α hα
    have := sel65_bounds X 2 α hα
    simpa [CRTBox.axes] using this
  simp only [dHatSlice65, Finset.card_product,
    haxis p a hp _ _ h0 hF0, haxis q b hq _ _ h1 hF1,
    haxis r c hr _ _ h2 hF2, mul_assoc]

/-- **切片铺砌**：固定 selected 标签的切片由同一
`dHatSlice65` 铺砌（切片点首差于保留 selected 位、
同 D 差集分离 + 基数）。 -/
theorem slice65_tilesWith (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (CRTBox.Crt p q r a b c)}
    (hCM : CM65 X)
    {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    SquareMissing.TilesWith (slice65 X F0 F1 F2 t0 t1 t2)
      ↑(dHatSlice65 X F0 F1 F2) := by
  classical
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne_zero⟩
  apply tilesWith_of_diffSep64
  · rw [slice65_card hp hq hr hCM hF0 hF1 hF2,
      dHatSlice65_card hp hq hr hF0 hF1 hF2]
    have hle0 : (sel65 X 0).card ≤ a := by
      have := sel65_card_le X 0
      simpa [CRTBox.axes] using this
    have hle1 : (sel65 X 1).card ≤ b := by
      have := sel65_card_le X 1
      simpa [CRTBox.axes] using this
    have hle2 : (sel65 X 2).card ≤ c := by
      have := sel65_card_le X 2
      simpa [CRTBox.axes] using this
    have hF0card : F0.card ≤ (sel65 X 0).card :=
      Finset.card_le_card hF0
    have hF1card : F1.card ≤ (sel65 X 1).card :=
      Finset.card_le_card hF1
    have hF2card : F2.card ≤ (sel65 X 2).card :=
      Finset.card_le_card hF2
    have hcardG : Fintype.card (CRTBox.Crt p q r a b c)
        = p ^ a * q ^ b * r ^ c := by
      simp [CRTBox.Crt, Fintype.card_prod, ZMod.card, mul_assoc]
    rw [hcardG]
    have e0 : p ^ ((sel65 X 0).card - F0.card)
        * p ^ (a - (sel65 X 0).card + F0.card) = p ^ a := by
      rw [← pow_add]
      congr 1
      omega
    have e1 : q ^ ((sel65 X 1).card - F1.card)
        * q ^ (b - (sel65 X 1).card + F1.card) = q ^ b := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : r ^ ((sel65 X 2).card - F2.card)
        * r ^ (c - (sel65 X 2).card + F2.card) = r ^ c := by
      rw [← pow_add]
      congr 1
      omega
    calc p ^ ((sel65 X 0).card - F0.card)
          * q ^ ((sel65 X 1).card - F1.card)
          * r ^ ((sel65 X 2).card - F2.card)
          * (p ^ (a - (sel65 X 0).card + F0.card)
            * q ^ (b - (sel65 X 1).card + F1.card)
            * r ^ (c - (sel65 X 2).card + F2.card))
        = (p ^ ((sel65 X 0).card - F0.card)
            * p ^ (a - (sel65 X 0).card + F0.card))
          * (q ^ ((sel65 X 1).card - F1.card)
            * q ^ (b - (sel65 X 1).card + F1.card))
          * (r ^ ((sel65 X 2).card - F2.card)
            * r ^ (c - (sel65 X 2).card + F2.card)) := by ring
      _ = p ^ a * q ^ b * r ^ c := by rw [e0, e1, e2]
  · intro x hx x' hx' d hd d' hd' h
    by_cases hxx : x = x'
    · refine ⟨hxx, ?_⟩
      rw [hxx] at h
      exact add_left_cancel h
    · exfalso
      rw [slice65, Finset.mem_filter] at hx hx'
      simp only [dHatSlice65, Finset.mem_product] at hd hd'
      rcases self_cover65 hp hq hr hCM hx.1 hx'.1 hxx with
        ⟨α, hα, hord⟩ | ⟨β, hβ, hord⟩ | ⟨γ, hγ, hord⟩
      · have hαb : 1 ≤ α ∧ α ≤ a := by
          have := sel65_bounds X 0 α hα
          simpa [CRTBox.axes] using this
        have hαF : α ∉ F0 := by
          intro hαF
          have hdigit := digitAt65_ne_of_order hp hαb hord
          apply hdigit
          rw [hx.2.1 ⟨α, hαF⟩, hx'.2.1 ⟨α, hαF⟩]
        have hαT : α ∉ (Finset.Icc 1 a \ sel65 X 0) ∪ F0 := by
          intro hαT
          rcases Finset.mem_union.mp hαT with hαT | hαT
          · exact (Finset.mem_sdiff.mp hαT).2 hα
          · exact hαF hαT
        have hTsub : (Finset.Icc 1 a \ sel65 X 0) ∪ F0
            ⊆ Finset.Icc 1 a := by
          intro δ hδ
          rcases Finset.mem_union.mp hδ with hδ | hδ
          · exact (Finset.mem_sdiff.mp hδ).1
          · exact Finset.mem_Icc.mpr (by
              have := sel65_bounds X 0 δ (hF0 hδ)
              simpa [CRTBox.axes] using this)
        exact axisBox65_refl_sep_of_not_mem hp hTsub hd.1 hd'.1
          hαb hαT hord (congrArg Prod.fst h)
      · have hβb : 1 ≤ β ∧ β ≤ b := by
          have := sel65_bounds X 1 β hβ
          simpa [CRTBox.axes] using this
        have hβF : β ∉ F1 := by
          intro hβF
          have hdigit := digitAt65_ne_of_order hq hβb hord
          apply hdigit
          rw [hx.2.2.1 ⟨β, hβF⟩, hx'.2.2.1 ⟨β, hβF⟩]
        have hβT : β ∉ (Finset.Icc 1 b \ sel65 X 1) ∪ F1 := by
          intro hβT
          rcases Finset.mem_union.mp hβT with hβT | hβT
          · exact (Finset.mem_sdiff.mp hβT).2 hβ
          · exact hβF hβT
        have hTsub : (Finset.Icc 1 b \ sel65 X 1) ∪ F1
            ⊆ Finset.Icc 1 b := by
          intro δ hδ
          rcases Finset.mem_union.mp hδ with hδ | hδ
          · exact (Finset.mem_sdiff.mp hδ).1
          · exact Finset.mem_Icc.mpr (by
              have := sel65_bounds X 1 δ (hF1 hδ)
              simpa [CRTBox.axes] using this)
        exact axisBox65_refl_sep_of_not_mem hq hTsub hd.2.1 hd'.2.1
          hβb hβT hord (congrArg (fun z => z.2.1) h)
      · have hγb : 1 ≤ γ ∧ γ ≤ c := by
          have := sel65_bounds X 2 γ hγ
          simpa [CRTBox.axes] using this
        have hγF : γ ∉ F2 := by
          intro hγF
          have hdigit := digitAt65_ne_of_order hr hγb hord
          apply hdigit
          rw [hx.2.2.2 ⟨γ, hγF⟩, hx'.2.2.2 ⟨γ, hγF⟩]
        have hγT : γ ∉ (Finset.Icc 1 c \ sel65 X 2) ∪ F2 := by
          intro hγT
          rcases Finset.mem_union.mp hγT with hγT | hγT
          · exact (Finset.mem_sdiff.mp hγT).2 hγ
          · exact hγF hγT
        have hTsub : (Finset.Icc 1 c \ sel65 X 2) ∪ F2
            ⊆ Finset.Icc 1 c := by
          intro δ hδ
          rcases Finset.mem_union.mp hδ with hδ | hδ
          · exact (Finset.mem_sdiff.mp hδ).1
          · exact Finset.mem_Icc.mpr (by
              have := sel65_bounds X 2 δ (hF2 hδ)
              simpa [CRTBox.axes] using this)
        exact axisBox65_refl_sep_of_not_mem hr hTsub hd.2.2 hd'.2.2
          hγb hγT hord (congrArg (fun z => z.2.2) h)

/-- **切片 CM**：切片铺砌 ⇒ 切片是 actual CM
（T1+T2'，62C2 桥 `cm65_of_tiles`）。 -/
theorem slice65_cm (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (hCM : CM65 X)
    {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    CM65 (slice65 X F0 F1 F2 t0 t1 t2) :=
  cm65_of_tiles hp hq hr hpq hpr hqr
    ⟨↑(dHatSlice65 X F0 F1 F2),
      slice65_tilesWith hp hq hr hCM hF0 hF1 hF2 t0 t1 t2⟩

/-! ## §5 mate cover 与 common complement `dBox65`

mate `B` 的差首差于反射 selected 位 ⟺ 某轴差阶为
`s^α`、`α ∈ sel`（conductor marked）。此时未选反射位
digitbox `dBox65`（Λ 的补）以差集分离 + 基数铺 `B`，
不需 `B` 的 (T2)。纯单轴差的 cover 由谱正交 +
PureZero 直接得；混合 conductor 全 unmarked 的排除
（no-both-unmarked 直方图论证）是本文件精确残余，
见文件头登记。 -/

/-- mate-cover 性质：`B` 两点差某轴阶为 selected 层级。 -/
def MateCover65 (X B : Finset (CRTBox.Crt p q r a b c)) : Prop :=
  ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
    (∃ α ∈ sel65 X 0, addOrderOf (x'.1 - x.1) = p ^ α)
      ∨ (∃ β ∈ sel65 X 1, addOrderOf (x'.2.1 - x.2.1) = q ^ β)
      ∨ (∃ γ ∈ sel65 X 2, addOrderOf (x'.2.2 - x.2.2) = r ^ γ)

/-- **mate cover + 基数 ⇒ `dBox65` 铺砌**：同一
`dBox65 X` 服务一切满足 mate-cover 且基数为 T1 基数的
`B`。 -/
theorem tilesWith_dBox65_of_mateCover (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X B : Finset (CRTBox.Crt p q r a b c)}
    (hcardB : B.card = p ^ (sel65 X 0).card
      * q ^ (sel65 X 1).card * r ^ (sel65 X 2).card)
    (hcover : MateCover65 X B) :
    SquareMissing.TilesWith B ↑(dBox65 X) := by
  classical
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne_zero⟩
  apply tilesWith_of_diffSep64
  · rw [hcardB, dBox65_card hp hq hr]
    have hle0 : (sel65 X 0).card ≤ a := by
      have := sel65_card_le X 0
      simpa [CRTBox.axes] using this
    have hle1 : (sel65 X 1).card ≤ b := by
      have := sel65_card_le X 1
      simpa [CRTBox.axes] using this
    have hle2 : (sel65 X 2).card ≤ c := by
      have := sel65_card_le X 2
      simpa [CRTBox.axes] using this
    have hcardG : Fintype.card (CRTBox.Crt p q r a b c)
        = p ^ a * q ^ b * r ^ c := by
      simp [CRTBox.Crt, Fintype.card_prod, ZMod.card, mul_assoc]
    rw [hcardG]
    have e0 : p ^ (sel65 X 0).card * p ^ (a - (sel65 X 0).card)
        = p ^ a := by
      rw [← pow_add, Nat.add_sub_cancel' hle0]
    have e1 : q ^ (sel65 X 1).card * q ^ (b - (sel65 X 1).card)
        = q ^ b := by
      rw [← pow_add, Nat.add_sub_cancel' hle1]
    have e2 : r ^ (sel65 X 2).card * r ^ (c - (sel65 X 2).card)
        = r ^ c := by
      rw [← pow_add, Nat.add_sub_cancel' hle2]
    calc p ^ (sel65 X 0).card * q ^ (sel65 X 1).card
          * r ^ (sel65 X 2).card
          * (p ^ (a - (sel65 X 0).card)
            * q ^ (b - (sel65 X 1).card)
            * r ^ (c - (sel65 X 2).card))
        = (p ^ (sel65 X 0).card * p ^ (a - (sel65 X 0).card))
          * (q ^ (sel65 X 1).card * q ^ (b - (sel65 X 1).card))
          * (r ^ (sel65 X 2).card * r ^ (c - (sel65 X 2).card)) := by
          ring
      _ = p ^ a * q ^ b * r ^ c := by rw [e0, e1, e2]
  · intro x hx x' hx' d hd d' hd' h
    by_cases hxx : x = x'
    · refine ⟨hxx, ?_⟩
      rw [hxx] at h
      exact add_left_cancel h
    · exfalso
      simp only [dBox65, Finset.mem_product] at hd hd'
      have haxis : ∀ (s e : ℕ) (hs : s.Prime) (L : Finset ℕ)
          (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e)
          {u u' v v' : ZMod (s ^ e)}
          (hv : v ∈ axisBox65 s e (Finset.Icc 1 e \ L))
          (hv' : v' ∈ axisBox65 s e (Finset.Icc 1 e \ L))
          {α : ℕ} (hα : α ∈ L)
          (hord : addOrderOf (u' - u) = s ^ α)
          (hh : u + v = u' + v'), False := by
        intro s e hs L hL u u' v v' hv hv' α hα hord hh
        have hLc : ∀ γ ∈ Finset.Icc 1 e \ L, 1 ≤ γ ∧ γ ≤ e := by
          intro γ hγ
          exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hγ).1
        obtain ⟨γ, hγ, hordγ⟩ :=
          axisBox65_sub_addOrderOf hs hLc hv hv'
        have hdiff : v - v' = u' - u := by linear_combination hh
        rw [hdiff, hord] at hordγ
        have hγα : γ = α := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := pow_lt_pow_right₀ hs.one_lt hlt
            omega
          · have := pow_lt_pow_right₀ hs.one_lt hgt
            omega
        rcases hγ with rfl | hγmem
        · have hα1 := (hL α hα).1
          omega
        · exact (Finset.mem_sdiff.mp hγmem).2 (hγα ▸ hα)
      have h0 : ∀ α ∈ sel65 X 0, 1 ≤ α ∧ α ≤ a := by
        intro α hα
        have := sel65_bounds X 0 α hα
        simpa [CRTBox.axes] using this
      have h1 : ∀ α ∈ sel65 X 1, 1 ≤ α ∧ α ≤ b := by
        intro α hα
        have := sel65_bounds X 1 α hα
        simpa [CRTBox.axes] using this
      have h2 : ∀ α ∈ sel65 X 2, 1 ≤ α ∧ α ≤ c := by
        intro α hα
        have := sel65_bounds X 2 α hα
        simpa [CRTBox.axes] using this
      have hu0 : unsel65 X 0 = Finset.Icc 1 a \ sel65 X 0 := rfl
      have hu1 : unsel65 X 1 = Finset.Icc 1 b \ sel65 X 1 := rfl
      have hu2 : unsel65 X 2 = Finset.Icc 1 c \ sel65 X 2 := rfl
      rcases hcover x hx x' hx' hxx with
        ⟨α, hα, hord⟩ | ⟨β, hβ, hord⟩ | ⟨γ, hγ, hord⟩
      · exact haxis p a hp _ h0 (hu0 ▸ hd.1) (hu0 ▸ hd'.1) hα hord
          (congrArg Prod.fst h)
      · exact haxis q b hq _ h1 (hu1 ▸ hd.2.1) (hu1 ▸ hd'.2.1) hβ
          hord (congrArg (fun z => z.2.1) h)
      · exact haxis r c hr _ h2 (hu2 ▸ hd.2.2) (hu2 ▸ hd'.2.2) hγ
          hord (congrArg (fun z => z.2.2) h)

/-- 谱 mate 基数 = T1 基数。 -/
theorem card_mate65 {X B : Finset (CRTBox.Crt p q r a b c)}
    (hCM : CM65 X) (hspec : IsSpectralPair X B) :
    B.card = p ^ (sel65 X 0).card * q ^ (sel65 X 1).card
      * r ^ (sel65 X 2).card := by
  rw [← hspec.card_eq, card_eq_of_finiteT1_65 hCM.1]

/-- **mate 共补集（cover 条件形）**：谱 mate `B` 若满足
mate-cover，则同一 `dBox65 X` 铺砌 `B`。cover 的混合
conductor 部分即 no-both-unmarked 残余（文件头登记）。 -/
theorem tilesWith_dBox65_mate_of_cover (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X B : Finset (CRTBox.Crt p q r a b c)}
    (hCM : CM65 X) (hspec : IsSpectralPair X B)
    (hcover : MateCover65 X B) :
    SquareMissing.TilesWith B ↑(dBox65 X) :=
  tilesWith_dBox65_of_mateCover hp hq hr
    (card_mate65 hCM hspec) hcover

/-- 单轴纯频率消失 ⇒ 对应分圆因子整除投影 mask
（本原根求值 + 最小多项式）。 -/
theorem cyclotomic_dvd_sum_pow_val65 {s e v : ℕ} [NeZero (s ^ e)]
    (hs : s.Prime) (hv : 1 ≤ v) {ι : Type*} {Y : Finset ι}
    {π : ι → ZMod (s ^ e)} {w : ZMod (s ^ e)}
    (hord : addOrderOf w = s ^ v)
    (hsum : ∑ y ∈ Y, ZMod.stdAddChar (π y * w) = 0) :
    Polynomial.cyclotomic (s ^ v) ℤ
      ∣ ∑ y ∈ Y, (Polynomial.X : Polynomial ℤ) ^ ((π y).val) := by
  have hζ : IsPrimitiveRoot (ZMod.stdAddChar w) (s ^ v) := by
    have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder w
    rwa [hord] at h
  have hsum' : ∑ y ∈ Y, (ZMod.stdAddChar w) ^ ((π y).val) = 0 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro y _
    have h1 : π y * w = (π y).val • w := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [h1, AddChar.map_nsmul_eq_pow]
  rw [Polynomial.cyclotomic_eq_minpoly hζ (pow_pos hs.pos v),
    ← minpoly.isIntegrallyClosed_dvd_iff
      (hζ.isIntegral (pow_pos hs.pos v))]
  simp only [map_sum, map_pow, Polynomial.aeval_X]
  exact hsum'

/-- **mate 纯单轴差 cover**：谱 mate `B` 两点差只在
一轴非零时，该轴 conductor 必 marked（阶层级 ∈ sel）。
混合 conductor 情形见文件头残余。 -/
theorem mateCover65_pure (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X B : Finset (CRTBox.Crt p q r a b c)}
    (hspec : IsSpectralPair X B)
    {x x' : CRTBox.Crt p q r a b c} (hx : x ∈ B) (hx' : x' ∈ B)
    (hne : x ≠ x')
    (hpure : (x'.2.1 = x.2.1 ∧ x'.2.2 = x.2.2)
      ∨ (x'.1 = x.1 ∧ x'.2.2 = x.2.2)
      ∨ (x'.1 = x.1 ∧ x'.2.1 = x.2.1)) :
    (∃ α ∈ sel65 X 0, addOrderOf (x'.1 - x.1) = p ^ α)
      ∨ (∃ β ∈ sel65 X 1, addOrderOf (x'.2.1 - x.2.1) = q ^ β)
      ∨ (∃ γ ∈ sel65 X 2, addOrderOf (x'.2.2 - x.2.2)
          = r ^ γ) := by
  have hfourier : fourier X (x' - x) = 0 :=
    (isSpectralPair_iff_fourier.mp hspec).2 x hx x' hx' hne
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne_zero⟩
  have haxis : ∀ (s e : ℕ) [NeZero (s ^ e)] (hs : s.Prime)
      (π : CRTBox.Crt p q r a b c → ZMod (s ^ e))
      (i : Fin 3) (haxes : CRTBox.axes p q r i = s)
      (hcoord : ∀ y : CRTBox.Crt p q r a b c,
        (CRTBox.equiv p q r a b c y i).val = (π y).val)
      (w : ZMod (s ^ e)) (hw : w ≠ 0)
      (hsum : ∑ y ∈ X, ZMod.stdAddChar (π y * w) = 0),
      ∃ v, CRTBox.PureZero X i v ∧ 1 ≤ v ∧ v ≤ e
        ∧ addOrderOf w = s ^ v := by
    intro s e _ hs π i haxes hcoord w hw hsum
    obtain ⟨v, hvle, hord⟩ : ∃ v ≤ e, addOrderOf w = s ^ v := by
      have hdvd : addOrderOf w ∣ s ^ e := by
        have h : addOrderOf w ∣ Fintype.card (ZMod (s ^ e)) :=
          addOrderOf_dvd_card
        rwa [ZMod.card] at h
      obtain ⟨v, hvle, hveq⟩ := (Nat.dvd_prime_pow hs).mp hdvd
      exact ⟨v, hvle, hveq⟩
    have hv1 : 1 ≤ v := by
      by_contra hlt
      interval_cases v
      simp only [pow_zero] at hord
      exact hw (AddMonoid.addOrderOf_eq_one_iff.mp hord)
    refine ⟨v, ?_, hv1, hvle, hord⟩
    have hdvd := cyclotomic_dvd_sum_pow_val65 hs hv1 hord hsum
    have hmask : Polynomial.cyclotomic ((CRTBox.axes p q r i) ^ v) ℤ
        ∣ axisMask X i := by
      have heq : axisMask X i
          = ∑ y ∈ X, (Polynomial.X : Polynomial ℤ) ^ ((π y).val) := by
        rw [axisMask]
        apply Finset.sum_congr rfl
        intro y _
        rw [hcoord y]
      rw [haxes, heq]
      exact hdvd
    exact (cyclotomic_dvd_axisMask_iff_pureZero hv1).mp hmask
  rcases hpure with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- p 轴纯差
    have hw : x'.1 - x.1 ≠ 0 := by
      intro h0
      apply hne
      exact Prod.ext (sub_eq_zero.mp h0).symm (Prod.ext h1.symm h2.symm)
    have hsum : ∑ y ∈ X, ZMod.stdAddChar (y.1 * (x'.1 - x.1)) = 0 := by
      rw [← hfourier]
      unfold ReverseDirection.fourier
      apply Finset.sum_congr rfl
      intro y _
      have hd : x' - x = (x'.1 - x.1, 0, 0) := by
        apply Prod.ext _ (Prod.ext _ _)
        · rfl
        · show x'.2.1 - x.2.1 = 0
          rw [h1, sub_self]
        · show x'.2.2 - x.2.2 = 0
          rw [h2, sub_self]
      rw [hd]
      simp [productChar]
    obtain ⟨v, hPure, hv1, hvle, hord⟩ :=
      haxis p a hp (fun y => y.1) 0 (by simp [CRTBox.axes])
        (fun y => rfl) (x'.1 - x.1) hw hsum
    exact Or.inl ⟨v, mem_sel65.mpr ⟨hv1, by
      simpa [CRTBox.axes] using hvle, hPure⟩, hord⟩
  · -- q 轴纯差
    have hw : x'.2.1 - x.2.1 ≠ 0 := by
      intro h0
      apply hne
      exact Prod.ext h1.symm (Prod.ext (sub_eq_zero.mp h0).symm h2.symm)
    have hsum : ∑ y ∈ X, ZMod.stdAddChar (y.2.1 * (x'.2.1 - x.2.1))
        = 0 := by
      rw [← hfourier]
      unfold ReverseDirection.fourier
      apply Finset.sum_congr rfl
      intro y _
      have hd : x' - x = (0, x'.2.1 - x.2.1, 0) := by
        apply Prod.ext _ (Prod.ext _ _)
        · show x'.1 - x.1 = 0
          rw [h1, sub_self]
        · rfl
        · show x'.2.2 - x.2.2 = 0
          rw [h2, sub_self]
      rw [hd]
      simp [productChar]
    obtain ⟨v, hPure, hv1, hvle, hord⟩ :=
      haxis q b hq (fun y => y.2.1) 1 (by simp [CRTBox.axes])
        (fun y => rfl) (x'.2.1 - x.2.1) hw hsum
    exact Or.inr (Or.inl ⟨v, mem_sel65.mpr ⟨hv1, by
      simpa [CRTBox.axes] using hvle, hPure⟩, hord⟩)
  · -- r 轴纯差
    have hw : x'.2.2 - x.2.2 ≠ 0 := by
      intro h0
      apply hne
      exact Prod.ext h1.symm (Prod.ext h2.symm (sub_eq_zero.mp h0).symm)
    have hsum : ∑ y ∈ X, ZMod.stdAddChar (y.2.2 * (x'.2.2 - x.2.2))
        = 0 := by
      rw [← hfourier]
      unfold ReverseDirection.fourier
      apply Finset.sum_congr rfl
      intro y _
      have hd : x' - x = (0, 0, x'.2.2 - x.2.2) := by
        apply Prod.ext _ (Prod.ext _ _)
        · show x'.1 - x.1 = 0
          rw [h1, sub_self]
        · show x'.2.1 - x.2.1 = 0
          rw [h2, sub_self]
        · rfl
      rw [hd]
      simp [productChar]
    obtain ⟨v, hPure, hv1, hvle, hord⟩ :=
      haxis r c hr (fun y => y.2.2) 2 (by simp [CRTBox.axes])
        (fun y => rfl) (x'.2.2 - x.2.2) hw hsum
    exact Or.inr (Or.inr ⟨v, mem_sel65.mpr ⟨hv1, by
      simpa [CRTBox.axes] using hvle, hPure⟩, hord⟩)

/-! ## §6 回归例与验收 -/

/-- 真调用例：`Crt 2 3 5 1 1 1` 全集铺砌 ⇒ CM、
canonical Λ 真谱、`dHat65` 铺全集、selected tuple 双射。 -/
theorem example65 :
    CM65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 1 1 1))
      ∧ IsSpectralPair (Finset.univ : Finset (CRTBox.Crt 2 3 5 1 1 1))
          (lambda65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 1 1 1)))
      ∧ SquareMissing.TilesWith
          (Finset.univ : Finset (CRTBox.Crt 2 3 5 1 1 1))
          ↑(dHat65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 1 1 1)))
      ∧ Function.Bijective
          (fun x : (Finset.univ : Finset (CRTBox.Crt 2 3 5 1 1 1)) =>
            selTuple65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 1 1 1))
              x.val) := by
  have hCM := cm65_of_tiles (p := 2) (q := 3) (r := 5)
    (a := 1) (b := 1) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ReflectDigit.tiles_univ
  exact ⟨hCM,
    isSpectralPair_lambda65 (by norm_num) (by norm_num)
      (by norm_num) hCM,
    tilesWith_dHat65_self (by norm_num) (by norm_num)
      (by norm_num) hCM,
    selTuple65_bijective (by norm_num) (by norm_num)
      (by norm_num) hCM⟩

/-- 真调用例（两轴退化）：指数 `a = 0` 时同结论。 -/
theorem example65_two_axis :
    CM65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 0 2 2))
      ∧ IsSpectralPair (Finset.univ : Finset (CRTBox.Crt 2 3 5 0 2 2))
          (lambda65 (Finset.univ : Finset (CRTBox.Crt 2 3 5 0 2 2))) := by
  have hCM := cm65_of_tiles (p := 2) (q := 3) (r := 5)
    (a := 0) (b := 2) (c := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ReflectDigit.tiles_univ
  exact ⟨hCM, isSpectralPair_lambda65 (by norm_num) (by norm_num)
    (by norm_num) hCM⟩

#check @cm65_of_tiles
#check @exists_complement_cm65
#check @isSpectralPair_lambda65
#check @lambda65_tilesWith_dBox65
#check @axisFourier65_eq_zero_iff
#check @self_cover65
#check @selTuple65_bijective
#check @tilesWith_dHat65_self
#check @slice65_card
#check @slice65_tilesWith
#check @slice65_cm
#check @tilesWith_dBox65_mate_of_cover
#check @mateCover65_pure
#check @example65

#print axioms cm65_of_tiles
#print axioms exists_complement_cm65
#print axioms isSpectralPair_lambda65
#print axioms lambda65_tilesWith_dBox65
#print axioms axisFourier65_eq_zero_iff
#print axioms self_cover65
#print axioms selTuple65_bijective
#print axioms tilesWith_dHat65_self
#print axioms slice65_card
#print axioms slice65_tilesWith
#print axioms slice65_cm
#print axioms tilesWith_dBox65_mate_of_cover
#print axioms mateCover65_pure
#print axioms example65
#print axioms example65_two_axis

end PaqBRC.SquareBatch65A1
