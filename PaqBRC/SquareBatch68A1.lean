module

public import PaqBRC.SquareBatch66A1
public import PaqBRC.SquareBatch67A2

@[expose] public section

/-!
# 三平方 batch68 项 A1：corrected selected-digit chart kernel /
# difference-avoidance（carry-safe actual CRT digitbox）

派单：batch68 A 节 A1（`batch68_7e6cc40.md`），含 root 纠正。
基线 batch67（`SquareBatch66A1` retained mark 等号、
`SquareBatch67A2` actual primitive seed source）。

## 纠正（先于一切结论）

R1 全称「任意 CM 的 selected marks = initial LOW prefix ∪
terminal TOP block」为**假**，本文件不证全称、并给出精确
非空 foil（§8）：一元标准 digitbox 指数 5、selected 物理
深度 `{2,4}` 的 genuine CM 集（`sel65 = {2,4}`、CM65 真证、
非空、基数 4），其 selected 集不是 initial+terminal block 形
（`IsInitTermBlock68` 谓词，foil 真调用）。§31 receiver 只
适用于已有 contiguous terminal TOP selected blocks +
complete LOWER-prefix 三臂 star 的 CM source，不在本线
冒充全称。`positiveGap_passive67` 只是计数，本文件不标
actual passive。

## 本文件真证（任意指数、distinct depths、无 fake 全局 chart）

1. **反射** `reflect68 e α = e + 1 - α`（§1）：selected
   conductor 层级 `α`（PureZero 于 `s^α`）的物理深度
   `d = e - α + 1`；Icc 上对合、像基数、补集像。
2. **difference-avoidance OR 核** `OR68`（§2，一般有限
   加法交换群）：OR ⇔ raw addition 单射 ⇔ 差集只交于 0；
   OR + 基数乘积 = 群阶 ⇒ `TilesWith`（既有定义）；
   反向 `TilesWith ⇒ OR ∧ 基数乘积` 亦真证（iff 全）。
3. **carry-safe digitbox OR**（§3）：同一轴上层级集不交
   的两个 `axisBox65` 互为 difference-avoiding（差阶层级
   分离，无进位假 chart）；补集层级基数乘积 = `s^e`。
4. **actual CRT 乘积 digitbox**（§4）：三轴任意层级集
   `L₀ L₁ L₂ ⊆ Icc` 的乘积 digitbox 与补集乘积 digitbox
   OR 且 `TilesWith`；`sel65` 逐轴恰为层级集的反射像
   （物理深度集 = 层级集本身，§5）。
5. **chart 读回与首差 digit**（§6）：`digitSum` 在反射
   物理深度 `e+1-β` 的 digit 恰为标签 `ε_β`（`β ∈ L`）
   或 0（`β ∉ L`，carry-safe：未选位恒零）；`ε ≠ δ` 时
   存在最大不同层级 `α ∈ L`（首差：更高层级标签全等、
   反射物理深度 `e+1-α` 处 digit 不同）——用首 DIFFERING
   digit，不要求全标签相等；digitbox 两点版同。
6. **消费 66A1/67A2**（§7）：切片 `lambda65/dBox65`
   经 retained mark 等号识别为不交层级 digitbox ⇒ OR +
   `TilesWith`；retained 层级的物理深度像等式；67A2
   seed source 以 retained 层级位置 `α-1`（conductor
   `q^α`）实例化，seed 假设显式具名（残余，见文末）。

## 新定义与原定义对照

`reflect68/IsInitTermBlock68/OR68` 为本文件新定义（OR 是
差集分离的显式谓词，非 supply 打包：§2 证其与 raw
addition 单射、与 `TilesWith`+基数的等价）。其余皆既有
定义（`sel65/CM65/axisBox65/lambda65/dBox65/slice65/
digitAt65` 65A1，`TilesWith` SquareMissing，
`hist66` 66A2），未替换、未弱化。

## 残余（精确登记，文末 §9 详列）

seed 频率消失的来源、mixed mate OR、§31 receiver 的
contiguous-block 前提供给均不在本线；本文件只供
selected-digit chart / difference-avoidance 核与 foil。
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch68A1

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch66A1
open PaqBRC.SquareBatch67A2

variable {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 反射：conductor 层级 ↔ 物理深度 `d = e - α + 1` -/

/-- 反射深度：指数 `e`、selected conductor 层级 `α`
（PureZero 于 `s^α`）对应的物理深度 `d = e + 1 - α`
（自由 digit 占位 `s^(e-α) = s^(d-1)`；补集纯 Fourier
阶的层级即物理深度）。 -/
def reflect68 (e α : ℕ) : ℕ := e + 1 - α

theorem reflect68_mem_Icc {e α : ℕ} (hα : α ∈ Finset.Icc 1 e) :
    reflect68 e α ∈ Finset.Icc 1 e := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hα
  exact Finset.mem_Icc.mpr ⟨by unfold reflect68; omega,
    by unfold reflect68; omega⟩

theorem reflect68_reflect68 {e α : ℕ} (hα : α ∈ Finset.Icc 1 e) :
    reflect68 e (reflect68 e α) = α := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hα
  unfold reflect68
  omega

/-- 反射像的像 = 原集（Icc 内对合）。 -/
theorem image_reflect68_image {e : ℕ} {L : Finset ℕ}
    (hL : L ⊆ Finset.Icc 1 e) :
    (L.image (reflect68 e)).image (reflect68 e) = L := by
  rw [Finset.image_image]
  have hcomp : ∀ α ∈ L, (reflect68 e ∘ reflect68 e) α = id α :=
    fun α hα => reflect68_reflect68 (hL hα)
  rw [Finset.image_congr hcomp, Finset.image_id]

/-- 反射不改变 selected 计数（distinct depths 一一对应）。 -/
theorem card_image_reflect68 {e : ℕ} {L : Finset ℕ}
    (hL : L ⊆ Finset.Icc 1 e) :
    (L.image (reflect68 e)).card = L.card := by
  apply Finset.card_image_of_injOn
  intro α hα β hβ hab
  have h := congrArg (reflect68 e) hab
  rwa [reflect68_reflect68 (hL hα),
    reflect68_reflect68 (hL hβ)] at h

/-- 反射把补集层级送到补集层级：selected 物理深度集的
补 = 未选物理深度集。 -/
theorem image_reflect68_sdiff {e : ℕ} {L : Finset ℕ}
    (hL : L ⊆ Finset.Icc 1 e) :
    (Finset.Icc 1 e \ L).image (reflect68 e)
      = Finset.Icc 1 e \ L.image (reflect68 e) := by
  ext β
  constructor
  · intro hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
    obtain ⟨hαI, hαL⟩ := Finset.mem_sdiff.mp hα
    refine Finset.mem_sdiff.mpr ⟨reflect68_mem_Icc hαI, ?_⟩
    intro hmem
    obtain ⟨γ, hγ, hγeq⟩ := Finset.mem_image.mp hmem
    have hγα : γ = α := by
      have h := congrArg (reflect68 e) hγeq
      rwa [reflect68_reflect68 (hL hγ),
        reflect68_reflect68 hαI] at h
    exact hαL (hγα ▸ hγ)
  · intro hβ
    obtain ⟨hβI, hβL⟩ := Finset.mem_sdiff.mp hβ
    refine Finset.mem_image.mpr
      ⟨reflect68 e β, Finset.mem_sdiff.mpr
        ⟨reflect68_mem_Icc hβI, ?_⟩,
        reflect68_reflect68 hβI⟩
    intro hmem
    exact hβL (Finset.mem_image.mpr ⟨reflect68 e β, hmem,
      reflect68_reflect68 hβI⟩)

/-! ## §2 block 谓词与 R1 foil 形状（集合层） -/

/-- initial LOW prefix ∪ terminal TOP block 形：
`S = Icc 1 m ∪ Icc (e+1-n) e`，`m + n ≤ e`
（两块可空、不可重叠越界）。R1 全称断言任意 CM 的
selected 集皆此形——为假，见 §8 foil。 -/
def IsInitTermBlock68 (e : ℕ) (S : Finset ℕ) : Prop :=
  ∃ m n : ℕ, m + n ≤ e
    ∧ S = Finset.Icc 1 m ∪ Finset.Icc (e + 1 - n) e

/-- `{2,4} ⊆ Icc 1 5` 不是 initial+terminal block：
1∉S 迫 `m = 0`，5∉S 迫 `n = 0`，与 2∈S 矛盾。 -/
theorem not_isInitTermBlock68_24 :
    ¬ IsInitTermBlock68 5 {2, 4} := by
  rintro ⟨m, n, _hmn, hS⟩
  have h2 : (2 : ℕ) ∈ Finset.Icc 1 m ∪ Finset.Icc (5 + 1 - n) 5 := by
    rw [← hS]; simp
  have h1 : (1 : ℕ) ∉ Finset.Icc 1 m ∪ Finset.Icc (5 + 1 - n) 5 := by
    rw [← hS]; simp
  have h5 : (5 : ℕ) ∉ Finset.Icc 1 m ∪ Finset.Icc (5 + 1 - n) 5 := by
    rw [← hS]; simp
  simp only [Finset.mem_union, Finset.mem_Icc, not_or,
    not_and, not_le] at h1 h5
  rcases Finset.mem_union.mp h2 with h2 | h2
  · obtain ⟨-, h2m⟩ := Finset.mem_Icc.mp h2
    have := h1.1 (by omega)
    omega
  · obtain ⟨h2n, -⟩ := Finset.mem_Icc.mp h2
    have := h5.2 (by omega)
    omega

/-! ## §3 difference-avoidance OR 核（一般群）

actual OR：`A` 内两点之差与 `B` 内两点之差只能在 0 相遇，
等价于 raw addition `A × B → G` 单射。基数乘积 = 群阶时
即铺砌；反向亦真。 -/

/-- **difference-avoidance OR**：`x + y = x' + y'`
（`x,x' ∈ A`，`y,y' ∈ B`）⇒ `x = x' ∧ y = y'`。 -/
def OR68 {G : Type*} [AddCommGroup G] (A B : Finset G) : Prop :=
  ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B,
    x + y = x' + y' → x = x' ∧ y = y'

/-- OR 的差形式：`x - x' = y' - y ⇒ x = x'`（则 `y = y'`）。 -/
theorem or68_iff_diff {G : Type*} [AddCommGroup G]
    {A B : Finset G} :
    OR68 A B ↔ ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B,
      x - x' = y' - y → x = x' := by
  constructor
  · intro hOR x hx x' hx' y hy y' hy' hdiff
    have hsum : x + y = x' + y' := by
      have h := sub_eq_sub_iff_add_eq_add.mp hdiff
      rwa [add_comm y' x'] at h
    exact (hOR x hx x' hx' y hy y' hy' hsum).1
  · intro hdiff x hx x' hx' y hy y' hy' hsum
    have hd : x - x' = y' - y :=
      sub_eq_sub_iff_add_eq_add.mpr (by rw [hsum, add_comm])
    have hxx : x = x' := hdiff x hx x' hx' y hy y' hy' hd
    refine ⟨hxx, ?_⟩
    rw [hxx] at hsum
    exact add_left_cancel hsum

/-- **OR ⇒ raw addition 单射**（且反之，iff 全证）。 -/
theorem or68_iff_add_injective {G : Type*} [AddCommGroup G]
    {A B : Finset G} :
    OR68 A B ↔ Function.Injective
      (fun p : A × B => p.1.val + p.2.val) := by
  constructor
  · intro hOR p p' hpp
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := p
    obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ := p'
    obtain ⟨hxx, hyy⟩ := hOR x hx x' hx' y hy y' hy' hpp
    simp [hxx, hyy]
  · intro hinj x hx x' hx' y hy y' hy' hsum
    have h := hinj (a₁ := (⟨x, hx⟩, ⟨y, hy⟩))
      (a₂ := (⟨x', hx'⟩, ⟨y', hy'⟩)) hsum
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact h

/-- OR ⇒ 基数乘积不超过群阶。 -/
theorem or68_card_mul_le {G : Type*} [AddCommGroup G] [Fintype G]
    {A B : Finset G} (hOR : OR68 A B) :
    A.card * B.card ≤ Fintype.card G := by
  have hinj := or68_iff_add_injective.mp hOR
  have hle := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    at hle

/-- **OR + 基数乘积 = 群阶 ⇒ `TilesWith A ↑B`**
（cardinal product ⇒ tiles，既有定义）。 -/
theorem tilesWith_of_or68_card {G : Type*} [AddCommGroup G]
    [Fintype G] {A B : Finset G} (hOR : OR68 A B)
    (hcard : A.card * B.card = Fintype.card G) :
    SquareMissing.TilesWith A ↑B := by
  classical
  have hinj := or68_iff_add_injective.mp hOR
  have hbij : Function.Bijective
      (fun p : A × B => p.1.val + p.2.val) := by
    refine ⟨hinj, ?_⟩
    intro z
    have himg : Finset.univ.image
        (fun p : A × B => p.1.val + p.2.val) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
      exact hcard
    have hz : z ∈ Finset.univ.image
        (fun p : A × B => p.1.val + p.2.val) := by
      rw [himg]; exact Finset.mem_univ z
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hz
    exact ⟨p, hp⟩
  intro z
  obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hz⟩ := hbij.surjective z
  refine ⟨(⟨x, hx⟩, ⟨y, Finset.mem_coe.mpr hy⟩), hz, ?_⟩
  rintro ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ hz'
  have h := hbij.injective (a₁ := (⟨x', hx'⟩,
      ⟨y', Finset.mem_coe.mp hy'⟩))
    (a₂ := (⟨x, hx⟩, ⟨y, hy⟩)) (hz'.trans hz.symm)
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  simp [h.1, h.2]

/-- **反向**：`TilesWith A ↑B` ⇒ OR ∧ 基数乘积 = 群阶。
与上条合为 iff（reverse implication 已证才写）。 -/
theorem or68_card_of_tilesWith {G : Type*} [AddCommGroup G]
    [Fintype G] {A B : Finset G}
    (hT : SquareMissing.TilesWith A ↑B) :
    OR68 A B ∧ A.card * B.card = Fintype.card G := by
  have hbij : Function.Bijective
      (fun p : A × B => p.1.val + p.2.val) := by
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ hpp
      obtain ⟨u, -, hu⟩ := hT (x + y)
      have h1 : ((⟨x, hx⟩, ⟨y, Finset.mem_coe.mpr hy⟩) :
            A × (↑B : Set G)) = u := hu _ rfl
      have h2 : ((⟨x', hx'⟩, ⟨y', Finset.mem_coe.mpr hy'⟩) :
            A × (↑B : Set G)) = u := hu _ hpp.symm
      have h := h1.trans h2.symm
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      simp [h.1, h.2]
    · intro z
      obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hz, -⟩ := hT z
      exact ⟨(⟨x, hx⟩, ⟨y, Finset.mem_coe.mp hy⟩), hz⟩
  refine ⟨or68_iff_add_injective.mpr hbij.injective, ?_⟩
  have hcard := Fintype.card_of_bijective hbij
  rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    at hcard

/-- **OR + 基数乘积 ⇔ `TilesWith`**（双向全证）。 -/
theorem tilesWith_iff_or68_card {G : Type*} [AddCommGroup G]
    [Fintype G] {A B : Finset G} :
    SquareMissing.TilesWith A ↑B
      ↔ OR68 A B ∧ A.card * B.card = Fintype.card G :=
  ⟨or68_card_of_tilesWith,
    fun h => tilesWith_of_or68_card h.1 h.2⟩

/-! ## §4 carry-safe digitbox OR：不交层级 ⇒ 差集分离

同一轴 `ZMod (s^e)` 上，层级集 `L M ⊆ Icc 1 e` 不交时
`axisBox65 s e L` 与 `axisBox65 s e M` difference-avoiding：
前者两点差的阶为 `s^α`（`α = 0 ∨ α ∈ L`），后者为
`s^β`（`β = 0 ∨ β ∈ M`）；差相等迫 `α = β`，不交迫
`α = β = 0`。自由 digit 占位互不相同、无进位 chart 假象：
任意 distinct depths、任意指数。 -/

/-- **不交层级 digitbox OR**（单轴，任意指数）。 -/
theorem or68_axisBox65_of_disjoint {s e : ℕ} {L M : Finset ℕ}
    (hs : s.Prime) (hL : L ⊆ Finset.Icc 1 e)
    (hM : M ⊆ Finset.Icc 1 e) (hdisj : Disjoint L M) :
    OR68 (axisBox65 s e L) (axisBox65 s e M) := by
  intro x hx x' hx' y hy y' hy' hsum
  have hLb : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e :=
    fun α hα => Finset.mem_Icc.mp (hL hα)
  have hMb : ∀ α ∈ M, 1 ≤ α ∧ α ≤ e :=
    fun α hα => Finset.mem_Icc.mp (hM hα)
  have hdiff : x - x' = y' - y :=
    sub_eq_sub_iff_add_eq_add.mpr (by rw [hsum, add_comm])
  obtain ⟨α, hα, hordα⟩ :=
    axisBox65_sub_addOrderOf hs hLb hx hx'
  obtain ⟨β, hβ, hordβ⟩ :=
    axisBox65_sub_addOrderOf hs hMb hy' hy
  have hordα0 := hordα
  rw [hdiff, hordβ] at hordα
  have hαβ : α = β := Nat.pow_right_injective hs.two_le hordα.symm
  have hα0 : α = 0 := by
    rcases hα with h | h
    · exact h
    · rcases hβ with h' | h'
      · exact hαβ.trans h'
      · exfalso
        exact Finset.disjoint_left.mp hdisj h (hαβ ▸ h')
  have hxx : x = x' := by
    have h0 : x - x' = 0 := by
      have h := addOrderOf_nsmul_eq_zero (x - x')
      rw [hordα0, hα0, pow_zero, one_nsmul] at h
      exact h
    exact sub_eq_zero.mp h0
  refine ⟨hxx, ?_⟩
  rw [hxx] at hsum
  exact add_left_cancel hsum


/-- `L ⊆ Icc 1 e` 时 `L.card + (Icc 1 e \ L).card = e`。 -/
theorem card_add_card_sdiff_Icc68 {e : ℕ} {L : Finset ℕ}
    (hL : L ⊆ Finset.Icc 1 e) :
    L.card + (Finset.Icc 1 e \ L).card = e := by
  have hle : L.card ≤ e := by
    calc L.card ≤ (Finset.Icc 1 e).card :=
          Finset.card_le_card hL
      _ = e := by rw [Nat.card_Icc]; omega
  rw [Finset.card_sdiff_of_subset hL, Nat.card_Icc]
  omega

/-- 补集层级 digitbox 与原 digitbox OR 且基数乘积 = `s^e`
（单轴 `TilesWith` 形）。 -/
theorem tilesWith_axisBox65_compl {s e : ℕ} {L : Finset ℕ}
    (hs : s.Prime) (hL : L ⊆ Finset.Icc 1 e) :
    OR68 (axisBox65 s e L) (axisBox65 s e (Finset.Icc 1 e \ L))
      ∧ SquareMissing.TilesWith (axisBox65 s e L)
          ↑(axisBox65 s e (Finset.Icc 1 e \ L)) := by
  have hdisj : Disjoint L (Finset.Icc 1 e \ L) :=
    Finset.disjoint_left.mpr
      (fun α hα hα' => (Finset.mem_sdiff.mp hα').2 hα)
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  have hOR := or68_axisBox65_of_disjoint hs hL
    Finset.sdiff_subset hdisj
  refine ⟨hOR, tilesWith_of_or68_card hOR ?_⟩
  have hLb : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e :=
    fun α hα => Finset.mem_Icc.mp (hL hα)
  have hMb : ∀ α ∈ Finset.Icc 1 e \ L, 1 ≤ α ∧ α ≤ e :=
    fun α hα => Finset.mem_Icc.mp (Finset.mem_sdiff.mp hα).1
  rw [axisBox65_card hs hLb, axisBox65_card hs hMb, ZMod.card,
    ← pow_add]
  congr 1
  have hcard := card_add_card_sdiff_Icc68 hL
  omega

/-! ## §5 actual CRT 乘积 digitbox：OR + 补集铺砌

三轴任意层级集（distinct depths、任意指数、含 2）：
乘积 digitbox 与逐轴不交层级的乘积 digitbox OR；
补集层级时基数乘积 = 群阶 ⇒ `TilesWith`。这是
carry-safe actual CRT digitbox 核：每轴差阶分离，
无全局假 chart。 -/

/-- 三轴乘积 digitbox（actual CRT digitbox）。 -/
def prodBox68 (p q r a b c : ℕ) (L0 L1 L2 : Finset ℕ) :
    Finset (CRTBox.Crt p q r a b c) :=
  axisBox65 p a L0 ×ˢ (axisBox65 q b L1 ×ˢ axisBox65 r c L2)

/-- **乘积 digitbox OR**：逐轴层级不交 ⇒ 三轴 OR。 -/
theorem or68_prodBox68 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {L0 L1 L2 M0 M1 M2 : Finset ℕ}
    (hL0 : L0 ⊆ Finset.Icc 1 a) (hL1 : L1 ⊆ Finset.Icc 1 b)
    (hL2 : L2 ⊆ Finset.Icc 1 c) (hM0 : M0 ⊆ Finset.Icc 1 a)
    (hM1 : M1 ⊆ Finset.Icc 1 b) (hM2 : M2 ⊆ Finset.Icc 1 c)
    (hd0 : Disjoint L0 M0) (hd1 : Disjoint L1 M1)
    (hd2 : Disjoint L2 M2) :
    OR68 (prodBox68 p q r a b c L0 L1 L2) (prodBox68 p q r a b c M0 M1 M2) := by
  intro x hx x' hx' y hy y' hy' hsum
  rw [prodBox68, Finset.mem_product] at hx hx' hy hy'
  rw [Finset.mem_product] at hx hx' hy hy'
  have h1 : x.1 + y.1 = x'.1 + y'.1 := congrArg Prod.fst hsum
  have h2 : x.2.1 + y.2.1 = x'.2.1 + y'.2.1 :=
    congrArg (fun z : CRTBox.Crt p q r a b c => z.2.1) hsum
  have h3 : x.2.2 + y.2.2 = x'.2.2 + y'.2.2 :=
    congrArg (fun z : CRTBox.Crt p q r a b c => z.2.2) hsum
  obtain ⟨hx1, hy1⟩ := or68_axisBox65_of_disjoint hp hL0 hM0 hd0
    x.1 hx.1 x'.1 hx'.1 y.1 hy.1 y'.1 hy'.1 h1
  obtain ⟨hx2, hy2⟩ := or68_axisBox65_of_disjoint hq hL1 hM1 hd1
    x.2.1 hx.2.1 x'.2.1 hx'.2.1 y.2.1 hy.2.1 y'.2.1 hy'.2.1 h2
  obtain ⟨hx3, hy3⟩ := or68_axisBox65_of_disjoint hr hL2 hM2 hd2
    x.2.2 hx.2.2 x'.2.2 hx'.2.2 y.2.2 hy.2.2 y'.2.2 hy'.2.2 h3
  constructor
  · exact Prod.ext hx1 (Prod.ext hx2 hx3)
  · exact Prod.ext hy1 (Prod.ext hy2 hy3)

/-- 乘积 digitbox 基数。 -/
theorem prodBox68_card (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {L0 L1 L2 : Finset ℕ}
    (hL0 : L0 ⊆ Finset.Icc 1 a) (hL1 : L1 ⊆ Finset.Icc 1 b)
    (hL2 : L2 ⊆ Finset.Icc 1 c) :
    (prodBox68 p q r a b c L0 L1 L2).card
      = p ^ L0.card * q ^ L1.card * r ^ L2.card := by
  rw [prodBox68, Finset.card_product, Finset.card_product,
    axisBox65_card hp (fun α hα => Finset.mem_Icc.mp (hL0 hα)),
    axisBox65_card hq (fun α hα => Finset.mem_Icc.mp (hL1 hα)),
    axisBox65_card hr (fun α hα => Finset.mem_Icc.mp (hL2 hα))]
  ring

/-- **乘积 digitbox 补集铺砌**：OR + 基数乘积 = 群阶
⇒ `TilesWith`，且反向 OR/基数由 §3 iff 回读。 -/
theorem tilesWith_prodBox68_compl (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {L0 L1 L2 : Finset ℕ}
    (hL0 : L0 ⊆ Finset.Icc 1 a) (hL1 : L1 ⊆ Finset.Icc 1 b)
    (hL2 : L2 ⊆ Finset.Icc 1 c) :
    OR68 (prodBox68 p q r a b c L0 L1 L2)
        (prodBox68 p q r a b c (Finset.Icc 1 a \ L0) (Finset.Icc 1 b \ L1)
          (Finset.Icc 1 c \ L2))
      ∧ SquareMissing.TilesWith (prodBox68 p q r a b c L0 L1 L2)
          ↑(prodBox68 p q r a b c (Finset.Icc 1 a \ L0)
            (Finset.Icc 1 b \ L1) (Finset.Icc 1 c \ L2)) := by
  have hOR := or68_prodBox68 hp hq hr hL0 hL1 hL2
    Finset.sdiff_subset Finset.sdiff_subset Finset.sdiff_subset
    (Finset.disjoint_left.mpr
      (fun α hα hα' => (Finset.mem_sdiff.mp hα').2 hα))
    (Finset.disjoint_left.mpr
      (fun α hα hα' => (Finset.mem_sdiff.mp hα').2 hα))
    (Finset.disjoint_left.mpr
      (fun α hα hα' => (Finset.mem_sdiff.mp hα').2 hα))
  refine ⟨hOR, tilesWith_of_or68_card hOR ?_⟩
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne_zero⟩
  have hc0 := card_add_card_sdiff_Icc68 hL0
  have hc1 := card_add_card_sdiff_Icc68 hL1
  have hc2 := card_add_card_sdiff_Icc68 hL2
  rw [prodBox68_card hp hq hr hL0 hL1 hL2,
    prodBox68_card hp hq hr Finset.sdiff_subset
      Finset.sdiff_subset Finset.sdiff_subset]
  simp only [Fintype.card_prod, ZMod.card]
  have e0 : p ^ L0.card * p ^ (Finset.Icc 1 a \ L0).card = p ^ a := by
    rw [← pow_add, hc0]
  have e1 : q ^ L1.card * q ^ (Finset.Icc 1 b \ L1).card = q ^ b := by
    rw [← pow_add, hc1]
  have e2 : r ^ L2.card * r ^ (Finset.Icc 1 c \ L2).card = r ^ c := by
    rw [← pow_add, hc2]
  calc (p ^ L0.card * q ^ L1.card * r ^ L2.card)
        * (p ^ (Finset.Icc 1 a \ L0).card
          * q ^ (Finset.Icc 1 b \ L1).card
          * r ^ (Finset.Icc 1 c \ L2).card)
      = (p ^ L0.card * p ^ (Finset.Icc 1 a \ L0).card)
        * (q ^ L1.card * q ^ (Finset.Icc 1 b \ L1).card)
        * (r ^ L2.card * r ^ (Finset.Icc 1 c \ L2).card) := by ring
    _ = p ^ a * (q ^ b * r ^ c) := by rw [e0, e1, e2]; ring

/-! ## §6 乘积 digitbox 的 selected 集 = 层级反射像

`prodBox68 p q r a b c L0 L1 L2` 第 `i` 轴 `sel65` 恰为
`L_i.image (reflect68 e_i)`：selected conductor 层级
`k` 满足物理深度 `e_i + 1 - k ∈ L_i`。即物理深度集
就是层级集 `L_i` 本身（反射对合）。消费 66A1
`axisBox65_pureSum_eq_zero_iff66` + 乘积纯和分解。 -/

theorem sel65_prodBox68_zero (hp : p.Prime)
    {L0 L1 L2 : Finset ℕ} (hL0 : L0 ⊆ Finset.Icc 1 a) :
    sel65 (prodBox68 p q r a b c L0 L1 L2) 0
      = L0.image (reflect68 a) := by
  have hT : L0.image (reflect68 a) ⊆ Finset.Icc 1 a := by
    intro β hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
    exact reflect68_mem_Icc (hL0 hα)
  ext k
  rw [mem_sel65]
  constructor
  · rintro ⟨hk1, hka, hP⟩
    rw [CRTBox.pureZero_iff] at hP
    have hP' : (∑ y ∈ prodBox68 p q r a b c L0 L1 L2,
        ZMod.stdAddChar ((y.1.val : ℕ) : ZMod (p ^ k))) = 0 := hP
    rw [prodBox68, sum_product_fst66 _ _
      (fun z : ZMod (p ^ a) =>
        ZMod.stdAddChar ((z.val : ℕ) : ZMod (p ^ k))),
      mul_eq_zero] at hP'
    have hcard : ((axisBox65 q b L1 ×ˢ axisBox65 r c L2).card : ℂ)
        ≠ 0 := by
      have hpos : 0 < (axisBox65 q b L1 ×ˢ axisBox65 r c L2).card :=
        Finset.card_pos.mpr (Finset.Nonempty.product
          (axisBox65_nonempty (NeZero.pos q) b L1)
          (axisBox65_nonempty (NeZero.pos r) c L2))
      exact_mod_cast hpos.ne'
    rcases hP' with h | h
    · exact absurd h hcard
    · have hL0eq : L0 = (L0.image (reflect68 a)).image
          (fun β => a + 1 - β) := by
        exact (image_reflect68_image hL0).symm
      rw [hL0eq] at h
      exact (axisBox65_pureSum_eq_zero_iff66 hp hT hk1
        (by simpa [CRTBox.axes] using hka)).mp h
  · intro hk
    have hkI := hT hk
    obtain ⟨hk1, hka⟩ := Finset.mem_Icc.mp hkI
    refine ⟨hk1, by simpa [CRTBox.axes] using hka, ?_⟩
    rw [CRTBox.pureZero_iff]
    show (∑ y ∈ prodBox68 p q r a b c L0 L1 L2,
        ZMod.stdAddChar ((y.1.val : ℕ) : ZMod (p ^ k))) = 0
    rw [prodBox68, sum_product_fst66 _ _
      (fun z : ZMod (p ^ a) =>
        ZMod.stdAddChar ((z.val : ℕ) : ZMod (p ^ k)))]
    have hL0eq : L0 = (L0.image (reflect68 a)).image
        (fun β => a + 1 - β) := by
      exact (image_reflect68_image hL0).symm
    rw [hL0eq, mul_eq_zero]
    exact Or.inr ((axisBox65_pureSum_eq_zero_iff66 hp hT hk1
      hka).mpr hk)

theorem sel65_prodBox68_one (hq : q.Prime)
    {L0 L1 L2 : Finset ℕ} (hL1 : L1 ⊆ Finset.Icc 1 b) :
    sel65 (prodBox68 p q r a b c L0 L1 L2) 1
      = L1.image (reflect68 b) := by
  have hT : L1.image (reflect68 b) ⊆ Finset.Icc 1 b := by
    intro β hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
    exact reflect68_mem_Icc (hL1 hα)
  ext k
  rw [mem_sel65]
  constructor
  · rintro ⟨hk1, hkb, hP⟩
    rw [CRTBox.pureZero_iff] at hP
    have hP' : (∑ y ∈ prodBox68 p q r a b c L0 L1 L2,
        ZMod.stdAddChar ((y.2.1.val : ℕ) : ZMod (q ^ k))) = 0 := hP
    rw [prodBox68, sum_product_snd_fst66 _ _ _
      (fun z : ZMod (q ^ b) =>
        ZMod.stdAddChar ((z.val : ℕ) : ZMod (q ^ k))),
      mul_eq_zero] at hP'
    have hcard : (((axisBox65 p a L0).card
        * (axisBox65 r c L2).card : ℕ) : ℂ) ≠ 0 := by
      have hpos : 0 < (axisBox65 p a L0).card
          * (axisBox65 r c L2).card :=
        Nat.mul_pos
          (Finset.card_pos.mpr
            (axisBox65_nonempty (NeZero.pos p) a L0))
          (Finset.card_pos.mpr
            (axisBox65_nonempty (NeZero.pos r) c L2))
      exact_mod_cast hpos.ne'
    rcases hP' with h | h
    · exact absurd h hcard
    · have hL1eq : L1 = (L1.image (reflect68 b)).image
          (fun β => b + 1 - β) := by
        exact (image_reflect68_image hL1).symm
      rw [hL1eq] at h
      exact (axisBox65_pureSum_eq_zero_iff66 hq hT hk1
        (by simpa [CRTBox.axes] using hkb)).mp h
  · intro hk
    have hkI := hT hk
    obtain ⟨hk1, hkb⟩ := Finset.mem_Icc.mp hkI
    refine ⟨hk1, by simpa [CRTBox.axes] using hkb, ?_⟩
    rw [CRTBox.pureZero_iff]
    show (∑ y ∈ prodBox68 p q r a b c L0 L1 L2,
        ZMod.stdAddChar ((y.2.1.val : ℕ) : ZMod (q ^ k))) = 0
    rw [prodBox68, sum_product_snd_fst66 _ _ _
      (fun z : ZMod (q ^ b) =>
        ZMod.stdAddChar ((z.val : ℕ) : ZMod (q ^ k)))]
    have hL1eq : L1 = (L1.image (reflect68 b)).image
        (fun β => b + 1 - β) := by
      exact (image_reflect68_image hL1).symm
    rw [hL1eq, mul_eq_zero]
    exact Or.inr ((axisBox65_pureSum_eq_zero_iff66 hq hT hk1
      hkb).mpr hk)

theorem sel65_prodBox68_two (hr : r.Prime)
    {L0 L1 L2 : Finset ℕ} (hL2 : L2 ⊆ Finset.Icc 1 c) :
    sel65 (prodBox68 p q r a b c L0 L1 L2) 2
      = L2.image (reflect68 c) := by
  have hT : L2.image (reflect68 c) ⊆ Finset.Icc 1 c := by
    intro β hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
    exact reflect68_mem_Icc (hL2 hα)
  ext k
  rw [mem_sel65]
  constructor
  · rintro ⟨hk1, hkc, hP⟩
    rw [CRTBox.pureZero_iff] at hP
    have hP' : (∑ y ∈ prodBox68 p q r a b c L0 L1 L2,
        ZMod.stdAddChar ((y.2.2.val : ℕ) : ZMod (r ^ k))) = 0 := hP
    rw [prodBox68, sum_product_snd_snd66 _ _ _
      (fun z : ZMod (r ^ c) =>
        ZMod.stdAddChar ((z.val : ℕ) : ZMod (r ^ k))),
      mul_eq_zero] at hP'
    have hcard : (((axisBox65 p a L0).card
        * (axisBox65 q b L1).card : ℕ) : ℂ) ≠ 0 := by
      have hpos : 0 < (axisBox65 p a L0).card
          * (axisBox65 q b L1).card :=
        Nat.mul_pos
          (Finset.card_pos.mpr
            (axisBox65_nonempty (NeZero.pos p) a L0))
          (Finset.card_pos.mpr
            (axisBox65_nonempty (NeZero.pos q) b L1))
      exact_mod_cast hpos.ne'
    rcases hP' with h | h
    · exact absurd h hcard
    · have hL2eq : L2 = (L2.image (reflect68 c)).image
          (fun β => c + 1 - β) := by
        exact (image_reflect68_image hL2).symm
      rw [hL2eq] at h
      exact (axisBox65_pureSum_eq_zero_iff66 hr hT hk1
        (by simpa [CRTBox.axes] using hkc)).mp h
  · intro hk
    have hkI := hT hk
    obtain ⟨hk1, hkc⟩ := Finset.mem_Icc.mp hkI
    refine ⟨hk1, by simpa [CRTBox.axes] using hkc, ?_⟩
    rw [CRTBox.pureZero_iff]
    show (∑ y ∈ prodBox68 p q r a b c L0 L1 L2,
        ZMod.stdAddChar ((y.2.2.val : ℕ) : ZMod (r ^ k))) = 0
    rw [prodBox68, sum_product_snd_snd66 _ _ _
      (fun z : ZMod (r ^ c) =>
        ZMod.stdAddChar ((z.val : ℕ) : ZMod (r ^ k)))]
    have hL2eq : L2 = (L2.image (reflect68 c)).image
        (fun β => c + 1 - β) := by
      exact (image_reflect68_image hL2).symm
    rw [hL2eq, mul_eq_zero]
    exact Or.inr ((axisBox65_pureSum_eq_zero_iff66 hr hT hk1
      hkc).mpr hk)

/-! ## §7 chart 读回与首 DIFFERING digit（carry-safe）

`digitSum e ε` 自由 digit 在占位 `s^(e-α)`（`α ∈ L`），
即反射物理深度 `e+1-α`。读回：该深度 digit 恰为标签
`ε_α`；未选深度 digit 恒 0（无进位污染）。两标签不同
时取最大不同层级 = 首差 digit（自顶向下第一个不同
物理深度），不要求全标签相等。 -/

/-- digit 和的截断界：指数 `< m` 的 digit 项和 `< s^m`。 -/
theorem sum_digit_lt68 {s e m : ℕ} {L : Finset ℕ} (hs : s.Prime)
    (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e) (S : Finset L)
    (ε : L → Fin s) (hS : ∀ γ ∈ S, e - γ.val < m) :
    ∑ γ ∈ S, (ε γ).val * s ^ (e - γ.val) < s ^ m := by
  calc ∑ γ ∈ S, (ε γ).val * s ^ (e - γ.val)
      ≤ ∑ γ ∈ S, (s - 1) * s ^ (e - γ.val) :=
        Finset.sum_le_sum fun γ _ =>
          Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (ε γ).isLt)
    _ = ∑ j ∈ S.image (fun γ : L => e - γ.val), (s - 1) * s ^ j := by
        rw [Finset.sum_image]
        intro γ _ δ _ h
        change e - γ.val = e - δ.val at h
        have hγ := (hL γ.val γ.property).2
        have hδ := (hL δ.val δ.property).2
        exact Subtype.ext (by omega)
    _ ≤ ∑ j ∈ Finset.range m, (s - 1) * s ^ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_range.mpr (hS γ hγ)
        · intro j _ _
          exact Nat.zero_le _
    _ = s ^ m - 1 := by
        rw [← Finset.mul_sum, mul_comm]
        exact geom_sum_mul_of_one_le hs.one_le m
    _ < s ^ m := Nat.sub_lt (pow_pos hs.pos m) one_pos

/-- `n / u % s = (n % (u * s)) / u`（`u > 0`）。 -/
theorem div_mod_eq68 {n u s : ℕ} (hu : 0 < u) :
    n / u % s = (n % (u * s)) / u := by
  by_cases hs : s = 0
  · simp [hs]
  have hdecomp : n = n % (u * s) + u * (s * (n / (u * s))) := by
    have h := Nat.mod_add_div n (u * s)
    have h2 : u * (s * (n / (u * s))) = u * s * (n / (u * s)) := by
      ring
    omega
  have hdiv : n / u = n % (u * s) / u + s * (n / (u * s)) := by
    conv_lhs => rw [hdecomp]
    exact Nat.add_mul_div_left _ _ hu
  have hlt : n % (u * s) / u < s := by
    rw [Nat.div_lt_iff_lt_mul hu]
    have h := Nat.mod_lt n (Nat.mul_pos hu (Nat.pos_of_ne_zero hs))
    calc n % (u * s) < u * s := h
      _ = s * u := by ring
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- **chart 读回**：`digitSum e ε` 在反射物理深度
`e+1-β`（`1 ≤ β ≤ e`）的 digit = 标签 `ε_β`（`β ∈ L`）
或 0（`β ∉ L`）。carry-safe：未选位恒零、已选位精确
读回，无全局假 chart（只在 digitbox 标签上）。 -/
theorem digitAt65_digitSum68 {s e β : ℕ} {L : Finset ℕ}
    (hs : s.Prime) (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e)
    (hβ : 1 ≤ β ∧ β ≤ e) (ε : L → Fin s) :
    digitAt65 (e + 1 - β) (digitSum e ε)
      = if h : β ∈ L then (ε ⟨β, h⟩).val else 0 := by
  classical
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  set f : L → ℕ := fun γ => (ε γ).val * s ^ (e - γ.val) with hf
  have hval : (digitSum e ε).val = digitNat e ε := by
    unfold digitSum
    exact ZMod.val_natCast_of_lt (digitNat_lt hs hL ε)
  have hdigit : digitAt65 (e + 1 - β) (digitSum e ε)
      = digitNat e ε / s ^ (e - β) % s := by
    unfold digitAt65
    rw [hval, show e + 1 - β - 1 = e - β by omega]
  rw [hdigit, div_mod_eq68 (pow_pos hs.pos _),
    show s ^ (e - β) * s = s ^ (e - β + 1) from
      (pow_succ s (e - β)).symm]
  -- digitNat 按 γ.val 与 β 的关系三分解
  have hsplit1 : digitNat e ε
      = (∑ γ ∈ Finset.univ.filter (fun γ : L => β ≤ γ.val), f γ)
        + ∑ γ ∈ Finset.univ.filter
            (fun γ : L => ¬ β ≤ γ.val), f γ := by
    unfold digitNat
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hdvd : s ^ (e - β + 1) ∣
      ∑ γ ∈ Finset.univ.filter (fun γ : L => ¬ β ≤ γ.val), f γ := by
    apply Finset.dvd_sum
    intro γ hγ
    have hγβ : γ.val < β := by
      have := (Finset.mem_filter.mp hγ).2
      omega
    have hγe := (hL γ.val γ.property).2
    refine ⟨(ε γ).val * s ^ (β - γ.val - 1), ?_⟩
    show f γ = s ^ (e - β + 1) * ((ε γ).val * s ^ (β - γ.val - 1))
    rw [hf]
    simp only []
    rw [show e - γ.val = (e - β + 1) + (β - γ.val - 1) by omega,
      pow_add]
    ring
  have hbound : (∑ γ ∈ Finset.univ.filter
        (fun γ : L => β ≤ γ.val), f γ) < s ^ (e - β + 1) := by
    apply sum_digit_lt68 hs hL _ ε
    intro γ hγ
    have hγβ := (Finset.mem_filter.mp hγ).2
    have hγe := (hL γ.val γ.property).2
    omega
  have hmod : digitNat e ε % s ^ (e - β + 1)
      = ∑ γ ∈ Finset.univ.filter (fun γ : L => β ≤ γ.val), f γ := by
    obtain ⟨t, ht⟩ := hdvd
    rw [hsplit1, ht, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hbound]
  rw [hmod]
  -- β ≤ γ 部分再分：γ = β（中项）+ γ > β（低位和 < s^(e-β)）
  have hsplit2 : (∑ γ ∈ Finset.univ.filter
        (fun γ : L => β ≤ γ.val), f γ)
      = (∑ γ ∈ Finset.univ.filter (fun γ : L => β < γ.val), f γ)
        + ∑ γ ∈ Finset.univ.filter (fun γ : L => γ.val = β), f γ := by
    have h := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun γ : L => β ≤ γ.val))
      (fun γ : L => β < γ.val) f
    have hA : (Finset.univ.filter (fun γ : L => β ≤ γ.val)).filter
        (fun γ : L => β < γ.val)
        = Finset.univ.filter (fun γ : L => β < γ.val) := by
      ext γ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hB : (Finset.univ.filter (fun γ : L => β ≤ γ.val)).filter
        (fun γ : L => ¬ β < γ.val)
        = Finset.univ.filter (fun γ : L => γ.val = β) := by
      ext γ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hA, hB] at h
    exact h.symm
  have hmid : (∑ γ ∈ Finset.univ.filter
        (fun γ : L => γ.val = β), f γ)
      = s ^ (e - β) * (if h : β ∈ L then (ε ⟨β, h⟩).val else 0) := by
    by_cases hβL : β ∈ L
    · rw [dite_eq_left hβL]
      have hfilter : Finset.univ.filter (fun γ : L => γ.val = β)
          = {⟨β, hβL⟩} := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
      rw [hfilter, Finset.sum_singleton]
      exact mul_comm _ _
    · rw [dite_eq_right hβL, mul_zero]
      have hfilter : Finset.univ.filter (fun γ : L => γ.val = β)
          = ∅ := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro h
        exact hβL (h ▸ γ.property)
      rw [hfilter, Finset.sum_empty]
  have hlo : (∑ γ ∈ Finset.univ.filter
        (fun γ : L => β < γ.val), f γ) < s ^ (e - β) := by
    apply sum_digit_lt68 hs hL _ ε
    intro γ hγ
    have hγβ := (Finset.mem_filter.mp hγ).2
    have hγe := (hL γ.val γ.property).2
    omega
  rw [hsplit2, hmid, Nat.add_mul_div_left _ _ (pow_pos hs.pos _),
    Nat.div_eq_of_lt hlo, zero_add]

/-- 已选深度读回（`β ∈ L`）。 -/
theorem digitAt65_digitSum_mem68 {s e β : ℕ} {L : Finset ℕ}
    (hs : s.Prime) (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e)
    (hβ : β ∈ L) (ε : L → Fin s) :
    digitAt65 (e + 1 - β) (digitSum e ε) = (ε ⟨β, hβ⟩).val := by
  rw [digitAt65_digitSum68 hs hL (hL β hβ) ε, dite_eq_left hβ]

/-- 未选深度恒零（carry-safe，`β ∈ Icc 1 e \ L`）。 -/
theorem digitAt65_digitSum_not_mem68 {s e β : ℕ} {L : Finset ℕ}
    (hs : s.Prime) (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e)
    (hβ : 1 ≤ β ∧ β ≤ e) (hβL : β ∉ L) (ε : L → Fin s) :
    digitAt65 (e + 1 - β) (digitSum e ε) = 0 := by
  rw [digitAt65_digitSum68 hs hL hβ ε, dite_eq_right hβL]

/-- **首 DIFFERING digit**：标签 `ε ≠ δ` 时存在最大不同
层级 `α ∈ L`：更高层级标签全等（首差之前无差异），
反射物理深度 `e+1-α` 处 digit 不同。用首差 digit，
不要求全标签相等。 -/
theorem first_differing_digit68 {s e : ℕ} {L : Finset ℕ}
    (hs : s.Prime) (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e)
    {ε δ : L → Fin s} (h : ε ≠ δ) :
    ∃ α, ∃ hα : α ∈ L, ε ⟨α, hα⟩ ≠ δ ⟨α, hα⟩
      ∧ (∀ β, ∀ hβ : β ∈ L, α < β →
          ε ⟨β, hβ⟩ = δ ⟨β, hβ⟩)
      ∧ digitAt65 (e + 1 - α) (digitSum e ε)
          ≠ digitAt65 (e + 1 - α) (digitSum e δ)
      ∧ ∀ β ∈ L, α < β →
          digitAt65 (e + 1 - β) (digitSum e ε)
            = digitAt65 (e + 1 - β) (digitSum e δ) := by
  obtain ⟨α, hαdiff, hαmax⟩ := exists_max_differing h
  refine ⟨α.val, α.property, hαdiff,
    fun β hβ hαβ => hαmax ⟨β, hβ⟩ hαβ, ?_, ?_⟩
  · rw [digitAt65_digitSum_mem68 hs hL α.property ε,
      digitAt65_digitSum_mem68 hs hL α.property δ]
    exact fun hval => hαdiff (Fin.ext hval)
  · intro β hβ hαβ
    rw [digitAt65_digitSum_mem68 hs hL hβ ε,
      digitAt65_digitSum_mem68 hs hL hβ δ,
      hαmax ⟨β, hβ⟩ hαβ]

/-- digitbox 两点版首差：`x ≠ y ∈ axisBox65 s e L` 时
存在首差层级 `α ∈ L`（反射物理深度 digit 不同、
更浅反射深度 digit 全等）。 -/
theorem first_differing_axisBox68 {s e : ℕ} {L : Finset ℕ}
    (hs : s.Prime) (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e)
    {x y : ZMod (s ^ e)} (hx : x ∈ axisBox65 s e L)
    (hy : y ∈ axisBox65 s e L) (hxy : x ≠ y) :
    ∃ α ∈ L, digitAt65 (e + 1 - α) x ≠ digitAt65 (e + 1 - α) y
      ∧ ∀ β ∈ L, α < β →
          digitAt65 (e + 1 - β) x = digitAt65 (e + 1 - β) y := by
  obtain ⟨ε, rfl⟩ := mem_axisBox65.mp hx
  obtain ⟨δ, rfl⟩ := mem_axisBox65.mp hy
  have hεδ : ε ≠ δ := fun h => hxy (by rw [h])
  obtain ⟨α, hα, -, -, hdiff, hsame⟩ :=
    first_differing_digit68 hs hL hεδ
  exact ⟨α, hα, hdiff, hsame⟩

/-- chart 单射读回：已选反射深度 digit 全等 ⇒ 标签相等
（chart 只在 digitbox 标签上单射，非 fake 全局 chart）。 -/
theorem eq_of_digitAt65_digitSum_eq68 {s e : ℕ} {L : Finset ℕ}
    (hs : s.Prime) (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e)
    {ε δ : L → Fin s}
    (h : ∀ β ∈ L, digitAt65 (e + 1 - β) (digitSum e ε)
      = digitAt65 (e + 1 - β) (digitSum e δ)) :
    ε = δ := by
  funext γ
  apply Fin.ext
  have hγ := h γ.val γ.property
  rwa [digitAt65_digitSum_mem68 hs hL γ.property ε,
    digitAt65_digitSum_mem68 hs hL γ.property δ] at hγ

/-! ## §8 消费 66A1 retained 等号与 67A2 actual primitive source -/

/-- **切片 chart OR + 铺砌**：66A1 retained mark 等号把
`lambda65 (slice)` / `dBox65 (slice)` 识别为层级
`sel \ F` 与其补 `Icc \ (sel \ F)` 的乘积 digitbox，
故 OR 且 `TilesWith`（§5 核真消费，非重证）。 -/
theorem or68_tilesWith_lambda65_dBox65_slice68 (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) {X : Finset (CRTBox.Crt p q r a b c)}
    (hCM : CM65 X) {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    OR68 (lambda65 (slice65 X F0 F1 F2 t0 t1 t2))
        (dBox65 (slice65 X F0 F1 F2 t0 t1 t2))
      ∧ SquareMissing.TilesWith
          (lambda65 (slice65 X F0 F1 F2 t0 t1 t2))
          ↑(dBox65 (slice65 X F0 F1 F2 t0 t1 t2)) := by
  have hL0 : sel65 X 0 ⊆ Finset.Icc 1 a := sel65_subset_Icc66 X 0
  have hL1 : sel65 X 1 ⊆ Finset.Icc 1 b := sel65_subset_Icc66 X 1
  have hL2 : sel65 X 2 ⊆ Finset.Icc 1 c := sel65_subset_Icc66 X 2
  rw [lambda65_slice66_eq hp hq hr hpq hpr hqr hCM hF0 hF1 hF2
      t0 t1 t2,
    dBox65_slice66_eq hp hq hr hpq hpr hqr hCM hF0 hF1 hF2
      t0 t1 t2,
    ← icc_sdiff_sdiff66 hF0 hL0,
    ← icc_sdiff_sdiff66 hF1 hL1,
    ← icc_sdiff_sdiff66 hF2 hL2]
  exact tilesWith_prodBox68_compl hp hq hr
    (Finset.sdiff_subset.trans hL0)
    (Finset.sdiff_subset.trans hL1)
    (Finset.sdiff_subset.trans hL2)

/-- retained 层级的物理深度像：切片 selected 物理深度集
恰为保留层级 `(sel \ F)` 的反射像（66A1 等号 + §1）。 -/
theorem retained_physical_depths68 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (hCM : CM65 X)
    {F0 F1 F2 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1) (hF2 : F2 ⊆ sel65 X 2)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q) (t2 : F2 → Fin r) :
    (sel65 (slice65 X F0 F1 F2 t0 t1 t2) 0).image (reflect68 a)
        = (sel65 X 0 \ F0).image (reflect68 a)
      ∧ (sel65 (slice65 X F0 F1 F2 t0 t1 t2) 1).image (reflect68 b)
        = (sel65 X 1 \ F1).image (reflect68 b)
      ∧ (sel65 (slice65 X F0 F1 F2 t0 t1 t2) 2).image (reflect68 c)
        = (sel65 X 2 \ F2).image (reflect68 c) := by
  obtain ⟨h0, h1, h2⟩ :=
    sel65_slice65_eq66 hp hq hr hpq hpr hqr hCM hF0 hF1 hF2
      t0 t1 t2
  exact ⟨by rw [h0], by rw [h1], by rw [h2]⟩

/-- retained 层级在 67A2 选位坐标中的位置集：
层级 `α`（conductor `s^α`）↦ 位置 `α - 1 ∈ Fin e`
（67A2 seed 频率 conductor 恰 `s^(k+1)`）。 -/
def retainedPos68 {e : ℕ} (L : Finset ℕ)
    (hL : L ⊆ Finset.Icc 1 e) : Finset (Fin e) :=
  L.attach.image (fun α => ⟨α.val - 1, by
    have hα := Finset.mem_Icc.mp (hL α.property)
    omega⟩)

theorem retainedPos68_card {e : ℕ} {L : Finset ℕ}
    (hL : L ⊆ Finset.Icc 1 e) :
    (retainedPos68 L hL).card = L.card := by
  rw [retainedPos68, Finset.card_image_of_injOn, Finset.card_attach]
  intro α _ β _ hab
  have hα := Finset.mem_Icc.mp (hL α.property)
  have hβ := Finset.mem_Icc.mp (hL β.property)
  have hval : α.val - 1 = β.val - 1 := by
    have h := congrArg Fin.val hab
    simpa using h
  exact Subtype.ext (by omega)

theorem mem_retainedPos68 {e : ℕ} {L : Finset ℕ}
    (hL : L ⊆ Finset.Icc 1 e) {k : Fin e} :
    k ∈ retainedPos68 L hL ↔ k.val + 1 ∈ L := by
  constructor
  · intro hk
    obtain ⟨α, -, hα⟩ := Finset.mem_image.mp hk
    have hα1 := (Finset.mem_Icc.mp (hL α.property)).1
    have hval : k.val = α.val - 1 := by
      rw [← hα]
    have : k.val + 1 = α.val := by omega
    rw [this]
    exact α.property
  · intro hk
    refine Finset.mem_image.mpr ⟨⟨k.val + 1, hk⟩,
      Finset.mem_attach _ _, ?_⟩
    apply Fin.ext
    simp

/-- **67A2 actual primitive source 消费**：以 retained
层级位置 `retainedPos68 (sel \ F)` 为选位 `I J` 实例化
`additive_hist_of_seed67`。seed 频率消失是显式具名假设
（残余：其来源是上游谱对/selected chart 桥，本文件不
声称已供；见 §9）。结论质量公式以 retained 层级计数
`#(sel \ F)` 写出。 -/
theorem additive_hist_retained68 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) {X : Finset (CRTBox.Crt p q r a b c)}
    {F1 F2 : Finset ℕ} (hF1 : F1 ⊆ sel65 X 1)
    (hF2 : F2 ⊆ sel65 X 2)
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c))
    (hseed : ∀ k ∈ retainedPos68 (sel65 X 1 \ F1)
          (Finset.sdiff_subset.trans (sel65_subset_Icc66 X 1)),
        ∀ l ∈ retainedPos68 (sel65 X 2 \ F2)
          (Finset.sdiff_subset.trans (sel65_subset_Icc66 X 2)),
        ∃ u0 : Fin (q ^ (k.val + 1)), ∃ v0 : Fin (r ^ (l.val + 1)),
        ¬ q ∣ u0.val ∧ ¬ r ∣ v0.val ∧
        ∑ x, ∑ y, (w x y : ℂ)
          * ζb ^ (u0.val * q ^ (b - k.val - 1) * x.val)
          * ηc ^ (v0.val * r ^ (c - l.val - 1) * y.val) = 0) :
    ∃ a' : ({i // i ∈ retainedPos68 (sel65 X 1 \ F1)
          (Finset.sdiff_subset.trans (sel65_subset_Icc66 X 1))}
        → Fin q) → ℕ,
    ∃ bpot : ({j // j ∈ retainedPos68 (sel65 X 2 \ F2)
          (Finset.sdiff_subset.trans (sel65_subset_Icc66 X 2))}
        → Fin r) → ℕ,
      (∃ α0, a' α0 = 0)
      ∧ (∀ α β, PaqBRC.SquareBatch66A2.hist66 hq.pos hr.pos
            (retainedPos68 (sel65 X 1 \ F1)
              (Finset.sdiff_subset.trans (sel65_subset_Icc66 X 1)))
            (retainedPos68 (sel65 X 2 \ F2)
              (Finset.sdiff_subset.trans (sel65_subset_Icc66 X 2)))
            w α β = a' α + bpot β)
      ∧ (∑ x, ∑ y, w x y)
          = r ^ (sel65 X 2 \ F2).card * (∑ α, a' α)
            + q ^ (sel65 X 1 \ F1).card * (∑ β, bpot β)
      ∧ (∃ m n : ℕ, (∑ x, ∑ y, w x y)
          = q ^ (sel65 X 1 \ F1).card * m
            + r ^ (sel65 X 2 \ F2).card * n) := by
  obtain ⟨a', bpot, hmin, hhist, hmass, hsg, -, -, -⟩ :=
    additive_hist_of_seed67 hq hr hqr
      (retainedPos68 (sel65 X 1 \ F1)
        (Finset.sdiff_subset.trans (sel65_subset_Icc66 X 1)))
      (retainedPos68 (sel65 X 2 \ F2)
        (Finset.sdiff_subset.trans (sel65_subset_Icc66 X 2)))
      w hζb hηc hseed
  rw [retainedPos68_card, retainedPos68_card] at hmass hsg
  exact ⟨a', bpot, hmin, hhist, hmass, hsg⟩

/-! ## §9 R1 foil：指数 5、selected 物理深度 `{2,4}` 的 genuine CM

一元标准 digitbox（`p = 2` 轴指数 5、层级 `{2,4}`，
另两轴平凡）是 genuine CM 集：`sel65 = {2,4}`（§6 反射
像，`{2,4}` 在 `e = 5` 反射下不变，物理深度集亦
`{2,4}`）、铺砌 ⇒ CM65（§5 + `cm65_of_tiles`）、非空、
基数 4。但 `{2,4}` 不是 initial+terminal block 形。
故 R1 全称为假；这不是 Fuglede 反例，只是 proxy 形状
为假。 -/

/-- foil 集：`prodBox68 2 3 5 5 1 1 {2,4} ∅ ∅`。 -/
def foilX68 : Finset (CRTBox.Crt 2 3 5 5 1 1) :=
  prodBox68 2 3 5 5 1 1 {2, 4} ∅ ∅

theorem foil_sel68 : sel65 foilX68 0 = {2, 4} := by
  unfold foilX68
  rw [sel65_prodBox68_zero (by norm_num) (by decide)]
  decide

theorem foil_card68 : foilX68.card = 4 := by
  unfold foilX68
  rw [prodBox68_card (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)]
  norm_num

theorem foil_nonempty68 : foilX68.Nonempty :=
  Finset.card_pos.mp (by rw [foil_card68]; norm_num)

theorem foil_cm68 : CM65 foilX68 := by
  apply cm65_of_tiles (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  unfold foilX68
  exact ⟨↑(prodBox68 2 3 5 5 1 1 (Finset.Icc 1 5 \ {2, 4})
      (Finset.Icc 1 1 \ ∅) (Finset.Icc 1 1 \ ∅)),
    (tilesWith_prodBox68_compl (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by decide) (by decide)).2⟩

/-- **foil 主结论**：genuine CM 的 selected 集 `{2,4}`
不是 initial LOW prefix ∪ terminal TOP block。 -/
theorem foil_not_block68 :
    ¬ IsInitTermBlock68 5 (sel65 foilX68 0) := by
  rw [foil_sel68]
  exact not_isInitTermBlock68_24

/-- 物理深度版 foil：selected 物理深度集亦 `{2,4}`、
亦非 block 形。 -/
theorem foil_physical_depths68 :
    (sel65 foilX68 0).image (reflect68 5) = {2, 4}
      ∧ ¬ IsInitTermBlock68 5
          ((sel65 foilX68 0).image (reflect68 5)) := by
  rw [foil_sel68]
  refine ⟨by decide, ?_⟩
  have h : ({2, 4} : Finset ℕ).image (reflect68 5) = {2, 4} := by
    decide
  rw [h]
  exact not_isInitTermBlock68_24

/-- **R1 全称为假**（形式否定，foil 为见证；非空真调用）。 -/
theorem r1_universal_false68 :
    ¬ ∀ (a : ℕ) (X : Finset (CRTBox.Crt 2 3 5 a 1 1)),
      CM65 X → IsInitTermBlock68 a (sel65 X 0) :=
  fun h => foil_not_block68 (h 5 foilX68 foil_cm68)

/-! ## §10 回归例（真调用主定理，非 decide 绕过） -/

theorem example68_foil :
    CM65 foilX68 ∧ sel65 foilX68 0 = {2, 4}
      ∧ ¬ IsInitTermBlock68 5 (sel65 foilX68 0)
      ∧ foilX68.Nonempty ∧ foilX68.card = 4 :=
  ⟨foil_cm68, foil_sel68, foil_not_block68, foil_nonempty68,
    foil_card68⟩

theorem example68_tiles :
    SquareMissing.TilesWith (prodBox68 2 3 5 5 1 1 {2, 4} ∅ ∅)
      ↑(prodBox68 2 3 5 5 1 1 (Finset.Icc 1 5 \ {2, 4})
        (Finset.Icc 1 1 \ ∅) (Finset.Icc 1 1 \ ∅)) :=
  (tilesWith_prodBox68_compl (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide)).2

theorem example68_or :
    OR68 (axisBox65 2 5 {2, 4}) (axisBox65 2 5 {1, 3, 5}) :=
  or68_axisBox65_of_disjoint (by norm_num) (by decide)
    (by decide) (by decide)

theorem example68_first_differing :
    ∃ α, ∃ hα : α ∈ ({2, 4} : Finset ℕ),
      (fun _ : ({2, 4} : Finset ℕ) => (0 : Fin 2)) ⟨α, hα⟩
        ≠ (fun γ : ({2, 4} : Finset ℕ) =>
            if γ.val = 4 then 1 else 0) ⟨α, hα⟩
      ∧ digitAt65 (5 + 1 - α)
            (digitSum (s := 2) (L := {2, 4}) 5
              (fun _ => (0 : Fin 2)))
          ≠ digitAt65 (5 + 1 - α)
            (digitSum (s := 2) (L := {2, 4}) 5
              (fun γ : ({2, 4} : Finset ℕ) =>
                if γ.val = 4 then 1 else 0)) := by
  obtain ⟨α, hα, h1, -, h2, -⟩ :=
    first_differing_digit68 (s := 2) (e := 5) (L := {2, 4})
      (by norm_num)
      (by intro β hβ; simp at hβ
          rcases hβ with rfl | rfl <;> norm_num)
      (ε := fun _ => (0 : Fin 2))
      (δ := fun γ => if γ.val = 4 then 1 else 0)
      (by intro h
          have h4 := congrFun h ⟨4, by simp⟩
          simp at h4)
  exact ⟨α, hα, h1, h2⟩

/-! ## §11 残余登记（精确，不打包、不冒充）

1. **seed 来源**：`additive_hist_retained68` 的 `hseed`
   （retained 选位每位一个 primitive 种子频率消失）是
   显式具名假设。由原始谱对/CM 切片推出种子消失是
   上游桥（67A2 文件头同一残余），本文件只消费其形状
   并把选位对齐到 retained 层级位置 `α-1`。
2. **mixed mate OR**：三素数混合 conductor 的
   no-both-unmarked OR 未证（66A1 残余）；本文件 OR 核
   只覆盖 digitbox/乘积 digitbox 与一般群等价形，
   不断言一般 mixed mate OR。
3. **§31 receiver 前提**：contiguous terminal TOP
   selected blocks + complete LOWER-prefix 三臂 star
   的供给不在本线；foil 只否定 R1 全称，不否定
   §31 条件形。
4. **actual passive**：`positiveGap_passive67` 只是
   计数；真 Fourier/actual cut 不在本线，未标 passive。
5. research/*.md 纸面（one-shore compressor 等）本地
   无（私有 archive），本文件以派单原文 + 既有模块
   签名为准，未编造纸面步。 -/

/-! ## §12 验收：#check / #print axioms -/

#check @reflect68_mem_Icc
#check @reflect68_reflect68
#check @image_reflect68_image
#check @card_image_reflect68
#check @image_reflect68_sdiff
#check @not_isInitTermBlock68_24
#check @or68_iff_diff
#check @or68_iff_add_injective
#check @or68_card_mul_le
#check @tilesWith_of_or68_card
#check @or68_card_of_tilesWith
#check @tilesWith_iff_or68_card
#check @or68_axisBox65_of_disjoint
#check @tilesWith_axisBox65_compl
#check @or68_prodBox68
#check @prodBox68_card
#check @tilesWith_prodBox68_compl
#check @sel65_prodBox68_zero
#check @sel65_prodBox68_one
#check @sel65_prodBox68_two
#check @sum_digit_lt68
#check @div_mod_eq68
#check @digitAt65_digitSum68
#check @digitAt65_digitSum_mem68
#check @digitAt65_digitSum_not_mem68
#check @first_differing_digit68
#check @first_differing_axisBox68
#check @eq_of_digitAt65_digitSum_eq68
#check @or68_tilesWith_lambda65_dBox65_slice68
#check @retained_physical_depths68
#check @retainedPos68_card
#check @mem_retainedPos68
#check @additive_hist_retained68
#check @foil_sel68
#check @foil_card68
#check @foil_nonempty68
#check @foil_cm68
#check @foil_not_block68
#check @foil_physical_depths68
#check @r1_universal_false68
#check @example68_foil
#check @example68_tiles
#check @example68_or
#check @example68_first_differing

#print axioms reflect68_mem_Icc
#print axioms reflect68_reflect68
#print axioms image_reflect68_image
#print axioms card_image_reflect68
#print axioms image_reflect68_sdiff
#print axioms not_isInitTermBlock68_24
#print axioms or68_iff_diff
#print axioms or68_iff_add_injective
#print axioms or68_card_mul_le
#print axioms tilesWith_of_or68_card
#print axioms or68_card_of_tilesWith
#print axioms tilesWith_iff_or68_card
#print axioms or68_axisBox65_of_disjoint
#print axioms tilesWith_axisBox65_compl
#print axioms or68_prodBox68
#print axioms prodBox68_card
#print axioms tilesWith_prodBox68_compl
#print axioms sel65_prodBox68_zero
#print axioms sel65_prodBox68_one
#print axioms sel65_prodBox68_two
#print axioms sum_digit_lt68
#print axioms div_mod_eq68
#print axioms digitAt65_digitSum68
#print axioms digitAt65_digitSum_mem68
#print axioms digitAt65_digitSum_not_mem68
#print axioms first_differing_digit68
#print axioms first_differing_axisBox68
#print axioms eq_of_digitAt65_digitSum_eq68
#print axioms or68_tilesWith_lambda65_dBox65_slice68
#print axioms retained_physical_depths68
#print axioms retainedPos68_card
#print axioms mem_retainedPos68
#print axioms additive_hist_retained68
#print axioms foil_sel68
#print axioms foil_card68
#print axioms foil_nonempty68
#print axioms foil_cm68
#print axioms foil_not_block68
#print axioms foil_physical_depths68
#print axioms r1_universal_false68
#print axioms example68_foil
#print axioms example68_tiles
#print axioms example68_or
#print axioms example68_first_differing

end PaqBRC.SquareBatch68A1
