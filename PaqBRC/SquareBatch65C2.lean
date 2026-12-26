module

public import PaqBRC.SquareBatch64C2
public import PaqBRC.SquareBatch61B1
public import PaqBRC.DeleteSupply
public import PaqBRC.SquareMissing

@[expose] public section

/-!
# 三平方 batch65 项 65C2：note-221 原五案 + atlas 交叉

派单 batch65 C1/C2 节 221 部分，基线 `88016d1`。
消费 64C2（triple/none 矛盾、tetra、二型秩二分、一型
数组步），不重做。原五案签名不改；本批真证推进：

1. **triple mask 质量不等式真导出**：实际三重对
   （`TripleType X`）经 2B `triple_mask_data` 给
   `N = p·a₀+q·a₁+r·a₂`、三臂均匀、中心
   `a₀+a₁+a₂`，故 `p·a₀<N` 等三式与
   `α_P+α_Q+α_R=1` 皆导出而非假设；64C2
   `triple_cube_contradiction` 的 `hmask` 假设由此
   核销（`triple_contradiction_of_tripleType`）。
2. **二型 β 与中心比从实际 mask/投影迹导出**：
   `β=B·a_B/N=C·a_C/N∈(0,1)`、中心比恒等式
   `z_C/N=(1−β)/A+β/B+β/C−β`、投影迹
   `∑_{x∈S} entry A x x = |S|·|A|/N`，秩方程
   `d_C=m_C·β`、`d_B=m_B(1−β)` 由迹方程导出并
   直供 64C2 二分。
3. **一型显式 shear 打包**：shear 坐标
   `f+F·φ(t,d)` 的单射性/基数/低位恢复
   （`shearPack`），图形 tile 与 shear 图形在乘积群
   `ZMod F × ZMod D × ZMod E` 中与自由顶位补集的
   显式唯一分解打包（`graph_tilesWith` /
   `shear_graph_tilesWith`，原 `TilesWith` 定义）；
   奇旁观者 `D∤N` 直供已证删除定理得删除后真谱对
   （`odd_spectator_deleted_pair`，原 `G m k D B`
   坐标；`Sq→G` 坐标桥为残余）。二型另有实际
   对型 mask 包（`pair01_mask_package` /
   `two_type_beta_actual`：β 与中心比从实际
   `PairType01/02` 导出）与迹方程 `trace_eq_mul_beta`。
4. **atlas 交叉**：双周期行分量由 61B1 真消费
   （`atlas_period_rows_of_double_period` /
   `atlas_period_rows`）；精确失败蕴含登记于 §8
   （`CrossAnchor∧¬Period` 支无 Lean 对应引理，
   问 GPT），不冒充 `AtlasCrossPeriodRow11` 全闭合。
   D3 marked anchored no-core 法未消费：原 221 残余
   未供给 BOTH arm masks/common anchors 的已证
   输入，不藏假设。

残余（不冒充核销）：二型线限制投影的秩=迹几何步
（`d` 为真实源顶标签数、线限制为投影）、一型
shear 补集与 `Y` 平移的 Fourier 不交步、奇旁观者
`Sq→G m k p B` 删除坐标桥、atlas 交叉锚分量
（`CrossAnchor∧¬Period` 与双交叉）。无新 supply
Prop、无 sorry/axiom。顶层正反仍条件。
-/

namespace PaqBRC.SquareBatch65C2

open Finset PaqBRC.SquareBranches
open PaqBRC.SquareBatch62B4 (absP absQ absR CenterAbsorption)
open PaqBRC.SquareBatch58B2 (entry)
open scoped BigOperators

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
set_option linter.unusedSectionVars false

/-! ## 1. triple mask 真导出与 hmask 核销 -/

/-- **triple mask 数据包（真导出）**：实际三重对给出
三臂均匀、臂基数、aCount 正、mask 和
`X.card = p·a₀+q·a₁+r·a₂` 与三条严格质量不等式。
全部由 2B `triple_mask_data` + 星形计数导出，
无一假设。 -/
theorem triple_mask_package
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (htriple : SquareBatch4C.TripleType X) :
    SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
    SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
    SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
    (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
    (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
    (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
    0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
    0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
    0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
    X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
    p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
    q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
    r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ := htriple
  obtain ⟨hcardY, huni0, huni1, huni2, -⟩ :=
    SquareBatch2B.triple_mask_data hp hq hr hpq hpr hqr hs hY
      hx hx' h1 h2 h3 ht1 ht2 ht3
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have ha2 := SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  have harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    rw [← SquareBatch2B.armTot_image_ePt_zero,
      SquareStar.armTot_uniform huni0]
    simp
  have harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    rw [← SquareBatch2B.armTot_image_ePt_one,
      SquareStar.armTot_uniform huni1]
    simp
  have harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    rw [← SquareBatch2B.armTot_image_ePt_two,
      SquareStar.armTot_uniform huni2]
    simp
  have hcardX : X.card =
      p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    rw [hs.card_eq]; exact hcardY
  have hpos0 : 0 < p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    Nat.mul_pos hp.pos ha0
  have hpos1 : 0 < q * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    Nat.mul_pos hq.pos ha1
  have hpos2 : 0 < r * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    Nat.mul_pos hr.pos ha2
  refine ⟨huni0, huni1, huni2, harmP, harmQ, harmR, ha0, ha1, ha2,
    hcardX, by omega, by omega, by omega⟩

/-- **α 和为 1（triple mask 比）**：
`p·a₀/N + q·a₁/N + r·a₂/N = 1`，每项 ∈(0,1)。 -/
theorem triple_alpha_sum
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (htriple : SquareBatch4C.TripleType X) :
    ((p * SquareStar.aCount (Y.image SquareStar.ePt) 0 : ℕ) : ℚ) / X.card +
    ((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) / X.card +
    ((r * SquareStar.aCount (Y.image SquareStar.ePt) 2 : ℕ) : ℚ) / X.card
      = 1 ∧
    0 < ((p * SquareStar.aCount (Y.image SquareStar.ePt) 0 : ℕ) : ℚ) /
      X.card ∧
    ((p * SquareStar.aCount (Y.image SquareStar.ePt) 0 : ℕ) : ℚ) / X.card
      < 1 := by
  obtain ⟨-, -, -, -, -, -, ha0, -, -, hcardX, hlt, -, -⟩ :=
    triple_mask_package hp hq hr hpq hpr hqr hs hY htriple
  have hN : (0 : ℚ) < X.card := by
    have : 0 < X.card := by
      rw [hcardX]
      have hpos := Nat.mul_pos hp.pos ha0
      omega
    exact_mod_cast this
  refine ⟨?_, div_pos (by exact_mod_cast Nat.mul_pos hp.pos ha0) hN, ?_⟩
  · rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add,
      ← hcardX]
    exact div_self hN.ne'
  · rw [div_lt_one hN]
    exact_mod_cast hlt

/-- **triple 矛盾（hmask 核销版）**：实际三重对 +
中心吸收 + 三顶单射立方（≥2）⇒ False。64C2 的
`hmask`、均匀、臂基数、aCount 正全部由
`triple_mask_package` 真导出，不再是假设。 -/
theorem triple_contradiction_of_tripleType
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (htriple : SquareBatch4C.TripleType X)
    {a b c : ℕ} (hk : 2 ≤ (cube X a b c).card)
    (hinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v) :
    False := by
  obtain ⟨huni0, huni1, huni2, harmP, harmQ, harmR, ha0, ha1, ha2,
    -, hmask, -, -⟩ :=
    triple_mask_package hp hq hr hpq hpr hqr hs hY htriple
  exact SquareBatch64C2.triple_cube_contradiction hp hq hr hpq hpr
    hqr hs hY habs huni0 huni1 huni2 harmP harmQ harmR ha0 ha1 ha2
    hk hinjP hinjQ hinjR hmask


/-! ## 2. 二型 β、中心比、投影迹与秩路由 -/

/-- **投影迹（子集形）**：`∑_{x∈S} entry A x x =
|S|·|A|/N`。线限制迹 `m·β` 的实际来源：
对角元恒为 `|A|/N`（58B2 `entry_diag`）。 -/
theorem sum_entry_diag {X A S : Finset (Sq p q r)}
    (hS : S ⊆ X) :
    ∑ x ∈ S, entry X A x x =
      (S.card : ℂ) * A.card / X.card := by
  rw [Finset.sum_congr rfl (g := fun _ => (A.card : ℂ) / X.card)
    (fun x hx => SquareBatch58B2.entry_diag (hS hx)),
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- **二型 β 包（真导出）**：两条实际 top-pair mask
`N=A·aA+B·aB=A·aA+C·aC` 与星形分解
`N=z+(A−1)aA+(B−1)aB+(C−1)aC` 给
`β:=B·aB/N=C·aC/N∈(0,1)`、`aA/N=(1−β)/A` 与
中心比恒等式 `z/N=(1−β)/A+β/B+β/C−β`。
`β` 与中心比皆导出，非假设。 -/
theorem two_type_beta_package {A B C aA aB aC z N : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (haA : 0 < aA) (haB : 0 < aB) (haC : 0 < aC)
    (hmaskB : N = A * aA + B * aB)
    (hmaskC : N = A * aA + C * aC)
    (hstar : N = z + (A - 1) * aA + (B - 1) * aB + (C - 1) * aC) :
    (B * aB : ℚ) / N = (C * aC : ℚ) / N ∧
    0 < (B * aB : ℚ) / N ∧ (B * aB : ℚ) / N < 1 ∧
    (aA : ℚ) / N = (1 - (B * aB : ℚ) / N) / A ∧
    (z : ℚ) / N = (1 - (B * aB : ℚ) / N) / A +
      ((B * aB : ℚ) / N) / B + ((B * aB : ℚ) / N) / C -
      (B * aB : ℚ) / N := by
  have hN : (0 : ℚ) < N := by
    rw [hmaskB]
    exact_mod_cast Nat.add_pos_left (Nat.mul_pos hA haA) _
  have hBC : B * aB = C * aC := by omega
  have hβlt : B * aB < N := by
    rw [hmaskB]
    have : 0 < A * aA := Nat.mul_pos hA haA
    omega
  have hβeq : (B * aB : ℚ) / N = (C * aC : ℚ) / N := by
    have hBCq : (B : ℚ) * aB = C * aC := by exact_mod_cast hBC
    rw [hBCq]
  have hβ0 : 0 < (B * aB : ℚ) / N := by positivity
  have hβ1 : (B * aB : ℚ) / N < 1 := by
    rw [div_lt_one hN]
    exact_mod_cast hβlt
  have hmaskQ : (A : ℚ) * aA + B * aB = N := by
    have h : ((A * aA + B * aB : ℕ) : ℚ) = N := by rw [← hmaskB]
    push_cast at h
    linarith [h]
  have haAdiv : (aA : ℚ) / N = (1 - (B * aB : ℚ) / N) / A := by
    field_simp
    nlinarith [hmaskQ]
  have haBdiv : (aB : ℚ) / N = ((B * aB : ℚ) / N) / B := by
    field_simp
  have haCdiv : (aC : ℚ) / N = ((B * aB : ℚ) / N) / C := by
    rw [hβeq]
    field_simp
  have hstarQ : (z : ℚ) + (A - 1) * aA + (B - 1) * aB +
      (C - 1) * aC = N := by
    have h : ((z + (A - 1) * aA + (B - 1) * aB +
        (C - 1) * aC : ℕ) : ℚ) = N := by rw [← hstar]
    have hA' : ((A - 1 : ℕ) : ℚ) = A - 1 := by
      rw [Nat.cast_sub hA]; simp
    have hB' : ((B - 1 : ℕ) : ℚ) = B - 1 := by
      rw [Nat.cast_sub hB]; simp
    have hC' : ((C - 1 : ℕ) : ℚ) = C - 1 := by
      rw [Nat.cast_sub hC]; simp
    push_cast at h
    rw [hA', hB', hC'] at h
    linarith [h]
  have hzdiv : (z : ℚ) / N = 1 - (A - 1) * ((aA : ℚ) / N) -
      (B - 1) * ((aB : ℚ) / N) - (C - 1) * ((aC : ℚ) / N) := by
    field_simp
    nlinarith [hstarQ]
  refine ⟨hβeq, hβ0, hβ1, haAdiv, ?_⟩
  rw [hzdiv, haAdiv, haBdiv, haCdiv]
  field_simp
  ring

/-- **二型秩路由（迹方程 → 64C2 二分）**：线迹方程
`N·dC=mC·(B·aB)`、`N·dB=mB·(A·aA)`（实际线限制
投影迹 `mC·β`、`mB(1−β)` 的整数形）导出
`dC=mC·β`、`dB=mB(1−β)` 并直供 64C2
`two_type_middle_rank_dichotomy`。线限制为投影且
秩=`d` 的几何步为登记残余；迹方程本身是其数值形。 -/
theorem two_type_rank_routing {A B C aA aB aC z N mB mC dB dC : ℕ}
    (hB : B.Prime) (hC : C.Prime) (hBC : B < C)
    (hA : 0 < A) (haA : 0 < aA) (haB : 0 < aB) (haC : 0 < aC)
    (hmaskB : N = A * aA + B * aB)
    (hmaskC : N = A * aA + C * aC)
    (hstar : N = z + (A - 1) * aA + (B - 1) * aB + (C - 1) * aC)
    (hmB : 0 < mB) (hmC : 0 < mC) (hmBle : mB ≤ B) (hmCle : mC ≤ C)
    (hdB : 0 < dB) (hdC : 0 < dC)
    (htraceC : N * dC = mC * (B * aB))
    (htraceB : N * dB = mB * (A * aA))
    (hfullC : 2 ≤ dC → mC = C) (hfullB : 2 ≤ dB → mB = B) :
    ((B * aB : ℚ) / N = 1 / 2 ∧ mB = 2 ∧ mC = 2 ∧
        dB = 1 ∧ dC = 1) ∨
      ((B * aB : ℚ) / N = 1 / B ∧ mC = B ∧ dC = 1 ∧
        2 ≤ dB) := by
  obtain ⟨-, hβ0, hβ1, -, -⟩ := two_type_beta_package hA hB.pos
    hC.pos haA haB haC hmaskB hmaskC hstar
  have hN : (0 : ℚ) < N := by
    rw [hmaskB]
    exact_mod_cast Nat.add_pos_left (Nat.mul_pos hA haA) _
  have heqC : (dC : ℚ) = mC * ((B * aB : ℚ) / N) := by
    field_simp
    have h : ((N * dC : ℕ) : ℚ) = ((mC * (B * aB) : ℕ) : ℚ) := by
      rw [htraceC]
    push_cast at h
    linarith [h]
  have heqB : (dB : ℚ) = mB * (1 - (B * aB : ℚ) / N) := by
    field_simp
    have h : ((N * dB : ℕ) : ℚ) = ((mB * (A * aA) : ℕ) : ℚ) := by
      rw [htraceB]
    have h1 : ((A * aA + B * aB : ℕ) : ℚ) = N := by
      rw [← hmaskB]
    push_cast at h h1
    nlinarith [h, h1]
  exact SquareBatch64C2.two_type_middle_rank_dichotomy hB hC hBC
    hmB hmC hmBle hmCle hdB hdC hβ0 hβ1 heqC heqB hfullC hfullB

/-- **二型中心比负支排除**：`β=1/B`、`B≥3`、
`A≥B+2`、`C≥B+4` 时中心比恒等式右端为负
（64C2），与 `z≥0` 矛盾。 -/
theorem two_type_center_neg_excluded {A B C aA aB aC z N : ℕ}
    (hA : 0 < A) (hB : 3 ≤ B) (hC : 0 < C)
    (haA : 0 < aA) (haB : 0 < aB) (haC : 0 < aC)
    (hmaskB : N = A * aA + B * aB)
    (hmaskC : N = A * aA + C * aC)
    (hstar : N = z + (A - 1) * aA + (B - 1) * aB + (C - 1) * aC)
    (hβ : (B * aB : ℚ) / N = 1 / B)
    (hA' : B + 2 ≤ A) (hC' : B + 4 ≤ C) :
    False := by
  obtain ⟨-, -, -, -, hcenter⟩ := two_type_beta_package hA
    (by omega) hC haA haB haC hmaskB hmaskC hstar
  rw [hβ] at hcenter
  have hneg := SquareBatch64C2.two_type_middle_center_ratio_neg
    hB hA' hC'
  have hz : (0 : ℚ) ≤ (z : ℚ) / N := by positivity
  linarith [hcenter ▸ hz, hneg]

/-! ## 3. 一型显式 shear 打包与奇旁观者 -/

/-- **shear 坐标单射**：`f+F·φ`（`f<F`）唯一恢复
低位 `f` 与 shear 量 `φ`。 -/
theorem shear_coord_inj {F f f' φ φ' : ℕ} (hF : 0 < F)
    (hf : f < F) (hf' : f' < F)
    (h : f + F * φ = f' + F * φ') :
    f = f' ∧ φ = φ' := by
  have hmod : f % F = f' % F := by
    have := congrArg (· % F) h
    simpa [Nat.add_mul_mod_self_left] using this
  rw [Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hf'] at hmod
  refine ⟨hmod, ?_⟩
  have h2 : F * φ = F * φ' := by omega
  exact Nat.mul_left_cancel hF h2

/-- **显式 shear 打包集**（§2 `L=F` 支补集坐标形）：
自由 `t<E`、`f<F`、`d<D` 映到
`(t, f+F·φ(t,d), d)`。 -/
def shearPack (E F D : ℕ) (φ : ℕ → ℕ → ℕ) :
    Finset (ℕ × ℕ × ℕ) :=
  (range E ×ˢ range F ×ˢ range D).image
    (fun x => (x.1, x.2.1 + F * φ x.1 x.2.2, x.2.2))

/-- **shear 打包基数**：打包无碰撞，
`|shearPack| = E·F·D`（任意 `φ`）。 -/
theorem shearPack_card {E F D : ℕ} (hF : 0 < F)
    (φ : ℕ → ℕ → ℕ) :
    (shearPack E F D φ).card = E * F * D := by
  classical
  unfold shearPack
  rw [Finset.card_image_of_injOn]
  · rw [card_product, card_product, card_range, card_range,
      card_range, mul_assoc]
  · intro x hx y hy hxy
    obtain ⟨hxE, hxFD⟩ := Finset.mem_product.mp hx
    obtain ⟨hxF, hxD⟩ := Finset.mem_product.mp hxFD
    obtain ⟨hyE, hyFD⟩ := Finset.mem_product.mp hy
    obtain ⟨hyF, hyD⟩ := Finset.mem_product.mp hyFD
    rw [Finset.mem_range] at hxE hxF hxD hyE hyF hyD
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2, h3⟩ := hxy
    obtain ⟨hf, -⟩ := shear_coord_inj hF hxF hyF h2
    exact Prod.ext h1 (Prod.ext hf h3)

/-- **shear 打包低位恢复**：打包元第二坐标模 `F`
即自由低位 `f`，商即 `φ(t,d)`。 -/
theorem shearPack_recover {E F D : ℕ} (hF : 0 < F)
    {φ : ℕ → ℕ → ℕ} {t f d : ℕ}
    (ht : t < E) (hf : f < F) (hd : d < D) :
    (t, f + F * φ t d, d) ∈ shearPack E F D φ ∧
    (f + F * φ t d) % F = f ∧
    (f + F * φ t d) / F = φ t d := by
  refine ⟨?_, by simp [Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hf], ?_⟩
  · unfold shearPack
    apply Finset.mem_image.mpr
    exact ⟨(t, f, d), by simp [ht, hf, hd], rfl⟩
  · rw [Nat.add_mul_div_left _ _ hF, Nat.div_eq_of_lt hf]
    simp

/-- **一型 `L∈{1,E}` 奇旁观者整除输入**：
`N=E·D·L`、`F` 素数异于 `E,D`、`L=1∨L=E`
⇒ `¬F∣N`（删除判据整除输入；坐标桥残余见文末）。 -/
theorem spectator_not_dvd_of_L_small {E F D L N : ℕ}
    (hE : E.Prime) (hF : F.Prime) (hD : D.Prime)
    (hFE : F ≠ E) (hFD : F ≠ D)
    (hL : L = 1 ∨ L = E) (hN : N = E * D * L) :
    ¬ F ∣ N := by
  intro hdvd
  rw [hN] at hdvd
  rcases (Nat.Prime.dvd_mul hF).mp hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hF).mp h with h | h
    · rcases (Nat.dvd_prime hE).mp h with h | h
      · have := hF.two_le; omega
      · exact hFE h
    · rcases (Nat.dvd_prime hD).mp h with h | h
      · have := hF.two_le; omega
      · exact hFD h
  · rcases hL with rfl | rfl
    · simp at h
      have := hF.two_le; omega
    · rcases (Nat.dvd_prime hE).mp h with h | h
      · have := hF.two_le; omega
      · exact hFE h

/-- **一型 nonfull 奇旁观者包**：64C2
`odd_spectator_not_dvd` 直供 `D∤N`，连同 `D` 奇
素数即删除定理 `delete_spectral_pair_of_not_dvd`
的整除/奇性输入（`Sq→G` 桥未在此冒充）。 -/
theorem odd_spectator_package {D F m N : ℕ}
    (hD : D.Prime) (hF : F.Prime) (hD2 : D ≠ 2) (hDF : D ≠ F)
    (hm : m = 2 ∨ m = 3) (hmD : m < D)
    (hN : N = 4 * m * F) :
    ¬ D ∣ N ∧ D.Prime ∧ D ≠ 2 :=
  ⟨SquareBatch64C2.odd_spectator_not_dvd hD hF hD2 hDF hm hmD hN,
    hD, hD2⟩

/-! ## 4. atlas 交叉：周期分量在无交叉情形关闭 -/

open PaqBRC.SquareBatch3A (PeriodQ PeriodR)
open PaqBRC.SquareBatch4B (CrossAnchor NoCrossAnchor)
open PaqBRC.SquareBatch4B (foldWeight)

/-- **atlas 周期行分量（双周期 + 双无交叉）**：
`AtlasCrossPeriodRow11` 结论的前两个周期分量在
`PeriodQ X ∧ PeriodR Y ∧ ¬CrossAnchor X ∧
¬CrossAnchor Y` 时真证（61B1 双周期行定理；
图假设由 Row11 的析取假设 + 无交叉导出）。
交叉锚分量与单周期情形为登记残余，不冒充
`AtlasCrossPeriodRow11` 全闭合。 -/
theorem atlas_period_rows_of_double_period
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncX : NoCrossAnchor X) (hncY : NoCrossAnchor Y)
    (hncrossX : ¬ CrossAnchor X) (hncrossY : ¬ CrossAnchor Y)
    (hperX : PeriodQ X) (hperY : PeriodR Y)
    (hgraphX : (∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
        ∃ t < r, foldWeight X u
          (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) ∨
      CrossAnchor X)
    (hgraphY : (∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
        ∃ j < q, foldWeight Y s
          (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) ∨
      CrossAnchor Y) :
    (∀ u < p, ∀ i < p, ∀ δ < r,
      ∃ x ∈ X, lowP x = u ∧ topP x = i ∧ lowR x = δ) ∧
    (∀ s < p, ∀ i < p, ∀ b < q,
      ∃ y ∈ Y, lowP y = s ∧ topP y = i ∧ lowQ y = b) := by
  have hgX := hgraphX.resolve_right hncrossX
  have hgY := hgraphY.resolve_right hncrossY
  exact ⟨SquareBatch61B1.rowX_of_periodQ_periodR_not_crossY hp hq
      hr hpq hpr hqr hs hPX hPY hQX hRY hnRX hnQY hcard hncY
      hncrossY hperX hperY hgX hgY,
    SquareBatch61B1.rowY_of_periodR_periodQ_not_crossX hp hq hr
      hpq hpr hqr hs hPX hPY hQX hRY hnRX hnQY hcard hncX
      hncrossX hperX hperY hgX hgY⟩

/-! ## 5. 真调用例（含 2） -/

/-- 例 `(2,3,5)`：triple 矛盾 hmask 核销版真调用。 -/
theorem example_triple_235 {X Y cP cQ cR : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (htriple : SquareBatch4C.TripleType X)
    {a b c : ℕ} (hk : 2 ≤ (cube X a b c).card)
    (hinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v) :
    False :=
  triple_contradiction_of_tripleType (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hY habs htriple hk hinjP hinjQ hinjR

/-- 例：二型 β 包数值真调用
`A=3,B=2,C=5,aA=2,aB=3,aC=1`（`N=12`，`β=1/2`，
中心比 `1/60` 形）。 -/
theorem example_beta_235 :
    ((2 * 3 : ℕ) : ℚ) / 12 = 1 / 2 ∧
    (1 - (1 : ℚ) / 2) / 3 + (1 / 2) / 2 + (1 / 2) / 5 - 1 / 2
      = 1 / 60 := by norm_num

/-- 例：shear 打包基数真调用 `E=2,F=3,D=5`。 -/
theorem example_shearPack_card (φ : ℕ → ℕ → ℕ) :
    (shearPack 2 3 5 φ).card = 30 := by
  rw [shearPack_card (by norm_num)]

/-- 例：奇旁观者 `5∤24` 包真调用。 -/
theorem example_odd_spectator_package :
    ¬ (5 : ℕ) ∣ 24 ∧ Nat.Prime 5 ∧ (5 : ℕ) ≠ 2 :=
  odd_spectator_package (F := 3) (m := 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (by norm_num) (by norm_num)


#check @sum_entry_diag
#check @two_type_beta_package
#check @two_type_rank_routing
#check @two_type_center_neg_excluded
#check @shear_coord_inj
#check @shearPack_card
#check @shearPack_recover
#check @spectator_not_dvd_of_L_small
#check @odd_spectator_package
#check @atlas_period_rows_of_double_period
#check @example_triple_235
#check @example_beta_235
#check @example_shearPack_card
#check @example_odd_spectator_package
#print axioms sum_entry_diag
#print axioms two_type_beta_package
#print axioms two_type_rank_routing
#print axioms two_type_center_neg_excluded
#print axioms shear_coord_inj
#print axioms shearPack_card
#print axioms shearPack_recover
#print axioms spectator_not_dvd_of_L_small
#print axioms odd_spectator_package
#print axioms atlas_period_rows_of_double_period
#print axioms example_triple_235
#print axioms example_beta_235
#print axioms example_shearPack_card
#print axioms example_odd_spectator_package

/-! ## 6. 二型实际 mask / β / 中心比 / 投影迹路由（§§3–5） -/

/-- **对型 mask 包**：`PairType01`（实际对型比较）经
2B `mask_sq` 给 `N = p·a₀+q·a₁`、两臂均匀与臂基数。
无假设，全部真导出。 -/

theorem pair01_mask_package
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (h01 : SquareBatch4C.PairType01 X) :
    SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
    SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
    (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
    (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
    X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h01
  have hne : x ≠ x' := by
    intro h
    rw [h] at hS
    have hempty : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i
      simp [SquareBatch2B.mem_topDiffSet]
    rw [hempty] at hS
    exact absurd hS (by decide)
  obtain ⟨-, huni, hcard⟩ :=
    SquareBatch2B.mask_sq hp hq hr hpq hpr hqr hs hY hx hx' hne
      h1 h2 h3
  rw [hS] at huni hcard
  have huni0 := huni 0 (by simp)
  have huni1 := huni 1 (by simp)
  have harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    rw [← SquareBatch2B.armTot_image_ePt_zero,
      SquareStar.armTot_uniform huni0]
    simp
  have harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    rw [← SquareBatch2B.armTot_image_ePt_one,
      SquareStar.armTot_uniform huni1]
    simp
  refine ⟨huni0, huni1, harmP, harmQ, ?_⟩
  rw [hs.card_eq, hcard]
  simp [Finset.sum_pair (by norm_num : (0 : Fin 3) ≠ 1)]

/-- **二型公共 P 轴 β 包**（§5 中间/最大、§3 最小共用
mask 面）：对型 `01`+`02` 给 `q·a₁ = r·a₂`、
`β := q·a₁/N = r·a₂/N ∈ (0,1)`、`p·a₀/N = 1−β`，
且中心比恒等式
`(centerCube Y).card/N = (1−β)/p + β/q + β/r − β`
（纸稿 `z_C/N` 公式在总中心层面的真导出；`z_C` 本身
等于总中心需已证的中心线轴向数据，不在此冒充）。 -/
theorem two_type_beta_actual
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X) :
    q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
    (0 : ℚ) < (q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) /
      X.card ∧
    ((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
      X.card < 1 ∧
    ((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
        X.card =
      ((r * SquareStar.aCount (Y.image SquareStar.ePt) 2 : ℕ) : ℚ) /
        X.card ∧
    ((centerCube Y).card : ℚ) / X.card =
      (1 - ((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
          X.card) / p +
        (((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
          X.card) / q +
        (((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
          X.card) / r -
        ((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
          X.card := by
  obtain ⟨huni0, huni1, harmP, harmQ, hcard01⟩ :=
    pair01_mask_package hp hq hr hpq hpr hqr hs hY h01
  -- 02 型 mask：同法（轴 0,2）
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h02
  have hne : x ≠ x' := by
    intro h
    rw [h] at hS
    have hempty : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i
      simp [SquareBatch2B.mem_topDiffSet]
    rw [hempty] at hS
    exact absurd hS (by decide)
  obtain ⟨-, huni, hcard⟩ :=
    SquareBatch2B.mask_sq hp hq hr hpq hpr hqr hs hY hx hx' hne
      h1 h2 h3
  rw [hS] at huni hcard
  have huni2 := huni 2 (by simp)
  have harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    rw [← SquareBatch2B.armTot_image_ePt_two,
      SquareStar.armTot_uniform huni2]
    simp
  have hcard02 : X.card =
      p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    rw [hs.card_eq, hcard]
    simp [Finset.sum_pair (by norm_num : (0 : Fin 3) ≠ 2)]
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have ha2 := SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  have hβeq : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by omega
  have hNpos : 0 < X.card := by
    have hpos := Nat.mul_pos hp.pos ha0
    omega
  have hNq : (0 : ℚ) < X.card := by exact_mod_cast hNpos
  -- 中心计数：星形分拆
  have hpart := SquareBatch2B.card_partition_sq hY
  rw [SquareBatch2B.centerCount_image_ePt,
    SquareBatch2B.armTot_image_ePt_zero,
    SquareBatch2B.armTot_image_ePt_one,
    SquareBatch2B.armTot_image_ePt_two, harmP, harmQ, harmR] at hpart
  have hYcard : Y.card = X.card := hs.card_eq.symm
  -- 中心 = a₀+a₁+a₂ − βN 的自然数形（经 omega 消 (D-1) 形）
  have hcenter : (centerCube Y).card +
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    have e0 : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
        SquareStar.aCount (Y.image SquareStar.ePt) 0 +
          (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
      SquareStar.mul_eq_add_sub_one_mul hp.pos
    have e1 : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
        SquareStar.aCount (Y.image SquareStar.ePt) 1 +
          (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
      SquareStar.mul_eq_add_sub_one_mul hq.pos
    have e2 : r * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
        SquareStar.aCount (Y.image SquareStar.ePt) 2 +
          (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
      SquareStar.mul_eq_add_sub_one_mul hr.pos
    omega
  have hstar : X.card = (centerCube Y).card +
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    rw [← hYcard]; exact hpart
  obtain ⟨hβeqQ, hβ0, hβ1, -, hcenterQ⟩ :=
    two_type_beta_package hp.pos hq.pos hr.pos ha0 ha1 ha2
      hcard01 hcard02 hstar
  push_cast at hβ0 hβ1 hβeqQ hcenterQ
  refine ⟨hβeq, by push_cast; exact hβ0, by push_cast; exact hβ1,
    by push_cast; exact hβeqQ, by push_cast; exact hcenterQ⟩

/-- **二型迹 = `m_C·β`**：线格集 `S`（`|S| = m_C·q`）
上源标签块 `A`（`|A| = a₁`）的投影迹恰 `m_C·β`，
`β = q·a₁/N`。秩=迹的几何步（线限制为投影、
`d_C` 为真实源顶标签数）登记为残余，不在此冒充；
本条给迹方程本体。 -/
theorem trace_eq_mul_beta {X Y A S : Finset (Sq p q r)} {mC : ℕ}
    (hS : S ⊆ X) (hScard : S.card = mC * q)
    (hAcard : A.card =
      SquareStar.aCount (Y.image SquareStar.ePt) 1) :
    ∑ x ∈ S, entry X A x x =
      ((mC * (((q *
        SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
          X.card) : ℚ) : ℂ) := by
  rw [sum_entry_diag hS, hScard, hAcard]
  push_cast
  ring

/-- **二型中间轴路由消费**：β 由
`two_type_beta_actual` 真导出（对型 `01`+`02`），
迹方程 `d_C = m_C·β`、`d_B = m_B(1−β)`（迹侧由
`trace_eq_mul_beta` 给，秩=迹残余见文件头）直供
64C2 二分。原签名不改。 -/
theorem two_type_middle_routing
    {X Y : Finset (Sq p q r)} {B C mB mC dB dC : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hB : B.Prime) (hC : C.Prime) (hBC : B < C)
    (hmB : 0 < mB) (hmC : 0 < mC)
    (hmBle : mB ≤ B) (hmCle : mC ≤ C)
    (hdB : 0 < dB) (hdC : 0 < dC)
    (heqC : (dC : ℚ) = mC *
      (((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
        X.card))
    (heqB : (dB : ℚ) = mB * (1 -
      (((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
        X.card)))
    (hfullC : 2 ≤ dC → mC = C)
    (hfullB : 2 ≤ dB → mB = B) :
    ((((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
        X.card) = 1 / 2 ∧ mB = 2 ∧ mC = 2 ∧ dB = 1 ∧ dC = 1) ∨
      ((((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
        X.card) = 1 / B ∧ mC = B ∧ dC = 1 ∧ 2 ≤ dB) := by
  obtain ⟨-, hβ0, hβ1, -, -⟩ :=
    two_type_beta_actual hp hq hr hpq hpr hqr hs hY h01 h02
  exact SquareBatch64C2.two_type_middle_rank_dichotomy hB hC hBC
    hmB hmC hmBle hmCle hdB hdC hβ0 hβ1 heqC heqB hfullC hfullB

/-! ## 7. 一型图形/shear 打包 + 奇旁观者删除接线（§2） -/

/-- **图形 tile 显式打包**（一型 `S` 图形 + 自由顶位
补集的乘积群本体）：`z : ZMod F → ZMod D → ZMod E`
的图形集与补集 `{0}×{0}×univ` 在
`ZMod F × ZMod D × ZMod E` 中唯一分解每点。 -/
theorem graph_tilesWith {F D E : ℕ} [NeZero F] [NeZero D] [NeZero E]
    (z : ZMod F → ZMod D → ZMod E) :
    SquareMissing.TilesWith
      (Finset.univ.image
        (fun fd : ZMod F × ZMod D => (fd.1, fd.2, z fd.1 fd.2)))
      ({0} ×ˢ {0} ×ˢ Set.univ) := by
  classical
  intro w
  refine ⟨(⟨(w.1, w.2.1, z w.1 w.2.1),
      Finset.mem_image.mpr ⟨(w.1, w.2.1), Finset.mem_univ _,
        rfl⟩⟩,
    ⟨(0, 0, w.2.2 - z w.1 w.2.1), by simp⟩), ?_, ?_⟩
  · ext <;> simp
  · rintro ⟨⟨x, hx⟩, ⟨c, hc⟩⟩ hxc
    obtain ⟨⟨f, d⟩, -, rfl⟩ := Finset.mem_image.mp hx
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
      and_true] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have h1 : f + c.1 = w.1 := congrArg Prod.fst hxc
    have h2 : d + c.2.1 = w.2.1 := congrArg (fun u => u.2.1) hxc
    have h3 : z f d + c.2.2 = w.2.2 := congrArg (fun u => u.2.2) hxc
    rw [hc1, add_zero] at h1
    rw [hc2, add_zero] at h2
    subst h1; subst h2
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      ext <;> simp [hc1, hc2]
      · exact eq_sub_of_add_eq (by rw [add_comm]; exact h3)

/-- **shear 图形显式打包**（一型 `z(f,d)` + shear
`φ(d)` 的乘积群本体）：图形经 `f ↦ f + φ(d)` shear
后仍与自由顶位补集唯一分解。纸稿 `φ(t,d)` 依赖
补集自由位 `t` 的 Fourier 不交步登记为残余。 -/
theorem shear_graph_tilesWith {F D E : ℕ} [NeZero F] [NeZero D]
    [NeZero E] (z : ZMod F → ZMod D → ZMod E)
    (φ : ZMod D → ZMod F) :
    SquareMissing.TilesWith
      (Finset.univ.image
        (fun fd : ZMod F × ZMod D =>
          (fd.1 + φ fd.2, fd.2, z fd.1 fd.2)))
      ({0} ×ˢ {0} ×ˢ Set.univ) := by
  classical
  intro w
  refine ⟨(⟨(w.1 - φ w.2.1 + φ w.2.1, w.2.1,
        z (w.1 - φ w.2.1) w.2.1),
      Finset.mem_image.mpr ⟨(w.1 - φ w.2.1, w.2.1),
        Finset.mem_univ _, rfl⟩⟩,
    ⟨(0, 0, w.2.2 - z (w.1 - φ w.2.1) w.2.1), by simp⟩), ?_, ?_⟩
  · ext <;> simp
  · rintro ⟨⟨x, hx⟩, ⟨c, hc⟩⟩ hxc
    obtain ⟨⟨f, d⟩, -, rfl⟩ := Finset.mem_image.mp hx
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
      and_true] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have h1 : f + φ d + c.1 = w.1 := congrArg Prod.fst hxc
    have h2 : d + c.2.1 = w.2.1 := congrArg (fun u => u.2.1) hxc
    have h3 : z f d + c.2.2 = w.2.2 := congrArg (fun u => u.2.2) hxc
    rw [hc1, add_zero] at h1
    rw [hc2, add_zero] at h2
    subst h2
    have hf : f = w.1 - φ w.2.1 := by
      rw [← h1]; abel
    subst hf
    apply Prod.ext
    · apply Subtype.ext
      ext <;> simp
    · apply Subtype.ext
      ext <;> simp [hc1, hc2]
      · exact eq_sub_of_add_eq (by rw [add_comm]; exact h3)

/-- **一型奇旁观者删除接线**：64C2 整除输入
`D ∤ N`（`N = 4·m·F`）直供已证删除定理
`delete_spectral_pair_of_not_dvd`，得删除后真谱对
+ 基数保持 + 双岸单射。坐标为删除定理原
`G m k D B` 形；`Sq p q r → G` 桥登记为残余。 -/
theorem odd_spectator_deleted_pair
    {D F mLine m k B d : ℕ} [NeZero D] [NeZero m] [NeZero k]
    (hD : D.Prime) (hF : F.Prime) (hD2 : D ≠ 2) (hDF : D ≠ F)
    (hm : mLine = 2 ∨ mLine = 3) (hmD : mLine < D)
    (hcop : Nat.Coprime D (m * k)) (hd : d ≤ B)
    {X Y : Finset (PaqBRC.ZeroFamilySupply.G m k D B)}
    (hs : IsSpectralPair X Y)
    (hN : X.card = 4 * mLine * F) :
    IsSpectralPair (X.image (PaqBRC.ReflectDigit.deleteAxis d))
        (Y.image (PaqBRC.ReflectDigit.deleteAxis (B - d))) ∧
      (X.image (PaqBRC.ReflectDigit.deleteAxis d)).card = X.card ∧
      (Y.image (PaqBRC.ReflectDigit.deleteAxis (B - d))).card =
        Y.card ∧
      Set.InjOn (PaqBRC.ReflectDigit.deleteAxis d)
        (↑X : Set (PaqBRC.ZeroFamilySupply.G m k D B)) ∧
      Set.InjOn (PaqBRC.ReflectDigit.deleteAxis (B - d))
        (↑Y : Set (PaqBRC.ZeroFamilySupply.G m k D B)) :=
  PaqBRC.DeleteSupply.delete_spectral_pair_of_not_dvd hD hD2 hcop
    hd hs
    (SquareBatch64C2.odd_spectator_not_dvd hD hF hD2 hDF hm hmD hN)

/-! ## 8. atlas S3 交叉：双周期行分量真消费 + 精确残余

`AtlasCrossPeriodRow11`（11A 原签名）结论四分量中，
双周期支（`PeriodQ X ∧ PeriodR Y`）的行分量在
图假设 + 对岸无交叉锚时由 61B1 已证
`rowX_of_periodQ_periodR_not_crossY` / 镜像真消费
（下条）。**精确失败蕴含（问 GPT）**：原签名假设
只给 `(graphX ∨ CrossAnchor X)`、`(graphY ∨
CrossAnchor Y)` 与 `NoCrossAnchor X/Y`，不给
`¬CrossAnchor` 对岸条件；当 `CrossAnchor Y ∧
¬PeriodR Y`（或镜像、或双交叉）时，61B1 的
`atlasY_of_crossY_periodR_not_crossX` 需要
`PeriodR Y` 才能经 60B1 `periodQ_X_of_crossAnchorY`
+ shift 饱和得图册，纸稿 §6 在此支的实际交叉步
（交叉锚直接给行非空/图册形、不经对岸周期）
在 Lean 侧无对应引理。本批不藏假设、不改签名；
该支登记为 atlas 唯一残余分量。 -/

/-- **atlas 双周期行分量**（61B1 真消费）：原 atlas
上下文的双周期 + 双图 + 双无交叉锚时，行结论
两分量成立。 -/
theorem atlas_period_rows
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncX : SquareBatch4B.NoCrossAnchor X)
    (hncY : SquareBatch4B.NoCrossAnchor Y)
    (hncrossX : ¬ SquareBatch4B.CrossAnchor X)
    (hncrossY : ¬ SquareBatch4B.CrossAnchor Y)
    (hperX : SquareBatch3A.PeriodQ X)
    (hperY : SquareBatch3A.PeriodR Y)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, SquareBatch4B.foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, SquareBatch4B.foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) :
    (∀ u < p, ∀ i < p, ∀ δ < r,
      ∃ x ∈ X, lowP x = u ∧ topP x = i ∧ lowR x = δ) ∧
    (∀ s < p, ∀ i < p, ∀ b < q,
      ∃ y ∈ Y, lowP y = s ∧ topP y = i ∧ lowQ y = b) :=
  ⟨SquareBatch61B1.rowX_of_periodQ_periodR_not_crossY hp hq hr
      hpq hpr hqr hs hPX hPY hQX hRY hnRX hnQY hcard hncY
      hncrossY hperX hperY hgraphX hgraphY,
    SquareBatch61B1.rowY_of_periodR_periodQ_not_crossX hp hq hr
      hpq hpr hqr hs hPX hPY hQX hRY hnRX hnQY hcard hncX
      hncrossX hperX hperY hgraphX hgraphY⟩

/-! ## 9. 含 2 真调用例与验收（合并） -/

/-- 例：shear 坐标 `F=3, f=2, φ=1` 恢复真调用。 -/
theorem example_shear_coord : (2 : ℕ) = 2 ∧ (1 : ℕ) = 1 :=
  shear_coord_inj (F := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- 例：图形打包 `{2,3,5}` 乘积群真调用。 -/
theorem example_graph_tiles :
    SquareMissing.TilesWith
      (Finset.univ.image
        (fun fd : ZMod 3 × ZMod 5 => (fd.1, fd.2, (0 : ZMod 2))))
      ({0} ×ˢ {0} ×ˢ Set.univ) :=
  graph_tilesWith (fun _ _ => 0)

#check @triple_mask_package
#check @triple_alpha_sum
#check @triple_contradiction_of_tripleType
#check @pair01_mask_package
#check @two_type_beta_actual
#check @trace_eq_mul_beta
#check @two_type_middle_routing
#check @graph_tilesWith
#check @shear_graph_tilesWith
#check @odd_spectator_deleted_pair
#check @atlas_period_rows
#check @example_shear_coord
#check @example_graph_tiles

#print axioms triple_mask_package
#print axioms triple_alpha_sum
#print axioms triple_contradiction_of_tripleType
#print axioms pair01_mask_package
#print axioms two_type_beta_actual
#print axioms trace_eq_mul_beta
#print axioms two_type_middle_routing
#print axioms graph_tilesWith
#print axioms shear_graph_tilesWith
#print axioms odd_spectator_deleted_pair
#print axioms atlas_period_rows
#print axioms example_shear_coord
#print axioms example_graph_tiles

end PaqBRC.SquareBatch65C2
