module

public import PaqBRC.SquareBatch75B6
public import PaqBRC.SquareBatch60A2

@[expose] public section

/-!
# 三平方 batch76 线 B2：note-221 §2 One 后半

目标与 B1 合起来闭合 `SquareBatch11C.OneType221Core11`
（§2 一型，结论 `TilesG X ∧ TilesG Y`）。B1 负责前半：
轴置换对齐 `hcase/hstruct`、`Q_E` 投影臂标签限制到真
`D` 线、Chebotarev prime Fourier minor 秩
`= min(m_λ, d_s)`、迹 `m_λ·E·a_E/N` → 公共线长 `m`
与源标签数。本文件负责后半，B1 结果以**显式定理假设**
（接口登记，见文末）消费，不藏进新 supply Prop：

1. **selector/trace 可复用部**（§1）：迹方程
   `m_λ·α = d`（`α = E·a_E/N ∈ (0,1)`）⇒ 所有线长
   相等、`0 < d < m`；`d ≥ 2 ⇒ m = D` 的 selector
   推论 `m < D ⇒ d = 1`；H 基饱和计数（每槽 `≤ L`、
   总和 `= d·L` ⇒ 每槽恰 `L`）；系数关系
   `(m-1)·N = m·(F·a_F)`（`d = 1` 迹 + mask）。
2. **`S` 二素数 CM tile 图形部**（§2）：`S ⊆ ZMod E ×
   ZMod F` 第二投影双射 ⇒ 真 `TilesWith`；`L = F` +
   第二投影单射 ⇒ 图形识别 `u = e(f)` + tile；乘积
   lift（full 支 `S × C_D` 支撑 + 补集 `T × {0}`，
   carry 唯一分解本体）。
3. **nonfull 矩阵 `QMQ` 源**（§3）：raw 形
   `c·M_ij - c' = -(1/m)(δ_ij - 1/E)`（`c = F·a_F/N
   = (m-1)/m`，`c' = a_F/N`）⇒ 75B6 入口形
   `(m-1)(QMQ)_ij = -(δ_ij - 1/E)` 展开式，真接
   `nonfull_qmq_E_ge_three_impossible` /
   `nonfull_qmq_E_eq_two`；`m ≥ E` 行计数本体；
   additive 表无满列 ⇒ 满行并集 ⇒ 基数被 `F` 整除
   （full `E` 线迫出本体）。
4. **real spectator deletion + carry**（§4）：`L` 偶
   （pure `E` 顶）⇒ `L = 2F`，接 65C2 删除定理得
   删除后真谱对包（`G` 坐标，`Sq → G` 桥登记接口）。
5. **full 支 graph product + Y Fourier shear**（§5）：
   `φ(t,d)` 依赖自由位的 shear 图形真 tile；shear
   坐标单射（`E ≤ F` 时 `t ↦ (t.val : ZMod F)`）；
   素数根真子集和非零（Fourier 避零本体，接 60A2
   系数全等）。

未闭合：`OneType221Core11` 本体（待 B1 前半 + 集成
接线）。最小卡点/接口见文末登记。无新 supply Prop、
无 sorry、不改历史定义。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch76B2

open Finset

/-! ## §1 selector/trace 可复用部 -/

/-- **公共线长（迹方程本体）**：每条真 `D` 线迹
`m_λ·α = d`（`α > 0`）⇒ 所有线长相等。B1 的
Fourier minor 秩步供给迹方程，本条只做迹代数。 -/
theorem common_line_length_of_trace {ι : Type*} {m : ι → ℕ}
    {α : ℚ} {d : ℕ} (hα : 0 < α)
    (h : ∀ lam, (m lam : ℚ) * α = d) (lam mu : ι) :
    m lam = m mu := by
  have h1 : (m lam : ℚ) = m mu := by
    apply mul_right_cancel₀ (ne_of_gt hα)
    rw [h lam, h mu]
  exact_mod_cast h1

/-- **迹严格介于**：`0 < α < 1`、`m > 0`、`m·α = d`
⇒ `0 < d < m`（纸稿迹严格介于 `0, m_λ`）。 -/
theorem trace_strict_between {m d : ℕ} {α : ℚ}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m)
    (h : (m : ℚ) * α = d) : 0 < d ∧ d < m := by
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  constructor
  · have : (0 : ℚ) < d := by rw [← h]; positivity
    exact_mod_cast this
  · have hlt : (d : ℚ) < m := by
      rw [← h]
      have := mul_lt_mul_of_pos_left hα1 hmQ
      simpa using this
    exact_mod_cast hlt

/-- **selector 推论**：源标签数 `d ≥ 1`、`d ≥ 2 ⇒
m = D`（prime 线正交，B1 供给）时 `m < D ⇒ d = 1`
（nonfull 支每源恰一 `D` 顶标签）。 -/
theorem selector_d_eq_one_of_lt {d m D : ℕ} (hd : 0 < d)
    (hm : m < D) (hfull : 2 ≤ d → m = D) : d = 1 := by
  by_contra hne
  have h2 : 2 ≤ d := by omega
  rw [hfull h2] at hm
  exact lt_irrefl _ hm

/-- **H 基饱和计数**：`d` 个槽每槽计数 `≤ L`、总和
恰 `d·L` ⇒ 每槽恰 `L`（纸稿 `a_E = L·d_s`、每
`τ` 槽 `≤ L` ⇒ 饱和真 H 基的计数本体）。 -/
theorem slot_saturation {ι : Type*} [Fintype ι]
    {count : ι → ℕ} {L : ℕ}
    (hle : ∀ i, count i ≤ L)
    (hsum : ∑ i, count i = Fintype.card ι * L) :
    ∀ i, count i = L := by
  intro i
  by_contra hne
  have hlt : count i < L := lt_of_le_of_ne (hle i) hne
  have hsum_lt : ∑ j, count j < ∑ _j : ι, L :=
    Finset.sum_lt_sum (fun j _ => hle j)
      ⟨i, Finset.mem_univ i, hlt⟩
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_lt
  omega

/-- **`α = E·a_E/N ∈ (0,1)`**：mask
`N = E·a_E + F·a_F`、各量正 ⇒ `α` 严格介于。 -/
theorem alpha_mem_Ioo {E F aE aF N : ℕ}
    (hE : 0 < E) (hF : 0 < F) (haE : 0 < aE) (haF : 0 < aF)
    (hN : N = E * aE + F * aF) :
    0 < ((E * aE : ℕ) : ℚ) / N ∧ ((E * aE : ℕ) : ℚ) / N < 1 := by
  have hNpos : 0 < N := by rw [hN]; positivity
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hNpos
  constructor
  · positivity
  · rw [div_lt_one hNQ]
    have hlt : E * aE < N := by
      rw [hN]
      have : 0 < F * aF := Nat.mul_pos hF haF
      omega
    exact_mod_cast hlt

/-- **nonfull 系数关系**：`d = 1` 迹 `m·(E·a_E) = N`
+ mask `N = E·a_E + F·a_F` + `m ≥ 1` ⇒
`(m-1)·N = m·(F·a_F)`，即 `F·a_F/N = (m-1)/m`
（`QMQ` 源系数本体，§3 消费）。 -/
theorem coeff_relation {E F aE aF N m : ℕ} (hm : 1 ≤ m)
    (htrace : m * (E * aE) = N)
    (hmask : N = E * aE + F * aF) :
    (m - 1) * N = m * (F * aF) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
    ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith [htrace, hmask]

/-- **系数有理形**：`(m-1)·N = m·(F·a_F)`、`m,N > 0`
⇒ `(F·a_F : ℚ)/N = (m-1)/m`。 -/
theorem coeff_rat {F aF N m : ℕ} (hm : 0 < m) (hN : 0 < N)
    (h : (m - 1) * N = m * (F * aF)) :
    ((F * aF : ℕ) : ℚ) / N = ((m : ℚ) - 1) / m := by
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [div_eq_div_iff hNQ hmQ]
  have h' : ((m - 1 : ℕ) : ℚ) * N = m * (F * aF) := by
    exact_mod_cast h
  have hm1 : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
    push_cast [Nat.cast_sub hm]
    ring
  rw [hm1] at h'
  push_cast
  linarith [h']

/-! ## §2 `S` 二素数 CM tile 图形部 -/

/-- **`S` 图形 tile（第二投影双射）**：`S ⊆ ZMod E ×
ZMod F` 的 `F` 投影双射（`L = F` 图形 `u = e(f)` 的
投影形态）⇒ `S` 以 `univ ×ˢ {0}` 为补集真 tile。
原 `SquareMissing.TilesWith` 定义。 -/
theorem s_graph_tilesWith {E F : ℕ} [NeZero E] [NeZero F]
    {S : Finset (ZMod E × ZMod F)}
    (h : Function.Bijective (fun x : S => x.val.2)) :
    SquareMissing.TilesWith S (Set.univ ×ˢ {0}) := by
  intro z
  obtain ⟨x, hx⟩ := h.surjective z.2
  refine ⟨(x, ⟨(z.1 - x.val.1, 0), by simp⟩), ?_, ?_⟩
  · ext <;> simp [hx]
  · rintro ⟨y, t⟩ ht
    have ht2 : t.val.2 = 0 := by
      have := t.property.2
      simpa using this
    have hy2 : y.val.2 = z.2 := by
      have h2 := congrArg Prod.snd ht
      simpa [ht2] using h2
    have hyx : y = x := h.injective (by simp [hy2, hx])
    have ht1 : t.val.1 = z.1 - x.val.1 := by
      have h1 := congrArg Prod.fst ht
      simp only [Prod.fst_add] at h1
      rw [hyx] at h1
      exact eq_sub_of_add_eq (by rw [add_comm]; exact h1)
    exact Prod.ext hyx (Subtype.ext (Prod.ext ht1 ht2))

/-- **`L = F` 图形识别 + tile**：`|S| = F` 且 `F`
投影在 `S` 上单射 ⇒ 投影双射、`S` 是函数
`e : ZMod F → ZMod E` 的图形、且真 tile（纸稿
full 支 `L = F`：`S` tile 大小 `F`、`F` 低标签各一、
图形 `u = e(f)`）。 -/
theorem s_graph_of_card_eq {E F : ℕ} [NeZero E] [NeZero F]
    {S : Finset (ZMod E × ZMod F)}
    (hcard : S.card = F)
    (hinj : Set.InjOn Prod.snd (↑S : Set (ZMod E × ZMod F))) :
    (∃ e : ZMod F → ZMod E,
      S = Finset.univ.image (fun f => (e f, f))) ∧
    SquareMissing.TilesWith S (Set.univ ×ˢ {0}) := by
  classical
  have hbij : Function.Bijective (fun x : S => x.val.2) := by
    have hinj' : Function.Injective (fun x : S => x.val.2) := by
      intro x y hxy
      apply Subtype.ext
      exact hinj x.property y.property hxy
    have hcard' : Fintype.card S = Fintype.card (ZMod F) := by
      rw [Fintype.card_coe, hcard, ZMod.card F]
    exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj', hcard'⟩
  refine ⟨?_, s_graph_tilesWith hbij⟩
  -- 图形函数：每 f 取唯一 S 点的 fst
  choose x hx using hbij.surjective
  refine ⟨fun f => (x f).val.1, ?_⟩
  ext s
  constructor
  · intro hs
    have hxs : x s.2 = ⟨s, hs⟩ :=
      hbij.injective (by simp [hx s.2])
    refine Finset.mem_image.mpr ⟨s.2, Finset.mem_univ _, ?_⟩
    show ((x s.2).val.1, s.2) = s
    rw [hxs]
  · intro hs
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hs
    have := (x f).property
    rwa [show ((x f).val.1, f) = (x f).val from
      Prod.ext rfl (hx f).symm]

/-- **乘积 lift（full 支 carry 本体）**：`S` 在
`A × B` 中以 `T` tile ⇒ `S ×ˢ univ` 在
`(A × B) × C` 中以 `T ×ˢ {0}` tile（full 支
`S × C_D` 全支撑 + canonical low 补集 lift、自由
`D` 低位；唯一分解含 carry 选择的乘积形态）。 -/
theorem tilesWith_prod_univ {A B C : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {S : Finset (A × B)} {T : Set (A × B)}
    (h : SquareMissing.TilesWith S T) :
    SquareMissing.TilesWith (S ×ˢ (Finset.univ : Finset C))
      (T ×ˢ ({0} : Set C)) := by
  intro z
  obtain ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, hst, huniq⟩ := h z.1
  refine ⟨(⟨(s, z.2), Finset.mem_product.mpr
      ⟨hs, Finset.mem_univ _⟩⟩,
    ⟨(t, 0), Set.mem_prod.mpr ⟨ht, rfl⟩⟩), ?_, ?_⟩
  · apply Prod.ext
    · exact hst
    · simp
  · rintro ⟨⟨⟨s', c'⟩, hs'⟩, ⟨⟨t', d'⟩, ht'⟩⟩ hsum
    rw [Finset.mem_product] at hs'
    obtain ⟨ht'T, hd'⟩ := ht'
    have hd'0 : d' = 0 := by simpa using hd'
    have h1 : s' + t' = z.1 := congrArg Prod.fst hsum
    have h2 : c' + d' = z.2 := congrArg Prod.snd hsum
    rw [hd'0, add_zero] at h2
    have hpair := huniq (⟨s', hs'.1⟩, ⟨t', ht'T⟩) h1
    have hs'eq : s' = s := congrArg (fun a => a.1.val) hpair
    have ht'eq : t' = t := congrArg (fun a => a.2.val) hpair
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext hs'eq h2
    · apply Subtype.ext
      exact Prod.ext ht'eq hd'0


/-! ## §3 nonfull 矩阵 `QMQ` 源 -/

/-- **nonfull `QMQ` 源代数**（§2 nonfull 支）：两不同
`δ,δ'` 立方间 raw 块
`c·M_ij - c' = -(1/m)(δ_ij - 1/E)`
（`c = F·a_F/N = (m-1)/m` 由 §1 系数关系，
`c' = a_F/N`，`M` 部分置换整数矩阵的 `F` 顶匹配）
⇒ 75B6 入口形 `(m-1)(QMQ)_ij = -(δ_ij - 1/E)`，
`Q = I - J/E` 展开形。行/列/总平均中 `c'` 全消去：
平均 `δ` 恰 `1/E`。真实 raw 块导出（`Q_E = J_m/m`
on zero-sum、`Q_F` raw 形、同 `τ0`）登记为 B1/集成
接口，本条证 raw ⇒ 入口形本体。 -/
theorem qmq_entry_of_raw {E m : ℕ} (hE : 0 < E) (hm : 2 ≤ m)
    {M : Fin E → Fin E → ℤ} {c c' : ℚ}
    (hc : c = ((m : ℚ) - 1) / m)
    (hraw : ∀ i j : Fin E, c * (M i j : ℚ) - c' =
      -(1 / m) * ((if i = j then 1 else 0) - 1 / E)) :
    ∀ i j : Fin E, ((m : ℚ) - 1) *
        ((M i j : ℚ) - (∑ k, (M i k : ℚ)) / E -
          (∑ k, (M k j : ℚ)) / E +
          (∑ k, ∑ l, (M k l : ℚ)) / (E : ℚ) ^ 2) =
      -((if i = j then 1 else 0) - 1 / (E : ℚ)) := by
  have hmQ : (m : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : m ≠ 0)
  have hEQ : (E : ℚ) ≠ 0 := by exact_mod_cast hE.ne'
  have hc0 : c ≠ 0 := by
    rw [hc]
    apply div_ne_zero _ hmQ
    have : (2 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  -- 每行平均：∑_j M_ij = E·(c'/c)
  have hrow : ∀ i : Fin E, ∑ j, (M i j : ℚ) = E * (c' / c) := by
    intro i
    have hsum : c * (∑ j, (M i j : ℚ)) =
        ∑ j, (c' + -(1 / m) *
          ((if i = j then (1 : ℚ) else 0) - 1 / E)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have := hraw i j
      linarith [this]
    have hdelta : ∑ j : Fin E,
        ((if i = j then (1 : ℚ) else 0) - 1 / E) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ j : Fin E, (if i = j then (1 : ℚ) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      norm_num
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hdelta,
      mul_zero, add_zero] at hsum
    have := mul_left_cancel₀ hc0 (a := c)
      (b := ∑ j, (M i j : ℚ)) (c := E * (c' / c)) (by
        rw [hsum]; field_simp)
    exact this
  have hcol : ∀ j : Fin E, ∑ i, (M i j : ℚ) = E * (c' / c) := by
    intro j
    have hsum : c * (∑ i, (M i j : ℚ)) =
        ∑ i, (c' + -(1 / m) *
          ((if i = j then (1 : ℚ) else 0) - 1 / E)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have := hraw i j
      linarith [this]
    have hdelta : ∑ i : Fin E,
        ((if i = j then (1 : ℚ) else 0) - 1 / E) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin E, (if i = j then (1 : ℚ) else 0) = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      norm_num
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hdelta,
      mul_zero, add_zero] at hsum
    exact mul_left_cancel₀ hc0 (a := c)
      (b := ∑ i, (M i j : ℚ)) (c := E * (c' / c)) (by
        rw [hsum]; field_simp)
  have htot : ∑ k, ∑ l, (M k l : ℚ) = E ^ 2 * (c' / c) := by
    rw [Finset.sum_congr rfl (g := fun _ : Fin E => E * (c' / c))
      (fun k _ => hrow k), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  intro i j
  rw [hrow i, hcol j, htot]
  have hM : (M i j : ℚ) = c' / c +
      (-(1 / m) * ((if i = j then (1 : ℚ) else 0) - 1 / E)) / c := by
    have hthis := hraw i j
    rw [← add_div, eq_div_iff hc0]
    linarith [hthis]
  rw [hM, hc]
  have hm1 : ((m : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  field_simp
  ring

/-- **nonfull `E ≥ 3` 排除（raw 源版）**：raw 块 +
`E ≥ 3`、`m ≥ 3` ⇒ `False`（§3 入口形真接 75B6
整数性本体）。 -/
theorem nonfull_raw_E_ge_three_impossible {E m : ℕ}
    (hE : 3 ≤ E) (hm : 3 ≤ m)
    {M : Fin E → Fin E → ℤ} {c c' : ℚ}
    (hc : c = ((m : ℚ) - 1) / m)
    (hraw : ∀ i j : Fin E, c * (M i j : ℚ) - c' =
      -(1 / m) * ((if i = j then 1 else 0) - 1 / E)) :
    False :=
  SquareBatch75B6.nonfull_qmq_E_ge_three_impossible hE hm
    (qmq_entry_of_raw (by omega) (by omega) hc hraw)

/-- **nonfull `E = 2` 线长（raw 源版）**：raw 块 +
`m ≥ 2` ⇒ `m = 2 ∨ m = 3`（真接 75B6）。 -/
theorem nonfull_raw_E_eq_two {m : ℕ} (hm : 2 ≤ m)
    {M : Fin 2 → Fin 2 → ℤ} {c c' : ℚ}
    (hc : c = ((m : ℚ) - 1) / m)
    (hraw : ∀ i j : Fin 2, c * (M i j : ℚ) - c' =
      -(1 / m) * ((if i = j then 1 else 0) - 1 / 2)) :
    m = 2 ∨ m = 3 :=
  SquareBatch75B6.nonfull_qmq_E_eq_two hm
    (qmq_entry_of_raw (by norm_num) hm hc hraw)

/-- **`m ≥ E` 行计数本体**（§2 nonfull）：每用到的
`F` 顶计数是 `E` 的正倍数且 `≤ m`（per-cube `F`
单射）⇒ `E ≤ m`。真实行总和 `= m`、additive 上层
匹配导出登记接口，本条证计数推论。 -/
theorem m_ge_E_of_counts {E F m : ℕ}
    {count : Fin F → ℕ}
    (hused : ∃ j, 0 < count j)
    (hdvd : ∀ j, E ∣ count j)
    (hle : ∀ j, count j ≤ m) : E ≤ m := by
  obtain ⟨j, hj⟩ := hused
  obtain ⟨k, hk⟩ := hdvd j
  have hkpos : 0 < k := by
    by_contra h
    push Not at h
    interval_cases k
    simp at hk
    omega
  calc E = E * 1 := by ring
    _ ≤ E * k := Nat.mul_le_mul_left E hkpos
    _ = count j := hk.symm
    _ ≤ m := hle j

/-- **additive 表满行并集**（§2 nonfull full `E` 线
迫出本体）：`0/1` 表 `A ⊆ Fin E × Fin F` 指示函数
additive（`1_A(i,j) = u_i + v_j`，固定 exact `D` 顶
后 `E/F` 顶表真 additive 的形态）、非空、无满列
（无 full `E` 线的对偶读法：每列不满）⇒ 每非空行
满、`F ∣ |A|`。纸稿用法：`|A| = a_F` 不被 `F` 整除
⇒ 必有满列即 full `E` 线（逆否）。 -/
theorem additive_card_dvd_of_no_full_col {E F : ℕ}
    {A : Finset (Fin E × Fin F)} {u : Fin E → ℚ}
    {v : Fin F → ℚ}
    (hadd : ∀ i j, (if (i, j) ∈ A then (1 : ℚ) else 0) =
      u i + v j)
    (hne : A.Nonempty)
    (hnocol : ∀ j, ¬ ∀ i, (i, j) ∈ A) :
    F ∣ A.card := by
  classical
  -- 每非空行满
  have hrowfull : ∀ i j, (i, j) ∈ A → ∀ j', (i, j') ∈ A := by
    intro i j hij j'
    by_contra hnot
    -- 无满列 j：取 i' 使 (i',j) ∉ A
    obtain ⟨i', hi'⟩ : ∃ i', (i', j) ∉ A := by
      by_contra h
      push Not at h
      exact hnocol j h
    have e1 := hadd i j
    have e2 := hadd i j'
    have e3 := hadd i' j
    have e4 := hadd i' j'
    rw [if_pos hij] at e1
    rw [if_neg hnot] at e2
    rw [if_neg hi'] at e3
    by_cases h4 : (i', j') ∈ A
    · rw [if_pos h4] at e4
      linarith
    · rw [if_neg h4] at e4
      linarith
  -- A = R ×ˢ univ，R = 非空行集
  set R : Finset (Fin E) :=
    Finset.univ.filter (fun i => ∃ j, (i, j) ∈ A) with hR
  have hA : A = R ×ˢ Finset.univ := by
    ext ⟨i, j⟩
    constructor
    · intro hij
      rw [Finset.mem_product]
      exact ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, j, hij⟩, Finset.mem_univ j⟩
    · intro hij
      rw [Finset.mem_product] at hij
      obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hij.1).2
      exact hrowfull i j₀ hj₀ j
  rw [hA, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact Dvd.intro_left _ rfl

/-- **full `E` 线迫出（逆否形）**：additive 非空表、
`¬F ∣ |A|` ⇒ 有满列（full `E` 线，纸稿 pure `E` 顶
比较的来源）。 -/
theorem exists_full_col_of_additive {E F : ℕ}
    {A : Finset (Fin E × Fin F)} {u : Fin E → ℚ}
    {v : Fin F → ℚ}
    (hadd : ∀ i j, (if (i, j) ∈ A then (1 : ℚ) else 0) =
      u i + v j)
    (hne : A.Nonempty)
    (hndvd : ¬ F ∣ A.card) :
    ∃ j, ∀ i, (i, j) ∈ A := by
  by_contra h
  push Not at h
  exact hndvd (additive_card_dvd_of_no_full_col hadd hne
    (fun j hall => by
      obtain ⟨i, hi⟩ := h j
      exact hi (hall i)))


/-! ## §4 real spectator deletion + carry -/

/-- **`L` 偶 ⇒ `L = 2F`**（§2 nonfull 结尾）：`L ∈
{F, 2F}`（75B6 `nonfull_L_eq_F_or_twoF`）、`F` 奇、
pure `E` 顶给 `L` 偶 ⇒ `L = 2F`，`N = 4mF`。 -/
theorem L_eq_twoF_of_even {F L : ℕ} (hF : F.Prime)
    (hF2 : F ≠ 2) (hL : L = F ∨ L = 2 * F)
    (heven : Even L) : L = 2 * F := by
  rcases hL with h | h
  · exfalso
    rw [h] at heven
    obtain ⟨k, hk⟩ := heven
    obtain ⟨k', hk'⟩ := Nat.Prime.odd_of_ne_two hF hF2
    omega
  · exact h

/-- **nonfull 删除包（`G` 坐标真接线）**：`E = 2`、
`F·a_F = 2(m-1)L`、`L ∈ {1,2,F,2F}`、`L` 偶 ⇒
`L = 2F ∧ ¬F ∣ a_F`，且删除坐标谱对（65C2
`odd_spectator_deleted_pair`，`N = 4mF`、`m ∈ {2,3}`、
`m < D`、奇旁观者 `D`）真删除为谱对 + 基数保持 +
双岸单射。`Sq p q r → G m k D B` 坐标桥与删除后
`TilesG` 回搬登记接口（文末），本条不冒充。 -/
theorem nonfull_deleted_package {D F m L aF mm k B d : ℕ}
    [NeZero D] [NeZero mm] [NeZero k]
    (hD : D.Prime) (hF : F.Prime) (hD2 : D ≠ 2)
    (hF2 : F ≠ 2) (hDF : D ≠ F)
    (hm : m = 2 ∨ m = 3) (hmD : m < D)
    (hLcases : L = 1 ∨ L = 2 ∨ L = F ∨ L = 2 * F)
    (heq : F * aF = 2 * (m - 1) * L)
    (heven : Even L)
    (hcop : Nat.Coprime D (mm * k)) (hd : d ≤ B)
    {X Y : Finset (PaqBRC.ZeroFamilySupply.G mm k D B)}
    (hs : IsSpectralPair X Y)
    (hN : X.card = 4 * m * F) :
    L = 2 * F ∧ ¬ F ∣ aF ∧
    IsSpectralPair (X.image (PaqBRC.ReflectDigit.deleteAxis d))
        (Y.image (PaqBRC.ReflectDigit.deleteAxis (B - d))) ∧
      (X.image (PaqBRC.ReflectDigit.deleteAxis d)).card =
        X.card ∧
      (Y.image (PaqBRC.ReflectDigit.deleteAxis (B - d))).card =
        Y.card ∧
      Set.InjOn (PaqBRC.ReflectDigit.deleteAxis d)
        (↑X : Set (PaqBRC.ZeroFamilySupply.G mm k D B)) ∧
      Set.InjOn (PaqBRC.ReflectDigit.deleteAxis (B - d))
        (↑Y : Set (PaqBRC.ZeroFamilySupply.G mm k D B)) := by
  obtain ⟨hL, hndvd⟩ :=
    SquareBatch75B6.nonfull_L_eq_F_or_twoF hF hF2 hm
      hLcases heq
  have hL2 := L_eq_twoF_of_even hF hF2 hL heven
  exact ⟨hL2, hndvd,
    SquareBatch65C2.odd_spectator_deleted_pair hD hF hD2 hDF
      hm hmD hcop hd hs hN⟩

/-- **full 支 `L ∈ {1,E}` 删除输入包**：`L ∣ E·F`、
`L ∈ {1,E}`、`N = E·D·L` ⇒ `¬F ∣ N`（75B6
`full_L_cases`）连同四情形，供奇旁观者删除消费。 -/
theorem full_small_L_spectator {E F D L N : ℕ}
    (hE : E.Prime) (hF : F.Prime) (hD : D.Prime)
    (hEF : E ≠ F) (hFE : F ≠ E) (hFD : F ≠ D)
    (hdvd : L ∣ E * F) (hN : N = E * D * L)
    (hL : L = 1 ∨ L = E) :
    (L = 1 ∨ L = E ∨ L = F ∨ L = E * F) ∧ ¬ F ∣ N :=
  let h := SquareBatch75B6.full_L_cases hE hF hD hEF hFE
    hFD hdvd hN
  ⟨h.1, h.2 hL⟩

/-! ## §5 full 支 graph product + Y Fourier shear -/

/-- **shear 图形真 tile（`φ` 依赖自由位 `t`）**：
`φ : ZMod E → ZMod D → ZMod F`，图形集
`{(t, φ(t,d), d)}` 以 `{0} ×ˢ univ ×ˢ {0}` 为补集
在 `ZMod E × ZMod F × ZMod D` 中唯一分解（纸稿
`L = F` 支 Y 打包：自由 `E` 顶 `t`、`F` 低 `f`、
`D` 低 `d`，`F` 补集坐标 shear `F·φ(t,d)` 的乘积
坐标本体；65C2 `shear_graph_tilesWith` 只给
`φ(d)`，本条推广到 `φ(t,d)`）。 -/
theorem shear_graph_tilesWith_td {E F D : ℕ} [NeZero E]
    [NeZero F] [NeZero D]
    (φ : ZMod E → ZMod D → ZMod F) :
    SquareMissing.TilesWith
      (Finset.univ.image
        (fun td : ZMod E × ZMod D =>
          (td.1, φ td.1 td.2, td.2)))
      ({0} ×ˢ Set.univ ×ˢ {0}) := by
  classical
  intro w
  refine ⟨(⟨(w.1, φ w.1 w.2.2, w.2.2),
      Finset.mem_image.mpr ⟨(w.1, w.2.2), Finset.mem_univ _,
        rfl⟩⟩,
    ⟨(0, w.2.1 - φ w.1 w.2.2, 0), by simp⟩), ?_, ?_⟩
  · ext <;> simp
  · rintro ⟨⟨x, hx⟩, ⟨c, hc⟩⟩ hxc
    obtain ⟨⟨t, d⟩, -, rfl⟩ := Finset.mem_image.mp hx
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
      and_true] at hc
    obtain ⟨hc1, -, hc3⟩ := hc
    have h1 : t + c.1 = w.1 := congrArg Prod.fst hxc
    have h3 : d + c.2.2 = w.2.2 :=
      congrArg (fun u => u.2.2) hxc
    have h2 : φ t d + c.2.1 = w.2.1 :=
      congrArg (fun u => u.2.1) hxc
    rw [hc1, add_zero] at h1
    rw [hc3, add_zero] at h3
    subst h1; subst h3
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      ext <;> simp [hc1, hc3]
      exact eq_sub_of_add_eq (by rw [add_comm]; exact h2)

/-- **shear 坐标单射**：`E ≤ F` 时
`t ↦ (t.val : ZMod F)` 单射（纸稿 `φ = t` 在
`E < F` 时 mod `F` 单射、`φ = d` 在 `D < F` 时
同理的本体）。 -/
theorem val_cast_injective {E F : ℕ} [NeZero E] [NeZero F]
    (hEF : E ≤ F) :
    Function.Injective (fun t : ZMod E => (t.val : ZMod F)) := by
  intro a b hab
  have ha : a.val < E := ZMod.val_lt a
  have hb : b.val < E := ZMod.val_lt b
  have hmod : a.val ≡ b.val [MOD F] :=
    (ZMod.natCast_eq_natCast_iff a.val b.val F).mp hab
  have heq : a.val = b.val := by
    by_contra hne
    have h1 : a.val % F = a.val :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le ha hEF)
    have h2 : b.val % F = b.val :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hb hEF)
    exact hne (by rw [← h1, ← h2]; exact hmod)
  exact ZMod.val_injective E heq

/-- **shear 选择三分**（纸稿 `L = F` 三情形本体）：
`e : ZMod F → ZMod E` 或变化或恒定；`z` 或有变化
切片或每切片恒定。集成时按此选 `φ = t / d / 0`，
Fourier 避零验算登记接口。 -/
theorem shear_choice_cases {E F D : ℕ}
    (e : ZMod F → ZMod E) (z : ZMod F → ZMod D → ZMod E) :
    ((∃ f f', e f ≠ e f') ∨ (∀ f f', e f = e f')) ∧
    ((∃ d₀ f f', z f d₀ ≠ z f' d₀) ∨
      (∀ d₀ f f', z f d₀ = z f' d₀)) := by
  constructor
  · by_cases h : ∃ f f', e f ≠ e f'
    · exact Or.inl h
    · right
      push Not at h
      exact h
  · by_cases h : ∃ d₀ f f', z f d₀ ≠ z f' d₀
    · exact Or.inl h
    · right
      push Not at h
      exact h

/-- **素数根真子集和非零**（Fourier 避零本体）：
`ζ` 原始 `D` 根（`D` 素数）、`s ⊊ Fin D` 非空真
子集 ⇒ `∑_{j ∈ s} ζ^{j} ≠ 0`。纸稿 full 支
`L = EF` 的 `E` 个 `D` 根和非零（`E < D` 或
`E` 不被 `D` 整除的真子集形态）、`L = F` 的
`F D` 根长度论证消费。接 60A2 系数全等。 -/
theorem prime_root_subset_sum_ne_zero {D : ℕ} (hD : D.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ D)
    {s : Finset (Fin D)} (hne : s.Nonempty)
    (hproper : s ≠ Finset.univ) :
    ∑ j ∈ s, ζ ^ j.val ≠ 0 := by
  intro hsum
  classical
  set C : Fin D → ℤ := fun j => if j ∈ s then 1 else 0 with hC
  have hCsum : ∑ j : Fin D, (C j : ℂ) * ζ ^ j.val = 0 := by
    calc ∑ j : Fin D, (C j : ℂ) * ζ ^ j.val
        = ∑ j ∈ s, (C j : ℂ) * ζ ^ j.val :=
          (Finset.sum_subset (Finset.subset_univ s)
            (fun j _ hj => by
              simp only [hC]
              simp [hj])).symm
      _ = ∑ j ∈ s, ζ ^ j.val := by
          apply Finset.sum_congr rfl
          intro j hj
          simp only [hC]
          simp [hj]
      _ = 0 := hsum
  have hall := SquareBatch60A2.coeff_eq_of_sum_pow_eq_zero60
    hD hζ C hCsum
  obtain ⟨j₀, hj₀⟩ := hne
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ ∉ s := by
    by_contra h
    push Not at h
    exact hproper (Finset.eq_univ_of_forall h)
  have := hall j₀ j₁
  have hC0 : C j₀ = 1 := by simp [hC, hj₀]
  have hC1 : C j₁ = 0 := by simp [hC, hj₁]
  rw [hC0, hC1] at this
  norm_num at this

/-- **根和长度形**：`E` 个互异 `D` 根指数（`E < D`、
`E ≥ 1`）和非零——`L = EF` 支 `E Σ ζ_D^{h·z}` 中
`E` 根和的直接消费形（指数集为真子集）。 -/
theorem prime_root_sum_ne_zero_of_card_lt {D E : ℕ}
    (hD : D.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ D)
    {s : Finset (Fin D)} (hcard : s.card = E)
    (hE : 1 ≤ E) (hED : E < D) :
    ∑ j ∈ s, ζ ^ j.val ≠ 0 := by
  apply prime_root_subset_sum_ne_zero hD hζ
  · rw [← Finset.card_pos, hcard]
    omega
  · intro huniv
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    omega


/-! ## 回归例与验收 -/

/-- 回归例：迹公共线长 `(α,d)=(1/2,1)` 真调用。 -/
theorem example76b2_trace {ι : Type*} {m : ι → ℕ}
    (h : ∀ lam, (m lam : ℚ) * (1 / 2) = 1) (lam mu : ι) :
    m lam = m mu :=
  common_line_length_of_trace (by norm_num) h lam mu

/-- 回归例：selector `m=2 < D=5` 真调用。 -/
theorem example76b2_selector {d : ℕ} (hd : 0 < d)
    (hfull : 2 ≤ d → (2 : ℕ) = 5) : d = 1 :=
  selector_d_eq_one_of_lt hd (by norm_num) hfull

/-- 回归例：`S` 图形 tile `(E,F)=(2,3)` 真调用。 -/
theorem example76b2_s_graph
    {S : Finset (ZMod 2 × ZMod 3)} (hcard : S.card = 3)
    (hinj : Set.InjOn Prod.snd
      (↑S : Set (ZMod 2 × ZMod 3))) :
    (∃ e : ZMod 3 → ZMod 2,
      S = Finset.univ.image (fun f => (e f, f))) ∧
    SquareMissing.TilesWith S (Set.univ ×ˢ {0}) :=
  s_graph_of_card_eq hcard hinj

/-- 回归例：nonfull raw 源 `E=2,m=3` 真调用。 -/
theorem example76b2_raw_E2
    {M : Fin 2 → Fin 2 → ℤ} {c' : ℚ}
    (hraw : ∀ i j : Fin 2, ((3 : ℚ) - 1) / 3 * (M i j : ℚ) -
        c' = -(1 / 3) * ((if i = j then 1 else 0) - 1 / 2)) :
    (3 : ℕ) = 2 ∨ (3 : ℕ) = 3 :=
  nonfull_raw_E_eq_two (by norm_num) rfl hraw

/-- 回归例：additive 表 `(E,F)=(2,3)`、`¬3∣|A|`
⇒ 满列真调用。 -/
theorem example76b2_additive
    {A : Finset (Fin 2 × Fin 3)} {u : Fin 2 → ℚ}
    {v : Fin 3 → ℚ}
    (hadd : ∀ i j, (if (i, j) ∈ A then (1 : ℚ) else 0) =
      u i + v j)
    (hne : A.Nonempty) (hndvd : ¬ 3 ∣ A.card) :
    ∃ j, ∀ i, (i, j) ∈ A :=
  exists_full_col_of_additive hadd hne hndvd

/-- 回归例：shear 图形 `(E,F,D)=(2,3,5)` 真调用。 -/
theorem example76b2_shear (φ : ZMod 2 → ZMod 5 → ZMod 3) :
    SquareMissing.TilesWith
      (Finset.univ.image
        (fun td : ZMod 2 × ZMod 5 =>
          (td.1, φ td.1 td.2, td.2)))
      ({0} ×ˢ Set.univ ×ˢ {0}) :=
  shear_graph_tilesWith_td φ

/-- 回归例：shear 坐标单射 `E=2 ≤ F=3` 真调用。 -/
theorem example76b2_val_cast :
    Function.Injective
      (fun t : ZMod 2 => (t.val : ZMod 3)) :=
  val_cast_injective (by norm_num)

/-- 回归例：素数根子集和 `D=5`、`|s|=2` 真调用。 -/
theorem example76b2_root_sum {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ 5) {s : Finset (Fin 5)}
    (hcard : s.card = 2) :
    ∑ j ∈ s, ζ ^ j.val ≠ 0 :=
  prime_root_sum_ne_zero_of_card_lt (by norm_num) hζ hcard
    (by norm_num) (by norm_num)

/-- 回归例：`L` 偶 ⇒ `L=2F`，`(F,L)=(3,6)` 真调用。 -/
theorem example76b2_L_even (heven : Even 6) :
    (6 : ℕ) = 2 * 3 :=
  L_eq_twoF_of_even (by norm_num) (by norm_num)
    (Or.inr rfl) heven

/-! ## 残余登记（精确，不冒充闭合）

`OneType221Core11` 本体**未闭合**（本文件后半 +
B1 前半 + 集成接线）。已真证核销（无条件）：
selector/trace 代数与 H 基饱和计数、系数关系
`(m-1)N = m(F·a_F)`、`S` 图形识别与真 tile、乘积
lift carry、nonfull raw ⇒ `QMQ` 入口形并真接
75B6 整数性（`E≥3` 排除、`E=2⇒m∈{2,3}`）、
`m≥E` 计数、additive 表满行并集/full `E` 线迫出、
`L` 偶 ⇒ `L=2F` 与 `G` 坐标删除包、full 小 `L`
旁观者输入、`φ(t,d)` shear 图形真 tile、shear
坐标单射与选择三分、素数根真子集和非零。

**B1 接口（显式假设形态，集成时接线；最终主定理
不得把下列藏进新 supply Prop）**：
1. 轴置换对齐：`hcase/hstruct` 三支对齐到 PQ 向
   （或 PR/QR 搬运后），供给 75B6
   `oneType_pq_geometry75` 的对齐输入与
   `E<F`、inactive 轴 `D` 识别。
2. `Q_E` 投影臂标签限制到真 `D` 线 + Chebotarev
   minor 秩 `= min(m_λ, d_s)` + 迹方程
   `m_λ·(E·a_E/N) = d_s`（本文件 §1 消费迹方程
   得公共 `m`、`0<d<m`；`d≥2⇒m=D` 供 selector）。
3. `S` 真二素数 tile 的 H 基饱和输入：每 `τ` 槽
   计数 `≤ L`、总和 `= L·d_s`（§1 `slot_saturation`
   消费）、`a_E = L·d_s`、`L ∣ E·F`；`L=F` 时
   `S` 第二投影单射（§2 图形识别消费）。
4. nonfull 真实 raw 块：`Y_E/Y_F` 同 exact `D` 顶
   `τ0`、`Q_E = J_m/m` on zero-sum、`Q_F` raw 形
   `(F·a_F/N)M - (a_F/N)J` 化到 §3 `hraw` 形态
   （`c=(m-1)/m` 由 §1 系数关系）、`m≥E` 的真实
   计数输入（§3 `m_ge_E_of_counts`）、additive 表
   的 `u/v` 导出与 `|A|=a_F`（§3 消费）、full
   `E` 线 ⇒ `PureTopE` ⇒ `L` 偶（§4 消费）。
5. 删除坐标桥：`Sq p q r → G mm k D B` 识别使
   §4 删除包的 `X/Y/N=4mF` 为真实一型数据，及
   删除后二素数谱对 ⇒ `TilesG` 回搬到原 `X/Y`。
6. full 支组装：`m=D` 全支撑 `S×C_D` 与 `X` 显式
   补集的 `Sq` 坐标识别（§2 乘积 lift 为乘积坐标
   本体）、`L=EF` 的 Y 打包 Fourier 避零完整验算
   （§5 根和非零为其根和步）、`L=F` 的 `z(f,d)`
   识别与三情形 shear 谱避零（§5 shear 图形/
   单射/选择三分/根和为其部件，相对 Galois 分离
   与 Lam–Leung 长度步未做）。
-/

#check @common_line_length_of_trace
#check @trace_strict_between
#check @selector_d_eq_one_of_lt
#check @slot_saturation
#check @alpha_mem_Ioo
#check @coeff_relation
#check @coeff_rat
#check @s_graph_tilesWith
#check @s_graph_of_card_eq
#check @tilesWith_prod_univ
#check @qmq_entry_of_raw
#check @nonfull_raw_E_ge_three_impossible
#check @nonfull_raw_E_eq_two
#check @m_ge_E_of_counts
#check @additive_card_dvd_of_no_full_col
#check @exists_full_col_of_additive
#check @L_eq_twoF_of_even
#check @nonfull_deleted_package
#check @full_small_L_spectator
#check @shear_graph_tilesWith_td
#check @val_cast_injective
#check @shear_choice_cases
#check @prime_root_subset_sum_ne_zero
#check @prime_root_sum_ne_zero_of_card_lt
#check @example76b2_trace
#check @example76b2_s_graph
#check @example76b2_raw_E2
#check @example76b2_shear
#check @example76b2_root_sum

#print axioms common_line_length_of_trace
#print axioms trace_strict_between
#print axioms selector_d_eq_one_of_lt
#print axioms slot_saturation
#print axioms alpha_mem_Ioo
#print axioms coeff_relation
#print axioms coeff_rat
#print axioms s_graph_tilesWith
#print axioms s_graph_of_card_eq
#print axioms tilesWith_prod_univ
#print axioms qmq_entry_of_raw
#print axioms nonfull_raw_E_ge_three_impossible
#print axioms nonfull_raw_E_eq_two
#print axioms m_ge_E_of_counts
#print axioms additive_card_dvd_of_no_full_col
#print axioms exists_full_col_of_additive
#print axioms L_eq_twoF_of_even
#print axioms nonfull_deleted_package
#print axioms full_small_L_spectator
#print axioms shear_graph_tilesWith_td
#print axioms val_cast_injective
#print axioms shear_choice_cases
#print axioms prime_root_subset_sum_ne_zero
#print axioms prime_root_sum_ne_zero_of_card_lt
#print axioms example76b2_trace
#print axioms example76b2_selector
#print axioms example76b2_s_graph
#print axioms example76b2_raw_E2
#print axioms example76b2_additive
#print axioms example76b2_shear
#print axioms example76b2_val_cast
#print axioms example76b2_root_sum
#print axioms example76b2_L_even

end PaqBRC.SquareBatch76B2
