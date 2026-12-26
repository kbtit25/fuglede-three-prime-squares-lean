module

public import PaqBRC.SquareBatch70B1

@[expose] public section

/-!
# 三平方 batch71 项 B1：note041/042/043/045 路径核 + n=qr h45 推进

派单 batch71 A2/B1 节第二部分（B1 线唯一负责本模块；
A2 线负责第一部分 radialization/shell kernel/weighted
deletion）。原稿 `coordination/papers/note045-dependencies/`
note-041/042/043 与 `note222-original/note-045.md`。
`n = q*r`、ambient `C_{q²}×C_{r²}` 特化消费
70B1 `WeightedFamily45/fourierH70/compD68/OR68`
原义，不改定义；`h45` 不作 supply 假设引入——
本文件真证的是四篇原稿中可独立形式化的有限核，
以及 n=qr 时 h45 的已达部分；未达部分文末精确登记。

## 本文件真证（计划，逐节落地后核对）

* §1 note041 §1 signed refinement 算术核：`L/C/S`
  定义（μ shell masses、q 步）、`S` 递推、last
  transition 存在性（`S_{r-1}>0≥S_r` 或 r=0，且其后
  `S_{i-1}≤0`）、simultaneous equation
  `C_i=(p-1)S_{i-1}` 的符号后果（正⇒`L_i>0` 记录、
  负⇒`μ(i,k)>0`、零⇒`L_i=μ(i,k)/(q-1)`）、
  no-negative-stopping 的传播核（负 S 沿步规则
  `C≤0` 传到 leaf，与 leaf `S_a≥0` 矛盾）、
  zero propagation（`S_d=S_a=0` 且中间 `C≤0`
  ⇒ 全部 `C=0`）。不假设 m̂ 正性；μ 非负仅在
  dual 侧用。
* §2 note042 核：inactive balanced split 不可能
  的整除核（child 计数被 `p^s` 整除、总数
  `p^s q^v`、p∤q^v ⇒ 不能 p 等分）、zero-cover
  ⇒ inactive 支持迫另一轴 active、cost-minimal
  common radial weight 的有限最小元存在性。
* §3 note043 noncrossing 核：raw vertex identity
  `M(d,j)=p^{s(d)}q^{w_X(j)}` 在两路径水平段上
  + 一轴 signature 在 `[b,B)` 不同 ⇒ 水平段不交
  ⇒ 路径次序不能反转（`d_Z(b)>d_Y(b)` 与
  `d_Y(B)>d_Z(B)` 矛盾）。一共同 signature 迫
  另一的路径部分由此组装。
* §4 note045 opposite sweep 核：差 `δ(t)` 步长
  ≤1 的离散介值（负到正必过 0）、等时等 p 深
  ⇒ common vertex `(d,j)`、raw saturation 后
  earlier lists 由包含+基数相等而相等、pushed
  weight origin/total 算术。
* §5 n=qr h45 已达部分：Fam 空时 h45 结论平凡；
  shell mass `μ(i,j)`（addOrderOf 分层）`μ(0,0)=1`、
  总和 qr、正 shell ⇒ member Fourier 零原子
  （消费 70B1 Bessel）；atom ≤1（energy 恒等式）；
  pure low shell 饱和 `μ(1,0)=q-1` ⇒ 全部 pure
  low 原子 =1 ⇒ 每 member 在一切 order-(q,1)
  频率消失（r 轴对称）；common ε 组装接口
  （每 member 同 ε aligned+chart 单射 ⇒ h45 形
  结论，假设逐 member 明示、非新 Prop）。
  h45 本体（refinement 把每 member 送到 CM
  profile 并对齐 ε）未在本文件闭合，文末登记
  精确残余，不冒充已 discharge。

定义对照：`WeightedFamily45/fourierH70` 沿 70B1；
`OR68/compD68/chart68/aligned68/lowSet68/topSet68`
沿 68A1/68B1；本文件新定义仅 `L71/C71/S71`
（note041 原稿记号）与 `shellMass71`（μ 分层），
均为显式定义非 supply 打包。无新公理。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch71B1

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1
open PaqBRC.SquareBatch70B1

variable {q r : ℕ} [NeZero q] [NeZero r]

/-! ## §1 note041 §1 signed refinement 算术核

μ : ℕ → ℕ → ℚ 为 shell masses（第一变元 p 阶、
第二变元 q 阶），非负（dual 侧）。固定 q 步 k：
`L_i = Σ_{j<k} μ(i,j)`，`C_i = L_i - μ(i,k)/(q-1)`，
`S_i = Σ_{0≤r≤i} C_r`（note041 §1 原记号，
此处 q 记原稿的 q、p 步方向的素数在方程中记 p）。 -/

/-- note041 `L_i`：q 步 k 之前已累积的 p-i shell。 -/
def L71 (μ : ℕ → ℕ → ℚ) (k i : ℕ) : ℚ :=
  ∑ j ∈ Finset.range k, μ i j

/-- note041 `C_i = L_i - μ(i,k)/(q-1)`。 -/
def C71 (μ : ℕ → ℕ → ℚ) (q k i : ℕ) : ℚ :=
  L71 μ k i - μ i k / (q - 1 : ℚ)

/-- note041 `S_i = Σ_{0≤r≤i} C_r`。 -/
def S71 (μ : ℕ → ℕ → ℚ) (q k i : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (i + 1), C71 μ q k r

theorem S71_succ (μ : ℕ → ℕ → ℚ) (q k i : ℕ) :
    S71 μ q k (i + 1) = S71 μ q k i + C71 μ q k (i + 1) := by
  unfold S71
  rw [Finset.sum_range_succ]

theorem S71_zero (μ : ℕ → ℕ → ℚ) (q k : ℕ) :
    S71 μ q k 0 = C71 μ q k 0 := by
  unfold S71
  simp

/-- `L_i ≥ 0`（μ 非负，dual 侧）。 -/
theorem L71_nonneg {μ : ℕ → ℕ → ℚ}
    (hμ : ∀ i j, 0 ≤ μ i j) (k i : ℕ) :
    0 ≤ L71 μ k i :=
  Finset.sum_nonneg fun j _ => hμ i j

/-- **simultaneous equation 正分支**（note041 §1）：
`C_i = (p-1) S_{i-1}`、`S_{i-1} > 0`、p>1、μ 非负
⇒ 记录 `L_i > 0`（balanced p split 的 fresh
invariant 记录由此产生）。 -/
theorem L71_pos_of_simul_pos {μ : ℕ → ℕ → ℚ}
    (hμ : ∀ i j, 0 ≤ μ i j) {p q k i : ℕ}
    (hp : 1 < p) (hq : 1 < q)
    {Sprev : ℚ} (hS : 0 < Sprev)
    (heq : C71 μ q k i = (p - 1 : ℚ) * Sprev) :
    0 < L71 μ k i := by
  have hC : 0 < C71 μ q k i := by
    rw [heq]
    apply mul_pos _ hS
    have : (1 : ℚ) < p := by exact_mod_cast hp
    linarith
  unfold C71 at hC
  have hdiv : 0 ≤ μ i k / (q - 1 : ℚ) := by
    apply div_nonneg (hμ i k)
    have : (1 : ℚ) ≤ q := by exact_mod_cast hq.le
    linarith
  linarith

/-- **simultaneous equation 负分支**：`C_i < 0`
⇒ `μ(i,k) > 0`（note041：C_r<0 forces μ(r,k)>0，
mixed zero 供给 q balance）。 -/
theorem mu_pos_of_C71_neg {μ : ℕ → ℕ → ℚ}
    {q k i : ℕ} (hq : 1 < q)
    (hC : C71 μ q k i < 0)
    (hL : 0 ≤ L71 μ k i) :
    0 < μ i k := by
  unfold C71 at hC
  have hdiv : 0 < μ i k / (q - 1 : ℚ) := by linarith
  have hq1 : (0 : ℚ) < (q - 1 : ℚ) := by
    have : (1 : ℚ) < q := by exact_mod_cast hq
    linarith
  exact (div_pos_iff_of_pos_right hq1).mp hdiv

/-- **simultaneous equation 零分支**：`S_{i-1} = 0`
且方程成立 ⇒ `C_i = 0` 且 `L_i = μ(i,k)/(q-1)`；
特别 `L_i > 0 ↔ μ(i,k) > 0`（zero propagation
处 first new activation 不可能：L_i=0、μ>0
不能同现）。 -/
theorem C71_eq_zero_of_simul_zero {μ : ℕ → ℕ → ℚ}
    {p q k i : ℕ} (hq : 1 < q)
    (heq : C71 μ q k i = (p - 1 : ℚ) * 0) :
    C71 μ q k i = 0 ∧
      L71 μ k i = μ i k / (q - 1 : ℚ) ∧
      (0 < L71 μ k i ↔ 0 < μ i k) := by
  have hC : C71 μ q k i = 0 := by simpa using heq
  refine ⟨hC, ?_, ?_⟩
  · unfold C71 at hC
    linarith [sub_eq_zero.mp hC]
  · have hq1 : (0 : ℚ) < (q - 1 : ℚ) := by
      have : (1 : ℚ) < q := by exact_mod_cast hq
      linarith
    unfold C71 at hC
    have hL : L71 μ k i = μ i k / (q - 1 : ℚ) := by
      linarith [sub_eq_zero.mp hC]
    rw [hL]
    exact div_pos_iff_of_pos_right hq1

/-- **last transition**（note041 §1 停点分析）：
`S_d ≤ 0` ⇒ 存在 `r ≤ d`，或 `r = 0 ∧ S_0 ≤ 0`，
或 `0 < r ∧ S_{r-1} > 0 ∧ S_r ≤ 0`，且其后
一切 `r < i ≤ d` 有 `S_{i-1} ≤ 0`（最后一次
由正转非正）。 -/
theorem exists_last_transition71 (S : ℕ → ℚ) {d : ℕ}
    (hd : S d ≤ 0) :
    ∃ r ≤ d, (r = 0 ∧ S 0 ≤ 0 ∨
        0 < r ∧ 0 < S (r - 1) ∧ S r ≤ 0) ∧
      ∀ i, r < i → i ≤ d → S (i - 1) ≤ 0 := by
  induction d with
  | zero =>
    exact ⟨0, le_refl 0, Or.inl ⟨rfl, hd⟩,
      fun i hi hi0 => by omega⟩
  | succ d ih =>
    by_cases hd0 : S d ≤ 0
    · obtain ⟨r, hr, htrans, hafter⟩ := ih hd0
      refine ⟨r, Nat.le_succ_of_le hr, htrans, ?_⟩
      intro i hi hid
      rcases Nat.lt_or_ge i (d + 1) with h | h
      · exact hafter i hi (by omega)
      · have : i = d + 1 := by omega
        subst this
        simpa using hd0
    · rw [not_le] at hd0
      refine ⟨d + 1, le_refl _, Or.inr ⟨by omega, ?_, hd⟩,
        fun i hi hid => by omega⟩
      simpa using hd0

/-- **no-negative-stopping 传播核**（note041 §1
local replacement）：若 `S_d < 0` 且每步
`S_i < 0 ⇒ C_{i+1} ≤ 0`（正 C 会由 fresh
invariant 迫 genuine p split、与 simultaneous
equation 矛盾——该物理步在消费处供给），则
一切 `a ≥ d` 有 `S_a < 0`。与 leaf 处
same-p comparison `S_a = 0`（q 仍分支时）
矛盾，故停点不能有 `S_d < 0`。 -/
theorem S71_neg_propagation {μ : ℕ → ℕ → ℚ}
    {q k d : ℕ} (hd : S71 μ q k d < 0)
    (hstep : ∀ i, d ≤ i → S71 μ q k i < 0 →
      C71 μ q k (i + 1) ≤ 0) :
    ∀ a, d ≤ a → S71 μ q k a < 0 := by
  intro a ha
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha
  induction t with
  | zero => simpa using hd
  | succ t ih =>
    have hSd : S71 μ q k (d + t) < 0 := ih (by omega)
    have hC := hstep (d + t) (by omega) hSd
    have hsucc : d + (t + 1) = (d + t) + 1 := by ring
    rw [hsucc, S71_succ]
    linarith

/-- **zero propagation 核**：`S_d = 0`、`S_a = 0`
（`d ≤ a`）且中间每步 `C_i ≤ 0`（正 C 由 fresh
invariant 排除、负 C 由 single-row q balance
排除——物理步消费处供给其一），则中间全部
`C_i = 0`、`S` 恒 0。 -/
theorem C71_eq_zero_of_S71_zero_ends {μ : ℕ → ℕ → ℚ}
    {q k d a : ℕ} (hda : d ≤ a)
    (hd : S71 μ q k d = 0) (ha : S71 μ q k a = 0)
    (hC : ∀ i, d < i → i ≤ a → C71 μ q k i ≤ 0) :
    ∀ i, d < i → i ≤ a → C71 μ q k i = 0 := by
  -- S_a - S_d = Σ_{d<i≤a} C_i = 0, 每项 ≤ 0
  have hsum : ∑ i ∈ Finset.Ioc d a, C71 μ q k i = 0 := by
    have h1 : S71 μ q k a =
        S71 μ q k d + ∑ i ∈ Finset.Ioc d a, C71 μ q k i := by
      unfold S71
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : d + 1 ≤ a + 1)]
      congr 1
      apply Finset.sum_congr _ (fun i _ => rfl)
      ext i
      simp only [Finset.mem_Ico, Finset.mem_Ioc]
      omega
    rw [hd, ha] at h1
    linarith
  intro i hi hia
  have hle := hC i hi hia
  have hge : 0 ≤ C71 μ q k i := by
    by_contra hneg
    rw [not_le] at hneg
    have hsum_neg : ∑ j ∈ Finset.Ioc d a, C71 μ q k j < 0 := by
      refine Finset.sum_neg' (fun j hj => hC j
        (Finset.mem_Ioc.mp hj).1 (Finset.mem_Ioc.mp hj).2)
        ⟨i, Finset.mem_Ioc.mpr ⟨hi, hia⟩, hneg⟩
    linarith
  exact le_antisymm hle hge


/-! ## §2 note042 核：inactive split 整除、zero-cover、cost-minimal -/

/-- **inactive balanced split 不可能**（note042 §1）：
part 总数 `p^s * q^v`（s = 剩余 active p 位数），
每个 p-child 计数被 `p^s` 整除（full Cartesian
tail 形）；若 p 个 child 等分（每 child = c），
则不可能。s=0 时 p∤q^v；s≥1 时 c=p^{s-1}q^v
不被 p^s 整除。两情形统一由 p∤q^v 推出。 -/
theorem not_balanced_inactive71 {p q s v c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hchild : p ^ s ∣ c)
    (htotal : p * c = p ^ s * q ^ v) :
    False := by
  obtain ⟨t, ht⟩ := hchild
  have hps : 0 < p ^ s := pow_pos hp.pos s
  have hpt : p * t = q ^ v := by
    apply Nat.mul_left_cancel hps
    calc p ^ s * (p * t) = p * (p ^ s * t) := by ring
      _ = p * c := by rw [ht]
      _ = p ^ s * q ^ v := htotal
  have hdvd : p ∣ q ^ v := ⟨t, hpt.symm⟩
  have : p ∣ q := hp.dvd_of_dvd_pow hdvd
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp this)

/-- **zero-cover**（note042 §2 首句）：positive shell
`μ(i,j) > 0` 必有一轴 active（或阶 0）；故 i
inactive 且 i>0 时 j 必 active。 -/
theorem active_of_mu_pos_inactive71 {μ : ℕ → ℕ → ℚ}
    {I J : Finset ℕ}
    (hcover : ∀ i j, 0 < μ i j →
      i = 0 ∨ i ∈ I ∨ j = 0 ∨ j ∈ J)
    {i j : ℕ} (hμ : 0 < μ i j)
    (hi0 : i ≠ 0) (hiI : i ∉ I) :
    j = 0 ∨ j ∈ J := by
  rcases hcover i j hμ with h | h | h | h
  · exact absurd h hi0
  · exact absurd h hiI
  · exact Or.inl h
  · exact Or.inr h

/-- **cost-minimal common radial weight 存在性**
（note042 §4）：有限非空可行集上 cost
`Σ (i+j) μ(i,j)`（此处抽象为任意 ℚ 值 cost 函数）
取最小元。compact polytope 上的存在性在消费处
由有限离散化/极点供给；本核只用有限性。 -/
theorem exists_cost_minimal71 {ι : Type*} [DecidableEq ι]
    (W : Finset ι) (hW : W.Nonempty) (cost : ι → ℚ) :
    ∃ w ∈ W, ∀ w' ∈ W, cost w ≤ cost w' := by
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image W cost hW
  exact ⟨w, hw, fun w' hw' => hmin w' hw'⟩

/-- **mandatory charge 计数核**（note042 §3）：
active 列表基数 = valuation（`|I| = u`）且
support 含于 I∪{0} 时，正 pure shell 阶必在 I；
等价地 inactive 正阶不存在。 -/
theorem mem_of_pure_support71 {μ : ℕ → ℕ → ℚ}
    {I : Finset ℕ}
    (hsupp : ∀ i, 0 < μ i 0 → i = 0 ∨ i ∈ I)
    {i : ℕ} (hμ : 0 < μ i 0) (hi0 : i ≠ 0) :
    i ∈ I := by
  rcases hsupp i hμ with h | h
  · exact absurd h hi0
  · exact h

/-! ## §3 note043 noncrossing 核

M : ℕ → ℕ → ℚ 为 cumulative shell mass
`M(d,j) = Σ_{i≤d,h≤j} μ(i,h)`（原稿记号）；
s(d) 共同 p signature 计数，wY/wZ 两 member 的
q signature 计数；dY/dZ 为 p-leading 路径在
q 高度 j 处的 p 深度（单调不减）。 -/

/-- **水平段不交**（note043 (1) 的推论）：两路径在
高度 j 的水平段上 raw identity 分别成立
`M(d,j) = p^{s(d)} q^{wY(j)}` / `p^{s(d)} q^{wZ(j)}`，
且 `wY(j) ≠ wZ(j)`，则两段无公共 d。 -/
theorem segments_disjoint71 {M : ℕ → ℕ → ℚ}
    {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {s wY wZ dY dZ : ℕ → ℕ} {j : ℕ}
    (hw : wY j ≠ wZ j)
    (hY : ∀ d, dY j ≤ d → d ≤ dY (j + 1) →
      M d j = (p : ℚ) ^ (s d) * (q : ℚ) ^ (wY j))
    (hZ : ∀ d, dZ j ≤ d → d ≤ dZ (j + 1) →
      M d j = (p : ℚ) ^ (s d) * (q : ℚ) ^ (wZ j)) :
    ∀ d, dY j ≤ d → d ≤ dY (j + 1) →
      dZ j ≤ d → d ≤ dZ (j + 1) → False := by
  intro d hd1 hd2 hd3 hd4
  have heq := (hY d hd1 hd2).symm.trans (hZ d hd3 hd4)
  have hpne : (p : ℚ) ^ (s d) ≠ 0 := by
    apply pow_ne_zero
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    positivity
  have hqeq : (q : ℚ) ^ (wY j) = (q : ℚ) ^ (wZ j) :=
    mul_left_cancel₀ hpne heq
  have hqeqN : q ^ (wY j) = q ^ (wZ j) := by
    have h := hqeq
    norm_cast at h
  exact hw (Nat.pow_right_injective hq hqeqN)

/-- **路径次序不能反转**（note043 noncrossing）：
`dZ b > dY b`、路径单调、`[b,B)` 每高度水平段
不交 ⇒ `dZ B > dY B`。与 catch-up 处
`dY B > dZ B` 矛盾，故 q signature 不能不同。 -/
theorem path_order_persists71 {dY dZ : ℕ → ℕ}
    (hmonoY : ∀ j, dY j ≤ dY (j + 1))
    (hmonoZ : ∀ j, dZ j ≤ dZ (j + 1))
    {b B : ℕ} (hbB : b ≤ B)
    (hstart : dY b < dZ b)
    (hdisj : ∀ j, b ≤ j → j < B →
      ∀ d, dY j ≤ d → d ≤ dY (j + 1) →
        dZ j ≤ d → d ≤ dZ (j + 1) → False) :
    dY B < dZ B := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hbB
  induction t with
  | zero => simpa using hstart
  | succ t ih =>
    have hlt : dY (b + t) < dZ (b + t) :=
      ih (by omega) (fun j hj1 hj2 => hdisj j hj1 (by omega))
    -- dY(b+t+1) < dZ(b+t)：否则 d = dZ(b+t) 在两段中
    have hmid : dY (b + t + 1) < dZ (b + t) := by
      by_contra hle
      rw [not_lt] at hle
      exact hdisj (b + t) (by omega) (by omega)
        (dZ (b + t)) (le_of_lt hlt) hle (le_refl _)
        (hmonoZ (b + t))
    have hsucc : b + (t + 1) = b + t + 1 := by ring
    rw [hsucc]
    exact lt_of_lt_of_le hmid (hmonoZ (b + t))

/-- **note043 组装**：共同 p signature 下 raw
identity 两路径成立、`wY ≠ wZ` 于 `[b,B)`、
first unequal mark 给 `dY b < dZ b`、catch-up
给 `dZ B < dY B` ⇒ 矛盾。即一轴 signature
相同迫另一轴相同（路径部分）。 -/
theorem note043_noncrossing71 {M : ℕ → ℕ → ℚ}
    {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {s wY wZ dY dZ : ℕ → ℕ}
    (hmonoY : ∀ j, dY j ≤ dY (j + 1))
    (hmonoZ : ∀ j, dZ j ≤ dZ (j + 1))
    {b B : ℕ} (hbB : b ≤ B)
    (hstart : dY b < dZ b) (hcatch : dZ B < dY B)
    (hw : ∀ j, b ≤ j → j < B → wY j ≠ wZ j)
    (hY : ∀ j d, dY j ≤ d → d ≤ dY (j + 1) →
      M d j = (p : ℚ) ^ (s d) * (q : ℚ) ^ (wY j))
    (hZ : ∀ j d, dZ j ≤ d → d ≤ dZ (j + 1) →
      M d j = (p : ℚ) ^ (s d) * (q : ℚ) ^ (wZ j)) :
    False := by
  have hlt := path_order_persists71 hmonoY hmonoZ hbB hstart
    (fun j hj1 hj2 => segments_disjoint71 hp hq (hw j hj1 hj2)
      (hY j) (hZ j))
  omega

/-! ## §4 note045 opposite sweep 核 -/

/-- **离散介值**（note045 §1 common vertex 的
引擎）：`δ : ℕ → ℤ` 步长 ≤1，`δ 0 < 0 < δ T`
⇒ 某 `t ≤ T` 使 `δ t = 0`。 -/
theorem exists_zero_of_step71 (δ : ℕ → ℤ) {T : ℕ}
    (hstep : ∀ t, |δ (t + 1) - δ t| ≤ 1)
    (h0 : δ 0 < 0) (hT : 0 < δ T) :
    ∃ t ≤ T, δ t = 0 := by
  induction T with
  | zero => omega
  | succ T ih =>
    by_cases hδT : δ T = 0
    · exact ⟨T, by omega, hδT⟩
    · by_cases hneg : δ T < 0
      · have h := hstep T
        rw [abs_le] at h
        refine ⟨T + 1, le_refl _, ?_⟩
        omega
      · have hpos : 0 < δ T := by omega
        obtain ⟨t, ht, hδt⟩ := ih hpos
        exact ⟨t, by omega, hδt⟩

/-- **common vertex 坐标**（note045 (V)）：
两路径等时 t、等 p 深度 d（d ≤ t）⇒ 共同
q 高度 j = t - d，顶点 (d, j) 且 d + j = t。 -/
theorem common_vertex71 {t d : ℕ} (hd : d ≤ t) :
    ∃ j, d + j = t ∧ j = t - d :=
  ⟨t - d, by omega, rfl⟩

/-- **earlier lists 相等**（note045 §3 首句）：
`K ⊆ I` 于 `[1,d]` 内（以 Finset 包含表述）且
基数相等 ⇒ 两 earlier list 相等。 -/
theorem earlier_lists_eq71 {I K : Finset ℕ}
    (hsub : K ⊆ I) (hcard : K.card = I.card) :
    K = I :=
  Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)

/-- **pushed weight 算术**（note045 §3）：
`M(d,j) = P > 0`、cell 行数 `n / P`（整除形
`P * rows = n`）⇒ pushed origin `M / P = 1`、
pushed total `n / P = rows`。 -/
theorem pushed_weight71 {M P n rows : ℚ}
    (hP : P ≠ 0) (hM : M = P) (hrows : P * rows = n) :
    M / P = 1 ∧ n / P = rows := by
  constructor
  · rw [hM]
    exact div_self hP
  · rw [← hrows]
    field_simp

/-- **raw saturation 两式迫 earlier 计数相等**
（note045 §3）：`p^{sI} q^{wJ} = p^{sK} q^{wL}`
（p q 不同素数）⇒ `sI = sK ∧ wJ = wL`
（唯一分解；此处 p q 互素的幂相等核）。 -/
theorem pow_eq_pow_imp71 {p q a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : p ^ a * q ^ b = p ^ c * q ^ d) :
    a = c ∧ b = d := by
  have hcop : Nat.Coprime p q :=
    (Nat.coprime_primes hp hq).mpr hpq
  have h1 : p ^ a ∣ p ^ c := by
    have hdvd : p ^ a ∣ p ^ c * q ^ d := ⟨q ^ b, h.symm⟩
    exact Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.pow_right d (Nat.Coprime.pow_left a hcop)) hdvd
  have h2 : p ^ c ∣ p ^ a := by
    have hdvd : p ^ c ∣ p ^ a * q ^ b := ⟨q ^ d, h⟩
    exact Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.pow_right b (Nat.Coprime.pow_left c hcop)) hdvd
  have hac : a = c := by
    have e1 := Nat.pow_dvd_pow_iff_le_right hp.two_le |>.mp h1
    have e2 := Nat.pow_dvd_pow_iff_le_right hp.two_le |>.mp h2
    omega
  subst hac
  refine ⟨rfl, ?_⟩
  have hqeq : q ^ b = q ^ d :=
    Nat.mul_left_cancel (pow_pos hp.pos a) h
  exact Nat.pow_right_injective hq.two_le hqeq


/-! ## §5 n=qr h45 已达部分

ambient `H = C_{q²}×C_{r²}`、n=qr。shell mass
按两分量阶分层；Bessel 消费 70B1。 -/

/-- shell mass `μ(i,j)`：阶恰 `(q^i, r^j)` 的
dual 原子总质量。 -/
noncomputable def shellMass71 (m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ)
    (i j : ℕ) : ℚ :=
  ∑ ξ ∈ Finset.univ.filter
      (fun ξ => addOrderOf ξ.1 = q ^ i ∧
        addOrderOf ξ.2 = r ^ j), m ξ

theorem shellMass71_nonneg
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    (hm : ∀ ξ, 0 ≤ m ξ) (i j : ℕ) :
    0 ≤ shellMass71 m i j :=
  Finset.sum_nonneg fun ξ _ => hm ξ

/-- `μ(0,0) = m 0`；weighted family 中 =1。 -/
theorem shellMass71_zero_zero
    (m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ) :
    shellMass71 m 0 0 = m 0 := by
  unfold shellMass71
  have hfilter : Finset.univ.filter
        (fun ξ : ZMod (q ^ 2) × ZMod (r ^ 2) =>
          addOrderOf ξ.1 = q ^ 0 ∧ addOrderOf ξ.2 = r ^ 0)
      = {0} := by
    ext ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      pow_zero, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have e1 : ξ.1 = 0 :=
        AddMonoid.addOrderOf_eq_one_iff.mp h1
      have e2 : ξ.2 = 0 :=
        AddMonoid.addOrderOf_eq_one_iff.mp h2
      exact Prod.ext e1 e2
    · intro h
      subst h
      simp
  rw [hfilter, Finset.sum_singleton]

/-- 正 shell ⇒ 存在正原子（阶恰该层），故每
member 在该原子消失（70B1 Bessel 消费）。 -/
theorem exists_atom_of_shellMass71_pos
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ} {n : ℕ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (h : WeightedFamily45 m n Fam)
    {Y : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} (hY : Y ∈ Fam)
    (hq : 2 ≤ q) (hr : 2 ≤ r)
    {i j : ℕ} (hpos : 0 < shellMass71 m i j)
    (hij : i ≠ 0 ∨ j ≠ 0) :
    ∃ ξ, addOrderOf ξ.1 = q ^ i ∧ addOrderOf ξ.2 = r ^ j ∧
      0 < m ξ ∧ fourierH70 Y ξ = 0 := by
  have hnn := h.1
  unfold shellMass71 at hpos
  obtain ⟨ξ, hξmem, hξpos⟩ :=
    (Finset.sum_pos_iff_of_nonneg
      (fun ξ _ => hnn ξ)).mp hpos
  rw [Finset.mem_filter] at hξmem
  obtain ⟨-, hord1, hord2⟩ := hξmem
  refine ⟨ξ, hord1, hord2, hξpos, ?_⟩
  apply fourierH70_eq_zero_of_atom70 h hY _ hξpos
  intro hξ0
  subst hξ0
  simp at hord1 hord2
  rcases hij with hi | hj
  · apply hi
    by_contra hi'
    have hgt : 1 < q ^ i := Nat.one_lt_pow hi' (by omega)
    omega
  · apply hj
    by_contra hj'
    have hgt : 1 < r ^ j := Nat.one_lt_pow hj' (by omega)
    omega

/-- **energy 恒等式**（Bessel 引擎，无 origin
假设版）：total=n、|Y|=n、m̂ 在 Y 非零差消失
⇒ `Σ_η m(η) |Ŷ(η)|² = n²`。 -/
theorem energy71
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ} {n : ℕ}
    (htot : (∑ ξ, m ξ) = n)
    {Y : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : Y.card = n)
    (hvan : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' →
      ∑ ξ, (m ξ : ℂ) *
        CRTBridge.productChar₂ ξ (y - y') = 0) :
    ∑ η, (m η : ℝ) * Complex.normSq (fourierH70 Y η)
      = (n : ℝ) ^ 2 := by
  classical
  set f : ZMod (q ^ 2) × ZMod (r ^ 2) → ℝ :=
    fun η => (m η : ℝ) * Complex.normSq (fourierH70 Y η)
    with hf
  have henergy : ∑ η, (f η : ℂ) = (n : ℂ) ^ 2 := by
    have hterm : ∀ η : ZMod (q ^ 2) × ZMod (r ^ 2),
        (f η : ℂ) = ∑ y ∈ Y, ∑ y' ∈ Y, (m η : ℂ) *
          CRTBridge.productChar₂ η (y - y') := by
      intro η
      have hnorm : (Complex.normSq (fourierH70 Y η) : ℂ) =
          fourierH70 Y η * star (fourierH70 Y η) := by
        rw [Complex.star_def,
          Complex.normSq_eq_conj_mul_self]
        ring
      have hexpand : fourierH70 Y η *
            star (fourierH70 Y η) =
          ∑ y ∈ Y, ∑ y' ∈ Y,
            CRTBridge.productChar₂ η (y - y') := by
        unfold fourierH70
        rw [star_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro y' _
        rw [productChar₂_symm70 y η,
          productChar₂_symm70 y' η,
          productChar₂_sub_right70]
      show (((m η : ℝ) *
          Complex.normSq (fourierH70 Y η) : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, hnorm, hexpand,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y' _
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun η _ => hterm η),
      Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ => (n : ℂ))
      (fun y hy => ?_)]
    · rw [Finset.sum_const, nsmul_eq_mul, hcard]
      ring
    · rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl
        (g := fun y' => if y' = y then (n : ℂ) else 0)
        (fun y' hy' => ?_)]
      · simp [hy]
      · by_cases hyy : y' = y
        · subst hyy
          rw [if_pos rfl]
          simp only [sub_self, productChar₂_zero_right70,
            mul_one]
          have hsum_m : ∑ η, (m η : ℂ) = (n : ℂ) := by
            rw [← Rat.cast_sum, htot]
            norm_cast
          exact hsum_m
        · rw [if_neg hyy]
          exact hvan y hy y' hy' (Ne.symm hyy)
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  exact henergy

/-- `productChar₂` 对第一变元的加法性。 -/
theorem productChar₂_add_left71
    (x y z : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    CRTBridge.productChar₂ (x + y) z =
      CRTBridge.productChar₂ x z *
        CRTBridge.productChar₂ y z := by
  rw [productChar₂_symm70 (x + y) z,
    productChar₂_add_right70 z x y,
    productChar₂_symm70 z x, productChar₂_symm70 z y]

/-- **atom ≤ 1**（note045 Bessel 首步，n>0、
Fam 非空时）：平移 weight 后 energy 的 origin
项 `m(ξ) n² ≤ n²`。 -/
theorem atom_le_one71
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ} {n : ℕ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (h : WeightedFamily45 m n Fam)
    {Y : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} (hY : Y ∈ Fam)
    (hn : 0 < n)
    (ξ : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    m ξ ≤ 1 := by
  classical
  obtain ⟨hnn, -, htot, hmem⟩ := h
  obtain ⟨hcard, hvan⟩ := hmem Y hY
  -- 平移 weight m'(η) = m(η+ξ)：total 与消失保持
  have htot' : (∑ η, m (η + ξ)) = n := by
    rw [← htot]
    exact Equiv.sum_comp (Equiv.addRight ξ) m
  have hvan' : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' →
      ∑ η, ((m (η + ξ) : ℚ) : ℂ) *
        CRTBridge.productChar₂ η (y - y') = 0 := by
    intro y hy y' hy' hne
    have hreindex :
        ∑ η, ((m (η + ξ) : ℚ) : ℂ) *
            CRTBridge.productChar₂ η (y - y') =
          star (CRTBridge.productChar₂ ξ (y - y')) *
            ∑ θ, (m θ : ℂ) *
              CRTBridge.productChar₂ θ (y - y') := by
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.addRight ξ)
        (fun θ => star (CRTBridge.productChar₂ ξ (y - y')) *
          ((m θ : ℂ) *
            CRTBridge.productChar₂ θ (y - y')))]
      apply Finset.sum_congr rfl
      intro η _
      simp only [Equiv.coe_addRight]
      have hχ : CRTBridge.productChar₂ (η + ξ) (y - y') =
          CRTBridge.productChar₂ η (y - y') *
            CRTBridge.productChar₂ ξ (y - y') :=
        productChar₂_add_left71 η ξ (y - y')
      have hnorm : star (CRTBridge.productChar₂ ξ (y - y')) *
          CRTBridge.productChar₂ ξ (y - y') = 1 := by
        apply star_mul_self_of_norm_one
        unfold CRTBridge.productChar₂
        rw [norm_mul]
        simp [ZMod.stdAddChar_apply, Circle.norm_coe]
      have hterm : star (CRTBridge.productChar₂ ξ (y - y')) *
            ((m (η + ξ) : ℂ) *
              (CRTBridge.productChar₂ η (y - y') *
                CRTBridge.productChar₂ ξ (y - y'))) =
          ((m (η + ξ) : ℚ) : ℂ) *
            CRTBridge.productChar₂ η (y - y') := by
        have hrw : star (CRTBridge.productChar₂ ξ (y - y')) *
              ((m (η + ξ) : ℂ) *
                (CRTBridge.productChar₂ η (y - y') *
                  CRTBridge.productChar₂ ξ (y - y'))) =
            (((m (η + ξ) : ℚ) : ℂ) *
              CRTBridge.productChar₂ η (y - y')) *
              (star (CRTBridge.productChar₂ ξ (y - y')) *
                CRTBridge.productChar₂ ξ (y - y')) := by ring
        rw [hrw, hnorm, mul_one]
      rw [hχ]
      exact hterm.symm
    rw [hreindex, hvan y hy y' hy' hne, mul_zero]
  have henergy := energy71 (m := fun η => m (η + ξ))
    htot' hcard hvan'
  have hfourier0 : fourierH70 Y 0 = (n : ℂ) := by
    unfold fourierH70
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
      (fun y _ => productChar₂_zero_right70 y),
      Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
  have hterm0 : (m (0 + ξ) : ℝ) *
      Complex.normSq (fourierH70 Y 0) ≤ (n : ℝ) ^ 2 := by
    rw [← henergy]
    apply Finset.single_le_sum
      (f := fun η => (m (η + ξ) : ℝ) *
        Complex.normSq (fourierH70 Y η)) _ (Finset.mem_univ 0)
    intro η _
    apply mul_nonneg _ (Complex.normSq_nonneg _)
    exact_mod_cast hnn (η + ξ)
  rw [zero_add, hfourier0] at hterm0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnormSq : Complex.normSq (n : ℂ) = (n : ℝ) ^ 2 := by
    simp [Complex.normSq_apply, pow_two]
  rw [hnormSq] at hterm0
  have hle : (m ξ : ℝ) ≤ 1 := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    apply le_of_mul_le_mul_right _ hpos
    calc (m ξ : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := hterm0
      _ = 1 * (n : ℝ) ^ 2 := by ring
  exact_mod_cast hle

/-- **pure shell 饱和**：shell mass 达到该层
原子数（每原子 ≤1）⇒ 该层每原子 =1 ⇒ 每
member 在该层一切频率消失。note045
`μ(1,0)=p-1` 饱和步的 exact 形（层原子数
即 p-1 的计数在消费处核对）。 -/
theorem fourier_eq_zero_of_shell_saturated71
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ} {n : ℕ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (h : WeightedFamily45 m n Fam)
    {Y : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} (hY : Y ∈ Fam)
    (hn : 0 < n) {i j : ℕ}
    (hsat : shellMass71 m i j =
      ((Finset.univ.filter
        (fun ξ : ZMod (q ^ 2) × ZMod (r ^ 2) =>
          addOrderOf ξ.1 = q ^ i ∧
          addOrderOf ξ.2 = r ^ j)).card : ℚ))
    {ξ : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (hξ1 : addOrderOf ξ.1 = q ^ i)
    (hξ2 : addOrderOf ξ.2 = r ^ j)
    (hξ0 : ξ ≠ 0) :
    m ξ = 1 ∧ fourierH70 Y ξ = 0 := by
  classical
  set s := Finset.univ.filter
    (fun ξ : ZMod (q ^ 2) × ZMod (r ^ 2) =>
      addOrderOf ξ.1 = q ^ i ∧
      addOrderOf ξ.2 = r ^ j) with hs
  have hξmem : ξ ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hξ1, hξ2⟩
  have hsum : ∑ θ ∈ s, (1 - m θ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hshell : shellMass71 m i j = ∑ θ ∈ s, m θ := rfl
    rw [hshell] at hsat
    rw [← hsat]
    ring
  have hterm : ∀ θ ∈ s, 1 - m θ = 0 := by
    have hnn : ∀ θ ∈ s, 0 ≤ 1 - m θ := fun θ _ => by
      have := atom_le_one71 h hY hn θ
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  have hmξ : m ξ = 1 := by
    have := hterm ξ hξmem
    linarith
  exact ⟨hmξ, fourierH70_eq_zero_of_atom70 h hY hξ0
    (by rw [hmξ]; norm_num)⟩

/-- **h45 空 family 形**：Fam 空时结论平凡
（任取 ε）。 -/
theorem h45_empty71
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    (h : WeightedFamily45 m (q * r) (∅ :
      Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2))))) :
    ∃ εq εr : Bool,
      ∀ Z ∈ (∅ : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))),
        OR68 Z (compD68 (q := q) (r := r) εq εr) :=
  ⟨true, true, fun Z hZ => absurd hZ (by simp)⟩

/-- **common ε 组装接口**（note045 结论形）：
每 member 同一 `(εq, εr)` 下 chart 单射且
aligned（CM profile 的 exact 内容，逐 member
明示假设、非新 Prop）⇒ h45 形 common OR。
refinement/alignment 把 member 送到此 profile
是残余本体，见文末。 -/
theorem h45_of_common_profile71
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (h : WeightedFamily45 m (q * r) Fam)
    (εq εr : Bool)
    (hprofile : ∀ Z ∈ Fam,
      Set.InjOn (chart68 (q := q) (r := r) εq εr)
        (↑Z : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧
      aligned68 εq εr Z) :
    ∃ εq' εr' : Bool, ∀ Z ∈ Fam,
      OR68 Z (compD68 (q := q) (r := r) εq' εr') := by
  refine ⟨εq, εr, fun Z hZ => ?_⟩
  obtain ⟨-, -, -, hmem⟩ := h
  obtain ⟨hcard, -⟩ := hmem Z hZ
  obtain ⟨hinj, hal⟩ := hprofile Z hZ
  exact (or68_card_of_tilesWith
    (tilesWith_compD68 hcard hinj hal)).1

/-! ## 回归真调用 -/

/-- 回归：离散介值 + last transition 具体调用。 -/
example :
    (∃ t : ℕ, t ≤ 3 ∧ (t : ℤ) - 2 = 0) ∧
    ∃ r ≤ 2, (r = 0 ∧ (fun i : ℕ => (2 : ℚ) - i) 0 ≤ 0 ∨
        0 < r ∧ 0 < (fun i : ℕ => (2 : ℚ) - i) (r - 1) ∧
          (fun i : ℕ => (2 : ℚ) - i) r ≤ 0) ∧
      ∀ i, r < i → i ≤ 2 →
        (fun i : ℕ => (2 : ℚ) - i) (i - 1) ≤ 0 := by
  refine ⟨exists_zero_of_step71 (fun t => (t : ℤ) - 2)
    (T := 3) (fun t => ?_) (by norm_num) (by norm_num),
    exists_last_transition71 (fun i : ℕ => (2 : ℚ) - i) (d := 2) (by norm_num)⟩
  have h : ((t + 1 : ℕ) : ℤ) - 2 - ((t : ℤ) - 2) = 1 := by
    push_cast
    ring
  rw [h]
  norm_num

/-- 回归：inactive balanced split 整除核具体
（p=2,q=3,s=1,v=1：child 偶、总数 6 不能
2 等分）。 -/
example {c : ℕ} (hchild : 2 ^ 1 ∣ c)
    (htotal : 2 * c = 2 ^ 1 * 3 ^ 1) : False :=
  not_balanced_inactive71 (by norm_num) (by norm_num)
    (by norm_num) hchild htotal

/-- 回归：note043 noncrossing 具体调用
（p=2,q=3、wY/wZ 在 [0,1) 不同、raw identity
两段成立时路径次序反转不可能）。 -/
example {M : ℕ → ℕ → ℚ} {dY dZ : ℕ → ℕ}
    (hmonoY : ∀ j, dY j ≤ dY (j + 1))
    (hmonoZ : ∀ j, dZ j ≤ dZ (j + 1))
    (hstart : dY 0 < dZ 0) (hcatch : dZ 1 < dY 1)
    (hY : ∀ j d, dY j ≤ d → d ≤ dY (j + 1) →
      M d j = (2 : ℚ) ^ d * (3 : ℚ) ^ (if j = 0 then 0 else 1))
    (hZ : ∀ j d, dZ j ≤ d → d ≤ dZ (j + 1) →
      M d j = (2 : ℚ) ^ d * (3 : ℚ) ^ 1) :
    False := by
  apply note043_noncrossing71 (M := M)
    (p := 2) (q := 3) (s := fun d => d)
    (wY := fun j => if j = 0 then 0 else 1)
    (wZ := fun _ => 1)
    (dY := dY) (dZ := dZ) (b := 0) (B := 1)
    (by norm_num) (by norm_num) hmonoY hmonoZ
    (by norm_num) hstart hcatch _ hY hZ
  intro j hj1 hj2
  interval_cases j
  norm_num

/-- 回归：h45 空 family + common profile 组装
真调用（q=3,r=5，m 仅 origin+一原子、Fam 空）。 -/
example :
    ∃ εq εr : Bool,
      ∀ Z ∈ (∅ : Set (Finset (ZMod (3 ^ 2) × ZMod (5 ^ 2)))),
        OR68 Z (compD68 (q := 3) (r := 5) εq εr) := by
  apply h45_empty71 (m := fun ξ =>
    if ξ = 0 then 1 else if ξ = (1, 0) then 14 else 0)
  refine ⟨fun ξ => by
      show (0 : ℚ) ≤ if ξ = 0 then 1 else
        if ξ = (1, 0) then 14 else 0
      by_cases h0 : ξ = 0
      · simp [h0]
      · by_cases h1 : ξ = (1, 0)
        · rw [if_neg h0, if_pos h1]
          norm_num
        · rw [if_neg h0, if_neg h1], ?_, ?_,
    fun Z hZ => absurd hZ (by simp)⟩
  · simp
  · -- total = 15：origin 1 + (1,0) 处 14
    have hsum : ∑ ξ : ZMod (3 ^ 2) × ZMod (5 ^ 2),
        (if ξ = 0 then (1 : ℚ) else
          if ξ = (1, 0) then 14 else 0) = 15 := by
      rw [← Finset.add_sum_erase Finset.univ _
        (Finset.mem_univ (0 : ZMod (3 ^ 2) × ZMod (5 ^ 2)))]
      rw [Finset.sum_eq_single (1, 0)]
      · rw [if_pos rfl, if_neg (by decide : ¬ (((1, 0) :
            ZMod (3 ^ 2) × ZMod (5 ^ 2)) = 0)), if_pos rfl]
        norm_num
      · intro ξ hξmem hξ
        rw [Finset.mem_erase] at hξmem
        simp [hξmem.1, hξ]
      · intro hmem
        exact absurd (Finset.mem_erase.mpr
          ⟨by decide, Finset.mem_univ _⟩) hmem
    exact hsum

#check @L71_pos_of_simul_pos
#check @mu_pos_of_C71_neg
#check @C71_eq_zero_of_simul_zero
#check @exists_last_transition71
#check @S71_neg_propagation
#check @C71_eq_zero_of_S71_zero_ends
#check @not_balanced_inactive71
#check @active_of_mu_pos_inactive71
#check @exists_cost_minimal71
#check @segments_disjoint71
#check @path_order_persists71
#check @note043_noncrossing71
#check @exists_zero_of_step71
#check @common_vertex71
#check @earlier_lists_eq71
#check @pushed_weight71
#check @pow_eq_pow_imp71
#check @shellMass71_zero_zero
#check @exists_atom_of_shellMass71_pos
#check @energy71
#check @atom_le_one71
#check @fourier_eq_zero_of_shell_saturated71
#check @h45_empty71
#check @h45_of_common_profile71
#print axioms L71_pos_of_simul_pos
#print axioms mu_pos_of_C71_neg
#print axioms C71_eq_zero_of_simul_zero
#print axioms exists_last_transition71
#print axioms S71_neg_propagation
#print axioms C71_eq_zero_of_S71_zero_ends
#print axioms not_balanced_inactive71
#print axioms active_of_mu_pos_inactive71
#print axioms exists_cost_minimal71
#print axioms segments_disjoint71
#print axioms path_order_persists71
#print axioms note043_noncrossing71
#print axioms exists_zero_of_step71
#print axioms common_vertex71
#print axioms earlier_lists_eq71
#print axioms pushed_weight71
#print axioms pow_eq_pow_imp71
#print axioms shellMass71_zero_zero
#print axioms exists_atom_of_shellMass71_pos
#print axioms energy71
#print axioms atom_le_one71
#print axioms fourier_eq_zero_of_shell_saturated71
#print axioms h45_empty71
#print axioms h45_of_common_profile71
/-!
## 残余 obligations（精确登记，未证，不 claim false）

forward 仍 conditional；`h45` 本体**未**在本文件
discharge，不拿 h45 当 supply。已真证：note041
§1 的 L/C/S 算术核（last transition、simultaneous
符号分支、no-negative-stopping 与 zero propagation
的传播核）、note042 的 inactive-split 整除核/
zero-cover/cost-minimal 存在性、note043
noncrossing 路径核、note045 opposite-sweep
介值/common-vertex/earlier-list/pushed 算术核、
n=qr 的 shell mass/Bessel 原子/atom≤1/pure shell
饱和/h45 空形与 common-profile 组装接口。

未证（h45 本体所需，逐项）：
1. **physical refinement 本体**（note041 §1）：
   prefix cells 上的 unary/balanced split、
   fresh invariant 的物理传播（本文件传播核的
   步规则假设 `S_i<0 ⇒ C_{i+1}≤0` 等须由
   simultaneous equation + 实际 branching 供给）、
   balanced child 计数相等。§§2–3 的 common
   deletion（exact weighted operation，A2 线
   第一部分）亦未接。
2. **note042 本体**：full active-word independence
   的物理部分（Cartesian tail、prefix determinacy
   (A)）、mandatory charges 的 anchor-star 论证、
   cost-minimal weight 的 union support 与 Haar
   compression 公式。整除核与最小元存在性已证，
   物理输入未证。
3. **note043 本体**：raw vertex identity (1)(2)
   本身（active q step 处 S_d=0、inactive 段
   μ 消失）——本文件只证由 (1)+signature 不同
   推 noncrossing 的路径部分。
4. **note045 本体**：两低纯 shell 情形分析
   （饱和 push/division、恰一正 nonsaturated、
   双正 simultaneous unary、双零 opposite
   orientation）、opposite sweeps 的
   `h_Y(C)<h_Z(C)` 等不等式来源、raw saturation
   (Y) 本体（crossing obstruction）、smaller
   family induction。介值与组装算术已证，
   物理输入未证。
5. **n=qr 特化闭合**：由 weighted family 推出
   每 member 同 ε 的 CM profile
   （`h45_of_common_profile71` 的 hprofile）
   未证；故 `horEven_fullFibre70` 的 h45 假设
   仍在，note222 top-level scope 不变
   （original 五假设 + h45 full-fibre corollary
   分开登记，见派单 audit correction）。
-/
end PaqBRC.SquareBatch71B1
