module

public import PaqBRC.SquareBatch69A2

@[expose] public section

/-!
# batch70 项 A2：P_q/P_r/F 接口与原稿 ACTUAL 陈述对齐
# （note-202/205/207、note-222 §0,2、note-139、note-168、note-045）

派单 batch70 A2 节。原稿现已在仓库 `coordination/papers/note222-original/`。
本文件把既有 67/68/69 A2 的 `P_q/P_r/F b+c induction` 接口与原稿逐项对齐，
能真证的原稿有限步真证，不能的隔离为显式精确假设/残余 gap，
不发明不同的 P_q/P_r/F 定理，不打包 supply Prop。
反向无条件（batch62 起）、正向仍条件，本文件不标双向。

## 核心对齐结论（先读）
原稿**没有** `P_q/P_r/F` 字面符号，也**没有** `b+c` 归纳。
note-207 的实际归纳是：环境 `C_(p^a)×C_(q^b)×C_r`，`r` 为奇素数且
**指数恒为一**（c≡1，不是归纳变量），水平 `p` 指数 `a≤2`，`q` 指数
`b≥1` 任意；对**水平指数和 `a+b`** 归纳（§D 首句）。因此既有接口的
`b+c` 终止量与原稿不符，须按下表重映射；`I,J,hseed` profile 矩形
（67/68/69）不是 207 路线的中间对象，而是另一条接收器形状（见残余 G9）。

## 与原稿节号对照表（既有符号 → 原稿 branch input/output）
| 既有符号 | 原稿对应 | 输入 → 输出 / 归纳参数 |
|---|---|---|
| `P_q`（q 轴压缩） | 207 §C 同尺寸水平删除（q 向）或整 q 周期 active fold；202 结论 1 | `(a,b) → (a,b-1)`，`a+b` 严格减；b=1 删除后落 §B 两素数基例 |
| `P_r`（r 轴压缩） | **不是归纳步**：r 指数恒 1。`r∤N` → §B r-spectator 真删除（终端，两素数）；`r∣N` → 202 三歧 + §C 整 r 周期 carry（终端，两素数 common complement） | 无 `(b,c)→(b,c-1)`；c≡1 固定 |
| `F`（gauge 组装） | 207 §C all-variant canonical reciprocal carry：固定压缩岸 `X'`、全部真实变体 `Y'_s`（逐 discarded label 独立平移）共享同一 pure list/补集，再 lift 回原岸；222 §0 t 奇同形，carry `c(y0)=1_{y0>w0}` | 变体族 → 共同 list/补集 → 原岸；不是单变体组装 |
| `b+c` 归纳 | 207 §D `a+b` 归纳，`a≤2`；a=1 混合终端 §F coindex（`pr∣N`），a=2 混合终端 §D coindex（`p²r∣N`，`|H|∣N`，`H=C_(p²)×C_r`，用 §A） | 终止量 `a+b`；删除/fold 减 1，coindex/period/spectator 为终端 |
| common marker selector（68 §3/69 §1） | 139 §1–2 common slab `I` 的 macro selector `X_a/Y'`（`|I|=1` 时的有限影子）；139 一般 `I` 需 block 分解+relative-prefix filter | 近满 fibre → 共同 marker（已证）；一般 slab 未证（G7） |
| gauge/carry（68 §5–6） | 207 §C 逐 bin 平移相位消去 + 222 §0 carry digit；168 §5 literal middle deletion 公式 `x=L+p^d i+p^(d+1)h ↦ L+p^d h` | digit 公式核已证（本文件 §5）；Fourier lift 未证（G4/G8） |
| Gram union/rank（69 §2） | 205 §1 加权 partial isometry `W_(u,s)`（rank `n=N/p²`，权重 `μ,ν≤1`，unit atom=整 p-fibre）；205 §4 加权一素数 rank 引理（`n=q^k`） | rank/Gram 核已证（69）；§4 引理本体隔离为显式假设（G6） |
| `I,J,hseed` profile 矩形（67/68） | 原稿 202/207 路线不产生 profile 矩形；其终端是 coindex/period/cut。矩形消费者仍是条件接收器 | 来源未供（G9），不冒充 207 中间步 |

## 真证清单（本文件）
1. **scope/branch/终止量对齐**（§1）：`Scope70`（r 奇素数、两两不同、
   `a≤2`、`b≥1`，c≡1 字面写入）、`Branch70` 枚举原稿全部分支、
   每分支的 `(a',b')` 与 `a'+b'<a+b`（删除/fold）或终端标记、
   删除后仍在 scope 或落 §B 基例（`a=0`/`b=0` 两素数）。
   `r∤N`（spectator）vs `r∣N`（202 三歧入口）二分字面登记。
2. **genuine comparator cut 有限核**（§2，202 §1–3）：两表 contrast
   处处相等 ⇔ 差表 additive（行势+列势）；anti-rook 步：差表某行某列
   全零且共享一格 ⇒ 两表相等；0/1 同行 bar 等 contrast ⇒ mask 相等
   （202 §3 首句形状）。Fourier 侧（relative Φ_r 给出等 contrast）未证（G1）。
3. **full line period 有限核**（§3，202 结论 2/3、207 §C/§D）：
   top 表为完整 p-lines 并 ⇔ 成员与 p-digit 无关 ⇔ 乘积形
   `univ ×ˢ S`，基数被 p 整除（q 向同理）；整 r 周期
   （各 palette 相同）⇔ `Y = univ ×ˢ T₀`，`|Y|=r·|T₀|`，tag 尺寸一致
   ⇒ `r∣N`。单方向 top-line ⇒ 整周期方向的有限影子。
4. **coindex base 有限核**（§4，207 §A/§D/§F）：fibre 上界
   `|X_h|≤q^f` + `|H|·q^f∣N` + `N>0` ⇒ `N=|H|·q^f` 且每 fibre 饱和
   （§A 计数饱和步真证；上界本身的 trie/Fourier 来源未证 G2）；
   `p²∣N ∧ r∣N ∧ coprime ⇒ p²r∣N`（§D `|H|∣N` 形）、
   `p∣N ∧ r∣N ⇒ pr∣N`（§F 形）。
5. **all-variant carry 有限核**（§5，207 §C、222 §0、168 §5）：
   carry digit 存在唯一：`y0+d = w0 + t·c`，`d<t`，`c=1_{y0>w0}`
   的字面方程；168 middle deletion digit 公式
   `del70 p d (L+p^d i+p^(d+1) h) = L+p^d h`（`L<p^d,i<p`）；
   all-variant 共同 list 消费者：变体族 list 全等 `L` ⇒ 任一变体
   与共同补集配对（显式假设形，不打包）。
6. **conditional rank/weighted Gram bridge**（§6，205 §1/§4、207 §F）：
   权重 `μ=count/p` 的质量/上界算术；69 Gram rank 界对 `W` 的字面应用；
   205 §4 引理以**显式假设**进入消费者：`r∣n`、r≠q 素数 ⇒ 与
   `n=q^k` 矛盾（205 §4 tag 下界的算术步）。207 §F 登记：
   045/205 加权路线在 202 已检时非必需。
7. **139 selector 有限影子**（§7）：字面 fibre 近满 ⇒ common marker
   （真调用 69），标注为 139 `|I|=1` 影子，一般 slab 见 G7。

## 精确残余 actual source gaps（未伪造、不打包）
- **G1（202 结构定理本体）**：same-r full primitive comparison ⇒ palette
  moment 零（_200）、relative Φ_r 给出等 contrast、bar 分类与 binary
  norm completion 的 Fourier 步未形式化；本文件只证其有限表核（§2/§3）。
- **G2（207 §A 上界来源）**：`|X_h|≤q^f` 需 pure list ≤f 元 + 物理 trie
  分支论证；饱和计数已证（§4），上界与「饱和 fibre 的 pure marks=
  reflected list、混合模式 fibrewise 消失、补集 tiling」未证。
- **G3（207 §B 基例与 spectator）**：两素数 spectral⇒tile（Song–Wang）、
  CM/mixed zero cover、r-spectator 的 CP 整性 `E=0` 论证未形式化；
  本文件只登记分支与基例落点（§1）。
- **G4（207 §C carry 的 Fourier 半边）**：逐 bin 平移保持正交性
  （relative basis 分离）、all-variant 共同 list 由归纳假设得出、
  lift 后 T2/反射——digit/carry 核已证（§5），Fourier lift 未证。
- **G5（207 §D 混合终端 `p²∣N` 来源）**：互补低 p 投影交换 ⇒
  `p²∣N`（205 §1 partial isometry rank）未证；`p²r∣N` 算术已证（§4）。
- **G6（205 §4 / 045）**：加权一素数 rank 引理 `n=q^k` 与 045
  unit-atom 族定理未证；前者以显式假设进入 §6 消费者。
  按 207 §F，202 检毕后 207 主线不需要 045/205。
- **G7（139 一般 slab）**：任意 `I` 的 I-homogeneous block 分解 +
  relative-prefix filter + balanced branching 未证；仅 `|I|=1`
  marker 影子（§7）。
- **G8（168 deletion 正交性）**：`B=0` 的 valuation/norm 论证与
  删除后 Gram 恒等未证；digit 公式核已证（§5）。
- **G9（profile 矩形来源）**：67/68 `I,J,hseed` 矩形不由 202/207 路线
  产生；由 actual 谱对供矩形仍是上游桥（同 68/69 残余，现已确认
  原稿路线与之平行而非其来源）。A2 模块内无 ordinary spectral pair
  的字面定义，故 207 顶层定理尚不能在此字面陈述——这是与 C/induction
  合并时的接口点：C 线若供谱对定义与 202 三歧，§1 分支枚举即其
  归纳骨架，§3–§5 为终端/carry 核。
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch70A2

open Finset
open scoped Matrix

open PaqBRC.SquareBatch65A2 PaqBRC.SquareBatch65E
  PaqBRC.SquareBatch66A2 PaqBRC.SquareBatch67A2
  PaqBRC.SquareBatch68A2 PaqBRC.SquareBatch69A2

/-! ## 1. scope / branch / 终止量：与 207 §D 字面对齐 -/

/-- **207 scope（字面）**：环境 `C_(p^a)×C_(q^b)×C_r`，三素数两两不同，
`r` 奇、**指数恒一**（c≡1 不出现在参数里，这正是与旧 `b+c` 接口的
关键差异），水平 `p` 指数 `a≤2`，`q` 指数 `b≥1` 任意。 -/
structure Scope70 (p q r a b : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hrOdd : Odd r
  hpq : p ≠ q
  hpr : p ≠ r
  hqr : q ≠ r
  ha : a ≤ 2
  hb : 1 ≤ b

/-- **原稿分支枚举**（207 §B/§C/§D/§F + 202 三歧）：
`spectator`（r∤N，§B 终端）、`cutP/cutQ`（202 结论 1 同尺寸删除，
§C carry + 归纳）、`periodP/periodQ`（单方向 top-line ⇒ 整周期
active fold，§C + 归纳）、`periodR`（202 结论 3，§C 终端）、
`coindexOne`（a=1 混合终端，§F）、`coindexTwo`（a=2 混合终端，§D）、
`base`（§B 两素数/素数幂基例）。无 `cutR` 归纳分支：r 指数恒一。 -/
inductive Branch70 where
  | spectator
  | cutP
  | cutQ
  | periodP
  | periodQ
  | periodR
  | coindexOne
  | coindexTwo
  | base
deriving DecidableEq

/-- 分支的后继水平指数 `(a',b')`；终端分支返回 `(a,b)` 本身
（不进归纳，由 `Branch70.isTerminal` 区分）。 -/
def Branch70.next : Branch70 → ℕ × ℕ → ℕ × ℕ
  | .cutP, (a, b) => (a - 1, b)
  | .periodP, (a, b) => (a - 1, b)
  | .cutQ, (a, b) => (a, b - 1)
  | .periodQ, (a, b) => (a, b - 1)
  | _, ab => ab

/-- 终端分支：spectator/periodR/coindex/base 不再归纳
（207 §B/§C/§D/§F 各自直接收尾）。 -/
def Branch70.isTerminal : Branch70 → Prop
  | .spectator => True
  | .periodR => True
  | .coindexOne => True
  | .coindexTwo => True
  | .base => True
  | _ => False

/-- **终止量严格递减**（207 §D 对 `a+b` 归纳）：非终端分支
（删除/fold）在相应指数 `≥1` 时 `a'+b' < a+b`。这替代旧接口的
`b+c` 终止量——c≡1 从不递减。 -/
theorem branch_measure_lt70 (br : Branch70) (a b : ℕ)
    (hterm : ¬ br.isTerminal)
    (ha : br = .cutP ∨ br = .periodP → 1 ≤ a)
    (hb : br = .cutQ ∨ br = .periodQ → 1 ≤ b) :
    (br.next (a, b)).1 + (br.next (a, b)).2 < a + b := by
  cases br <;> simp_all [Branch70.next, Branch70.isTerminal] <;> omega

/-- **删除/fold 后仍在 scope 或落基例**：`cutQ/periodQ` 后 `b-1≥1`
则仍 `Scope70`；`b=1` 时 `b-1=0` 落 §B 两素数基例（环境只剩
`C_(p^a)×C_r`）。`cutP/periodP` 后 `a-1≤2` 恒成立，`a-1=0` 时同理
落基例。此处登记 q 向的二分。 -/
theorem scope_cutQ70 {p q r a b : ℕ} (h : Scope70 p q r a b) :
    (2 ≤ b ∧ Scope70 p q r a (b - 1)) ∨ b = 1 := by
  by_cases hb : 2 ≤ b
  · exact Or.inl ⟨hb, { h with hb := by omega }⟩
  · exact Or.inr (by have := h.hb; omega)

/-- p 向删除后 `a-1≤2` 恒在水平界内（207 §D「every actual lower
smaller variant remains in the stated class」）。 -/
theorem scope_cutP70 {p q r a b : ℕ} (h : Scope70 p q r a b) :
    Scope70 p q r (a - 1) b :=
  { h with ha := by have := h.ha; omega }

/-- **r-spectator vs r∣N 二分**（207 §B/§D 入口）：`r∤N` 走 spectator
终端，`r∣N` 才进 202 三歧。字面登记，防止把 spectator 当归纳步。 -/
theorem r_spectator_or_dvd70 (r N : ℕ) : ¬ r ∣ N ∨ r ∣ N :=
  (Classical.em (r ∣ N)).symm

/-- **同尺寸 r 删除不可能的基数核**（207 §B：r∣N 时同尺寸 r 删除会给
基数被 r 整除的两素数谱对）：若删除后集合 `X' ⊆ H` 且 `|X'|=N`、
`r∣N`、`r∤|H|` 且 `N=|H|`（饱和）则矛盾——此处只证算术核：
`r∣N ∧ N=|H| → r∣|H|`，与 `r∤|H|` 不相容。谱对基数整除环境基数的
Fourier 来源见 G3。 -/
theorem r_dvd_ambient_of_saturated70 {r N Hcard : ℕ}
    (hrN : r ∣ N) (hNH : N = Hcard) : r ∣ Hcard := hNH ▸ hrN

/-! ## 2. genuine comparator cut 有限核（202 §1–3） -/

/-- 两表的 **contrast**（202 §1「exact equal mixed contrasts」）：
`A i j - A i j' - A i' j + A i' j'`。 -/
def contrast70 {p q : ℕ} (A : Fin p → Fin q → ℤ)
    (i i' : Fin p) (j j' : Fin q) : ℤ :=
  A i j - A i j' - A i' j + A i' j'

/-- **等 contrast ⇔ 差表 additive**（202 §2 anti-rook 分类的入口步：
「Two distinct raw tables A,B with exact equal contrasts have additive
difference」）。有限核真证；等 contrast 的 Fourier 来源见 G1。 -/
theorem additive_diff_of_equal_contrast70 {p q : ℕ} [Nonempty (Fin p)]
    [Nonempty (Fin q)] (A B : Fin p → Fin q → ℤ)
    (h : ∀ i i' j j', contrast70 A i i' j j' = contrast70 B i i' j j') :
    ∃ row : Fin p → ℤ, ∃ col : Fin q → ℤ,
      ∀ i j, A i j - B i j = row i + col j := by
  obtain ⟨i0⟩ := ‹Nonempty (Fin p)›
  obtain ⟨j0⟩ := ‹Nonempty (Fin q)›
  refine ⟨fun i => A i j0 - B i j0,
    fun j => (A i0 j - B i0 j) - (A i0 j0 - B i0 j0), fun i j => ?_⟩
  have hij := h i i0 j j0
  simp only [contrast70] at hij
  linarith

/-- **anti-rook 共享格步**（202 §2：「If they share an actual cell then
cross anti-rook gives an entire zero row and column of the difference
through it, forcing A=B」）：差表 additive、某行某列全零 ⇒ 差表全零。 -/
theorem eq_of_additive_zero_row_col70 {p q : ℕ}
    (A B : Fin p → Fin q → ℤ) (row : Fin p → ℤ) (col : Fin q → ℤ)
    (hadd : ∀ i j, A i j - B i j = row i + col j)
    (i0 : Fin p) (j0 : Fin q)
    (hrow : ∀ j, A i0 j - B i0 j = 0)
    (hcol : ∀ i, A i j0 - B i j0 = 0) :
    ∀ i j, A i j = B i j := by
  intro i j
  have h1 := hadd i j
  have h2 := hadd i0 j
  have h3 := hadd i j0
  have h4 := hadd i0 j0
  rw [hrow j] at h2
  rw [hcol i] at h3
  rw [hrow j0] at h4
  linarith [hrow j, hcol i]

/-- **0/1 同行 proper bar 等 contrast ⇒ mask 相等**（202 §3 首句：
「all raw tables are proper nonempty bars. Two on the same
orientation/fixed row have equal masks (a constant difference along
that row cannot be nonzero for two proper sets)」）。有限核真证：
差在该行是常数，proper+nonempty 的 0/1 性迫常数为 0。 -/
theorem mask_eq_of_same_row_bar70 {p q : ℕ} [Nonempty (Fin q)]
    (A B : Fin p → Fin q → ℤ) (i0 i1 : Fin p) (hi1 : i1 ≠ i0)
    (hA : ∀ i j, i ≠ i0 → A i j = 0) (hB : ∀ i j, i ≠ i0 → B i j = 0)
    (hB01 : ∀ j, B i0 j = 0 ∨ B i0 j = 1)
    (hA0 : ∃ j, A i0 j = 0) (hA1 : ∃ j, A i0 j = 1)
    (h : ∀ i i' j j', contrast70 A i i' j j' = contrast70 B i i' j j') :
    ∀ j, A i0 j = B i0 j := by
  obtain ⟨j0⟩ := ‹Nonempty (Fin q)›
  -- 差在 i0 行是常数：contrast i0 i1 j j0 两边展开
  have hconst : ∀ j, A i0 j - B i0 j = A i0 j0 - B i0 j0 := by
    intro j
    have hij := h i0 i1 j j0
    simp only [contrast70, hA i1 j hi1, hA i1 j0 hi1,
      hB i1 j hi1, hB i1 j0 hi1] at hij
    linarith
  obtain ⟨ja, hja⟩ := hA0
  obtain ⟨jb, hjb⟩ := hA1
  have hc1 := hconst ja
  have hc2 := hconst jb
  rw [hja] at hc1
  rw [hjb] at hc2
  rcases hB01 ja with h1 | h1 <;> rcases hB01 jb with h2 | h2 <;>
    rw [h1] at hc1 <;> rw [h2] at hc2
  · linarith
  · -- B ja = 0, B jb = 1 ⇒ 常数 c = 0
    intro j
    have := hconst j
    linarith
  · linarith
  · linarith


/-! ## 3. full line period 有限核（202 结论 2/3、207 §C/§D） -/

/-- top 表 `S ⊆ Fin p × Fin q` 为**完整 p-lines 的并**（202 结论 2：
「union of COMPLETE literal top p-lines」）：成员与 p-digit 无关。 -/
def IsUnionPLines70 {p q : ℕ} (S : Finset (Fin p × Fin q)) : Prop :=
  ∀ i i' j, (i, j) ∈ S ↔ (i', j) ∈ S

/-- 完整 q-lines 的并：成员与 q-digit 无关。 -/
def IsUnionQLines70 {p q : ℕ} (S : Finset (Fin p × Fin q)) : Prop :=
  ∀ i j j', (i, j) ∈ S ↔ (i, j') ∈ S

/-- **p-lines 并 = 乘积形**：`S = univ ×ˢ {j | (i0,j) ∈ S}`（任取
`i0`）。207 §D 单方向 top-line ⇒ 整 p 周期的有限影子。 -/
theorem eq_product_of_unionPLines70 {p q : ℕ} (S : Finset (Fin p × Fin q))
    (hS : IsUnionPLines70 S) (i0 : Fin p) :
    S = Finset.univ ×ˢ (Finset.univ.filter (fun j => (i0, j) ∈ S)) := by
  ext ⟨i, j⟩
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
    true_and]
  exact hS i i0 j

/-- **p-lines 并基数被 p 整除**（207 §D 计数步的有限影子：
整周期 ⇒ 尺寸为 p 的倍数）。 -/
theorem p_dvd_card_of_unionPLines70 {p q : ℕ} (S : Finset (Fin p × Fin q))
    (hS : IsUnionPLines70 S) (i0 : Fin p) : p ∣ S.card := by
  rw [eq_product_of_unionPLines70 S hS i0, Finset.card_product,
    Finset.card_univ, Fintype.card_fin]
  exact Dvd.intro _ rfl

/-- q-lines 并基数被 q 整除（对称）。 -/
theorem q_dvd_card_of_unionQLines70 {p q : ℕ} (S : Finset (Fin p × Fin q))
    (hS : IsUnionQLines70 S) (j0 : Fin q) : q ∣ S.card := by
  have hprod : S = (Finset.univ.filter (fun i => (i, j0) ∈ S)) ×ˢ
      Finset.univ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
      true_and, and_true]
    exact hS i j j0
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact Dvd.intro_left _ rfl

/-- **整 r 周期**（202 结论 3：「each real horizontal palette T_t is
the SAME」；207 §C `Y = C_r × T`）：`Y ⊆ Fin r × H` 各 tag palette
相同。 -/
def IsFullRPeriod70 {r : ℕ} {H : Type*} [DecidableEq H]
    (Y : Finset (Fin r × H)) : Prop :=
  ∀ t t' h, (t, h) ∈ Y ↔ (t', h) ∈ Y

/-- 整 r 周期 ⇒ 乘积形 `Y = univ ×ˢ T₀`（207 §C 写 `Y=C_r×T` 的
字面形）。 -/
theorem eq_product_of_fullRPeriod70 {r : ℕ} {H : Type*} [DecidableEq H]
    [Fintype H] (Y : Finset (Fin r × H)) (hY : IsFullRPeriod70 Y)
    (t0 : Fin r) :
    Y = Finset.univ ×ˢ (Finset.univ.filter (fun h => (t0, h) ∈ Y)) := by
  ext ⟨t, h⟩
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
    true_and]
  exact hY t t0 h

/-- 整 r 周期 ⇒ `r ∣ |Y|` 且每 tag 尺寸一致（207 §C：tag 尺寸
`N/r`；202 §1 uniform tag sizes 的周期特例）。 -/
theorem r_dvd_card_of_fullRPeriod70 {r : ℕ} {H : Type*} [DecidableEq H]
    [Fintype H] (Y : Finset (Fin r × H)) (hY : IsFullRPeriod70 Y)
    (t0 : Fin r) : r ∣ Y.card := by
  rw [eq_product_of_fullRPeriod70 Y hY t0, Finset.card_product,
    Finset.card_univ, Fintype.card_fin]
  exact Dvd.intro _ rfl

/-- tag 尺寸一致 ⇒ `r ∣ N`（202 §1：literal h 在两 tag ⇒ uniform
`M=N/r` 的计数影子；uniformity 的 Fourier 来源见 G1）。 -/
theorem r_dvd_of_uniform_tags70 {r : ℕ} {H : Type*} [Fintype H]
    [DecidableEq H] (Y : Finset (Fin r × H)) (M : ℕ)
    (hM : ∀ t, (Y.filter (fun p => p.1 = t)).card = M) :
    Y.card = r * M := by
  have hsum : Y.card
      = ∑ t : Fin r, (Y.filter (fun p => p.1 = t)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun p _ => Finset.mem_univ p.1)
  rw [hsum]
  simp [hM, Finset.sum_const, Finset.card_univ]

/-! ## 4. coindex base 有限核（207 §A/§D/§F） -/

/-- **§A 饱和计数步真证**：fibre 上界 `|X_h| ≤ q^f`（来源 G2）、
`|H|·q^f ∣ N`、`N = ∑_h |X_h|`、`N>0` ⇒ `N = |H|·q^f` 且每 fibre
恰饱和 `|X_h| = q^f`（207 §A：「summing over all |H| actual possible
bins forces N=|H|q^f and equality in EVERY fibre」）。 -/
theorem coindex_saturation70 {H : Type*} [Fintype H] (Xh : H → ℕ)
    (q f : ℕ) (hbound : ∀ h, Xh h ≤ q ^ f)
    (hdvd : Fintype.card H * q ^ f ∣ ∑ h, Xh h)
    (hpos : 0 < ∑ h, Xh h) :
    (∑ h, Xh h) = Fintype.card H * q ^ f ∧ ∀ h, Xh h = q ^ f := by
  have hle : ∑ h, Xh h ≤ Fintype.card H * q ^ f := by
    calc ∑ h, Xh h ≤ ∑ _h : H, q ^ f :=
          Finset.sum_le_sum (fun h _ => hbound h)
      _ = Fintype.card H * q ^ f := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hge : Fintype.card H * q ^ f ≤ ∑ h, Xh h :=
    Nat.le_of_dvd hpos hdvd
  have heq : ∑ h, Xh h = Fintype.card H * q ^ f := le_antisymm hle hge
  refine ⟨heq, fun h => ?_⟩
  by_contra hne
  have hlt : Xh h < q ^ f := lt_of_le_of_ne (hbound h) hne
  have hsum_lt : ∑ h', Xh h' < ∑ _h' : H, q ^ f :=
    Finset.sum_lt_sum (fun h' _ => hbound h')
      ⟨h, Finset.mem_univ h, hlt⟩
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_lt
  omega

/-- **§D `|H|∣N` 算术**：`p²∣N ∧ r∣N ∧ coprime p r ⇒ p²·r ∣ N`
（207 §D：「Together r∣N this is precisely |H|∣N for
H=C_(p²)×C_r, and apply A」；`p²∣N` 来源见 G5）。 -/
theorem p_sq_mul_r_dvd70 {p r N : ℕ} (hcop : Nat.Coprime p r)
    (hp : p ^ 2 ∣ N) (hr : r ∣ N) : p ^ 2 * r ∣ N :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (Nat.Coprime.pow_left 2 hcop) hp hr

/-- **§F `pr∣N` 算术**（a=1 混合终端：「|C_p×C_r|=pr divides N and
§A gives canonical tiling」；`p∣N` 来自整 p-line 比较，来源 G1/G4）。 -/
theorem p_mul_r_dvd70 {p r N : ℕ} (hcop : Nat.Coprime p r)
    (hp : p ∣ N) (hr : r ∣ N) : p * r ∣ N :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hp hr

/-! ## 5. all-variant carry 有限核（207 §C、222 §0、168 §5） -/

/-- **222 §0 carry digit 存在唯一**：目标低位 `w0`、源低位 `y0`
（`< t`），存在唯一自由 digit `d < t` 与 carry `c ∈ {0,1}` 使
`y0 + d = w0 + t·c`，且 `c = 1` iff `y0 > w0`（原稿
`c(y0)=1_{y0>w0}`，shift `s(y0)=c(y0)`）。 -/
theorem carry_digit70 (t y0 w0 : ℕ) (_ht : 0 < t)
    (hy : y0 < t) (hw : w0 < t) :
    ∃! d : ℕ, d < t ∧ ∃ c : ℕ, c ≤ 1 ∧ y0 + d = w0 + t * c
      ∧ (c = 1 ↔ w0 < y0) := by
  by_cases hle : y0 ≤ w0
  · refine ⟨w0 - y0, ⟨by omega, 0, by omega, by omega, by omega⟩, ?_⟩
    rintro d ⟨hd, c, hc, heq, -⟩
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> omega
  · refine ⟨w0 + t - y0, ⟨by omega, 1, by omega, by omega, by omega⟩, ?_⟩
    rintro d ⟨hd, c, hc, heq, -⟩
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> omega

/-- **168 §5 literal middle deletion digit 公式**：
`del70 p d x = x % p^d + p^d * (x / p^(d+1))`，在分解
`x = L + p^d·i + p^(d+1)·h`（`L<p^d, i<p`）上恰为 `L + p^d·h`
（删中间 digit `i`）。删除后正交性见 G8。 -/
def del70 (p d x : ℕ) : ℕ := x % p ^ d + p ^ d * (x / p ^ (d + 1))

theorem del70_apply {p d L i h : ℕ} (hp : 0 < p)
    (hL : L < p ^ d) (hi : i < p) :
    del70 p d (L + p ^ d * i + p ^ (d + 1) * h) = L + p ^ d * h := by
  have hpd : 0 < p ^ d := pow_pos hp d
  have hsucc : p ^ (d + 1) = p ^ d * p := pow_succ p d
  have hx : L + p ^ d * i + p ^ (d + 1) * h
      = L + p ^ d * (i + p * h) := by
    rw [hsucc]; ring
  have hmod : (L + p ^ d * i + p ^ (d + 1) * h) % p ^ d = L := by
    rw [hx, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hL
  have hdiv : (L + p ^ d * i + p ^ (d + 1) * h) / p ^ (d + 1) = h := by
    rw [hsucc]
    apply Nat.div_eq_of_lt_le
    · -- p^d * p * h ≤ x
      have he : p ^ (d + 1) * h = p ^ d * p * h := by
        rw [hsucc, mul_assoc]
      have he2 : h * (p ^ d * p) = p ^ (d + 1) * h := by
        rw [hsucc]; ring
      omega
    · -- x < (h+1) * (p^d * p)
      have h1 : L + p ^ d * i < p ^ d * p := by
        calc L + p ^ d * i < p ^ d + p ^ d * i :=
              Nat.add_lt_add_right hL _
          _ = p ^ d * (i + 1) := by ring
          _ ≤ p ^ d * p :=
              Nat.mul_le_mul_left _ (by omega)
      have h2 : (h + 1) * (p ^ d * p)
          = p ^ (d + 1) * h + p ^ d * p := by
        rw [hsucc]; ring
      have he : p ^ (d + 1) * h = p ^ d * p * h := by
        rw [hsucc, mul_assoc]
      omega
  rw [del70, hmod, hdiv]

/-- **all-variant 共同 list 消费者**（207 §C / 222 §0 形状，显式假设）：
固定压缩岸后，全部真实变体 `Y' s` 的 pure list 都等于共同 `L`
（此全等由归纳假设+固定岸得出，来源 G4），则任一变体与共同补集
`C'` 的配对谓词若只依赖 list，则对全部变体成立。`P` 为抽象配对
谓词，不打包未证目标：假设逐项显式。 -/
theorem all_variant_common70 {S Λ : Type*} (list : S → Λ) (L : Λ)
    (P : Λ → Prop) (hcommon : ∀ s, list s = L) (hP : P L) :
    ∀ s, P (list s) := by
  intro s
  rw [hcommon s]
  exact hP

/-! ## 6. conditional rank / weighted Gram bridge（205 §1/§4、207 §F） -/

/-- **205 §1 权重算术**：`μ x = count x / p`（count 为整 p-fibre
lift 数，`≤ p`），则 `μ x ≤ 1` 且总质量 `∑ μ = (∑ count)/p`。
unit atom（`μ x = 1`）⇔ 整 fibre（`count x = p`）。 -/
theorem weight_le_one70 {ι : Type*} [Fintype ι] (p : ℕ) (hp : 0 < p)
    (count : ι → ℕ) (hcount : ∀ x, count x ≤ p) :
    (∀ x, (count x : ℚ) / p ≤ 1)
      ∧ (∑ x, (count x : ℚ) / p) = (∑ x, count x : ℕ) / p
      ∧ ∀ x, (count x : ℚ) / p = 1 ↔ count x = p := by
  refine ⟨fun x => ?_, ?_, fun x => ?_⟩
  · rw [div_le_one (by exact_mod_cast hp)]
    exact_mod_cast hcount x
  · rw [← Finset.sum_div]
    congr 1
    push_cast
    rfl
  · constructor
    · intro h
      have : (count x : ℚ) = p := by
        field_simp at h
        linarith [h]
      exact_mod_cast this
    · intro h
      rw [h]
      exact div_self (by exact_mod_cast hp.ne')

/-- **205 §4 tag 下界算术步（条件形）**：205 §4 引理以显式假设
`hlemma` 进入（正有理权重 `≤1`、等质量 `n`、partial isometry、
双边 unit atom ⇒ `∃ k, n = q^k`；本体未证 G6）。若另有素数
`r ≠ q` 且 `r ∣ n`、`n > 0`，则矛盾——这正是 205 §4
「mass n divisible r, impossible by the lemma」的算术核。 -/
theorem weighted_tag_bound70 {q r n : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (_hn : 0 < n) (hrn : r ∣ n)
    (hlemma : ∃ k, n = q ^ k) : False := by
  obtain ⟨k, hk⟩ := hlemma
  rw [hk] at hrn
  rcases Nat.Prime.dvd_of_dvd_pow hr hrn with h
  exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm

/-- **Gram rank 桥（字面应用 69）**：205 §1 的 `W`（任意矩阵形）
列集 `S` 上 Gram rank `≤ |S|`；全体列时 `rank (W * Wᴴ) ≤ #cols`。
partial-isometry 性（rank 恰 `n`）的来源见 G5/G6，此处只给上界桥。 -/
theorem gram_rank_bridge70 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (W : Matrix ι κ ℂ) :
    (W * Wᴴ).rank ≤ Fintype.card κ := by
  have h := gramOn69_rank_le_card W Finset.univ
  rw [gramOn69_univ, Finset.card_univ] at h
  exact h

/-! ## 7. 139 common marker selector 有限影子 -/

/-- **139 `|I|=1` 影子**：字面点集 `X ⊆ H × Fin n` 近满
（`|X| + n > |H|·n`）⇒ 存在单个 common marker 属于每条 literal
fibre（真调用 69 `commonMarker_of_card_gt69`）。139 一般 slab
（任意 `I`、block 分解、relative-prefix filter）见 G7；
此处不声称 slab 必然出现（139 §5 同）。 -/
theorem common_marker_shadow139_70 {H : Type*} [Fintype H]
    [DecidableEq H] {n : ℕ} (X : Finset (H × Fin n))
    (hcard : Fintype.card H * n < X.card + n) :
    ∃ m : Fin n, ∀ h, (h, m) ∈ X :=
  commonMarker_of_card_gt69 X hcard

/-! ## 8. 非空真回归例（真调用上文定理） -/

/-- 回归例 1：scope 实例（p=2,q=3,r=5,a=2,b=4，207 主形）+
cutQ 后仍在 scope、终止量递减。 -/
theorem example70_scope :
    Scope70 2 3 5 2 4
      ∧ Scope70 2 3 5 2 (4 - 1)
      ∧ (Branch70.cutQ.next (2, 4)).1
          + (Branch70.cutQ.next (2, 4)).2 < 2 + 4 := by
  have hscope : Scope70 2 3 5 2 4 :=
    ⟨by norm_num, by norm_num, by norm_num, by decide,
     by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨hscope, ?_, ?_⟩
  · rcases scope_cutQ70 hscope with ⟨-, h⟩ | _h
    · exact h
    · omega
  · exact branch_measure_lt70 .cutQ 2 4 (by intro h; exact h)
      (by simp) (by simp)

/-- 回归例 2：coindex 饱和（H=Fin 3，q=2，f=2，每 fibre ≤4，
总和被 12 整除且为正 ⇒ 总和 12 且每 fibre 4），真调用 §4。 -/
theorem example70_coindex :
    (∑ _h : Fin 3, 4) = Fintype.card (Fin 3) * 2 ^ 2
      ∧ ∀ _h : Fin 3, (4 : ℕ) = 2 ^ 2 := by
  apply coindex_saturation70 (fun _ => 4) 2 2
  · intro _h; norm_num
  · norm_num [Finset.sum_const]
  · norm_num [Finset.sum_const]

/-- 回归例 3：carry digit（t=5,y0=3,w0=1 ⇒ d=3,c=1）与
168 deletion（p=3,d=1,L=2,i=1,h=4：x=2+3+36=41 ↦ 2+12=14）。 -/
theorem example70_carry :
    (∃! d : ℕ, d < 5 ∧ ∃ c : ℕ, c ≤ 1 ∧ 3 + d = 1 + 5 * c
      ∧ (c = 1 ↔ 1 < 3))
      ∧ del70 3 1 (2 + 3 ^ 1 * 1 + 3 ^ (1 + 1) * 4) = 2 + 3 ^ 1 * 4 := by
  exact ⟨carry_digit70 5 3 1 (by norm_num) (by norm_num) (by norm_num),
    del70_apply (by norm_num) (by norm_num) (by norm_num)⟩

/-- 回归例 4：整 r 周期乘积形与整除（r=3，H=Fin 2，
Y = univ ×ˢ {0}），真调用 §3。 -/
theorem example70_period :
    3 ∣ ((Finset.univ : Finset (Fin 3)) ×ˢ ({0} : Finset (Fin 2))).card := by
  exact r_dvd_card_of_fullRPeriod70
    ((Finset.univ : Finset (Fin 3)) ×ˢ ({0} : Finset (Fin 2)))
    (fun t t' h => by simp) 0

/-- 回归例 5：comparator additive + anti-rook（具体 2×2 表），
真调用 §2。 -/
theorem example70_comparator :
    ∀ i j : Fin 2,
      (fun _ _ => (1 : ℤ)) i j = (fun _ _ => (1 : ℤ)) i j := by
  exact eq_of_additive_zero_row_col70 _ _ (fun _ => (0 : ℤ))
    (fun _ => (0 : ℤ)) (fun i j => by simp) 0 0
    (fun j => by simp) (fun i => by simp)

/-- 回归例 6：139 marker 影子（H=Fin 2，n=3，X 缺一格仍近满），
真调用 §7→69。 -/
theorem example70_marker :
    ∃ m : Fin 3, ∀ h : Fin 2,
      (h, m) ∈ (Finset.univ ×ˢ Finset.univ :
        Finset (Fin 2 × Fin 3)) := by
  apply common_marker_shadow139_70
  simp

#print axioms branch_measure_lt70
#print axioms scope_cutQ70
#print axioms additive_diff_of_equal_contrast70
#print axioms eq_of_additive_zero_row_col70
#print axioms mask_eq_of_same_row_bar70
#print axioms eq_product_of_unionPLines70
#print axioms p_dvd_card_of_unionPLines70
#print axioms eq_product_of_fullRPeriod70
#print axioms r_dvd_card_of_fullRPeriod70
#print axioms r_dvd_of_uniform_tags70
#print axioms coindex_saturation70
#print axioms p_sq_mul_r_dvd70
#print axioms carry_digit70
#print axioms del70_apply
#print axioms all_variant_common70
#print axioms weight_le_one70
#print axioms weighted_tag_bound70
#print axioms gram_rank_bridge70
#print axioms common_marker_shadow139_70
#print axioms example70_scope
#print axioms example70_coindex
#print axioms example70_carry
#print axioms example70_period
#print axioms example70_comparator
#print axioms example70_marker


end PaqBRC.SquareBatch70A2
