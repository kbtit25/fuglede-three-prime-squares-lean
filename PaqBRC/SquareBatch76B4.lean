module

public import PaqBRC.SquareBatch75B7
public import PaqBRC.SquareBatch62B4

@[expose] public section

/-!
# 三平方 batch76 线 B4：note-221 Two 后半
（common-smallest / largest / middle 不等式实际矛盾 +
One/Two 轴置换与假设对齐只证一次）

派单 batch76 B 节 B3/B4 + note-221 §§3–5。B3 负责
local full cube、跨型耦合消失、同型 matching palette、
线限制秩=迹=源标签；本文件负责其后的实际矛盾收尾
与对齐，目标与 B3 合闭 `TwoType221Core11`。

本文件真证（无条件部分）：
1. **对齐只证一次**（One/Two 共用）：对型见证立方
   的顶位异同杀一切错位 `hstruct` 支——One 型平面
   常数轴与见证顶差冲突、Two 型公共轴单射与见证
   公共顶同冲突。故 `hcase` 支与 `hstruct` 支必同
   指标（组装定理内逐案消费，B1 可直接引用本节
   错位杀引理，勿重复证）。
2. **中心线轴向 + 正质量**：吸收分拆中两轴中心块
   为空、中心正 ⇒ 中心基数 ≥ 剩余轴素数（整线）。
3. **轴通用三情形收尾**（§§3/4/5 不等式本体，
   `A` 公共轴、`B,C` 另两轴）：最小支 `qr∣m−1`
   型、最大支整除型、中间支迹路由 + 中心比 +
   `(B,A,C)=(2,3,5)` + 中心 `≥C` 与 `N≤90` 冲突。
   三个公共轴位置（P/Q/R）皆由同一通用定理实例化，
   不做几何置换搬运、不重复三份算术。
4. **组装**：`twoType221Core11_of_b3`——B3 接口以
   显式假设（中间定理）写入签名：每公共轴支 B3
   供给三情形数值包之一（见签名登记），本文件
   对齐 + 收尾得原签名 `TwoType221Core11`。
   接口非新 supply Prop、不藏假设；B3 交付后以其
   定理实例化即无条件闭合。

无 sorry/admit/custom axiom/新 supply Prop；不改
历史定义。残余登记见文末。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch76B4

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch62B4 (CenterAbsorption)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 对型见证顶位事实（对齐基础，One/Two 共用） -/

/-- 对型见证两点同低位、异同顶位由 `topDiffSet` 读出：
`01` 型顶 P/Q 异、顶 R 同。 -/
theorem pair01_top_facts {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType01 X) :
    ∃ x ∈ X, ∃ x' ∈ X, x ≠ x' ∧
      lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧
      topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
      topR x = topR x' := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h
  have hmem : ∀ i : Fin 3, i ∈ SquareBatch2B.topDiffSet x x' ↔
      i = 0 ∨ i = 1 := by
    intro i
    rw [hS]
    simp [Finset.mem_insert, Finset.mem_singleton]
  have hP : topP x ≠ topP x' := by
    have := (hmem 0).mpr (Or.inl rfl)
    rwa [SquareBatch2B.mem_topDiffSet] at this
  have hQ : topQ x ≠ topQ x' := by
    have := (hmem 1).mpr (Or.inr rfl)
    rwa [SquareBatch2B.mem_topDiffSet] at this
  have hR : topR x = topR x' := by
    by_contra hne
    have h2mem : (2 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [SquareBatch2B.mem_topDiffSet]
      simpa using hne
    rcases (hmem 2).mp h2mem with h | h <;> simp at h
  exact ⟨x, hx, x', hx', fun he => hP (by rw [he]),
    h1, h2, h3, hP, hQ, hR⟩

/-- `02` 型：顶 P/R 异、顶 Q 同。 -/
theorem pair02_top_facts {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType02 X) :
    ∃ x ∈ X, ∃ x' ∈ X, x ≠ x' ∧
      lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧
      topP x ≠ topP x' ∧ topQ x = topQ x' ∧
      topR x ≠ topR x' := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h
  have hmem : ∀ i : Fin 3, i ∈ SquareBatch2B.topDiffSet x x' ↔
      i = 0 ∨ i = 2 := by
    intro i
    rw [hS]
    simp [Finset.mem_insert, Finset.mem_singleton]
  have hP : topP x ≠ topP x' := by
    have := (hmem 0).mpr (Or.inl rfl)
    rwa [SquareBatch2B.mem_topDiffSet] at this
  have hR : topR x ≠ topR x' := by
    have := (hmem 2).mpr (Or.inr rfl)
    rwa [SquareBatch2B.mem_topDiffSet] at this
  have hQ : topQ x = topQ x' := by
    by_contra hne
    have h1mem : (1 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [SquareBatch2B.mem_topDiffSet]
      simpa using hne
    rcases (hmem 1).mp h1mem with h | h <;> simp at h
  exact ⟨x, hx, x', hx', fun he => hP (by rw [he]),
    h1, h2, h3, hP, hQ, hR⟩

/-- `12` 型：顶 Q/R 异、顶 P 同。 -/
theorem pair12_top_facts {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType12 X) :
    ∃ x ∈ X, ∃ x' ∈ X, x ≠ x' ∧
      lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧
      topP x = topP x' ∧ topQ x ≠ topQ x' ∧
      topR x ≠ topR x' := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h
  have hmem : ∀ i : Fin 3, i ∈ SquareBatch2B.topDiffSet x x' ↔
      i = 1 ∨ i = 2 := by
    intro i
    rw [hS]
    simp [Finset.mem_insert, Finset.mem_singleton]
  have hQ : topQ x ≠ topQ x' := by
    have := (hmem 1).mpr (Or.inl rfl)
    rwa [SquareBatch2B.mem_topDiffSet] at this
  have hR : topR x ≠ topR x' := by
    have := (hmem 2).mpr (Or.inr rfl)
    rwa [SquareBatch2B.mem_topDiffSet] at this
  have hP : topP x = topP x' := by
    by_contra hne
    have h0mem : (0 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [SquareBatch2B.mem_topDiffSet]
      simpa using hne
    rcases (hmem 0).mp h0mem with h | h <;> simp at h
  exact ⟨x, hx, x', hx', fun he => hQ (by rw [he]),
    h1, h2, h3, hP, hQ, hR⟩

/-- 见证两点同属其低位立方。 -/
theorem mem_cube_of_lows {X : Finset (Sq p q r)} {x x' : Sq p q r}
    (hx : x ∈ X) (hx' : x' ∈ X)
    (h1 : lowP x = lowP x') (h2 : lowQ x = lowQ x')
    (h3 : lowR x = lowR x') :
    x ∈ cube X (lowP x) (lowQ x) (lowR x) ∧
    x' ∈ cube X (lowP x) (lowQ x) (lowR x) := by
  constructor
  · simp [cube, hx]
  · simp [cube, hx', ← h1, ← h2, ← h3]

/-! ## §2 错位杀引理（One 平面常数轴 / Two 公共轴单射）

One `hstruct` 三支的常数轴依次为 R/Q/P；Two
`hstruct` 三支的公共单射轴依次为 P/Q/R。下列
引理逐一杀错位组合，B1（One）与本文件组装
（Two）共用，不重复证。 -/

/-- `01` 见证杀「每立方顶 Q 常数」（One 支2 / 平面 PR）。 -/
theorem pair01_not_constQ_cube {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType01 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v := by
  intro hconst
  obtain ⟨x, hx, x', hx', -, h1, h2, h3, -, hQ, -⟩ :=
    pair01_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hQ (hconst _ _ _ x hm x' hm')

/-- `01` 见证杀「每立方顶 P 常数」（One 支3 / 平面 QR）。 -/
theorem pair01_not_constP_cube {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType01 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v := by
  intro hconst
  obtain ⟨x, hx, x', hx', -, h1, h2, h3, hP, -, -⟩ :=
    pair01_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hP (hconst _ _ _ x hm x' hm')

/-- `02` 见证杀「每立方顶 R 常数」（One 支1 / 平面 PQ）。 -/
theorem pair02_not_constR_cube {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType02 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v := by
  intro hconst
  obtain ⟨x, hx, x', hx', -, h1, h2, h3, -, -, hR⟩ :=
    pair02_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hR (hconst _ _ _ x hm x' hm')

/-- `02` 见证杀「每立方顶 P 常数」（One 支3）。 -/
theorem pair02_not_constP_cube {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType02 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v := by
  intro hconst
  obtain ⟨x, hx, x', hx', -, h1, h2, h3, hP, -, -⟩ :=
    pair02_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hP (hconst _ _ _ x hm x' hm')

/-- `12` 见证杀「每立方顶 R 常数」（One 支1）。 -/
theorem pair12_not_constR_cube {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType12 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v := by
  intro hconst
  obtain ⟨x, hx, x', hx', -, h1, h2, h3, -, -, hR⟩ :=
    pair12_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hR (hconst _ _ _ x hm x' hm')

/-- `12` 见证杀「每立方顶 Q 常数」（One 支2）。 -/
theorem pair12_not_constQ_cube {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType12 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v := by
  intro hconst
  obtain ⟨x, hx, x', hx', -, h1, h2, h3, -, hQ, -⟩ :=
    pair12_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hQ (hconst _ _ _ x hm x' hm')

/-- `12` 见证杀「每立方顶 P 单射」（Two 支1 公共 P
错位：见证顶 P 同而两点异）。 -/
theorem pair12_not_injP_cube {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType12 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      u ≠ v → topP u ≠ topP v := by
  intro hinj
  obtain ⟨x, hx, x', hx', hne, h1, h2, h3, hP, -, -⟩ :=
    pair12_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hinj _ _ _ x hm x' hm' hne hP

/-- `02` 见证杀「每立方顶 Q 单射」（Two 支2 公共 Q 错位）。 -/
theorem pair02_not_injQ_cube {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType02 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      u ≠ v → topQ u ≠ topQ v := by
  intro hinj
  obtain ⟨x, hx, x', hx', hne, h1, h2, h3, -, hQ, -⟩ :=
    pair02_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hinj _ _ _ x hm x' hm' hne hQ

/-- `01` 见证杀「每立方顶 R 单射」（Two 支3 公共 R 错位）。 -/
theorem pair01_not_injR_cube {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType01 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      u ≠ v → topR u ≠ topR v := by
  intro hinj
  obtain ⟨x, hx, x', hx', hne, h1, h2, h3, -, -, hR⟩ :=
    pair01_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hinj _ _ _ x hm x' hm' hne hR

/-! ## §3 中心线轴向 + 正质量

note-221 §1：每非空立方大小 = 较小活跃素数且该轴
中心线质量为零；故二型三情形中心全为一轴线并
（最小/最大支公共轴线、中间支最大轴线）。B3 供给
「两轴中心块为空」后，本节给数值形：中心正 ⇒
中心基数 ≥ 剩余轴素数。中间支 `(2,3,5)` 收尾
正是中心 `=1` 与中心 `≥5` 冲突。 -/

/-- 整线并正质量下界：不交整线（每线基数 `L`）之并
非空 ⇒ 基数 `≥ L`。 -/
theorem le_card_of_lineUnion_gen {S : Finset (Sq p q r)} {L : ℕ}
    {lines : Finset (Finset (Sq p q r))}
    (hcard : ∀ ℓ ∈ lines, ℓ.card = L)
    (hS : S = lines.biUnion id) (hpos : 0 < S.card) :
    L ≤ S.card := by
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  rw [hS, Finset.mem_biUnion] at hy
  obtain ⟨ℓ, hℓ, hyℓ⟩ := hy
  have hsub : ℓ ⊆ S := by
    rw [hS]
    exact Finset.subset_biUnion_of_mem id hℓ
  rw [← hcard ℓ hℓ]
  exact Finset.card_le_card hsub

/-- 中心全 `p` 线（`cQ = cR = ∅`）+ 中心正 ⇒ `p ≤ 中心`。 -/
theorem le_center_card_of_absP_only {Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (habs : CenterAbsorption Y cP cQ cR)
    (hcQ : cQ = ∅) (hcR : cR = ∅)
    (hpos : 0 < (centerCube Y).card) :
    p ≤ (centerCube Y).card := by
  obtain ⟨lines, hlines, -, hcP⟩ := habs.hlinesP
  have hcenter : centerCube Y = lines.biUnion id := by
    have h := habs.hunion
    rw [hcQ, hcR] at h
    simp at h
    rw [← h, hcP]
  exact le_card_of_lineUnion_gen
    (fun ℓ hℓ => by
      obtain ⟨w, rfl⟩ := hlines ℓ hℓ
      exact card_lineP hp.pos w)
    hcenter hpos

/-- 中心全 `q` 线（`cP = cR = ∅`）+ 中心正 ⇒ `q ≤ 中心`。 -/
theorem le_center_card_of_absQ_only {Y cP cQ cR : Finset (Sq p q r)}
    (hq : q.Prime) (habs : CenterAbsorption Y cP cQ cR)
    (hcP : cP = ∅) (hcR : cR = ∅)
    (hpos : 0 < (centerCube Y).card) :
    q ≤ (centerCube Y).card := by
  obtain ⟨lines, hlines, -, hcQ⟩ := habs.hlinesQ
  have hcenter : centerCube Y = lines.biUnion id := by
    have h := habs.hunion
    rw [hcP, hcR] at h
    simp at h
    rw [← h, hcQ]
  exact le_card_of_lineUnion_gen
    (fun ℓ hℓ => by
      obtain ⟨w, rfl⟩ := hlines ℓ hℓ
      exact card_lineQ hq.pos w)
    hcenter hpos

/-- 中心全 `r` 线（`cP = cQ = ∅`）+ 中心正 ⇒ `r ≤ 中心`。
中间支（公共轴中间、最大轴 `r`）收尾消费此形。 -/
theorem le_center_card_of_absR_only {Y cP cQ cR : Finset (Sq p q r)}
    (hr : r.Prime) (habs : CenterAbsorption Y cP cQ cR)
    (hcP : cP = ∅) (hcQ : cQ = ∅)
    (hpos : 0 < (centerCube Y).card) :
    r ≤ (centerCube Y).card := by
  obtain ⟨lines, hlines, -, hcR⟩ := habs.hlinesR
  have hcenter : centerCube Y = lines.biUnion id := by
    have h := habs.hunion
    rw [hcP, hcQ] at h
    simp at h
    rw [← h, hcR]
  exact le_card_of_lineUnion_gen
    (fun ℓ hℓ => by
      obtain ⟨w, rfl⟩ := hlines ℓ hℓ
      exact card_lineR hr.pos w)
    hcenter hpos

/-! ## §4 轴通用三情形收尾（note-221 §§3–5 不等式本体）

`A` = 公共轴素数，`B, C` = 另两轴素数。三个公共
轴位置共用同一组通用定理（实例化 `A,B,C`），
不做几何置换搬运。几何输入（`aA=A`、`N=A²m`、
整除、迹方程、满线、中心线向）由 B3 供给，
登记于组装签名；本节只消费数值形。 -/

/-- **§3 公共最小支通用收尾**：`A` 最小，
`aA = A`、`N = A²m`、`2 ≤ m ≤ min B C` 与两 mask
⇒ `BC ∣ m−1` 型矛盾（75B7 通用实例化）。 -/
theorem two_smallest_false_gen {A B C aA aB aC N m : ℕ}
    (hA : A.Prime) (hB : B.Prime) (hC : C.Prime)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hmaskB : N = A * aA + B * aB)
    (hmaskC : N = A * aA + C * aC)
    (haA : aA = A) (hN : N = A ^ 2 * m)
    (hm2 : 2 ≤ m) (hmB : m ≤ B) (hmC : m ≤ C) :
    False := by
  haveI : NeZero A := ⟨hA.pos.ne'⟩
  haveI : NeZero B := ⟨hB.pos.ne'⟩
  haveI : NeZero C := ⟨hC.pos.ne'⟩
  exact SquareBatch75B7.two_type_smallest_arith hA hB hC
    hAB hAC hBC hmaskB hmaskC haA hN hm2 hmB hmC

/-- **§§4–5 公共最大支通用收尾**：`A` 最大，
`B < C`、`A ∣ aB`（整块迹整数）、`C ∣ aB`（mask）、
`aB ≤ A·B`（`d=1` 纤维界）、`aB > 0` ⇒ 矛盾。 -/
theorem two_largest_false_gen {A B C aB : ℕ}
    (hA : A.Prime) (hC : C.Prime) (hAC : A ≠ C)
    (haB : 0 < aB) (hdvdA : A ∣ aB) (hdvdC : C ∣ aB)
    (hle : aB ≤ A * B) (hBC : B < C) :
    False := by
  haveI : NeZero A := ⟨hA.pos.ne'⟩
  haveI : NeZero B := ⟨fun hB0 => by rw [hB0, mul_zero] at hle; omega⟩
  haveI : NeZero C := ⟨hC.pos.ne'⟩
  exact SquareBatch75B7.two_type_largest_arith hA hC hAC
    haB hdvdA hdvdC hle hBC

/-- **§5 公共中间支通用收尾（实际矛盾）**：
`B < A < C`（`A` 公共中间轴），两 mask + 星形分解
+ 线迹方程 `N·dC = mC·(B·aB)`、`N·dB = mB·(A·aA)`
+ 满线 `d≥2 ⇒ m=` 活跃素数 + 中心正且中心全
`C` 线（`C ≤ z`，§3）+ 立方界 `N ≤ A·(ABC)`
⇒ 矛盾。路由（65C2）：`β = 1/2` 或 `β = 1/B`；
后者 `B ≥ 3` 时中心比为负、`B = 2` 时即前者；
前者中心比正给倒数和 `> 1`，素数强制
`(B,A,C) = (2,3,5)`、`60z = N ≤ 90`，与 `z ≥ C = 5`
冲突。 -/
theorem two_middle_false_gen
    {A B C aA aB aC z N mB mC dB dC : ℕ}
    (hA : A.Prime) (hB : B.Prime) (hC : C.Prime)
    (hBA : B < A) (hAC : A < C)
    (haA : 0 < aA) (haB : 0 < aB) (haC : 0 < aC)
    (hz : 0 < z) (hzC : C ≤ z)
    (hmaskB : N = A * aA + B * aB)
    (hmaskC : N = A * aA + C * aC)
    (hstar : N = z + (A - 1) * aA + (B - 1) * aB +
      (C - 1) * aC)
    (hNle : N ≤ A * (A * B * C))
    (hmB : 0 < mB) (hmC : 0 < mC)
    (hmBle : mB ≤ B) (hmCle : mC ≤ C)
    (hdB : 0 < dB) (hdC : 0 < dC)
    (htraceC : N * dC = mC * (B * aB))
    (htraceB : N * dB = mB * (A * aA))
    (hfullC : 2 ≤ dC → mC = C)
    (hfullB : 2 ≤ dB → mB = B) :
    False := by
  have hBC : B < C := hBA.trans hAC
  obtain ⟨-, -, -, -, hcenter⟩ :=
    SquareBatch65C2.two_type_beta_package hA.pos hB.pos
      hC.pos haA haB haC hmaskB hmaskC hstar
  rcases SquareBatch65C2.two_type_rank_routing hB hC hBC
      hA.pos haA haB haC hmaskB hmaskC hstar
      hmB hmC hmBle hmCle hdB hdC htraceC htraceB
      hfullC hfullB with
    ⟨hβ, -, -, -, -⟩ | ⟨hβ, -, -, -⟩
  · -- β = 1/2：中心比正 ⇒ 倒数和 > 1 ⇒ (B,A,C)=(2,3,5)
    have hNpos : (0 : ℚ) < N := by
      rw [hmaskB]
      exact_mod_cast Nat.add_pos_left (Nat.mul_pos hA.pos haA) _
    have hzposQ : (0 : ℚ) < (z : ℚ) / N :=
      div_pos (by exact_mod_cast hz) hNpos
    rw [hcenter, hβ] at hzposQ
    have hAq : (0 : ℚ) < A := by exact_mod_cast hA.pos
    have hBq : (0 : ℚ) < B := by exact_mod_cast hB.pos
    have hCq : (0 : ℚ) < C := by exact_mod_cast hC.pos
    have heq : (1 - (1 : ℚ) / 2) / A + (1 / 2) / B +
        (1 / 2) / C - 1 / 2 =
        (1 / 2) * (1 / A + 1 / B + 1 / C - 1) := by
      field_simp
      ring
    rw [heq] at hzposQ
    have hsum : (1 : ℚ) < 1 / A + 1 / B + 1 / C := by
      linarith
    haveI : NeZero A := ⟨hA.pos.ne'⟩
    haveI : NeZero B := ⟨hB.pos.ne'⟩
    haveI : NeZero C := ⟨hC.pos.ne'⟩
    obtain ⟨hA3, hB2, hC5⟩ :=
      SquareBatch75B7.middle_primes_eq_325 hA hB hC hBA hAC
        hsum
    -- 中心比 = 1/60，60z = N ≤ 90，但 z ≥ C = 5
    have h60 : (z : ℚ) / N = 1 / 60 := by
      rw [hcenter, hβ, hA3, hB2, hC5]
      norm_num
    have hNne : (N : ℚ) ≠ 0 := hNpos.ne'
    field_simp at h60
    have h60' : z * 60 = N := by
      have h : ((z * 60 : ℕ) : ℚ) = N := by
        push_cast
        linarith [h60]
      exact_mod_cast h
    rw [hA3, hB2, hC5] at hNle
    rw [hC5] at hzC
    omega
  · -- β = 1/B：B = 2 时即 β = 1/2 支（同上收尾经
    -- 中心比正）；B ≥ 3 时中心比为负排除
    by_cases hB2 : B = 2
    · have hβ' : (B * aB : ℚ) / N = 1 / 2 := by
        rw [hβ, hB2]
        norm_num
      have hNpos : (0 : ℚ) < N := by
        rw [hmaskB]
        exact_mod_cast Nat.add_pos_left
          (Nat.mul_pos hA.pos haA) _
      have hzposQ : (0 : ℚ) < (z : ℚ) / N :=
        div_pos (by exact_mod_cast hz) hNpos
      rw [hcenter, hβ'] at hzposQ
      have heq : (1 - (1 : ℚ) / 2) / A + (1 / 2) / B +
          (1 / 2) / C - 1 / 2 =
          (1 / 2) * (1 / A + 1 / B + 1 / C - 1) := by
        field_simp
        ring
      rw [heq] at hzposQ
      have hsum : (1 : ℚ) < 1 / A + 1 / B + 1 / C := by
        linarith
      haveI : NeZero A := ⟨hA.pos.ne'⟩
      haveI : NeZero B := ⟨hB.pos.ne'⟩
      haveI : NeZero C := ⟨hC.pos.ne'⟩
      obtain ⟨hA3, -, hC5⟩ :=
        SquareBatch75B7.middle_primes_eq_325 hA hB hC hBA hAC
          hsum
      have h60 : (z : ℚ) / N = 1 / 60 := by
        rw [hcenter, hβ', hA3, hB2, hC5]
        norm_num
      have hNpos' : (0 : ℚ) < N := hNpos
      have hNne : (N : ℚ) ≠ 0 := hNpos'.ne'
      field_simp at h60
      have h60' : z * 60 = N := by
        have h : ((z * 60 : ℕ) : ℚ) = N := by
          push_cast
          linarith [h60]
        exact_mod_cast h
      rw [hA3, hB2, hC5] at hNle
      rw [hC5] at hzC
      omega
    · have hB3 : 3 ≤ B := by
        have := hB.two_le
        omega
      obtain ⟨kB, hkB⟩ := hB.odd_of_ne_two hB2
      obtain ⟨kA, hkA⟩ :=
        hA.odd_of_ne_two (fun h => by omega)
      obtain ⟨kC, hkC⟩ :=
        hC.odd_of_ne_two (fun h => by omega)
      exact SquareBatch65C2.two_type_center_neg_excluded
        hA.pos hB3 hC.pos haA haB haC hmaskB hmaskC hstar
        hβ (by omega) (by omega)

/-! ## §5 mask 包补齐（02/12 型）与星形分解

65C2 只有 `pair01_mask_package`；公共 Q/R 支需
02/12 型同形包，在此一次补齐（同法 `mask_sq`）。
三臂均匀 ⇒ 星形分解数值形，供中间支通用收尾。 -/

/-- **02 型 mask 包**：`N = p·a₀ + r·a₂`、两臂均匀。 -/
theorem pair02_mask_package76 {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (h02 : SquareBatch4C.PairType02 X) :
    SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
    SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
    (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
    (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
    X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
  obtain ⟨x0, hx0, x0', hx0', g1, g2, g3, hS⟩ := h02
  have hne : x0 ≠ x0' := by
    intro h
    rw [h] at hS
    have hempty :
        SquareBatch2B.topDiffSet x0' x0' = ∅ := by
      ext i
      simp [SquareBatch2B.mem_topDiffSet]
    rw [hempty] at hS
    exact absurd hS (by decide)
  obtain ⟨-, huni, hcard⟩ :=
    SquareBatch2B.mask_sq hp hq hr hpq hpr hqr hs hY hx0 hx0'
      hne g1 g2 g3
  rw [hS] at huni hcard
  have huni0 := huni 0 (by simp)
  have huni2 := huni 2 (by simp)
  have harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    rw [← SquareBatch2B.armTot_image_ePt_zero,
      SquareStar.armTot_uniform huni0]
    simp
  have harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    rw [← SquareBatch2B.armTot_image_ePt_two,
      SquareStar.armTot_uniform huni2]
    simp
  refine ⟨huni0, huni2, harmP, harmR, ?_⟩
  rw [hs.card_eq, hcard]
  simp [Finset.sum_pair (by norm_num : (0 : Fin 3) ≠ 2)]

/-- **12 型 mask 包**：`N = q·a₁ + r·a₂`、两臂均匀。 -/
theorem pair12_mask_package76 {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (h12 : SquareBatch4C.PairType12 X) :
    SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
    SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
    (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
    (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
    X.card = q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
  obtain ⟨x0, hx0, x0', hx0', g1, g2, g3, hS⟩ := h12
  have hne : x0 ≠ x0' := by
    intro h
    rw [h] at hS
    have hempty :
        SquareBatch2B.topDiffSet x0' x0' = ∅ := by
      ext i
      simp [SquareBatch2B.mem_topDiffSet]
    rw [hempty] at hS
    exact absurd hS (by decide)
  obtain ⟨-, huni, hcard⟩ :=
    SquareBatch2B.mask_sq hp hq hr hpq hpr hqr hs hY hx0 hx0'
      hne g1 g2 g3
  rw [hS] at huni hcard
  have huni1 := huni 1 (by simp)
  have huni2 := huni 2 (by simp)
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
  refine ⟨huni1, huni2, harmQ, harmR, ?_⟩
  rw [hs.card_eq, hcard]
  simp [Finset.sum_pair (by norm_num : (1 : Fin 3) ≠ 2)]

/-- **星形分解数值形**：三臂均匀 ⇒
`N = z + (p−1)a₀ + (q−1)a₁ + (r−1)a₂`。 -/
theorem star_eq_of_uniform76 {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hu0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (hu1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (hu2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2) :
    X.card = (centerCube Y).card +
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
  have harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    rw [← SquareBatch2B.armTot_image_ePt_zero,
      SquareStar.armTot_uniform hu0]
    simp
  have harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    rw [← SquareBatch2B.armTot_image_ePt_one,
      SquareStar.armTot_uniform hu1]
    simp
  have harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    rw [← SquareBatch2B.armTot_image_ePt_two,
      SquareStar.armTot_uniform hu2]
    simp
  have hpart := SquareBatch2B.card_partition_sq hY
  rw [SquareBatch2B.centerCount_image_ePt,
    SquareBatch2B.armTot_image_ePt_zero,
    SquareBatch2B.armTot_image_ePt_one,
    SquareBatch2B.armTot_image_ePt_two, harmP, harmQ,
    harmR] at hpart
  rw [hs.card_eq]
  exact hpart

/-! ## §6 三公共轴支闭合（消费 B3 数值包）

每支数值包 = B3 几何步（local full cube / 跨型
耦合消失 / same-type matching / 线限制秩=迹 /
中心线轴向）输出的数值形，五选一：最小支 /
最大支（两序）/ 中间支（两序）。mask、星形分解、
臂正、立方界由本文件从 `Peeled221Hyps` + 对型 +
对齐立方界真导出，不在包内重复假设。 -/

/-- **公共 P 支闭合**：对型 `01+02` + 立方 `≤ p`
（对齐 `hstruct` 支1）+ B3 数值包 ⇒ `False`。 -/
theorem two_commonP_false_of_pkg {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hcubeP : ∀ a b c : ℕ, (cube X a b c).card ≤ p)
    (hpkg :
      (∃ m : ℕ, p < q ∧ p < r ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = p ∧
        X.card = p ^ 2 * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r) ∨
      (q < r ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
        r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ p * q) ∨
      (r < q ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ p * r) ∨
      (∃ mB mC dB dC : ℕ, q < p ∧ p < r ∧
        0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ r ∧
        0 < dB ∧ 0 < dC ∧
        X.card * dC = mC *
          (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
        X.card * dB = mB *
          (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
        (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = q) ∧
        r ≤ (centerCube Y).card) ∨
      (∃ mB mC dB dC : ℕ, r < p ∧ p < q ∧
        0 < mB ∧ 0 < mC ∧ mB ≤ r ∧ mC ≤ q ∧
        0 < dB ∧ 0 < dC ∧
        X.card * dC = mC *
          (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
        X.card * dB = mB *
          (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
        (2 ≤ dC → mC = q) ∧ (2 ≤ dB → mB = r) ∧
        q ≤ (centerCube Y).card)) :
    False := by
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, -,
    hcenterpos⟩ := hhyps
  obtain ⟨hu0, hu1, -, -, hmask01⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  obtain ⟨-, hu2, -, -, hmask02⟩ :=
    pair02_mask_package76 hp hq hr hpq hpr hqr hs hY h02
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have ha2 := SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  have hstar := star_eq_of_uniform76 hs hY hu0 hu1 hu2
  have hNle : X.card ≤ p * (p * q * r) :=
    SquareBatch75B7.card_le_of_cube_le hp hq hr hcubeP
  rcases hpkg with
    ⟨m, -, -, ha0eq, hN, hm2, hmq, hmr⟩ |
    ⟨hqr', hdvdP, hdvdR, hle⟩ |
    ⟨hrq, hdvdP, hdvdQ, hle⟩ |
    ⟨mB, mC, dB, dC, hqp, hpr', hmB, hmC, hmBle, hmCle,
      hdB, hdC, htraceC, htraceB, hfullC, hfullB, hzC⟩ |
    ⟨mB, mC, dB, dC, hrp, hpq', hmB, hmC, hmBle, hmCle,
      hdB, hdC, htraceC, htraceB, hfullC, hfullB, hzC⟩
  · exact two_smallest_false_gen hp hq hr hpq hpr hqr
      hmask01 hmask02 ha0eq hN hm2 hmq hmr
  · exact two_largest_false_gen hp hr hpr ha1 hdvdP hdvdR
      hle hqr'
  · exact two_largest_false_gen hp hq hpq ha2 hdvdP hdvdQ
      hle hrq
  · exact two_middle_false_gen hp hq hr hqp hpr' ha0 ha1 ha2
      hcenterpos hzC hmask01 hmask02 hstar hNle
      hmB hmC hmBle hmCle hdB hdC htraceC htraceB
      hfullC hfullB
  · have hstar' : X.card = (centerCube Y).card +
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
      omega
    have hNle' : X.card ≤ p * (p * r * q) := by
      have he : p * (p * r * q) = p * (p * q * r) := by ring
      omega
    exact two_middle_false_gen hp hr hq hrp hpq' ha0 ha2 ha1
      hcenterpos hzC hmask02 hmask01 hstar' hNle'
      hmB hmC hmBle hmCle hdB hdC htraceC htraceB
      hfullC hfullB

/-- **公共 Q 支闭合**：对型 `01+12` + 立方 `≤ q`
（对齐 `hstruct` 支2）+ B3 数值包 ⇒ `False`。
与 P 支共用 §4 通用收尾，仅标签实例化不同。 -/
theorem two_commonQ_false_of_pkg {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h12 : SquareBatch4C.PairType12 X)
    (hcubeQ : ∀ a b c : ℕ, (cube X a b c).card ≤ q)
    (hpkg :
      (∃ m : ℕ, q < p ∧ q < r ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = q ∧
        X.card = q ^ 2 * m ∧ 2 ≤ m ∧ m ≤ p ∧ m ≤ r) ∨
      (p < r ∧ q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
        r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤ q * p) ∨
      (r < p ∧ q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ q * r) ∨
      (∃ mB mC dB dC : ℕ, p < q ∧ q < r ∧
        0 < mB ∧ 0 < mC ∧ mB ≤ p ∧ mC ≤ r ∧
        0 < dB ∧ 0 < dC ∧
        X.card * dC = mC *
          (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
        X.card * dB = mB *
          (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
        (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = p) ∧
        r ≤ (centerCube Y).card) ∨
      (∃ mB mC dB dC : ℕ, r < q ∧ q < p ∧
        0 < mB ∧ 0 < mC ∧ mB ≤ r ∧ mC ≤ p ∧
        0 < dB ∧ 0 < dC ∧
        X.card * dC = mC *
          (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
        X.card * dB = mB *
          (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
        (2 ≤ dC → mC = p) ∧ (2 ≤ dB → mB = r) ∧
        p ≤ (centerCube Y).card)) :
    False := by
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, -,
    hcenterpos⟩ := hhyps
  obtain ⟨hu0, hu1, -, -, hmask01⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  obtain ⟨-, hu2, -, -, hmask12⟩ :=
    pair12_mask_package76 hp hq hr hpq hpr hqr hs hY h12
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have ha2 := SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  have hstar := star_eq_of_uniform76 hs hY hu0 hu1 hu2
  have hNle : X.card ≤ q * (p * q * r) :=
    SquareBatch75B7.card_le_of_cube_le hp hq hr hcubeQ
  have hmaskP : X.card =
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      p * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    omega
  rcases hpkg with
    ⟨m, -, -, ha1eq, hN, hm2, hmp, hmr⟩ |
    ⟨hpr', hdvdQ, hdvdR, hle⟩ |
    ⟨hrp, hdvdQ, hdvdP, hle⟩ |
    ⟨mB, mC, dB, dC, hpq', hqr', hmB, hmC, hmBle, hmCle,
      hdB, hdC, htraceC, htraceB, hfullC, hfullB, hzC⟩ |
    ⟨mB, mC, dB, dC, hrq, hqp, hmB, hmC, hmBle, hmCle,
      hdB, hdC, htraceC, htraceB, hfullC, hfullB, hzC⟩
  · exact two_smallest_false_gen hq hp hr hpq.symm hqr hpr
      hmaskP hmask12 ha1eq hN hm2 hmp hmr
  · exact two_largest_false_gen hq hr hqr ha0 hdvdQ hdvdR
      hle hpr'
  · exact two_largest_false_gen hq hp hpq.symm ha2 hdvdQ
      hdvdP hle hrp
  · have hstar' : X.card = (centerCube Y).card +
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
      omega
    have hNle' : X.card ≤ q * (q * p * r) := by
      have he : q * (q * p * r) = q * (p * q * r) := by ring
      omega
    exact two_middle_false_gen hq hp hr hpq' hqr' ha1 ha0 ha2
      hcenterpos hzC hmaskP hmask12 hstar' hNle'
      hmB hmC hmBle hmCle hdB hdC htraceC htraceB
      hfullC hfullB
  · have hstar' : X.card = (centerCube Y).card +
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
      omega
    have hNle' : X.card ≤ q * (q * r * p) := by
      have he : q * (q * r * p) = q * (p * q * r) := by ring
      omega
    exact two_middle_false_gen hq hr hp hrq hqp ha1 ha2 ha0
      hcenterpos hzC hmask12 hmaskP hstar' hNle'
      hmB hmC hmBle hmCle hdB hdC htraceC htraceB
      hfullC hfullB

/-- **公共 R 支闭合**：对型 `02+12` + 立方 `≤ r`
（对齐 `hstruct` 支3）+ B3 数值包 ⇒ `False`。 -/
theorem two_commonR_false_of_pkg {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h02 : SquareBatch4C.PairType02 X)
    (h12 : SquareBatch4C.PairType12 X)
    (hcubeR : ∀ a b c : ℕ, (cube X a b c).card ≤ r)
    (hpkg :
      (∃ m : ℕ, r < p ∧ r < q ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = r ∧
        X.card = r ^ 2 * m ∧ 2 ≤ m ∧ m ≤ p ∧ m ≤ q) ∨
      (p < q ∧ r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
        q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤ r * p) ∨
      (q < p ∧ r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
        p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ r * q) ∨
      (∃ mB mC dB dC : ℕ, p < r ∧ r < q ∧
        0 < mB ∧ 0 < mC ∧ mB ≤ p ∧ mC ≤ q ∧
        0 < dB ∧ 0 < dC ∧
        X.card * dC = mC *
          (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
        X.card * dB = mB *
          (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
        (2 ≤ dC → mC = q) ∧ (2 ≤ dB → mB = p) ∧
        q ≤ (centerCube Y).card) ∨
      (∃ mB mC dB dC : ℕ, q < r ∧ r < p ∧
        0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ p ∧
        0 < dB ∧ 0 < dC ∧
        X.card * dC = mC *
          (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
        X.card * dB = mB *
          (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
        (2 ≤ dC → mC = p) ∧ (2 ≤ dB → mB = q) ∧
        p ≤ (centerCube Y).card)) :
    False := by
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, -,
    hcenterpos⟩ := hhyps
  obtain ⟨hu0, hu2, -, -, hmask02⟩ :=
    pair02_mask_package76 hp hq hr hpq hpr hqr hs hY h02
  obtain ⟨hu1, -, -, -, hmask12⟩ :=
    pair12_mask_package76 hp hq hr hpq hpr hqr hs hY h12
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have ha2 := SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  have hstar := star_eq_of_uniform76 hs hY hu0 hu1 hu2
  have hNle : X.card ≤ r * (p * q * r) :=
    SquareBatch75B7.card_le_of_cube_le hp hq hr hcubeR
  have hmaskP : X.card =
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 +
      p * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    omega
  have hmaskQ : X.card =
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 +
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    omega
  rcases hpkg with
    ⟨m, -, -, ha2eq, hN, hm2, hmp, hmq⟩ |
    ⟨hpq', hdvdR, hdvdQ, hle⟩ |
    ⟨hqp, hdvdR, hdvdP, hle⟩ |
    ⟨mB, mC, dB, dC, hpr', hrq, hmB, hmC, hmBle, hmCle,
      hdB, hdC, htraceC, htraceB, hfullC, hfullB, hzC⟩ |
    ⟨mB, mC, dB, dC, hqr', hrp, hmB, hmC, hmBle, hmCle,
      hdB, hdC, htraceC, htraceB, hfullC, hfullB, hzC⟩
  · exact two_smallest_false_gen hr hp hq hpr.symm hqr.symm
      hpq hmaskP hmaskQ ha2eq hN hm2 hmp hmq
  · exact two_largest_false_gen hr hq hqr.symm ha0 hdvdR
      hdvdQ hle hpq'
  · exact two_largest_false_gen hr hp hpr.symm ha1 hdvdR
      hdvdP hle hqp
  · have hstar' : X.card = (centerCube Y).card +
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
      omega
    have hNle' : X.card ≤ r * (r * p * q) := by
      have he : r * (r * p * q) = r * (p * q * r) := by ring
      omega
    exact two_middle_false_gen hr hp hq hpr' hrq ha2 ha0 ha1
      hcenterpos hzC hmaskP hmaskQ hstar' hNle'
      hmB hmC hmBle hmCle hdB hdC htraceC htraceB
      hfullC hfullB
  · have hstar' : X.card = (centerCube Y).card +
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
      omega
    have hNle' : X.card ≤ r * (r * q * p) := by
      have he : r * (r * q * p) = r * (p * q * r) := by ring
      omega
    exact two_middle_false_gen hr hq hp hqr' hrp ha2 ha1 ha0
      hcenterpos hzC hmaskQ hmaskP hstar' hNle'
      hmB hmC hmBle hmCle hdB hdC htraceC htraceB
      hfullC hfullB

/-! ## §7 组装：对齐 + B3 接口 ⇒ `TwoType221Core11`

**B3 接口登记（显式假设，非 supply Prop）**：
`hB3P/hB3Q/hB3R` 分别为三公共轴支的中间定理——
输入 `Peeled221Hyps` + 该支两对型 + 第三对型缺席，
输出 §6 对应数值包（最小/最大/中间五选一）。
B3 的几何步（local full cube、跨型耦合消失、
same-type matching palette、线限制秩=迹=源标签、
中心线轴向经 §3 转数值形）负责证此三条；
本文件负责对齐（§2 错位杀）与实际矛盾收尾
（§4/§6）。B3 交付后以其定理实例化本定理即得
无条件 `TwoType221Core11` 原签名。 -/

theorem twoType221Core11_of_b3
    (hB3P : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      SquareBatch4C.PairType02 X →
      ¬ SquareBatch4C.PairType12 X →
      (∃ m : ℕ, p < q ∧ p < r ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 = p ∧
  X.card = p ^ 2 * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r) ∨
(q < r ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ p * q) ∨
(r < q ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ p * r) ∨
(∃ mB mC dB dC : ℕ, q < p ∧ p < r ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ r ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = q) ∧
  r ≤ (centerCube Y).card) ∨
(∃ mB mC dB dC : ℕ, r < p ∧ p < q ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ r ∧ mC ≤ q ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = q) ∧ (2 ≤ dB → mB = r) ∧
  q ≤ (centerCube Y).card))
    (hB3Q : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      SquareBatch4C.PairType12 X →
      ¬ SquareBatch4C.PairType02 X →
      (∃ m : ℕ, q < p ∧ q < r ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 1 = q ∧
  X.card = q ^ 2 * m ∧ 2 ≤ m ∧ m ≤ p ∧ m ≤ r) ∨
(p < r ∧ q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
  r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤ q * p) ∨
(r < p ∧ q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ q * r) ∨
(∃ mB mC dB dC : ℕ, p < q ∧ q < r ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ p ∧ mC ≤ r ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  X.card * dB = mB *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = p) ∧
  r ≤ (centerCube Y).card) ∨
(∃ mB mC dB dC : ℕ, r < q ∧ q < p ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ r ∧ mC ≤ p ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  X.card * dB = mB *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  (2 ≤ dC → mC = p) ∧ (2 ≤ dB → mB = r) ∧
  p ≤ (centerCube Y).card))
    (hB3R : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType02 X →
      SquareBatch4C.PairType12 X →
      ¬ SquareBatch4C.PairType01 X →
      (∃ m : ℕ, r < p ∧ r < q ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 2 = r ∧
  X.card = r ^ 2 * m ∧ 2 ≤ m ∧ m ≤ p ∧ m ≤ q) ∨
(p < q ∧ r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
  q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤ r * p) ∨
(q < p ∧ r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ r * q) ∨
(∃ mB mC dB dC : ℕ, p < r ∧ r < q ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ p ∧ mC ≤ q ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  X.card * dB = mB *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  (2 ≤ dC → mC = q) ∧ (2 ≤ dB → mB = p) ∧
  q ≤ (centerCube Y).card) ∨
(∃ mB mC dB dC : ℕ, q < r ∧ r < p ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ p ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  X.card * dB = mB *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  (2 ≤ dC → mC = p) ∧ (2 ≤ dB → mB = q) ∧
  p ≤ (centerCube Y).card)) :
    SquareBatch11C.TwoType221Core11 := by
  intro p q r _ _ _ X Y hhyps _ hcase _ _ _ _ hstruct _ _
  rcases hcase with ⟨h01, h02, hnot12⟩ | ⟨h01, hnot02, h12⟩ |
    ⟨hnot01, h02, h12⟩
  · -- 公共 P：struct 支2/3 被见证杀，只剩支1 立方 ≤ p
    rcases hstruct with ⟨-, hst⟩ | ⟨-, hst⟩ | ⟨-, hst⟩
    · exact two_commonP_false_of_pkg hhyps h01 h02
        (fun a b c => (hst a b c).2.2)
        (hB3P hhyps h01 h02 hnot12)
    · exact absurd (fun a b c => (hst a b c).1)
        (pair02_not_injQ_cube h02)
    · exact absurd (fun a b c => (hst a b c).1)
        (pair01_not_injR_cube h01)
  · -- 公共 Q：struct 支1/3 被见证杀，只剩支2 立方 ≤ q
    rcases hstruct with ⟨-, hst⟩ | ⟨-, hst⟩ | ⟨-, hst⟩
    · exact absurd (fun a b c => (hst a b c).1)
        (pair12_not_injP_cube h12)
    · exact two_commonQ_false_of_pkg hhyps h01 h12
        (fun a b c => (hst a b c).2.2)
        (hB3Q hhyps h01 h12 hnot02)
    · exact absurd (fun a b c => (hst a b c).1)
        (pair01_not_injR_cube h01)
  · -- 公共 R：struct 支1/2 被见证杀，只剩支3 立方 ≤ r
    rcases hstruct with ⟨-, hst⟩ | ⟨-, hst⟩ | ⟨-, hst⟩
    · exact absurd (fun a b c => (hst a b c).1)
        (pair12_not_injP_cube h12)
    · exact absurd (fun a b c => (hst a b c).1)
        (pair02_not_injQ_cube h02)
    · exact two_commonR_false_of_pkg hhyps h02 h12
        (fun a b c => (hst a b c).2.2)
        (hB3R hhyps h02 h12 hnot01)

/-! ## §8 One 对齐消费形（ne 版常数杀，B1 接口）

One `hstruct` 支的常数轴以 `x ≠ x'` 形给出；
下列 ne 版错位杀与之逐字对接：B1 在
`hcase` 支1（`01`）时以 `pair01_not_constQ_cube_ne`
杀 struct 支2 的顶 Q 常数分量、以
`pair01_not_constP_cube_ne` 杀支3；余支同理
（`02`：杀支1 顶 R 常数、支3 顶 P 常数；
`12`：杀支1 顶 R 常数、支2 顶 Q 常数）。
对齐只证一次，B1 勿重复。 -/

theorem pair01_not_constQ_cube_ne {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType01 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      u ≠ v → topQ u = topQ v := by
  intro hconst
  obtain ⟨x, hx, x', hx', hne, h1, h2, h3, -, hQ, -⟩ :=
    pair01_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hQ (hconst _ _ _ x hm x' hm' hne)

theorem pair01_not_constP_cube_ne {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType01 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      u ≠ v → topP u = topP v := by
  intro hconst
  obtain ⟨x, hx, x', hx', hne, h1, h2, h3, hP, -, -⟩ :=
    pair01_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hP (hconst _ _ _ x hm x' hm' hne)

theorem pair02_not_constR_cube_ne {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType02 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      u ≠ v → topR u = topR v := by
  intro hconst
  obtain ⟨x, hx, x', hx', hne, h1, h2, h3, -, -, hR⟩ :=
    pair02_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hR (hconst _ _ _ x hm x' hm' hne)

theorem pair02_not_constP_cube_ne {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType02 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      u ≠ v → topP u = topP v := by
  intro hconst
  obtain ⟨x, hx, x', hx', hne, h1, h2, h3, hP, -, -⟩ :=
    pair02_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hP (hconst _ _ _ x hm x' hm' hne)

theorem pair12_not_constR_cube_ne {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType12 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      u ≠ v → topR u = topR v := by
  intro hconst
  obtain ⟨x, hx, x', hx', hne, h1, h2, h3, -, -, hR⟩ :=
    pair12_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hR (hconst _ _ _ x hm x' hm' hne)

theorem pair12_not_constQ_cube_ne {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType12 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      u ≠ v → topQ u = topQ v := by
  intro hconst
  obtain ⟨x, hx, x', hx', hne, h1, h2, h3, -, hQ, -⟩ :=
    pair12_top_facts h
  obtain ⟨hm, hm'⟩ := mem_cube_of_lows hx hx' h1 h2 h3
  exact hQ (hconst _ _ _ x hm x' hm' hne)

/-! ## 残余登记（精确，不冒充闭合）

* `TwoType221Core11` 本体**未无条件闭合**：组装
  `twoType221Core11_of_b3` 条件于 B3 三条中间
  定理 `hB3P/hB3Q/hB3R`（签名即登记接口）。
  B3 须供给每支数值包：最小支 `aA=A∧N=A²m∧
  2≤m≤min`、最大支两整除 + 纤维界、中间支
  迹方程 + 满线 + 中心线向数值形 `C≤中心`
  （可经 §3 `le_center_card_of_abs*_only` 由
  两轴中心块为空导出）。其几何来源（local full
  cube、跨型耦合消失、same-type matching、
  线限制秩=迹=源标签）归 B3，本文件未证。
* 本文件无条件真证：对齐错位杀（One/Two 共用，
  §2/§8）、中心线向正质量（§3）、轴通用三情形
  实际矛盾（§4，含中间支中心 `≥C` 收尾）、
  02/12 mask 包与星形分解（§5）、三支数值包
  闭合（§6）、对齐组装（§7）。
* One 本体归 B1/B2；本文件只供对齐接口（§8），
  未证 One 几何步。 -/

/-! ## 回归例与验收 -/

/-- 回归：中间支通用收尾在 `(B,A,C)=(2,3,5)` 真调用
（数值输入为 B3 包形，不冒充已导出）。 -/
theorem example76b4_middle_325
    {aA aB aC z N mB mC dB dC : ℕ}
    (haA : 0 < aA) (haB : 0 < aB) (haC : 0 < aC)
    (hz : 0 < z) (hzC : 5 ≤ z)
    (hmaskB : N = 3 * aA + 2 * aB)
    (hmaskC : N = 3 * aA + 5 * aC)
    (hstar : N = z + (3 - 1) * aA + (2 - 1) * aB +
      (5 - 1) * aC)
    (hNle : N ≤ 3 * (3 * 2 * 5))
    (hmB : 0 < mB) (hmC : 0 < mC)
    (hmBle : mB ≤ 2) (hmCle : mC ≤ 5)
    (hdB : 0 < dB) (hdC : 0 < dC)
    (htraceC : N * dC = mC * (2 * aB))
    (htraceB : N * dB = mB * (3 * aA))
    (hfullC : 2 ≤ dC → mC = 5)
    (hfullB : 2 ≤ dB → mB = 2) :
    False :=
  two_middle_false_gen (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    haA haB haC hz hzC hmaskB hmaskC hstar hNle
    hmB hmC hmBle hmCle hdB hdC htraceC htraceB
    hfullC hfullB

/-- 回归：最小支通用收尾在 `(A,B,C)=(2,3,5)` 真调用。 -/
theorem example76b4_smallest_235 {aA aB aC N m : ℕ}
    (hmaskB : N = 2 * aA + 3 * aB)
    (hmaskC : N = 2 * aA + 5 * aC)
    (haA : aA = 2) (hN : N = 2 ^ 2 * m)
    (hm2 : 2 ≤ m) (hmB : m ≤ 3) (hmC : m ≤ 5) :
    False :=
  two_smallest_false_gen (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hmaskB hmaskC haA hN hm2 hmB hmC

/-- 回归：最大支通用收尾在 `(A,B,C)=(5,2,3)` 真调用。 -/
theorem example76b4_largest_523 {aB : ℕ}
    (haB : 0 < aB) (hdvdA : 5 ∣ aB) (hdvdC : 3 ∣ aB)
    (hle : aB ≤ 5 * 2) :
    False :=
  two_largest_false_gen (by norm_num) (by norm_num)
    (by norm_num) haB hdvdA hdvdC hle (by norm_num)

/-- 回归：对齐错位杀在 `(2,3,5)` 真调用。 -/
theorem example76b4_align_235 {X : Finset (Sq 2 3 5)}
    (h02 : SquareBatch4C.PairType02 X) :
    ¬ ∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      u ≠ v → topQ u ≠ topQ v :=
  pair02_not_injQ_cube h02

/-- 回归：中心线向正质量在 `(2,3,5)` 真调用。 -/
theorem example76b4_center_235
    {Y cP cQ cR : Finset (Sq 2 3 5)}
    (habs : CenterAbsorption Y cP cQ cR)
    (hcP : cP = ∅) (hcQ : cQ = ∅)
    (hpos : 0 < (centerCube Y).card) :
    5 ≤ (centerCube Y).card :=
  le_center_card_of_absR_only (by norm_num) habs hcP hcQ hpos

#check @pair01_top_facts
#check @pair02_not_injQ_cube
#check @pair01_not_constQ_cube_ne
#check @le_center_card_of_absR_only
#check @two_smallest_false_gen
#check @two_largest_false_gen
#check @two_middle_false_gen
#check @pair02_mask_package76
#check @pair12_mask_package76
#check @star_eq_of_uniform76
#check @two_commonP_false_of_pkg
#check @two_commonQ_false_of_pkg
#check @two_commonR_false_of_pkg
#check @twoType221Core11_of_b3
#print axioms pair01_top_facts
#print axioms pair02_top_facts
#print axioms pair12_top_facts
#print axioms pair01_not_constQ_cube
#print axioms pair12_not_injP_cube
#print axioms pair02_not_injQ_cube
#print axioms pair01_not_injR_cube
#print axioms pair01_not_constQ_cube_ne
#print axioms pair12_not_constQ_cube_ne
#print axioms le_card_of_lineUnion_gen
#print axioms le_center_card_of_absP_only
#print axioms le_center_card_of_absQ_only
#print axioms le_center_card_of_absR_only
#print axioms two_smallest_false_gen
#print axioms two_largest_false_gen
#print axioms two_middle_false_gen
#print axioms pair02_mask_package76
#print axioms pair12_mask_package76
#print axioms star_eq_of_uniform76
#print axioms two_commonP_false_of_pkg
#print axioms two_commonQ_false_of_pkg
#print axioms two_commonR_false_of_pkg
#print axioms twoType221Core11_of_b3
#print axioms example76b4_middle_325
#print axioms example76b4_smallest_235
#print axioms example76b4_largest_523
#print axioms example76b4_align_235
#print axioms example76b4_center_235

end PaqBRC.SquareBatch76B4
