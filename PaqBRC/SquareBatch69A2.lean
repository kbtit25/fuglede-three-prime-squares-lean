module

public import PaqBRC.SquareBatch68A2

@[expose] public section

/-!
# batch69 项 A2：literal H fibre common single marker、weighted Gram union/rank、
# actual mixed-zero receiver 与 conditional source profiles

派单 batch69 A2 节。基线 batch68：`SquareBatch68A2` 已有 coefficient grouping、
actual profile/矩形消费者、common mark 计数 selector（缺失界为显式输入）、
predecessor/child 重数、gauge/carry/Gram 条目。本文件续
selected-profile/seed rank bridge（single-pivot/local chart/near-min 方向），
只真证能真证的，不改任何原签名、不 assert global source、
不新造 supply Prop 打包未证目标。反向无条件（batch62 起）、正向仍条件，
本文件不标双向。

## 真证内容
1. **literal H fibre 上的 actual common single marker**（§1）：
   `fibreMarks69 X h` 由字面点集 `X ⊆ H × Fin n` 的第 `h` 条 fibre 投影构造
   （非假设打包）；成员 iff `(h,m) ∈ X`；全部 fibre mark 数之和恰 `|X|`
   （partition 计数）；`|X| + n > |H|·n`（near-min 总量形）⇒ 存在单个
   common marker 属于每条 literal fibre（经 68 计数定理）。
   加权缺失双计数恒等式：`∑ m, ∑_{h: m∉M h} c h = ∑ h, c h·(n-|M h|)`
   精确成立；由此平均形：存在 marker 其加权缺失 `·n ≤` 总加权缺失；
   权重 `≥1` 且加权缺失 `< n` ⇒ common marker（68 的加权加强）。
   marker 一致性：子族限制、mark 集放大（refinement）下 common marker 保持；
   `ZMod n` 平移等变：整族平移 `t` 后 common marker 恰平移 `t`
   （固定 marker 值非平移不变、等变才是正确形状，与 batch69 A1/B1
   对 aligned chart 的纠正同向）。
2. **exact weighted H Gram union/rank course**（§2）：
   `gramOn69 M S` = 列集 `S` 上的 Gram（字面条目公式）；空集为零、
   不交并精确相加、全体列 `= M * Mᴴ`；fibre partition
   （两两不交、并为全体）下 `∑ h, gramOn69 M (S h) = M * Mᴴ` 精确恒等；
   加权版 `wGram69 M c S` 条目/对角/迹精确公式
   （对角 `= ∑_{k∈S} c k·‖M i k‖²`，`c ≥ 0` 时对角实非负）；
   rank course：`rank (gramOn69 M S) ≤ |S|`（经子矩阵因子分解）、
   不交并 rank 次可加、partition 下 `rank (M*Mᴴ) ≤ ∑ h, |S h|` 与
   `≤ ∑ h, rank (gramOn69 M (S h))`；单列 fibre（single pivot 列）
   Gram rank `≤ 1`，`|H|` 条单列 fibre 并 rank `≤ |H|`。
   自证 rank 次可加（range ⊆ sup + finrank 公式），不借未 import 模块。
3. **actual mixed-zero receiver**（§3）：mixed conductor 零点
   （一轴 primitive、另一轴任意字面频率）的接收器——显式假设形：
   矩形选位上每点有一个 mixed seed 消失（q 轴 primitive、r 轴任意
   `¬ r ∣ v` 或 `r ∣ v` 两形分别登记）时，究竟能推出什么、不能推出什么
   分开真证：(a) 两轴皆 primitive 的 mixed seed 即 68 profile 成员，
   矩形 ⇒ 68 组装全结论（真调用）；(b) 单轴 primitive 消失沿该轴
   Galois unit 共轭传播（用 68 `vanish_iff_unit_mul68` 的单轴特化形状
   真证：频率 `(W·U, V)` 中仅 q 轴乘 unit 时消失不变——经全 conductor
   unit 乘子与 r 轴频率模 `r^c` 不变的组合，见定理陈述的精确条件）；
   (c) 纯单轴（另一轴频率为 0）消失只给边际方程，不给 profile 成员：
   登记有限反例形状（边际消失而 primitive 混合频率不消失的权重存在，
   字面构造并验算），防止把 mixed-zero 误读为 seed supply。
4. **conditional source profiles**（§4）：`SourceProfile69` 为具名字段的
   条件数据（选位矩形 `I,J` + 每选位 seed 消失的显式字段），
   消费者真调用 68 矩形组装；给出非空实例（`q=2,r=3` 零权重与
   非零均匀权重两例，字段逐项验算）。这是条件登记，不冒充已供应：
   由原始谱对推出某 `SourceProfile69` 存在仍是上游桥（见残余）。

## 新定义对照
- `fibreMarks69`：字面点集 fibre 投影，对照 68 §3 抽象 `M h`
  （68 的 `M` 为任意输入；此处 `M h` 由 `X` 字面决定，缺失界由 `|X|` 推出）。
- `gramOn69/wGram69`：对照 68 `gram_apply68` 的全体列 Gram；
  此处列集限制/加权，全体列时与 68 条目公式逐字一致（`gramOn69_univ`）。
- `SourceProfile69`：对照 68 `profile68`（由 `w ζb ηc` 判定的实际集合）；
  此处是把「矩形 ⊆ profile」拆成具名字段的条件数据，消费者经
  `mem_profile68` 回到 68，不新造判定性质。

## 精确残余（纸稿缺口，未伪造、不打包）
- **P_q/P_r/F b+c induction 原陈述缺失**：本地无 research 原文，
  以下为供 STATUS 转载的精确缺口形状。本文件能供的部件：
  coefficient grouping（68 §1）、common marker selector（68 §3 + 本文件 §1）、
  child 重数（68 §4）、gauge/carry（68 §5–6）、Gram union/rank（本文件 §2）。
  缺的原陈述须由纸稿给出，形状至少须明确：
  (i) `P_q`、`P_r` 各自的定义域/陪域（压缩映射 `ν_Q/ν_R` 作用在何种
  权重/图表上、输出的 conductor 指数如何由 `b,c` 递减）；
  (ii) `F` 的定义（gauge 组装把两轴压缩结果拼回何种对象）；
  (iii) induction 命题的精确量词：对 `b+c` 归纳时归纳假设对哪些
  `(b',c')`、哪些谱对/权重类成立，基例 `b+c` 最小值与基例结论；
  (iv) 每步保持的不变量（seed 消失/profile 矩形/common marker 中
  哪些被保持、哪些被消耗）与终止量严格递减的证明；
  (v) 结论如何回到 67/68 组装的 `I,J` 与 `hseed` 形状。
  在 (i)–(v) 原文到达前，不写该 induction、不改其定理、不以
  条件消费者冒充已证。
- **common marker 的 Fourier/rank 输入**：§1 缺失界由字面点集总量推出；
  由 actual 谱对的 H fibre Fourier/rank 数据推出 `|X|` 近满
  （near-min 输入）仍是上游桥，未在此声称。
- **profile 矩形来源**：同 68 残余；§4 只登记条件形状与实例。
- 私有 research archive 链接本地不可达（未打开/执行任意 repo 脚本）；
  本文件只用派单自含定义与已合并模块，缺口如上登记。
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch69A2

open Finset
open scoped Matrix

open PaqBRC.SquareBatch65A2 PaqBRC.SquareBatch65E
  PaqBRC.SquareBatch66A2 PaqBRC.SquareBatch67A2
  PaqBRC.SquareBatch68A2

/-! ## 1. literal H fibre 上的 actual common single marker -/

/-- **literal fibre mark 集**：字面点集 `X ⊆ H × Fin n` 第 `h` 条 fibre
的 mark 投影。由 `X` 字面构造，非假设打包。 -/
def fibreMarks69 {H : Type*} [DecidableEq H] {n : ℕ}
    (X : Finset (H × Fin n)) (h : H) : Finset (Fin n) :=
  (X.filter (fun p => p.1 = h)).image Prod.snd

theorem mem_fibreMarks69 {H : Type*} [DecidableEq H] {n : ℕ}
    (X : Finset (H × Fin n)) (h : H) (m : Fin n) :
    m ∈ fibreMarks69 X h ↔ (h, m) ∈ X := by
  constructor
  · intro hm
    obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_filter] at hp
    have : p = (h, m) := Prod.ext hp.2 hpm
    rw [this] at hp
    exact hp.1
  · intro hm
    exact Finset.mem_image.mpr
      ⟨(h, m), Finset.mem_filter.mpr ⟨hm, rfl⟩, rfl⟩

/-- **fibre mark 总数 = |X|**：全部 literal fibre 的 mark 数之和恰为
点集基数（每点恰属一条 fibre）。 -/
theorem sum_card_fibreMarks69 {H : Type*} [Fintype H] [DecidableEq H]
    {n : ℕ} (X : Finset (H × Fin n)) :
    (∑ h, (fibreMarks69 X h).card) = X.card := by
  have h1 : ∀ h : H, (fibreMarks69 X h).card
      = (X.filter (fun p => p.1 = h)).card := by
    intro h
    rw [fibreMarks69, Finset.card_image_of_injOn]
    intro p hp p' hp' hpp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp hp'
    exact Prod.ext (hp.2.trans hp'.2.symm) hpp
  rw [Finset.sum_congr rfl (fun h _ => h1 h)]
  exact (Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ p.1)).symm

/-- **near-min 总量 ⇒ common single marker**：字面点集满足
`|H|·n < |X| + n`（总缺失 `< n`）⇒ 存在单个 marker 属于每条
literal H fibre，即 `∀ h, (h, m) ∈ X`。缺失界由此处总量推出，
非外部假设。 -/
theorem commonMarker_of_card_gt69 {H : Type*} [Fintype H] [DecidableEq H]
    {n : ℕ} (X : Finset (H × Fin n))
    (hcard : Fintype.card H * n < X.card + n) :
    ∃ m : Fin n, ∀ h, (h, m) ∈ X := by
  have hmiss : (∑ h, (n - (fibreMarks69 X h).card)) < n := by
    have hle : ∀ h : H, (fibreMarks69 X h).card ≤ n := by
      intro h
      calc (fibreMarks69 X h).card
          ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    have hsum : (∑ h, (n - (fibreMarks69 X h).card))
        = Fintype.card H * n - X.card := by
      rw [← sum_card_fibreMarks69 X,
        Finset.sum_tsub_distrib (s := Finset.univ) (fun h _ => hle h),
        Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hXle : X.card ≤ Fintype.card H * n := by
      rw [← sum_card_fibreMarks69 X]
      calc (∑ h, (fibreMarks69 X h).card)
          ≤ ∑ _h : H, n := Finset.sum_le_sum (fun h _ => hle h)
        _ = Fintype.card H * n := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  obtain ⟨m, hm⟩ := commonMark_of_missing_lt68 (fibreMarks69 X) hmiss
  exact ⟨m, fun h => (mem_fibreMarks69 X h m).mp (hm h)⟩

/-- **加权缺失双计数恒等式**：`∑ m, ∑_{h : m ∉ M h} c h
= ∑ h, c h · (n - |M h|)`，精确恒等（交换求和 + 补集基数）。 -/
theorem weighted_missing_double_count69 {H : Type*} [Fintype H]
    {n : ℕ} (M : H → Finset (Fin n)) (c : H → ℕ) :
    (∑ m : Fin n, ∑ h ∈ Finset.univ.filter (fun h => m ∉ M h), c h)
      = ∑ h, c h * (n - (M h).card) := by
  have hL : (∑ m : Fin n,
        ∑ h ∈ Finset.univ.filter (fun h => m ∉ M h), c h)
      = ∑ m : Fin n, ∑ h, if m ∉ M h then c h else 0 :=
    Finset.sum_congr rfl (fun m _ => Finset.sum_filter _ _)
  rw [hL, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  have hterm : ∀ m : Fin n,
      (if m ∉ M h then c h else 0)
        = if m ∈ (M h)ᶜ then c h else 0 := by
    intro m
    by_cases hm : m ∈ M h <;> simp [hm]
  rw [Finset.sum_congr rfl (fun m _ => hterm m),
    ← Finset.sum_filter]
  have hcompl : Finset.univ.filter (fun m : Fin n => m ∈ (M h)ᶜ)
      = (M h)ᶜ := by
    ext m
    simp
  rw [hcompl, Finset.sum_const, Finset.card_compl,
    Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **平均形**：存在 marker，其加权缺失乘 `n` 不超过总加权缺失。
`n = 0` 时无 marker，结论以 `n` 乘积形陈述需 `0 < n`。 -/
theorem exists_marker_weighted_missing_le69 {H : Type*} [Fintype H]
    {n : ℕ} (hn : 0 < n) (M : H → Finset (Fin n)) (c : H → ℕ) :
    ∃ m : Fin n,
      n * (∑ h ∈ Finset.univ.filter (fun h => m ∉ M h), c h)
        ≤ ∑ h, c h * (n - (M h).card) := by
  by_contra hcon
  push Not at hcon
  have hsum_eq : (∑ m : Fin n,
        n * (∑ h ∈ Finset.univ.filter (fun h => m ∉ M h), c h))
      = n * (∑ h, c h * (n - (M h).card)) := by
    rw [← Finset.mul_sum, weighted_missing_double_count69 M c]
  have hlt : n * (∑ h, c h * (n - (M h).card))
      < ∑ m : Fin n,
        n * (∑ h ∈ Finset.univ.filter (fun h => m ∉ M h), c h) := by
    calc n * (∑ h, c h * (n - (M h).card))
        = ∑ _m : Fin n, (∑ h, c h * (n - (M h).card)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ < ∑ m : Fin n,
            n * (∑ h ∈ Finset.univ.filter (fun h => m ∉ M h), c h) :=
          Finset.sum_lt_sum_of_nonempty
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun m _ => hcon m)
  omega

/-- **加权加强**：权重处处 `≥ 1` 且总加权缺失 `< n`
⇒ common marker（加权缺失控制无权缺失，经 68 计数定理）。 -/
theorem commonMark_of_weighted_missing_lt69 {H : Type*} [Fintype H]
    {n : ℕ} (M : H → Finset (Fin n)) (c : H → ℕ)
    (hc : ∀ h, 1 ≤ c h)
    (hmiss : (∑ h, c h * (n - (M h).card)) < n) :
    ∃ m : Fin n, ∀ h, m ∈ M h := by
  apply commonMark_of_missing_lt68 M
  calc (∑ h, (n - (M h).card))
      ≤ ∑ h, c h * (n - (M h).card) :=
        Finset.sum_le_sum (fun h _ =>
          Nat.le_mul_of_pos_left _ (hc h))
    _ < n := hmiss

/-- **子族限制**：common marker 对任意子族仍 common。 -/
theorem commonMark_restrict69 {H : Type*} {n : ℕ}
    (M : H → Finset (Fin n)) {m : Fin n}
    (hm : ∀ h, m ∈ M h) (S : Finset H) :
    ∀ h ∈ S, m ∈ M h :=
  fun h _ => hm h

/-- **refinement 一致性**：mark 集逐 fibre 放大后 common marker 保持。 -/
theorem commonMark_mono69 {H : Type*} {n : ℕ}
    (M M' : H → Finset (Fin n)) (hle : ∀ h, M h ⊆ M' h)
    {m : Fin n} (hm : ∀ h, m ∈ M h) :
    ∀ h, m ∈ M' h :=
  fun h => hle h (hm h)

/-- **平移等变（ZMod 形）**：整族 mark 集同平移 `t` 后，
common marker 恰为原 marker 平移 `t`。固定 marker 值不是平移不变量，
等变才是正确形状。 -/
theorem commonMark_translate69 {H : Type*} {n : ℕ}
    (M : H → Finset (ZMod n)) (t : ZMod n) {m : ZMod n}
    (hm : ∀ h, m ∈ M h) :
    ∀ h, m + t ∈ (M h).image (· + t) := by
  intro h
  exact Finset.mem_image.mpr ⟨m, hm h, rfl⟩

/-- **平移等变（逆向）**：平移族有 common marker `m'`
⇒ 原族有 common marker `m' - t`。 -/
theorem commonMark_of_translate69 {H : Type*} {n : ℕ}
    (M : H → Finset (ZMod n)) (t : ZMod n) {m' : ZMod n}
    (hm : ∀ h, m' ∈ (M h).image (· + t)) :
    ∀ h, m' - t ∈ M h := by
  intro h
  obtain ⟨m, hmM, hmt⟩ := Finset.mem_image.mp (hm h)
  have : m = m' - t := by
    rw [← hmt]; simp
  rwa [this] at hmM

/-! ## 2. exact weighted H Gram union/rank course -/

/-- **列集 Gram**：`gramOn69 M S i j = ∑ k ∈ S, M i k · conj (M j k)`，
字面条目定义。`S = univ` 时与 68 `gram_apply68` 逐字一致。 -/
def gramOn69 {ι κ : Type*} (M : Matrix ι κ ℂ) (S : Finset κ) :
    Matrix ι ι ℂ :=
  Matrix.of (fun i j =>
    ∑ k ∈ S, M i k * (starRingEnd ℂ) (M j k))

theorem gramOn69_apply {ι κ : Type*} (M : Matrix ι κ ℂ)
    (S : Finset κ) (i j : ι) :
    gramOn69 M S i j
      = ∑ k ∈ S, M i k * (starRingEnd ℂ) (M j k) := rfl

theorem gramOn69_empty {ι κ : Type*} (M : Matrix ι κ ℂ) :
    gramOn69 M ∅ = 0 := by
  ext i j
  simp [gramOn69_apply]

/-- **不交并精确相加**：列集不交时 Gram 并 = Gram 和，无交叉项。 -/
theorem gramOn69_union_disjoint {ι κ : Type*} [DecidableEq κ] (M : Matrix ι κ ℂ)
    {S T : Finset κ} (hST : Disjoint S T) :
    gramOn69 M (S ∪ T) = gramOn69 M S + gramOn69 M T := by
  ext i j
  rw [gramOn69_apply, Finset.sum_union hST]
  rfl

/-- **全体列 = M Mᴴ**（与 68 Gram 条目公式对照）。 -/
theorem gramOn69_univ {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℂ) :
    gramOn69 M Finset.univ = M * Mᴴ := by
  ext i j
  rw [gramOn69_apply, gram_apply68]

/-- **fibre partition 精确恒等**：列集族两两不交且并为全体
⇒ 各 fibre Gram 之和恰 `M * Mᴴ`。 -/
theorem sum_gramOn69_partition {ι κ H : Type*} [Fintype κ] [Fintype H]
    [DecidableEq κ]
    (M : Matrix ι κ ℂ) (S : H → Finset κ)
    (hdisj : ∀ h h', h ≠ h' → Disjoint (S h) (S h'))
    (hunion : Finset.univ.biUnion S = Finset.univ) :
    (∑ h, gramOn69 M (S h)) = M * Mᴴ := by
  rw [← gramOn69_univ M, ← hunion]
  ext i j
  rw [gramOn69_apply]
  have hsum : (∑ h, gramOn69 M (S h)) i j
      = ∑ h, ∑ k ∈ S h, M i k * (starRingEnd ℂ) (M j k) := by
    rw [Matrix.sum_apply]
    exact Finset.sum_congr rfl (fun h _ => gramOn69_apply M (S h) i j)
  rw [hsum, Finset.sum_biUnion]
  intro h _ h' _ hne
  exact hdisj h h' hne

/-- **加权 Gram**：列权重 `c : κ → ℝ`，条目
`∑ k ∈ S, c k · M i k · conj (M j k)`。 -/
def wGram69 {ι κ : Type*} (M : Matrix ι κ ℂ) (c : κ → ℝ)
    (S : Finset κ) : Matrix ι ι ℂ :=
  Matrix.of (fun i j =>
    ∑ k ∈ S, (c k : ℂ) * (M i k * (starRingEnd ℂ) (M j k)))

theorem wGram69_apply {ι κ : Type*} (M : Matrix ι κ ℂ) (c : κ → ℝ)
    (S : Finset κ) (i j : ι) :
    wGram69 M c S i j
      = ∑ k ∈ S, (c k : ℂ) * (M i k * (starRingEnd ℂ) (M j k)) := rfl

theorem wGram69_union_disjoint {ι κ : Type*} [DecidableEq κ] (M : Matrix ι κ ℂ)
    (c : κ → ℝ) {S T : Finset κ} (hST : Disjoint S T) :
    wGram69 M c (S ∪ T) = wGram69 M c S + wGram69 M c T := by
  ext i j
  rw [wGram69_apply, Finset.sum_union hST]
  rfl

/-- **加权对角精确形**：对角 `= ∑ k ∈ S, c k · ‖M i k‖²`（实嵌入）。 -/
theorem wGram69_diag {ι κ : Type*} (M : Matrix ι κ ℂ) (c : κ → ℝ)
    (S : Finset κ) (i : ι) :
    wGram69 M c S i i
      = ∑ k ∈ S, ((c k * ‖M i k‖ ^ 2 : ℝ) : ℂ) := by
  rw [wGram69_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.mul_conj']
  push_cast
  ring

/-- **加权对角非负**：`c ≥ 0` 时对角为非负实数嵌入。 -/
theorem wGram69_diag_nonneg {ι κ : Type*} (M : Matrix ι κ ℂ)
    (c : κ → ℝ) (hc : ∀ k, 0 ≤ c k) (S : Finset κ) (i : ι) :
    ∃ r : ℝ, 0 ≤ r ∧ wGram69 M c S i i = (r : ℂ) := by
  refine ⟨∑ k ∈ S, c k * ‖M i k‖ ^ 2, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun k _ =>
      mul_nonneg (hc k) (sq_nonneg _))
  · rw [wGram69_diag, Complex.ofReal_sum]

/-- **迹精确形**（有限行）：`trace (wGram69 M c S)
= ∑ i, ∑ k ∈ S, c k·‖M i k‖²`。 -/
theorem wGram69_trace {ι κ : Type*} [Fintype ι] (M : Matrix ι κ ℂ)
    (c : κ → ℝ) (S : Finset κ) :
    (wGram69 M c S).trace
      = ((∑ i, ∑ k ∈ S, c k * ‖M i k‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, wGram69_diag, Complex.ofReal_sum]

/-- **rank 次可加（自证）**：range ⊆ range ⊔ range + finrank sup 公式。 -/
theorem rank_add_le69 {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A B : Matrix m n ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin
      ≤ LinearMap.range A.mulVecLin
        ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hsum : (A + B).mulVecLin x
        = A.mulVecLin x + B.mulVecLin x := by
      simp
    rw [hsum]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  unfold Matrix.rank
  omega

/-- **Gram rank ≤ 列数**：`gramOn69 M S` 经 `S` 列子矩阵因子分解
`B * Bᴴ`，rank `≤ |S|`。 -/
theorem gramOn69_rank_le_card {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι κ ℂ) (S : Finset κ) :
    (gramOn69 M S).rank ≤ S.card := by
  classical
  set B : Matrix ι S ℂ := M.submatrix id (fun k : S => k.val) with hB
  have hfact : gramOn69 M S = B * Bᴴ := by
    ext i j
    rw [gramOn69_apply, gram_apply68]
    simp only [hB, Matrix.submatrix_apply, id_eq]
    exact (Finset.sum_attach S
      (fun k => M i k * (starRingEnd ℂ) (M j k))).symm
  calc (gramOn69 M S).rank = (B * Bᴴ).rank := congrArg Matrix.rank hfact
    _ ≤ B.rank := Matrix.rank_mul_le_left B Bᴴ
    _ ≤ Fintype.card S := Matrix.rank_le_card_width B
    _ = S.card := Fintype.card_coe S

/-- **不交并 rank course**：并 Gram rank ≤ 两部分 rank 和 ≤ 列数和。 -/
theorem gramOn69_union_rank_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ]
    (M : Matrix ι κ ℂ) {S T : Finset κ} (hST : Disjoint S T) :
    (gramOn69 M (S ∪ T)).rank
      ≤ (gramOn69 M S).rank + (gramOn69 M T).rank
      ∧ (gramOn69 M (S ∪ T)).rank ≤ S.card + T.card := by
  constructor
  · rw [gramOn69_union_disjoint M hST]
    exact rank_add_le69 _ _
  · calc (gramOn69 M (S ∪ T)).rank ≤ (S ∪ T).card :=
          gramOn69_rank_le_card M _
      _ = S.card + T.card := Finset.card_union_of_disjoint hST

/-- **partition rank course**：`rank (M*Mᴴ) ≤ ∑ h, rank (fibre Gram)`
且 `≤ ∑ h, |S h|`。 -/
theorem gram_partition_rank_le {ι κ H : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype H] [DecidableEq κ] [DecidableEq H] (M : Matrix ι κ ℂ) (S : H → Finset κ)
    (hdisj : ∀ h h', h ≠ h' → Disjoint (S h) (S h'))
    (hunion : Finset.univ.biUnion S = Finset.univ) :
    (M * Mᴴ).rank ≤ ∑ h, (gramOn69 M (S h)).rank
      ∧ (M * Mᴴ).rank ≤ ∑ h, (S h).card := by
  have hsumrank : ∀ (t : Finset H),
      (∑ h ∈ t, gramOn69 M (S h)).rank
        ≤ ∑ h ∈ t, (gramOn69 M (S h)).rank := by
    intro t
    induction t using Finset.induction with
    | empty => simp [Matrix.rank_zero]
    | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat]
        exact le_trans (rank_add_le69 _ _) (Nat.add_le_add_left ih _)
  have heq := sum_gramOn69_partition M S hdisj hunion
  constructor
  · rw [← heq]
    simpa using hsumrank Finset.univ
  · calc (M * Mᴴ).rank ≤ ∑ h, (gramOn69 M (S h)).rank := by
          rw [← heq]; simpa using hsumrank Finset.univ
      _ ≤ ∑ h, (S h).card :=
          Finset.sum_le_sum (fun h _ => gramOn69_rank_le_card M (S h))

/-- **single-pivot 列**：单列 fibre Gram rank `≤ 1`；
`|H|` 条单列（两两不同列）fibre 并 rank `≤ |H|`。 -/
theorem gramOn69_singleton_rank_le {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι κ ℂ) (k : κ) :
    (gramOn69 M {k}).rank ≤ 1 := by
  simpa using gramOn69_rank_le_card M {k}

theorem gram_singleton_fibres_rank_le {ι κ H : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [Fintype H] [DecidableEq κ]
    [DecidableEq H] (M : Matrix ι κ ℂ)
    (k : H → κ) (hk : Function.Injective k)
    (hunion : Finset.univ.biUnion (fun h => {k h}) = Finset.univ) :
    (M * Mᴴ).rank ≤ Fintype.card H := by
  have hdisj : ∀ h h', h ≠ h' → Disjoint ({k h} : Finset κ) {k h'} := by
    intro h h' hne
    rw [Finset.disjoint_singleton]
    exact fun he => hne (hk he)
  have h := (gram_partition_rank_le M (fun h => {k h}) hdisj hunion).2
  simpa using h


/-! ## 3. actual mixed-zero receiver（显式假设形） -/

/-- **mixed seed ⇒ profile 成员**：选位 `(k,l)` 处两轴皆 primitive 的
mixed seed 消失（显式假设）即 68 actual profile 成员。
这是 receiver 的正向入口，不声称 seed 由谱对供应。 -/
theorem mem_profile_of_mixed_seed69 {q r b c : ℕ}
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ) (ζb ηc : ℂ)
    (k : Fin b) (l : Fin c)
    (u0 : Fin (q ^ (k.val + 1))) (v0 : Fin (r ^ (l.val + 1)))
    (hu : ¬ q ∣ u0.val) (hv : ¬ r ∣ v0.val)
    (hzero : ∑ x, ∑ y, (w x y : ℂ)
      * ζb ^ (u0.val * q ^ (b - k.val - 1) * x.val)
      * ηc ^ (v0.val * r ^ (c - l.val - 1) * y.val) = 0) :
    (k, l) ∈ profile68 w ζb ηc :=
  (mem_profile68 w ζb ηc k l).mpr ⟨u0, v0, hu, hv, hzero⟩

/-- **mixed-zero receiver（矩形形）**：矩形选位每点显式给出 mixed seed
消失 ⇒ 68 组装全结论（势分解/质量/orientation/边际）。
真调用 `additive_of_rectangle_profile68`；seed 来源是显式假设，
不冒充已供应。 -/
theorem additive_of_mixed_seeds69 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (I : Finset (Fin b)) (J : Finset (Fin c))
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c))
    (hseed : ∀ k ∈ I, ∀ l ∈ J,
      ∃ u0 : Fin (q ^ (k.val + 1)), ∃ v0 : Fin (r ^ (l.val + 1)),
        ¬ q ∣ u0.val ∧ ¬ r ∣ v0.val ∧
        ∑ x, ∑ y, (w x y : ℂ)
          * ζb ^ (u0.val * q ^ (b - k.val - 1) * x.val)
          * ηc ^ (v0.val * r ^ (c - l.val - 1) * y.val) = 0) :
    ∃ a : ({i // i ∈ I} → Fin q) → ℕ,
    ∃ bpot : ({j // j ∈ J} → Fin r) → ℕ,
      (∃ α0, a α0 = 0)
      ∧ (∀ α β, hist66 hq.pos hr.pos I J w α β = a α + bpot β)
      ∧ (∑ x, ∑ y, w x y)
          = r ^ J.card * (∑ α, a α) + q ^ I.card * (∑ β, bpot β)
      ∧ (∃ m n : ℕ, (∑ x, ∑ y, w x y)
          = q ^ I.card * m + r ^ J.card * n)
      ∧ ((∑ x, ∑ y, w x y) < q ^ I.card + r ^ J.card
          → (∀ α, a α = 0) ∨ (∀ β, bpot β = 0))
      ∧ ((∀ α α', (∑ β, hist66 hq.pos hr.pos I J w α β)
            = ∑ β, hist66 hq.pos hr.pos I J w α' β)
          → ∀ α, a α = 0)
      ∧ ((∀ β β', (∑ α, hist66 hq.pos hr.pos I J w α β)
            = ∑ α, hist66 hq.pos hr.pos I J w α β')
          → ∀ β β', bpot β = bpot β') :=
  additive_of_rectangle_profile68 hq hr hqr I J w hζb hηc
    (fun k hk l hl => by
      obtain ⟨u0, v0, hu, hv, hz⟩ := hseed k hk l hl
      exact mem_profile_of_mixed_seed69 w ζb ηc k l u0 v0 hu hv hz)

/-- **单轴 unit 传播**：mixed 频率 `(U,V)` 消失，`W` 与 `q^b` 互素
⇒ `(W·U, V)` 消失（仅 q 轴乘 unit，r 轴频率不动）。
证法：CRT 取全 conductor unit 乘子 `W' ≡ W [MOD q^b]`、
`W' ≡ 1 [MOD r^c]`，用 67 `fourier_mul67` 后指数模约化。
对称地 r 轴版本由交换角色同理（`vanish_mul_unit_right69`）。 -/
theorem vanish_mul_unit_left69 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c)) (U V W : ℕ)
    (hW : Nat.Coprime W (q ^ b))
    (h : ∑ x, ∑ y, (w x y : ℂ) * ζb ^ (U * x.val)
        * ηc ^ (V * y.val) = 0) :
    ∑ x, ∑ y, (w x y : ℂ) * ζb ^ ((W * U) * x.val)
        * ηc ^ (V * y.val) = 0 := by
  have hcop_pow : Nat.Coprime (q ^ b) (r ^ c) :=
    ((Nat.coprime_primes hq hr).mpr hqr).pow b c
  obtain ⟨W', hW'q, hW'r⟩ := Nat.chineseRemainder hcop_pow W 1
  have hW'cop_q : Nat.Coprime W' (q ^ b) := by
    obtain ⟨u, hu⟩ := exists_inv_modEq67 hW
    apply Nat.coprime_of_mul_modEq_one u
    calc W' * u ≡ W * u [MOD q ^ b] :=
          Nat.ModEq.mul_right u hW'q
      _ = u * W := Nat.mul_comm W u
      _ ≡ 1 [MOD q ^ b] := hu
  have hW'cop_r : Nat.Coprime W' (r ^ c) := by
    apply Nat.coprime_of_mul_modEq_one 1
    simpa using hW'r
  have hW'cop : Nat.Coprime W' (q ^ b * r ^ c) :=
    Nat.Coprime.mul_right hW'cop_q hW'cop_r
  have hmul := fourier_mul67 hq hr hqr w hζb hηc U V W' hW'cop h
  rw [← hmul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have hexp_q : (W' * U) * x.val ≡ (W * U) * x.val [MOD q ^ b] := by
    calc (W' * U) * x.val = W' * (U * x.val) := by ring
      _ ≡ W * (U * x.val) [MOD q ^ b] :=
          Nat.ModEq.mul_right _ hW'q
      _ = (W * U) * x.val := by ring
  have hexp_r : (W' * V) * y.val ≡ V * y.val [MOD r ^ c] := by
    calc (W' * V) * y.val = W' * (V * y.val) := by ring
      _ ≡ 1 * (V * y.val) [MOD r ^ c] :=
          Nat.ModEq.mul_right _ hW'r
      _ = V * y.val := one_mul _
  rw [pow_modEq67 hζb.pow_eq_one hexp_q,
    pow_modEq67 hηc.pow_eq_one hexp_r]

/-- **单轴 unit 传播（r 轴）**：`(U,V)` 消失、`W` 与 `r^c` 互素
⇒ `(U, W·V)` 消失。CRT 乘子 `W' ≡ 1 [MOD q^b]`、`W' ≡ W [MOD r^c]`。 -/
theorem vanish_mul_unit_right69 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c)) (U V W : ℕ)
    (hW : Nat.Coprime W (r ^ c))
    (h : ∑ x, ∑ y, (w x y : ℂ) * ζb ^ (U * x.val)
        * ηc ^ (V * y.val) = 0) :
    ∑ x, ∑ y, (w x y : ℂ) * ζb ^ (U * x.val)
        * ηc ^ ((W * V) * y.val) = 0 := by
  have hcop_pow : Nat.Coprime (q ^ b) (r ^ c) :=
    ((Nat.coprime_primes hq hr).mpr hqr).pow b c
  obtain ⟨W', hW'q, hW'r⟩ := Nat.chineseRemainder hcop_pow 1 W
  have hW'cop_q : Nat.Coprime W' (q ^ b) := by
    apply Nat.coprime_of_mul_modEq_one 1
    simpa using hW'q
  have hW'cop_r : Nat.Coprime W' (r ^ c) := by
    obtain ⟨u, hu⟩ := exists_inv_modEq67 hW
    apply Nat.coprime_of_mul_modEq_one u
    calc W' * u ≡ W * u [MOD r ^ c] :=
          Nat.ModEq.mul_right u hW'r
      _ = u * W := Nat.mul_comm W u
      _ ≡ 1 [MOD r ^ c] := hu
  have hW'cop : Nat.Coprime W' (q ^ b * r ^ c) :=
    Nat.Coprime.mul_right hW'cop_q hW'cop_r
  have hmul := fourier_mul67 hq hr hqr w hζb hηc U V W' hW'cop h
  rw [← hmul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have hexp_q : (W' * U) * x.val ≡ U * x.val [MOD q ^ b] := by
    calc (W' * U) * x.val = W' * (U * x.val) := by ring
      _ ≡ 1 * (U * x.val) [MOD q ^ b] :=
          Nat.ModEq.mul_right _ hW'q
      _ = U * x.val := one_mul _
  have hexp_r : (W' * V) * y.val ≡ (W * V) * y.val [MOD r ^ c] := by
    calc (W' * V) * y.val = W' * (V * y.val) := by ring
      _ ≡ W * (V * y.val) [MOD r ^ c] :=
          Nat.ModEq.mul_right _ hW'r
      _ = (W * V) * y.val := by ring
  rw [pow_modEq67 hζb.pow_eq_one hexp_q,
    pow_modEq67 hηc.pow_eq_one hexp_r]

/-- **纯单轴消失 ≠ mixed seed（有限反例形状登记）**：
`q=2, r=3, b=c=1`，权重行 `![2,0,0] / ![0,1,1]`：
边际频率 `(1,0)` 消失（行和皆 2），但 primitive mixed 频率
`(1,1)` 不消失（值 `3`）。故 mixed-zero receiver 不能把
单轴边际消失误读为 seed supply；两轴 primitive 条件不可省。 -/
theorem marginal_vanish_not_mixed69 {η : ℂ}
    (hη : IsPrimitiveRoot η 3) :
    ∃ w : Fin 2 → Fin 3 → ℕ,
      (∑ x, ∑ y, (w x y : ℂ) * (-1 : ℂ) ^ (1 * x.val)
          * η ^ (0 * y.val) = 0)
      ∧ ¬ (∑ x, ∑ y, (w x y : ℂ) * (-1 : ℂ) ^ (1 * x.val)
          * η ^ (1 * y.val) = 0) := by
  refine ⟨![![2, 0, 0], ![0, 1, 1]], ?_, ?_⟩
  · simp [Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  · have hη2 : η ^ 2 = -1 - η := by
      have hsum := hη.geom_sum_eq_zero (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hsum
      simp only [pow_zero, pow_one] at hsum
      linear_combination hsum
    simp only [Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
    rw [hη2]
    intro hcon
    have h3 : (3 : ℂ) = 0 := by linear_combination hcon
    norm_num at h3

/-! ## 4. conditional source profiles（具名登记，非已供应） -/

/-- **conditional source profile**：选位矩形 `I × J` 与每选位
seed 消失的显式字段。具名登记的条件数据；由原始谱对推出其存在
仍是上游桥，本结构不冒充已供应，也不打包未证目标为 Prop——
字段逐项即 68 `seedVanishAt68` 字面形状。 -/
structure SourceProfile69 {q r b c : ℕ}
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ) (ζb ηc : ℂ) where
  I : Finset (Fin b)
  J : Finset (Fin c)
  hseed : ∀ k ∈ I, ∀ l ∈ J, seedVanishAt68 w ζb ηc k l

/-- **conditional profile 消费者**：真调用 68 矩形组装。 -/
theorem additive_of_sourceProfile69 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c))
    (P : SourceProfile69 w ζb ηc) :
    ∃ a : ({i // i ∈ P.I} → Fin q) → ℕ,
    ∃ bpot : ({j // j ∈ P.J} → Fin r) → ℕ,
      (∃ α0, a α0 = 0)
      ∧ (∀ α β, hist66 hq.pos hr.pos P.I P.J w α β = a α + bpot β)
      ∧ (∑ x, ∑ y, w x y)
          = r ^ P.J.card * (∑ α, a α) + q ^ P.I.card * (∑ β, bpot β)
      ∧ (∃ m n : ℕ, (∑ x, ∑ y, w x y)
          = q ^ P.I.card * m + r ^ P.J.card * n)
      ∧ ((∑ x, ∑ y, w x y) < q ^ P.I.card + r ^ P.J.card
          → (∀ α, a α = 0) ∨ (∀ β, bpot β = 0))
      ∧ ((∀ α α', (∑ β, hist66 hq.pos hr.pos P.I P.J w α β)
            = ∑ β, hist66 hq.pos hr.pos P.I P.J w α' β)
          → ∀ α, a α = 0)
      ∧ ((∀ β β', (∑ α, hist66 hq.pos hr.pos P.I P.J w α β)
            = ∑ α, hist66 hq.pos hr.pos P.I P.J w α β')
          → ∀ β β', bpot β = bpot β') :=
  additive_of_rectangle_profile68 hq hr hqr P.I P.J w hζb hηc
    (fun k hk l hl =>
      (mem_profile68 w ζb ηc k l).mpr (P.hseed k hk l hl))

/-- **非空实例（零权重）**：`q=2, r=3, b=c=1`，全选位矩形，
字段逐项验算（种子 `u₀=v₀=1`，和为零）。 -/
def sourceProfile69_zero {ζb ηc : ℂ} :
    SourceProfile69 (q := 2) (r := 3) (b := 1) (c := 1)
      (fun _ _ => 0) ζb ηc where
  I := Finset.univ
  J := Finset.univ
  hseed := by
    intro k _ l _
    have hb1 : 1 < 2 ^ (k.val + 1) :=
      lt_of_lt_of_le (by norm_num)
        (Nat.le_self_pow (Nat.succ_ne_zero k.val) 2)
    have hb2 : 1 < 3 ^ (l.val + 1) :=
      lt_of_lt_of_le (by norm_num)
        (Nat.le_self_pow (Nat.succ_ne_zero l.val) 3)
    exact ⟨⟨1, hb1⟩, ⟨1, hb2⟩, by decide +revert,
      by decide +revert, by simp⟩

/-- **非空实例（均匀非零权重）**：`w ≡ 1`、`q=2, r=3, b=c=1`，
种子频率 `(1,1)` 处和因子化为 `(∑ x, ζb^x)·(∑ y, ηc^y)`，
后者由 primitive 根几何和为零。字段真验算，非空转。 -/
def sourceProfile69_uniform {ζb ηc : ℂ}
    (hηc : IsPrimitiveRoot ηc (3 ^ 1)) :
    SourceProfile69 (q := 2) (r := 3) (b := 1) (c := 1)
      (fun _ _ => 1) ζb ηc where
  I := Finset.univ
  J := Finset.univ
  hseed := by
    intro k _ l _
    have hk0 : k = 0 :=
      Fin.ext (Nat.lt_one_iff.mp k.isLt)
    have hl0 : l = 0 :=
      Fin.ext (Nat.lt_one_iff.mp l.isLt)
    subst hk0; subst hl0
    refine ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩,
      by decide +revert, by decide +revert, ?_⟩
    have hfact : (∑ x : Fin (2 ^ 1), ∑ y : Fin (3 ^ 1),
          ((1 : ℕ) : ℂ) * ζb ^ ((1 : Fin (2 ^ (0 + 1))).val
              * 2 ^ (1 - (0 : Fin 1).val - 1) * x.val)
            * ηc ^ ((1 : Fin (3 ^ (0 + 1))).val
              * 3 ^ (1 - (0 : Fin 1).val - 1) * y.val))
        = (∑ x : Fin (2 ^ 1), ζb ^ x.val)
          * (∑ y : Fin (3 ^ 1), ηc ^ y.val) := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      norm_num
    show (∑ x : Fin (2 ^ 1), ∑ y : Fin (3 ^ 1),
          ((1 : ℕ) : ℂ) * ζb ^ ((1 : Fin (2 ^ (0 + 1))).val
              * 2 ^ (1 - (0 : Fin 1).val - 1) * x.val)
            * ηc ^ ((1 : Fin (3 ^ (0 + 1))).val
              * 3 ^ (1 - (0 : Fin 1).val - 1) * y.val)) = 0
    rw [hfact]
    have hgeom : (∑ y : Fin (3 ^ 1), ηc ^ y.val) = 0 := by
      have h := hηc.geom_sum_eq_zero (by norm_num)
      rw [Fin.sum_univ_eq_sum_range (fun i => ηc ^ i) (3 ^ 1)]
      simpa using h
    rw [hgeom, mul_zero]


/-! ## 5. 回归例（真调用主定理，非空实例） -/

/-- 回归：literal fibre near-min ⇒ common marker 真调用。
`H = Fin 3, n = 2`，`X` 为全点集删 `(0,0)`，`|X| = 5`，
`3·2 < 5 + 2`，common marker 存在（实为 `1`）。 -/
theorem example69_commonMarker :
    ∃ m : Fin 2, ∀ h : Fin 3,
      (h, m) ∈ Finset.univ.filter (fun p : Fin 3 × Fin 2 => p ≠ (0, 0)) :=
  commonMarker_of_card_gt69 _ (by decide)

/-- 回归：加权缺失加强真调用。mark 集 `{0,1}, {1}, {0,1}`，
权重 `![2,1,1]`，加权缺失 `1 < 2`。 -/
theorem example69_weighted :
    ∃ m : Fin 2, ∀ h : Fin 3,
      m ∈ ![({0, 1} : Finset (Fin 2)), {1}, {0, 1}] h :=
  commonMark_of_weighted_missing_lt69 _ ![2, 1, 1]
    (by decide +revert) (by decide)

/-- 回归：单列 fibre partition rank course 真调用。
`M = 1 : Matrix (Fin 2) (Fin 2) ℂ`，两条单列 fibre，
`rank (M * Mᴴ) ≤ 2`。 -/
theorem example69_gramRank :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ)
      * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).rank ≤ 2 :=
  gram_singleton_fibres_rank_le 1 id Function.injective_id (by decide)

/-- 回归：加权 Gram 对角真调用。`M = ![![1, 2]]`（1×2），
权重 `![3, 5]`，对角 `= 3·1 + 5·4 = 23`。 -/
theorem example69_wGramDiag :
    wGram69 (Matrix.of ![![(1 : ℂ), 2]])
        ![3, 5] Finset.univ 0 0 = 23 := by
  rw [wGram69_diag]
  simp [Fin.sum_univ_two]
  norm_num

/-- 回归：单轴 unit 传播真调用（零权重，`W = 3` 与 `2^1` 互素，
仅 q 轴乘 unit）。 -/
theorem example69_unitLeft {ζb ηc : ℂ}
    (hζb : IsPrimitiveRoot ζb (2 ^ 1))
    (hηc : IsPrimitiveRoot ηc (3 ^ 1)) :
    ∑ x : Fin (2 ^ 1), ∑ y : Fin (3 ^ 1),
        ((0 : ℕ) : ℂ) * ζb ^ ((3 * 1) * x.val)
          * ηc ^ (1 * y.val) = 0 :=
  vanish_mul_unit_left69 (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => 0) hζb hηc 1 1 3 (by decide) (by simp)

/-- 回归：conditional source profile 消费者真调用（均匀权重实例，
`q=2, r=3`，经 `sourceProfile69_uniform` 字段验算后组装，
质量公式读出总质量 `6`）。 -/
theorem example69_sourceProfile {ζb ηc : ℂ}
    (hζ : IsPrimitiveRoot ζb (2 ^ 1))
    (hη : IsPrimitiveRoot ηc (3 ^ 1)) :
    ∃ a : ({i // i ∈ (sourceProfile69_uniform (ζb := ζb) hη).I} → Fin 2) → ℕ,
    ∃ bpot : ({j // j ∈ (sourceProfile69_uniform (ζb := ζb) hη).J} → Fin 3) → ℕ,
      (6 : ℕ) = 3 ^ 1 * (∑ α, a α) + 2 ^ 1 * (∑ β, bpot β) := by
  obtain ⟨a, bpot, -, -, hmass, -, -, -, -⟩ :=
    additive_of_sourceProfile69 (by norm_num : Nat.Prime 2)
      (by norm_num : Nat.Prime 3) (by norm_num)
      (fun _ _ => 1) hζ hη (sourceProfile69_uniform (ζb := ζb) hη)
  have hJ : (sourceProfile69_uniform (ζb := ζb) hη).J.card = 1 := rfl
  have hI : (sourceProfile69_uniform (ζb := ζb) hη).I.card = 1 := rfl
  rw [hJ, hI] at hmass
  exact ⟨a, bpot, by simpa using hmass⟩

/-- 回归：边际消失 ≠ mixed seed 真调用（`η = exp(2πi/3)`）。 -/
theorem example69_marginal :
    ∃ w : Fin 2 → Fin 3 → ℕ,
      (∑ x, ∑ y, (w x y : ℂ) * (-1 : ℂ) ^ (1 * x.val)
          * (Complex.exp (2 * Real.pi * Complex.I / 3))
            ^ (0 * y.val) = 0)
      ∧ ¬ (∑ x, ∑ y, (w x y : ℂ) * (-1 : ℂ) ^ (1 * x.val)
          * (Complex.exp (2 * Real.pi * Complex.I / 3))
            ^ (1 * y.val) = 0) := by
  have hη : IsPrimitiveRoot
      (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
    simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)
  exact marginal_vanish_not_mixed69 hη

#check @commonMarker_of_card_gt69
#check @weighted_missing_double_count69
#check @exists_marker_weighted_missing_le69
#check @commonMark_of_weighted_missing_lt69
#check @gramOn69_union_disjoint
#check @sum_gramOn69_partition
#check @wGram69_diag
#check @wGram69_trace
#check @gramOn69_rank_le_card
#check @gram_partition_rank_le
#check @additive_of_mixed_seeds69
#check @vanish_mul_unit_left69
#check @vanish_mul_unit_right69
#check @marginal_vanish_not_mixed69
#check @additive_of_sourceProfile69
#print axioms fibreMarks69
#print axioms mem_fibreMarks69
#print axioms sum_card_fibreMarks69
#print axioms commonMarker_of_card_gt69
#print axioms weighted_missing_double_count69
#print axioms exists_marker_weighted_missing_le69
#print axioms commonMark_of_weighted_missing_lt69
#print axioms commonMark_restrict69
#print axioms commonMark_mono69
#print axioms commonMark_translate69
#print axioms commonMark_of_translate69
#print axioms gramOn69
#print axioms gramOn69_apply
#print axioms gramOn69_empty
#print axioms gramOn69_union_disjoint
#print axioms gramOn69_univ
#print axioms sum_gramOn69_partition
#print axioms wGram69
#print axioms wGram69_apply
#print axioms wGram69_union_disjoint
#print axioms wGram69_diag
#print axioms wGram69_diag_nonneg
#print axioms wGram69_trace
#print axioms rank_add_le69
#print axioms gramOn69_rank_le_card
#print axioms gramOn69_union_rank_le
#print axioms gram_partition_rank_le
#print axioms gramOn69_singleton_rank_le
#print axioms gram_singleton_fibres_rank_le
#print axioms mem_profile_of_mixed_seed69
#print axioms additive_of_mixed_seeds69
#print axioms vanish_mul_unit_left69
#print axioms vanish_mul_unit_right69
#print axioms marginal_vanish_not_mixed69
#print axioms SourceProfile69
#print axioms additive_of_sourceProfile69
#print axioms sourceProfile69_zero
#print axioms sourceProfile69_uniform
#print axioms example69_commonMarker
#print axioms example69_weighted
#print axioms example69_gramRank
#print axioms example69_wGramDiag
#print axioms example69_unitLeft
#print axioms example69_sourceProfile
#print axioms example69_marginal


end PaqBRC.SquareBatch69A2
