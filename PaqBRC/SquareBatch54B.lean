module

public import PaqBRC.SquareBatch53B

@[expose] public section

/-!
# 三平方 batch54M2：219 inactive P/Q 轴真实换轴搬运 + active 全轴 receiver

派单：Dot batch54（对方 commit `ce8a6d2`，基线 batch53 `11a6ea5`）54M2 项。
与 54M1（S3）/54M3（FKMS 共补集 + 反向）不重叠。

## 本批实际推进（语义均为原命题，不复制假设、不加实质假设）

* **inactive P 轴**：用集成库已有真实坐标置换 `SquareBranches.rotate`
  （`Sq p q r → Sq q r p`，把 P 轴搬到第三轴位置）与已证谱对搬运
  `spectralPair_rotate`，把 53B 已核的 R 轴 inactive 结果
  （`actual_inactive_R_separation` / `actual_inactive_R_one_top` /
  `actual_inactive_R_raw_coefficients_eq` /
  `actual_inactive_R_selected_entries_eq`，均为附件原文真消费）
  搬运到 P 轴。搬运中逐项核对：`LowStar`、中心立方基数、三臂像、
  raw 系数 `cP/cQ` 的像、投影算子 `proj` 的像，全部是字面坐标映射的
  等式证明，不是把 R 轴假设复制一份。结论中的系数是原臂
  （Q 臂 / R 臂）上以 P 坐标相位求和的原 bin 和
  （`cQwrtP` / `cRwrtP`，定义见下，与 53B `cP/cQ` 同形：臂内按
  本轴低位分 bin、相位取 inactive 轴坐标差）。
* **inactive Q 轴**：同理用 `SquareBranches.swap23`
  （`Sq p q r → Sq p r q`）搬运，系数 `cPwrtQ` / `cRwrtQ`，
  selected entries 结论落在原 P 臂投影。
* **active 换轴**：53B 活跃边 `actual_active_low_step_armEntry_constant`
  的签名本就对任意两两不同的 `(i, d, e) : Fin 3` 量化，故六种有序
  三元组（retained 臂 i、step 轴 d、顶位相同轴 e）全部已在原命题内；
  本批把 53B 未登记的其余五种以原 low/top/arm 语言写成 receiver
  真调用（53B 已登记 `(P, Q, R)` 一种）。所谓「retained comparison
  改 e 轴」即交换 d/e 角色，同在原量化内，不是新假设。
* **真实非空消费**：(2,3,5) 原模型（含 2）上 inactive P/Q 的
  separation / selected receiver 真实例化，以及非空臂上的 raw 系数
  具体等式（臂为单点非空集、端点低位相同而顶位不同，真调用原定理，
  `decide` 只验数值低位前提）。

## 未核销（如实登记，不冒充）

* `Modal219CubeCore11`（立方 ≥2 支）本体未证：剩余本体 =
  note-219 §2 offblock 消失 + 局部压缩特征向量（11C 定义处标注）。
  本批只推进其输入侧的 inactive/active 边接口，未声称 cube 支闭合。
* 220 核心未证：`TilesOfBigCube22011`（note-220 §§2–4 product 图/shear）、
  `TilesOfSqDvd22011`（note-220 §5 二元特征二入射 + shear 铺砌）、
  `BinaryComparator22011`（note-220 §1 + §5）、
  `GridTiles220InjectiveSmallCore11` / `GridTiles220NonInjectiveSmallCore11`
  （note-220 §§2–4，`k ≥ 2`）。库内无现成纸面证明可消费的独立核心，
  本批不以通用假设兜底，交最小卡点（见交付报告）。
* 221 五案核心未证：`Triple221Core11`（note-221 §1）、
  `OneType221Core11`（note-221 §2）、`TwoType221Core11`
  （note-221 §§3–5）、`ThreeType221Core11`（note-221 §1）、
  `NoneType221Core11`（note-221 §1）。同上，交最小卡点。
* 顶层正向/反向仍条件，**不标三平方过 Lean**。
* Terra 消费：本批只消费 53B 已登记嵌入的 Wave52TerraB219Inactive /
  Wave52TerraB219CubeEdges 原签名（经 53B 模块），未新迁移 Terra 模块。
-/

namespace PaqBRC.SquareBatch54B

open Finset PaqBRC.SquareBranches
open PaqBRC.SquareBatch2B (proj ind)
open scoped BigOperators

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
set_option linter.unusedSectionVars false

/-! ## 1. inactive P/Q 轴的原臂 bin 系数（与 53B `cP/cQ` 同形） -/

/-- Q 臂 bin 和，相位取 P 坐标差（inactive P 比较的横向系数）。 -/
noncomputable def cQwrtP (Y : Finset (Sq p q r)) (x z : Sq p q r) (i : ℕ) : ℂ :=
  ∑ y ∈ (armQ Y).filter (fun y => lowQ y = i),
    ZMod.stdAddChar ((x.1 - z.1) * y.1)

/-- R 臂 bin 和，相位取 P 坐标差。 -/
noncomputable def cRwrtP (Y : Finset (Sq p q r)) (x z : Sq p q r) (i : ℕ) : ℂ :=
  ∑ y ∈ (armR Y).filter (fun y => lowR y = i),
    ZMod.stdAddChar ((x.1 - z.1) * y.1)

/-- P 臂 bin 和，相位取 Q 坐标差（inactive Q 比较的横向系数）。 -/
noncomputable def cPwrtQ (Y : Finset (Sq p q r)) (x z : Sq p q r) (i : ℕ) : ℂ :=
  ∑ y ∈ (armP Y).filter (fun y => lowP y = i),
    ZMod.stdAddChar ((x.2.1 - z.2.1) * y.2.1)

/-- R 臂 bin 和，相位取 Q 坐标差。 -/
noncomputable def cRwrtQ (Y : Finset (Sq p q r)) (x z : Sq p q r) (i : ℕ) : ℂ :=
  ∑ y ∈ (armR Y).filter (fun y => lowR y = i),
    ZMod.stdAddChar ((x.2.1 - z.2.1) * y.2.1)

/-! ## 2. 置换搬运基础等式（字面坐标映射核对） -/

private theorem filter_image_perm {α β : Type*} [DecidableEq β]
    (f : α → β) (S : Finset α) (P : β → Prop) [DecidablePred P]
    (Q : α → Prop) [DecidablePred Q] (h : ∀ a, P (f a) ↔ Q a) :
    (S.image f).filter P = (S.filter Q).image f := by
  ext y
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hP⟩
    exact ⟨a, ⟨ha, (h a).mp hP⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hQ⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (h a).mpr hQ⟩

/-- `rotate` 下 P 臂（目标第三轴为原 P）的原像臂是原 Q 臂。 -/
theorem armP_image_rotate (Y : Finset (Sq p q r)) :
    armP (Y.image rotate) = (armQ Y).image rotate := by
  ext y'
  simp only [armP, armQ, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h1, h2, h3⟩
    exact ⟨w, ⟨hw, h2, h1, h3⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h1, h2, h3⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, h2, h1, h3⟩

/-- `rotate` 下目标 Q 臂的原像臂是原 R 臂。 -/
theorem armQ_image_rotate (Y : Finset (Sq p q r)) :
    armQ (Y.image rotate) = (armR Y).image rotate := by
  ext y'
  simp only [armQ, armR, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h1, h2, h3⟩
    exact ⟨w, ⟨hw, h2, h1, h3⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h1, h2, h3⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, h2, h1, h3⟩

/-- `swap23` 下 P 臂不变（原像臂仍是原 P 臂）。 -/
theorem armP_image_swap23 (Y : Finset (Sq p q r)) :
    armP (Y.image swap23) = (armP Y).image swap23 := by
  ext y'
  simp only [armP, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h1, h2, h3⟩
    exact ⟨w, ⟨hw, h2, h1, h3⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h1, h2, h3⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, h2, h1, h3⟩

/-- `swap23` 下目标 Q 臂的原像臂是原 R 臂。 -/
theorem armQ_image_swap23 (Y : Finset (Sq p q r)) :
    armQ (Y.image swap23) = (armR Y).image swap23 := by
  ext y'
  simp only [armQ, armR, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h1, h2, h3⟩
    exact ⟨w, ⟨hw, h1, h2, h3⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h1, h2, h3⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, h1, h2, h3⟩

/-- `LowStar` 沿 `rotate` 搬运（逐点三分情形轮换）。 -/
theorem lowStar_image_rotate {Y : Finset (Sq p q r)} (hY : LowStar Y) :
    LowStar (Y.image rotate) := by
  intro y' hy'
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hy'
  rcases hY w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · exact Or.inl ⟨h1, h2⟩

/-- `LowStar` 沿 `swap23` 搬运。 -/
theorem lowStar_image_swap23 {Y : Finset (Sq p q r)} (hY : LowStar Y) :
    LowStar (Y.image swap23) := by
  intro y' hy'
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hy'
  rcases hY w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inr ⟨h2, h1⟩)

/-- 中心立方沿 `rotate` 的像与基数。 -/
theorem centerCube_image_rotate (Y : Finset (Sq p q r)) :
    centerCube (Y.image rotate) = (centerCube Y).image rotate := by
  ext y'
  simp only [centerCube, cube, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h1, h2, h3⟩
    exact ⟨w, ⟨hw, h3, h1, h2⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h1, h2, h3⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, h2, h3, h1⟩

theorem centerCube_card_image_rotate (Y : Finset (Sq p q r)) :
    (centerCube (Y.image rotate)).card = (centerCube Y).card := by
  rw [centerCube_image_rotate, card_image_of_injective _ rotate_injective]

/-- 中心立方沿 `swap23` 的像与基数。 -/
theorem centerCube_image_swap23 (Y : Finset (Sq p q r)) :
    centerCube (Y.image swap23) = (centerCube Y).image swap23 := by
  ext y'
  simp only [centerCube, cube, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h1, h2, h3⟩
    exact ⟨w, ⟨hw, h1, h3, h2⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h1, h2, h3⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, h1, h3, h2⟩

theorem centerCube_card_image_swap23 (Y : Finset (Sq p q r)) :
    (centerCube (Y.image swap23)).card = (centerCube Y).card := by
  rw [centerCube_image_swap23, card_image_of_injective _ swap23_injective]

/-- 投影算子沿保持 `productChar` 的单射坐标映射搬运（原定义逐项核对）。 -/
theorem proj_image_perm {p' q' r' : ℕ} [NeZero p'] [NeZero q'] [NeZero r']
    {f : Sq p q r → Sq p' q' r'} (hf : Function.Injective f)
    (hchar : ∀ x y, productChar (f x) (f y) = productChar x y)
    {X A : Finset (Sq p q r)} {u x : Sq p q r} :
    proj (X.image f) (A.image f) (ind {f u}) (f x) =
      proj X A (ind {u}) x := by
  unfold proj
  rw [card_image_of_injective _ hf,
    sum_image (fun a _ b _ h => hf h)]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [hchar, sum_image (fun a _ b _ h => hf h)]
  congr 1
  apply sum_congr rfl
  intro x' _
  rw [hchar]
  congr 1
  by_cases h : x' = u
  · subst h; simp [ind]
  · have h' : f x' ≠ f u := fun e => h (hf e)
    simp [ind, h, h']

/-- 53B `cP` 沿 `rotate` 的像即原 Q 臂 P 相位系数。 -/
theorem cP_image_rotate (Y : Finset (Sq p q r)) (x z : Sq p q r) (i : ℕ) :
    PaqBRC.Wave52TerraB219Inactive.cP (Y.image rotate)
        (rotate x) (rotate z) i = cQwrtP Y x z i := by
  unfold PaqBRC.Wave52TerraB219Inactive.cP cQwrtP
  rw [armP_image_rotate,
    filter_image_perm rotate (armQ Y) (fun y' => lowP y' = i)
      (fun y => lowQ y = i) (fun _ => Iff.rfl),
    sum_image (fun a _ b _ h => rotate_injective h)]
  exact sum_congr rfl (fun _ _ => rfl)

/-- 53B `cQ` 沿 `rotate` 的像即原 R 臂 P 相位系数。 -/
theorem cQ_image_rotate (Y : Finset (Sq p q r)) (x z : Sq p q r) (i : ℕ) :
    PaqBRC.Wave52TerraB219Inactive.cQ (Y.image rotate)
        (rotate x) (rotate z) i = cRwrtP Y x z i := by
  unfold PaqBRC.Wave52TerraB219Inactive.cQ cRwrtP
  rw [armQ_image_rotate,
    filter_image_perm rotate (armR Y) (fun y' => lowQ y' = i)
      (fun y => lowR y = i) (fun _ => Iff.rfl),
    sum_image (fun a _ b _ h => rotate_injective h)]
  exact sum_congr rfl (fun _ _ => rfl)

/-- 53B `cP` 沿 `swap23` 的像即原 P 臂 Q 相位系数。 -/
theorem cP_image_swap23 (Y : Finset (Sq p q r)) (x z : Sq p q r) (i : ℕ) :
    PaqBRC.Wave52TerraB219Inactive.cP (Y.image swap23)
        (swap23 x) (swap23 z) i = cPwrtQ Y x z i := by
  unfold PaqBRC.Wave52TerraB219Inactive.cP cPwrtQ
  rw [armP_image_swap23,
    filter_image_perm swap23 (armP Y) (fun y' => lowP y' = i)
      (fun y => lowP y = i) (fun _ => Iff.rfl),
    sum_image (fun a _ b _ h => swap23_injective h)]
  exact sum_congr rfl (fun _ _ => rfl)

/-- 53B `cQ` 沿 `swap23` 的像即原 R 臂 Q 相位系数。 -/
theorem cQ_image_swap23 (Y : Finset (Sq p q r)) (x z : Sq p q r) (i : ℕ) :
    PaqBRC.Wave52TerraB219Inactive.cQ (Y.image swap23)
        (swap23 x) (swap23 z) i = cRwrtQ Y x z i := by
  unfold PaqBRC.Wave52TerraB219Inactive.cQ cRwrtQ
  rw [armQ_image_swap23,
    filter_image_perm swap23 (armR Y) (fun y' => lowQ y' = i)
      (fun y => lowR y = i) (fun _ => Iff.rfl),
    sum_image (fun a _ b _ h => swap23_injective h)]
  exact sum_congr rfl (fun _ _ => rfl)

/-! ## 3. inactive P 轴（经 `rotate` 真搬运 53B R 轴原结果） -/

/-- inactive P 比较的系数分离：低位 Q/R 相同、P 不同，两横向顶位
都真变化时，Q 臂与 R 臂的非中心 bin 系数各自恒定。原命题为 53B
`actual_inactive_R_separation` 在素数序 `(q, r, p)` 的字面实例，
经 `rotate` 坐标映射搬回；假设逐项对应，无复制、无新增。 -/
theorem actual_inactive_P_separation {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hc : (centerCube Y).card = 0)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hQ : lowQ x = lowQ z) (hR : lowR x = lowR z) (hP : lowP x ≠ lowP z)
    (htQ : topQ x ≠ topQ z) (htR : topR x ≠ topR z) :
    (∀ i j, i < q → j < q → i ≠ 0 → j ≠ 0 → cQwrtP Y x z i = cQwrtP Y x z j) ∧
    (∀ i j, i < r → j < r → i ≠ 0 → j ≠ 0 → cRwrtP Y x z i = cRwrtP Y x z j) := by
  have h := PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_separation
    (p := q) (q := r) (r := p) hq hr hp hqr (Ne.symm hpq) (Ne.symm hpr)
    (spectralPair_rotate hs) (lowStar_image_rotate hY)
    (by rw [centerCube_card_image_rotate]; exact hc)
    (mem_image.mpr ⟨x, hx, rfl⟩) (mem_image.mpr ⟨z, hz, rfl⟩)
    hQ hR hP htQ htR
  exact ⟨fun i j hi hj hi0 hj0 => by
      rw [← cP_image_rotate, ← cP_image_rotate]
      exact h.1 i j hi hj hi0 hj0,
    fun i j hi hj hi0 hj0 => by
      rw [← cQ_image_rotate, ← cQ_image_rotate]
      exact h.2 i j hi hj hi0 hj0⟩

/-- inactive P 比较恰一横向顶位变化版（53B `actual_inactive_R_one_top`
在 `(q, r, p)` 的字面搬运）。 -/
theorem actual_inactive_P_one_top {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hc : (centerCube Y).card = 0)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hQ : lowQ x = lowQ z) (hR : lowR x = lowR z) (hP : lowP x ≠ lowP z) :
    ((topQ x ≠ topQ z) → (topR x = topR z) →
      ∀ i < q, i ≠ 0 → cQwrtP Y x z i = ∑ a ∈ range r, cRwrtP Y x z a) ∧
    ((topR x ≠ topR z) → (topQ x = topQ z) →
      ∀ i < r, i ≠ 0 → cRwrtP Y x z i = ∑ a ∈ range q, cQwrtP Y x z a) := by
  have h := PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_one_top
    (p := q) (q := r) (r := p) hq hr hp hqr (Ne.symm hpq) (Ne.symm hpr)
    (spectralPair_rotate hs) (lowStar_image_rotate hY)
    (by rw [centerCube_card_image_rotate]; exact hc)
    (mem_image.mpr ⟨x, hx, rfl⟩) (mem_image.mpr ⟨z, hz, rfl⟩)
    hQ hR hP
  constructor
  · intro htQ htR i hi hi0
    rw [← cP_image_rotate]
    have := h.1 htQ htR i hi hi0
    rwa [Finset.sum_congr rfl (fun a _ => cQ_image_rotate Y x z a)] at this
  · intro htR htQ i hi hi0
    rw [← cQ_image_rotate]
    have := h.2 htR htQ i hi hi0
    rwa [Finset.sum_congr rfl (fun a _ => cP_image_rotate Y x z a)] at this

/-- inactive P raw 系数跨比较等式：只依赖两端点 P 低位
（53B `actual_inactive_R_raw_coefficients_eq` 字面搬运，无谱假设）。 -/
theorem actual_inactive_P_raw_coefficients_eq {Y : Finset (Sq p q r)}
    {x x' z z' : Sq p q r}
    (hx : lowP x = lowP x') (hz : lowP z = lowP z') :
    (∀ i, cQwrtP Y x z i = cQwrtP Y x' z' i) ∧
    (∀ j, cRwrtP Y x z j = cRwrtP Y x' z' j) := by
  have h := PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_raw_coefficients_eq
    (p := q) (q := r) (r := p) (Y := Y.image rotate)
    (x := rotate x) (x' := rotate x') (z := rotate z) (z' := rotate z') hx hz
  exact ⟨fun i => by rw [← cP_image_rotate, ← cP_image_rotate]; exact h.1 i,
    fun j => by rw [← cQ_image_rotate, ← cQ_image_rotate]; exact h.2 j⟩

/-- inactive P selected entries：原 Q 臂投影在两个 retained-P
比较点上相等（53B `actual_inactive_R_selected_entries_eq` 字面搬运；
结论臂为原 Q 臂，因目标 P 臂原像即 Q 臂，已逐项核对）。 -/
theorem actual_inactive_P_selected_entries_eq {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hC : (centerCube Y).card = 0)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x = lowR u) (hRv : lowR x = lowR v)
    (hPu : lowP x ≠ lowP u) (hPuv : lowP u = lowP v)
    (hqUV : topQ u ≠ topQ v) (hrUV : topR u ≠ topR v) :
    proj X (armQ Y) (ind {u}) x = proj X (armQ Y) (ind {v}) x := by
  have h := PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_selected_entries_eq
    (p := q) (q := r) (r := p) hq hr hp hqr (Ne.symm hpq) (Ne.symm hpr)
    (spectralPair_rotate hs) (lowStar_image_rotate hY)
    (by rw [centerCube_card_image_rotate]; exact hC)
    (mem_image.mpr ⟨x, hx, rfl⟩) (mem_image.mpr ⟨u, hu, rfl⟩)
    (mem_image.mpr ⟨v, hv, rfl⟩)
    hQu hQv hRu hRv hPu hPuv hqUV hrUV
  rwa [armP_image_rotate,
    proj_image_perm rotate_injective productChar_rotate,
    proj_image_perm rotate_injective productChar_rotate] at h

/-! ## 4. inactive Q 轴（经 `swap23` 真搬运 53B R 轴原结果） -/

/-- inactive Q 比较的系数分离（53B R 轴原命题在素数序 `(p, r, q)`
的字面实例，经 `swap23` 搬回；假设逐项对应，无复制、无新增）。 -/
theorem actual_inactive_Q_separation {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hc : (centerCube Y).card = 0)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP z) (hR : lowR x = lowR z) (hQ : lowQ x ≠ lowQ z)
    (htP : topP x ≠ topP z) (htR : topR x ≠ topR z) :
    (∀ i j, i < p → j < p → i ≠ 0 → j ≠ 0 → cPwrtQ Y x z i = cPwrtQ Y x z j) ∧
    (∀ i j, i < r → j < r → i ≠ 0 → j ≠ 0 → cRwrtQ Y x z i = cRwrtQ Y x z j) := by
  have h := PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_separation
    (p := p) (q := r) (r := q) hp hr hq hpr hpq (Ne.symm hqr)
    (spectralPair_swap23 hs) (lowStar_image_swap23 hY)
    (by rw [centerCube_card_image_swap23]; exact hc)
    (mem_image.mpr ⟨x, hx, rfl⟩) (mem_image.mpr ⟨z, hz, rfl⟩)
    hP hR hQ htP htR
  exact ⟨fun i j hi hj hi0 hj0 => by
      rw [← cP_image_swap23, ← cP_image_swap23]
      exact h.1 i j hi hj hi0 hj0,
    fun i j hi hj hi0 hj0 => by
      rw [← cQ_image_swap23, ← cQ_image_swap23]
      exact h.2 i j hi hj hi0 hj0⟩

/-- inactive Q 比较恰一横向顶位变化版。 -/
theorem actual_inactive_Q_one_top {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hc : (centerCube Y).card = 0)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP z) (hR : lowR x = lowR z) (hQ : lowQ x ≠ lowQ z) :
    ((topP x ≠ topP z) → (topR x = topR z) →
      ∀ i < p, i ≠ 0 → cPwrtQ Y x z i = ∑ a ∈ range r, cRwrtQ Y x z a) ∧
    ((topR x ≠ topR z) → (topP x = topP z) →
      ∀ i < r, i ≠ 0 → cRwrtQ Y x z i = ∑ a ∈ range p, cPwrtQ Y x z a) := by
  have h := PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_one_top
    (p := p) (q := r) (r := q) hp hr hq hpr hpq (Ne.symm hqr)
    (spectralPair_swap23 hs) (lowStar_image_swap23 hY)
    (by rw [centerCube_card_image_swap23]; exact hc)
    (mem_image.mpr ⟨x, hx, rfl⟩) (mem_image.mpr ⟨z, hz, rfl⟩)
    hP hR hQ
  constructor
  · intro htP htR i hi hi0
    rw [← cP_image_swap23]
    have := h.1 htP htR i hi hi0
    rwa [Finset.sum_congr rfl (fun a _ => cQ_image_swap23 Y x z a)] at this
  · intro htR htP i hi hi0
    rw [← cQ_image_swap23]
    have := h.2 htR htP i hi hi0
    rwa [Finset.sum_congr rfl (fun a _ => cP_image_swap23 Y x z a)] at this

/-- inactive Q raw 系数跨比较等式：只依赖两端点 Q 低位。 -/
theorem actual_inactive_Q_raw_coefficients_eq {Y : Finset (Sq p q r)}
    {x x' z z' : Sq p q r}
    (hx : lowQ x = lowQ x') (hz : lowQ z = lowQ z') :
    (∀ i, cPwrtQ Y x z i = cPwrtQ Y x' z' i) ∧
    (∀ j, cRwrtQ Y x z j = cRwrtQ Y x' z' j) := by
  have h := PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_raw_coefficients_eq
    (p := p) (q := r) (r := q) (Y := Y.image swap23)
    (x := swap23 x) (x' := swap23 x') (z := swap23 z) (z' := swap23 z') hx hz
  exact ⟨fun i => by rw [← cP_image_swap23, ← cP_image_swap23]; exact h.1 i,
    fun j => by rw [← cQ_image_swap23, ← cQ_image_swap23]; exact h.2 j⟩

/-- inactive Q selected entries：原 P 臂投影在两个 retained-Q
比较点上相等（目标 P 臂原像仍是原 P 臂，已逐项核对）。 -/
theorem actual_inactive_Q_selected_entries_eq {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hC : (centerCube Y).card = 0)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hRu : lowR x = lowR u) (hRv : lowR x = lowR v)
    (hQu : lowQ x ≠ lowQ u) (hQuv : lowQ u = lowQ v)
    (hpUV : topP u ≠ topP v) (hrUV : topR u ≠ topR v) :
    proj X (armP Y) (ind {u}) x = proj X (armP Y) (ind {v}) x := by
  have h := PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_selected_entries_eq
    (p := p) (q := r) (r := q) hp hr hq hpr hpq (Ne.symm hqr)
    (spectralPair_swap23 hs) (lowStar_image_swap23 hY)
    (by rw [centerCube_card_image_swap23]; exact hC)
    (mem_image.mpr ⟨x, hx, rfl⟩) (mem_image.mpr ⟨u, hu, rfl⟩)
    (mem_image.mpr ⟨v, hv, rfl⟩)
    hPu hPv hRu hRv hQu hQuv hpUV hrUV
  rwa [armP_image_swap23,
    proj_image_perm swap23_injective productChar_swap23,
    proj_image_perm swap23_injective productChar_swap23] at h

/-! ## 5. active 换轴 receiver（53B 原命题其余五种有序三元组）

53B `actual_active_low_step_armEntry_constant_53` 对任意两两不同的
`(i, d, e)` 量化；53B 只登记了 `(i, d, e) = (P, Q, R)` 的 (2,3,5)
receiver。以下五种均为原命题字面实例（真调用原定理 +
`projData11_of_hyps`），语义即原 note-219 §2 incoming row constancy，
无新增假设。 -/

open PaqBRC.Wave52TerraB219CubeEdges (lowAt topAt armEntry)

/-- 通用 receiver 骨架：任意有序三元组，结论以原臂投影表述。 -/
theorem active_receiver {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    {i d e : Fin 3} (hid : i ≠ d) (hie : i ≠ e) (hde : d ≠ e)
    {x x' z : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X) (hz : z ∈ X)
    (hcube : ∀ j, lowAt x j = lowAt x' j)
    (htop : topAt x e = topAt x' e) (hstep : lowAt x d ≠ lowAt z d) :
    armEntry X Y i x z = armEntry X Y i x' z :=
  PaqBRC.SquareBatch53B.actual_active_low_step_armEntry_constant_53
    hs hY.1 hcenter
    (PaqBRC.SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr hqr hs hY.1)
    hid hie hde hx hx' hz hcube htop hstep

private theorem cube_lows {x x' : Sq p q r}
    (hp : lowP x = lowP x') (hq : lowQ x = lowQ x') (hr : lowR x = lowR x') :
    ∀ j, lowAt x j = lowAt x' j := by
  intro j
  fin_cases j
  · simpa [lowAt] using hp
  · simpa [lowAt] using hq
  · simpa [lowAt] using hr

/-- `(i, d, e) = (P, R, Q)`：P 臂 retained，step 改 R 低位，Q 顶位相同。 -/
theorem active_P_arm_stepR_topQ {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    {x x' z : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP x') (hQ : lowQ x = lowQ x') (hR : lowR x = lowR x')
    (htop : topQ x = topQ x') (hstep : lowR x ≠ lowR z) :
    proj X (armP Y) (ind {z}) x = proj X (armP Y) (ind {z}) x' := by
  have h := active_receiver hp hq hr hpq hpr hqr hs hY hcenter
    (i := 0) (d := 2) (e := 1) (by decide) (by decide) (by decide)
    hx hx' hz (cube_lows hP hQ hR) (by simpa [topAt] using htop)
    (by simpa [lowAt] using hstep)
  simpa [armEntry, PaqBRC.Wave52TerraB219CubeEdges.armAt] using h

/-- `(i, d, e) = (Q, P, R)`：Q 臂 retained，step 改 P 低位，R 顶位相同。 -/
theorem active_Q_arm_stepP_topR {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    {x x' z : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP x') (hQ : lowQ x = lowQ x') (hR : lowR x = lowR x')
    (htop : topR x = topR x') (hstep : lowP x ≠ lowP z) :
    proj X (armQ Y) (ind {z}) x = proj X (armQ Y) (ind {z}) x' := by
  have h := active_receiver hp hq hr hpq hpr hqr hs hY hcenter
    (i := 1) (d := 0) (e := 2) (by decide) (by decide) (by decide)
    hx hx' hz (cube_lows hP hQ hR) (by simpa [topAt] using htop)
    (by simpa [lowAt] using hstep)
  simpa [armEntry, PaqBRC.Wave52TerraB219CubeEdges.armAt] using h

/-- `(i, d, e) = (Q, R, P)`：Q 臂 retained，step 改 R 低位，P 顶位相同。 -/
theorem active_Q_arm_stepR_topP {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    {x x' z : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP x') (hQ : lowQ x = lowQ x') (hR : lowR x = lowR x')
    (htop : topP x = topP x') (hstep : lowR x ≠ lowR z) :
    proj X (armQ Y) (ind {z}) x = proj X (armQ Y) (ind {z}) x' := by
  have h := active_receiver hp hq hr hpq hpr hqr hs hY hcenter
    (i := 1) (d := 2) (e := 0) (by decide) (by decide) (by decide)
    hx hx' hz (cube_lows hP hQ hR) (by simpa [topAt] using htop)
    (by simpa [lowAt] using hstep)
  simpa [armEntry, PaqBRC.Wave52TerraB219CubeEdges.armAt] using h

/-- `(i, d, e) = (R, P, Q)`：R 臂 retained，step 改 P 低位，Q 顶位相同。 -/
theorem active_R_arm_stepP_topQ {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    {x x' z : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP x') (hQ : lowQ x = lowQ x') (hR : lowR x = lowR x')
    (htop : topQ x = topQ x') (hstep : lowP x ≠ lowP z) :
    proj X (armR Y) (ind {z}) x = proj X (armR Y) (ind {z}) x' := by
  have h := active_receiver hp hq hr hpq hpr hqr hs hY hcenter
    (i := 2) (d := 0) (e := 1) (by decide) (by decide) (by decide)
    hx hx' hz (cube_lows hP hQ hR) (by simpa [topAt] using htop)
    (by simpa [lowAt] using hstep)
  simpa [armEntry, PaqBRC.Wave52TerraB219CubeEdges.armAt] using h

/-- `(i, d, e) = (R, Q, P)`：R 臂 retained，step 改 Q 低位，P 顶位相同。 -/
theorem active_R_arm_stepQ_topP {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    {x x' z : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP x') (hQ : lowQ x = lowQ x') (hR : lowR x = lowR x')
    (htop : topP x = topP x') (hstep : lowQ x ≠ lowQ z) :
    proj X (armR Y) (ind {z}) x = proj X (armR Y) (ind {z}) x' := by
  have h := active_receiver hp hq hr hpq hpr hqr hs hY hcenter
    (i := 2) (d := 1) (e := 0) (by decide) (by decide) (by decide)
    hx hx' hz (cube_lows hP hQ hR) (by simpa [topAt] using htop)
    (by simpa [lowAt] using hstep)
  simpa [armEntry, PaqBRC.Wave52TerraB219CubeEdges.armAt] using h

/-! ## 6. (2,3,5) 原模型真实非空消费（含 2） -/

/-- inactive P separation 在 (2,3,5) 真实例化：Q 臂两个非中心 bin
（1 与 2）系数相等。 -/
theorem actual_inactive_P_compare_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hc : (centerCube Y).card = 0)
    {x z : Sq 2 3 5} (hx : x ∈ X) (hz : z ∈ X)
    (hQ : lowQ x = lowQ z) (hR : lowR x = lowR z) (hP : lowP x ≠ lowP z)
    (htQ : topQ x ≠ topQ z) (htR : topR x ≠ topR z) :
    cQwrtP Y x z 1 = cQwrtP Y x z 2 :=
  (actual_inactive_P_separation (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hY hc hx hz
    hQ hR hP htQ htR).1 1 2 (by decide) (by decide) (by decide) (by decide)

/-- inactive Q separation 在 (2,3,5) 真实例化：R 臂 bin 1 与 2 相等。 -/
theorem actual_inactive_Q_compare_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hc : (centerCube Y).card = 0)
    {x z : Sq 2 3 5} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP z) (hR : lowR x = lowR z) (hQ : lowQ x ≠ lowQ z)
    (htP : topP x ≠ topP z) (htR : topR x ≠ topR z) :
    cRwrtQ Y x z 1 = cRwrtQ Y x z 2 :=
  (actual_inactive_Q_separation (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hY hc hx hz
    hP hR hQ htP htR).2 1 2 (by decide) (by decide) (by decide) (by decide)

/-- inactive P selected entries 在 (2,3,5) 真实例化（原 Q 臂投影）。 -/
theorem actual_inactive_P_selected_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hC : (centerCube Y).card = 0)
    {x u v : Sq 2 3 5} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x = lowR u) (hRv : lowR x = lowR v)
    (hPu : lowP x ≠ lowP u) (hPuv : lowP u = lowP v)
    (hqUV : topQ u ≠ topQ v) (hrUV : topR u ≠ topR v) :
    proj X (armQ Y) (ind {u}) x = proj X (armQ Y) (ind {v}) x :=
  actual_inactive_P_selected_entries_eq (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs hY hC
    hx hu hv hQu hQv hRu hRv hPu hPuv hqUV hrUV

/-- inactive Q selected entries 在 (2,3,5) 真实例化（原 P 臂投影）。 -/
theorem actual_inactive_Q_selected_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hC : (centerCube Y).card = 0)
    {x u v : Sq 2 3 5} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hRu : lowR x = lowR u) (hRv : lowR x = lowR v)
    (hQu : lowQ x ≠ lowQ u) (hQuv : lowQ u = lowQ v)
    (hpUV : topP u ≠ topP v) (hrUV : topR u ≠ topR v) :
    proj X (armP Y) (ind {u}) x = proj X (armP Y) (ind {v}) x :=
  actual_inactive_Q_selected_entries_eq (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs hY hC
    hx hu hv hPu hPv hRu hRv hQu hQuv hpUV hrUV

/-- 非空 Q 臂上的 inactive P raw 系数具体等式：臂为单点
`{(0,1,0)}`（非空），端点 P 低位相同（1 与 1、0 与 0）而
P 顶位不同（0↔1），真调用原定理。 -/
theorem actual_inactive_P_raw_coefficients_235 :
    cQwrtP ({(0, 1, 0)} : Finset (Sq 2 3 5)) (1, 0, 0) (0, 0, 0) 1 =
      cQwrtP ({(0, 1, 0)} : Finset (Sq 2 3 5)) (3, 0, 0) (2, 0, 0) 1 :=
  (actual_inactive_P_raw_coefficients_eq (by decide) (by decide)).1 1

/-- 非空 P 臂上的 inactive Q raw 系数具体等式：臂为单点
`{(1,0,0)}`（非空），端点 Q 低位相同（1 与 1、0 与 0）而
Q 顶位不同（0↔1）。 -/
theorem actual_inactive_Q_raw_coefficients_235 :
    cPwrtQ ({(1, 0, 0)} : Finset (Sq 2 3 5)) (0, 1, 0) (0, 0, 0) 1 =
      cPwrtQ ({(1, 0, 0)} : Finset (Sq 2 3 5)) (0, 4, 0) (0, 3, 0) 1 :=
  (actual_inactive_Q_raw_coefficients_eq (by decide) (by decide)).1 1

/-- active 换轴在 (2,3,5) 真实例化：`(Q, P, R)` receiver。 -/
theorem active_Q_arm_stepP_topR_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    {x x' z : Sq 2 3 5} (hx : x ∈ X) (hx' : x' ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP x') (hQ : lowQ x = lowQ x') (hR : lowR x = lowR x')
    (htop : topR x = topR x') (hstep : lowP x ≠ lowP z) :
    proj X (armQ Y) (ind {z}) x = proj X (armQ Y) (ind {z}) x' :=
  active_Q_arm_stepP_topR (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hY hcenter
    hx hx' hz hP hQ hR htop hstep

/-! ## 7. 先行已核销供给的路由引用（不重证、不冒充本批新核销） -/

/-- 引用 53B 已核销的 218 两原接口、219 singleton core 本体与
planar 终点，仅作本批路由上下文登记；singleton 本批未重证。 -/
theorem batch54M2_prior_routing_package :
    PaqBRC.SquareBatch3B.Residual218Supply ∧
    PaqBRC.SquareBatch2B.Residual218Supply ∧
    PaqBRC.SquareBatch11C.Modal219SingletonCore11 ∧
    PaqBRC.SquareBatch5C.Planar219SingletonCore :=
  ⟨PaqBRC.SquareBatch53B.residual218Supply53_3B,
   PaqBRC.SquareBatch53B.residual218Supply53_2B,
   PaqBRC.SquareBatch53B.modal219SingletonCore11_53,
   PaqBRC.SquareBatch53B.planar219SingletonCore53⟩

#print axioms actual_inactive_P_separation
#print axioms actual_inactive_P_one_top
#print axioms actual_inactive_P_raw_coefficients_eq
#print axioms actual_inactive_P_selected_entries_eq
#print axioms actual_inactive_Q_separation
#print axioms actual_inactive_Q_one_top
#print axioms actual_inactive_Q_raw_coefficients_eq
#print axioms actual_inactive_Q_selected_entries_eq
#print axioms active_P_arm_stepR_topQ
#print axioms active_Q_arm_stepP_topR
#print axioms active_Q_arm_stepR_topP
#print axioms active_R_arm_stepP_topQ
#print axioms active_R_arm_stepQ_topP
#print axioms actual_inactive_P_compare_235
#print axioms actual_inactive_Q_compare_235
#print axioms actual_inactive_P_selected_235
#print axioms actual_inactive_Q_selected_235
#print axioms actual_inactive_P_raw_coefficients_235
#print axioms actual_inactive_Q_raw_coefficients_235
#print axioms active_Q_arm_stepP_topR_235
#print axioms batch54M2_prior_routing_package

end PaqBRC.SquareBatch54B
