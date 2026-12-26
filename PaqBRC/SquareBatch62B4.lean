module

public import PaqBRC.SquareBatch61B4

@[expose] public section

/-!
# 三平方 batch62 项 62B4：note-221 §§1–5 原机制

派单 batch62 B3/B4 节 B4 部分，基线 batch61 `31288aa`。
纸稿 `note-221.md` §1–§5。61B4 的 selected 缺陷公式只定位
失败范围；本批回到纸面原机制，不 blanket 假设 `C = 0`：

1. **中心吸收**：`LineUnion (centerCube Y)` 的线按轴向分拆为
   `cP ∪ cQ ∪ cR`（存在性真证，非新假设），吸收块
   `absP = armP ∪ cP` 等三块分拆 `Y`、两两正交、投影和为
   恒等（§1 首段 `Q_D`）。
2. **本轴 offblock + ≥2 轴 offblock**：吸收块保留本轴低位
   （中心线沿本轴 DFT 几何和为零）；两低位不同 ⇒ 对面块
   入口为零（分拆恒等式 + 另两块本轴消失）。
3. **唯一角点 / incoming range 湮灭**（§1）：沿 P 边
   （低 Q/R 同、低 P 异），`Q_P Q_Q = 0` 的中间点求和只剩
   目标立方——其余候选或本轴消失、或 ≥2 轴消失。故局部
   `Q_P` 块湮灭沿 P 边 incoming 的 `Q_Q`/`Q_R` 向量。
4. **mode-axis 局部形**：吸收块入口在立方内只依赖本轴顶位；
   匹配立方常数对角行和 `((D-k)a_D + k z_D)/N`（`z_D` 吸收
   中心 D 线质量），为零 iff `k = D ∧ z_D = 0`（§1 末段）。
5. **tetra 方程**：4 点立方、顶纤维 2+2、`D a_D = N/2` 时
   常数行和 `= 1 - 2/D + 4 z_D/N`；二元轴 `z_2 > 0` 时
   严格为正、无常数核（§1 tetra）。
6. **line-axis `C = 0` where forced**：中心全 R 线
   （`cP = cQ = ∅`）时 inactive R 中心相位真为零，接 61B4
   二分；一般吸收不假设 `C = 0`（§5 公共中间轴）。
7. **singleton one-point receiver**（§1 末/NoneType）：单点
   立方沿 P 边 incoming `Q_Q`/`Q_R` 入口本身为零（湮灭和
   只剩一项且对角为正），无 selected 比较。

未核销五案核心：§2 一型显式铺砌/奇旁观者、§§3–5 二型
模态路由的秩/迹论证、triple 型特征值排除的完整组装仍缺；
本批交付其投影机制本体。不改原签名、无新 supply Prop、
无 sorry/axiom。顶层正反仍条件。
-/

namespace PaqBRC.SquareBatch62B4

open Finset PaqBRC.SquareBranches
open PaqBRC.SquareBatch2B (proj ind)
open PaqBRC.SquareBatch58B2 (entry)
open scoped BigOperators

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
set_option linter.unusedSectionVars false

/-! ## 1. 入口基础与通用三块抽象 -/

theorem entry_union_disjoint {X A B : Finset (Sq p q r)}
    (hdisj : Disjoint A B) (x z : Sq p q r) :
    entry X (A ∪ B) x z = entry X A x z + entry X B x z :=
  SquareBatch2B.proj_union hdisj (ind {z}) x

theorem entry_empty (X : Finset (Sq p q r)) (x z : Sq p q r) :
    entry X (∅ : Finset (Sq p q r)) x z = 0 := by
  unfold entry proj
  simp

/-- 入口 over 不交线并 = 各线入口和。 -/
theorem entry_biUnion {X : Finset (Sq p q r)}
    {lines : Finset (Finset (Sq p q r))}
    (hdisj : (lines : Set (Finset (Sq p q r))).PairwiseDisjoint id)
    {x z : Sq p q r} (hz : z ∈ X) :
    entry X (lines.biUnion id) x z =
      ∑ ℓ ∈ lines, entry X ℓ x z := by
  rw [SquareBatch58B2.entry_formula hz, sum_biUnion hdisj,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [SquareBatch58B2.entry_formula hz]
  simp only [id_eq]

/-- 通用三块：分拆 `Y`、两两不交、本轴低位保留
（`f/g/h` 为三轴低位函数）。§1 `Q_D` 的抽象形，
P/Q/R 三轴循环实例化。 -/
structure AbsBlocks (X Y A B C : Finset (Sq p q r))
    (f g h : Sq p q r → ℕ) : Prop where
  hA : A ⊆ Y
  hB : B ⊆ Y
  hC : C ⊆ Y
  hdisjAB : Disjoint A B
  hdisjAC : Disjoint A C
  hdisjBC : Disjoint B C
  hunion : A ∪ B ∪ C = Y
  hoffA : ∀ x ∈ X, ∀ z ∈ X, f x ≠ f z → entry X A x z = 0
  hoffB : ∀ x ∈ X, ∀ z ∈ X, g x ≠ g z → entry X B x z = 0
  hoffC : ∀ x ∈ X, ∀ z ∈ X, h x ≠ h z → entry X C x z = 0

/-- 三块入口和为 Kronecker delta（投影和恒等入口形）。 -/
theorem AbsBlocks.entry_sum {X Y A B C : Finset (Sq p q r)}
    {f g h : Sq p q r → ℕ} (hs : IsSpectralPair X Y)
    (habs : AbsBlocks X Y A B C f g h)
    {x z : Sq p q r} (hx : x ∈ X) :
    entry X A x z + entry X B x z + entry X C x z = ind {z} x := by
  have hdisj1 : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_union_left]
    exact ⟨habs.hdisjAC, habs.hdisjBC⟩
  have h1 : entry X (A ∪ B ∪ C) x z =
      entry X A x z + entry X B x z + entry X C x z := by
    rw [entry_union_disjoint hdisj1,
      entry_union_disjoint habs.hdisjAB]
  rw [habs.hunion] at h1
  rw [← h1]
  exact SquareBatch2B.proj_Y hs (ind {z}) hx

/-- **≥2 轴 offblock**（§1）：`f/h` 两低位不同 ⇒ 对面块
`B` 入口为零。分拆恒等式 + 另两块本轴消失，不需任何
中心相位假设。 -/
theorem AbsBlocks.entry_B_eq_zero_of_fh_ne
    {X Y A B C : Finset (Sq p q r)} {f g h : Sq p q r → ℕ}
    (hs : IsSpectralPair X Y) (habs : AbsBlocks X Y A B C f g h)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hf : f x ≠ f z) (hh : h x ≠ h z) :
    entry X B x z = 0 := by
  have hsum := habs.entry_sum hs hx (z := z)
  have hxz : x ≠ z := fun e => hf (congrArg f e)
  rw [habs.hoffA x hx z hz hf, habs.hoffC x hx z hz hh] at hsum
  simp only [ind, mem_singleton, if_neg hxz, zero_add,
    add_zero] at hsum
  exact hsum

/-- **唯一角点 / incoming range 湮灭**（§1 核心）：
沿 `f` 边（`g/h` 低位同、`f` 低位异），`Q_A Q_B = 0`
的中间点求和只剩目标立方（`f/g/h` 低位与 `x` 全同）：
其余候选 `w` 或 `f w ≠ f x`（`A` 本轴消失）、或
`g w ≠ g z`（`B` 本轴消失）、或 `f/h` 与 `z` 双异
（`B` ≥2 轴消失）。故局部 `A` 块湮灭沿 `f` 边
incoming 的 `B` 向量。 -/
theorem AbsBlocks.incoming_annihilation
    {X Y A B C : Finset (Sq p q r)} {f g h : Sq p q r → ℕ}
    (hs : IsSpectralPair X Y) (habs : AbsBlocks X Y A B C f g h)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hf : f x ≠ f z) (hg : g x = g z) (hh : h x = h z) :
    ∑ w ∈ X.filter (fun w => f w = f x ∧ g w = g x ∧ h w = h x),
        entry X A x w * entry X B w z = 0 := by
  classical
  have htotal : ∑ w ∈ X, entry X A x w * entry X B w z = 0 := by
    rw [SquareBatch58B2.entry_comp hs ⟨x, hx⟩ habs.hA habs.hB x hz]
    have hinter : A ∩ B = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp habs.hdisjAB
    rw [hinter, entry_empty]
  rw [← htotal]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro w hwX hwnot
  simp only [mem_filter, not_and] at hwnot
  by_cases hfw : f w = f x
  · by_cases hgw : g w = g x
    · -- h w ≠ h x：B 对 w/z 是 f/h 双异
      have hhw : h w ≠ h x := fun e => hwnot hwX hfw hgw e
      have hB : entry X B w z = 0 :=
        habs.entry_B_eq_zero_of_fh_ne hs hwX hz
          (fun e => hf (hfw.symm.trans e))
          (fun e => hhw (e.trans hh.symm))
      rw [hB, mul_zero]
    · have hB : entry X B w z = 0 :=
        habs.hoffB w hwX z hz (fun e => hgw (e.trans hg.symm))
      rw [hB, mul_zero]
  · have hA : entry X A x w = 0 :=
      habs.hoffA x hx w hwX (fun e => hfw e.symm)
    rw [hA, zero_mul]

/-! ## 2. 中心线入口消失与吸收分拆 -/

/-- 低位差非零 ⇒ 差坐标 val 模素数非零（61B4 R 版同法）。 -/
theorem sub_val_mod_ne_zero {n : ℕ} (hn : n.Prime)
    {a b : ZMod (n ^ 2)} (h : a.val % n ≠ b.val % n) :
    (a - b).val % n ≠ 0 := by
  haveI : NeZero n := ⟨hn.pos.ne'⟩
  haveI : NeZero (n ^ 2) := ⟨pow_ne_zero 2 hn.pos.ne'⟩
  intro hk
  apply h
  have hval := congrArg (· % n) (ZMod.val_add (a - b) b)
  rw [sub_add_cancel] at hval
  have hmod : ((a - b).val + b.val) % (n ^ 2) % n =
      ((a - b).val + b.val) % n :=
    Nat.mod_mod_of_dvd _ (Dvd.intro n (by ring))
  rw [hmod, Nat.add_mod, hk, zero_add, Nat.mod_mod] at hval
  exact hval

/-- **P 中心线入口消失**：`w` 低位全零（中心点）、
`lowP x ≠ lowP z` ⇒ 沿整条 P 顶线的 DFT 几何和为零。
吸收后 `Q_P` 保留低 P 的本体（§1 首段）。 -/
theorem entry_lineP_eq_zero {X : Finset (Sq p q r)}
    (hp : p.Prime) {x z w : Sq p q r} (hz : z ∈ X)
    (hw : lowP w = 0) (hP : lowP x ≠ lowP z) :
    entry X (lineP w) x z = 0 := by
  classical
  set k : ℕ := (x - z).1.val % p with hkdef
  have hklt : k < p := Nat.mod_lt _ hp.pos
  have hk0 : k ≠ 0 := sub_val_mod_ne_zero hp hP
  rw [SquareBatch58B2.entry_formula hz]
  have hterm : ∀ t ∈ range p,
      productChar x (shiftTopP w t) *
          star (productChar z (shiftTopP w t)) =
        (ZMod.stdAddChar ((x - z).2.1 * w.2.1) *
          ZMod.stdAddChar ((x - z).2.2 * w.2.2)) *
          (ZMod.stdAddChar (1 : ZMod p) ^ k) ^ t := by
    intro t _
    have hphase : productChar x (shiftTopP w t) *
        star (productChar z (shiftTopP w t)) =
        productChar (x - z) (shiftTopP w t) := by
      rw [mul_comm]
      exact star_productChar_mul z x _
    rw [hphase]
    unfold productChar shiftTopP
    simp only [Prod.fst, Prod.snd]
    rw [hw, zero_add, mul_comm ((x - z).1) (((p * t : ℕ) : ZMod (p ^ 2))),
      stdAddChar_top_mul, ← hkdef, ← pow_mul, mul_comm t k]
    ring
  unfold lineP
  rw [sum_image (fun i hi j hj hh => by
    simp only [mem_coe, mem_range] at hi hj
    have := congrArg topP hh
    rwa [topP_shiftTopP hp.pos w hi, topP_shiftTopP hp.pos w hj]
      at this)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) ^ k) p :=
    (CoarseChar.prim p).pow_of_coprime k
      ((hp.coprime_iff_not_dvd.mpr
        (fun hd => hk0 (Nat.eq_zero_of_dvd_of_lt hd hklt))).symm)
  rw [hprim.geom_sum_eq_zero hp.one_lt, mul_zero, mul_zero]

/-- **Q 中心线入口消失**（`lowQ x ≠ lowQ z`）。 -/
theorem entry_lineQ_eq_zero {X : Finset (Sq p q r)}
    (hq : q.Prime) {x z w : Sq p q r} (hz : z ∈ X)
    (hw : lowQ w = 0) (hQ : lowQ x ≠ lowQ z) :
    entry X (lineQ w) x z = 0 := by
  classical
  set k : ℕ := (x - z).2.1.val % q with hkdef
  have hklt : k < q := Nat.mod_lt _ hq.pos
  have hk0 : k ≠ 0 := sub_val_mod_ne_zero hq hQ
  rw [SquareBatch58B2.entry_formula hz]
  have hterm : ∀ t ∈ range q,
      productChar x (shiftTopQ w t) *
          star (productChar z (shiftTopQ w t)) =
        (ZMod.stdAddChar ((x - z).1 * w.1) *
          ZMod.stdAddChar ((x - z).2.2 * w.2.2)) *
          (ZMod.stdAddChar (1 : ZMod q) ^ k) ^ t := by
    intro t _
    have hphase : productChar x (shiftTopQ w t) *
        star (productChar z (shiftTopQ w t)) =
        productChar (x - z) (shiftTopQ w t) := by
      rw [mul_comm]
      exact star_productChar_mul z x _
    rw [hphase]
    unfold productChar shiftTopQ
    simp only [Prod.fst, Prod.snd]
    rw [hw, zero_add,
      mul_comm ((x - z).2.1) (((q * t : ℕ) : ZMod (q ^ 2))),
      stdAddChar_top_mul, ← hkdef, ← pow_mul, mul_comm t k]
    ring
  unfold lineQ
  rw [sum_image (fun i hi j hj hh => by
    simp only [mem_coe, mem_range] at hi hj
    have := congrArg topQ hh
    rwa [topQ_shiftTopQ hq.pos w hi, topQ_shiftTopQ hq.pos w hj]
      at this)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod q) ^ k) q :=
    (CoarseChar.prim q).pow_of_coprime k
      ((hq.coprime_iff_not_dvd.mpr
        (fun hd => hk0 (Nat.eq_zero_of_dvd_of_lt hd hklt))).symm)
  rw [hprim.geom_sum_eq_zero hq.one_lt, mul_zero, mul_zero]

/-- **R 中心线入口消失**（`lowR x ≠ lowR z`）。 -/
theorem entry_lineR_eq_zero {X : Finset (Sq p q r)}
    (hr : r.Prime) {x z w : Sq p q r} (hz : z ∈ X)
    (hw : lowR w = 0) (hR : lowR x ≠ lowR z) :
    entry X (lineR w) x z = 0 := by
  classical
  set k : ℕ := (x - z).2.2.val % r with hkdef
  have hklt : k < r := Nat.mod_lt _ hr.pos
  have hk0 : k ≠ 0 := sub_val_mod_ne_zero hr hR
  rw [SquareBatch58B2.entry_formula hz]
  have hterm : ∀ t ∈ range r,
      productChar x (shiftTopR w t) *
          star (productChar z (shiftTopR w t)) =
        (ZMod.stdAddChar ((x - z).1 * w.1) *
          ZMod.stdAddChar ((x - z).2.1 * w.2.1)) *
          (ZMod.stdAddChar (1 : ZMod r) ^ k) ^ t := by
    intro t _
    have hphase : productChar x (shiftTopR w t) *
        star (productChar z (shiftTopR w t)) =
        productChar (x - z) (shiftTopR w t) := by
      rw [mul_comm]
      exact star_productChar_mul z x _
    rw [hphase]
    unfold productChar shiftTopR
    simp only [Prod.fst, Prod.snd]
    rw [hw, zero_add,
      mul_comm ((x - z).2.2) (((r * t : ℕ) : ZMod (r ^ 2))),
      stdAddChar_top_mul, ← hkdef, ← pow_mul, mul_comm t k]
  unfold lineR
  rw [sum_image (fun i hi j hj hh => by
    simp only [mem_coe, mem_range] at hi hj
    have := congrArg topR hh
    rwa [topR_shiftTopR hr.pos w hi, topR_shiftTopR hr.pos w hj]
      at this)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod r) ^ k) r :=
    (CoarseChar.prim r).pow_of_coprime k
      ((hr.coprime_iff_not_dvd.mpr
        (fun hd => hk0 (Nat.eq_zero_of_dvd_of_lt hd hklt))).symm)
  rw [hprim.geom_sum_eq_zero hr.one_lt, mul_zero, mul_zero]

/-- 中心吸收数据：中心按线轴向分拆 `cP ∪ cQ ∪ cR`，
每块为同轴整顶线的不交并。由 `LineUnion` 真导出
（下一定理），非新假设。 -/
structure CenterAbsorption (Y cP cQ cR : Finset (Sq p q r)) :
    Prop where
  hsubP : cP ⊆ centerCube Y
  hsubQ : cQ ⊆ centerCube Y
  hsubR : cR ⊆ centerCube Y
  hdisjPQ : Disjoint cP cQ
  hdisjPR : Disjoint cP cR
  hdisjQR : Disjoint cQ cR
  hunion : cP ∪ cQ ∪ cR = centerCube Y
  hlinesP : ∃ lines : Finset (Finset (Sq p q r)),
    (∀ ℓ ∈ lines, ∃ w, ℓ = lineP w) ∧
    ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
    cP = lines.biUnion id
  hlinesQ : ∃ lines : Finset (Finset (Sq p q r)),
    (∀ ℓ ∈ lines, ∃ w, ℓ = lineQ w) ∧
    ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
    cQ = lines.biUnion id
  hlinesR : ∃ lines : Finset (Finset (Sq p q r)),
    (∀ ℓ ∈ lines, ∃ w, ℓ = lineR w) ∧
    ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
    cR = lines.biUnion id

/-- **吸收分拆存在性**（§1 首段）：中心线并 ⇒ 按轴向
分拆。线长 `p/q/r` 两两不同保证轴向唯一分类。 -/
theorem exists_centerAbsorption {Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcenter : LineUnion (centerCube Y)) :
    ∃ cP cQ cR : Finset (Sq p q r),
      CenterAbsorption Y cP cQ cR := by
  classical
  obtain ⟨lines, hline, hdisj, hEq⟩ := hcenter
  set linesP := lines.filter (fun ℓ => ∃ w, ℓ = lineP w) with hLP
  set linesQ := lines.filter
    (fun ℓ => (¬ ∃ w, ℓ = lineP w) ∧ ∃ w, ℓ = lineQ w) with hLQ
  set linesR := lines.filter
    (fun ℓ => (¬ ∃ w, ℓ = lineP w) ∧ ¬ ∃ w, ℓ = lineQ w) with hLR
  refine ⟨linesP.biUnion id, linesQ.biUnion id,
    linesR.biUnion id, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cP ⊆ center
    intro y hy
    rw [mem_biUnion] at hy
    obtain ⟨ℓ, hℓ, hyℓ⟩ := hy
    have hℓlines : ℓ ∈ lines := (mem_filter.mp hℓ).1
    rw [hEq]
    exact mem_biUnion.mpr ⟨ℓ, hℓlines, hyℓ⟩
  · intro y hy
    rw [mem_biUnion] at hy
    obtain ⟨ℓ, hℓ, hyℓ⟩ := hy
    have hℓlines : ℓ ∈ lines := (mem_filter.mp hℓ).1
    rw [hEq]
    exact mem_biUnion.mpr ⟨ℓ, hℓlines, hyℓ⟩
  · intro y hy
    rw [mem_biUnion] at hy
    obtain ⟨ℓ, hℓ, hyℓ⟩ := hy
    have hℓlines : ℓ ∈ lines := (mem_filter.mp hℓ).1
    rw [hEq]
    exact mem_biUnion.mpr ⟨ℓ, hℓlines, hyℓ⟩
  · -- Disjoint cP cQ
    rw [Finset.disjoint_left]
    intro y hyP hyQ
    rw [mem_biUnion] at hyP hyQ
    obtain ⟨ℓ₁, hℓ₁, hy₁⟩ := hyP
    obtain ⟨ℓ₂, hℓ₂, hy₂⟩ := hyQ
    have h1 := mem_filter.mp hℓ₁
    have h2 := mem_filter.mp hℓ₂
    by_cases heq : ℓ₁ = ℓ₂
    · exact h2.2.1 (heq ▸ h1.2)
    · have hd := hdisj (Finset.mem_coe.mpr h1.1)
        (Finset.mem_coe.mpr h2.1) heq
      exact (Finset.disjoint_left.mp hd) hy₁ hy₂
  · rw [Finset.disjoint_left]
    intro y hyP hyR
    rw [mem_biUnion] at hyP hyR
    obtain ⟨ℓ₁, hℓ₁, hy₁⟩ := hyP
    obtain ⟨ℓ₂, hℓ₂, hy₂⟩ := hyR
    have h1 := mem_filter.mp hℓ₁
    have h2 := mem_filter.mp hℓ₂
    by_cases heq : ℓ₁ = ℓ₂
    · exact h2.2.1 (heq ▸ h1.2)
    · have hd := hdisj (Finset.mem_coe.mpr h1.1)
        (Finset.mem_coe.mpr h2.1) heq
      exact (Finset.disjoint_left.mp hd) hy₁ hy₂
  · rw [Finset.disjoint_left]
    intro y hyQ hyR
    rw [mem_biUnion] at hyQ hyR
    obtain ⟨ℓ₁, hℓ₁, hy₁⟩ := hyQ
    obtain ⟨ℓ₂, hℓ₂, hy₂⟩ := hyR
    have h1 := mem_filter.mp hℓ₁
    have h2 := mem_filter.mp hℓ₂
    by_cases heq : ℓ₁ = ℓ₂
    · exact h2.2.2 (heq ▸ h1.2.2)
    · have hd := hdisj (Finset.mem_coe.mpr h1.1)
        (Finset.mem_coe.mpr h2.1) heq
      exact (Finset.disjoint_left.mp hd) hy₁ hy₂
  · -- union = center
    ext y
    simp only [mem_union, mem_biUnion]
    constructor
    · rintro ((⟨ℓ, hℓ, hyℓ⟩ | ⟨ℓ, hℓ, hyℓ⟩) | ⟨ℓ, hℓ, hyℓ⟩) <;>
        · rw [hEq]
          exact mem_biUnion.mpr ⟨ℓ, (mem_filter.mp hℓ).1, hyℓ⟩
    · intro hy
      rw [hEq, mem_biUnion] at hy
      obtain ⟨ℓ, hℓ, hyℓ⟩ := hy
      rcases hline ℓ hℓ with hP | hQ | hR
      · exact Or.inl (Or.inl ⟨ℓ, mem_filter.mpr ⟨hℓ, hP⟩, hyℓ⟩)
      · by_cases hP : ∃ w, ℓ = lineP w
        · exact Or.inl (Or.inl ⟨ℓ, mem_filter.mpr ⟨hℓ, hP⟩, hyℓ⟩)
        · exact Or.inl (Or.inr
            ⟨ℓ, mem_filter.mpr ⟨hℓ, hP, hQ⟩, hyℓ⟩)
      · by_cases hP : ∃ w, ℓ = lineP w
        · exact Or.inl (Or.inl ⟨ℓ, mem_filter.mpr ⟨hℓ, hP⟩, hyℓ⟩)
        · by_cases hQ : ∃ w, ℓ = lineQ w
          · exact Or.inl (Or.inr
              ⟨ℓ, mem_filter.mpr ⟨hℓ, hP, hQ⟩, hyℓ⟩)
          · exact Or.inr ⟨ℓ, mem_filter.mpr ⟨hℓ, hP, hQ⟩, hyℓ⟩
  · refine ⟨linesP, fun ℓ hℓ => (mem_filter.mp hℓ).2,
      (fun ℓ₁ h₁ ℓ₂ h₂ hne => hdisj
        (Finset.mem_coe.mpr (mem_filter.mp (Finset.mem_coe.mp h₁)).1)
        (Finset.mem_coe.mpr (mem_filter.mp (Finset.mem_coe.mp h₂)).1)
        hne), rfl⟩
  · refine ⟨linesQ, fun ℓ hℓ => (mem_filter.mp hℓ).2.2,
      (fun ℓ₁ h₁ ℓ₂ h₂ hne => hdisj
        (Finset.mem_coe.mpr (mem_filter.mp (Finset.mem_coe.mp h₁)).1)
        (Finset.mem_coe.mpr (mem_filter.mp (Finset.mem_coe.mp h₂)).1)
        hne), rfl⟩
  · refine ⟨linesR, fun ℓ hℓ => ?_,
      (fun ℓ₁ h₁ ℓ₂ h₂ hne => hdisj
        (Finset.mem_coe.mpr (mem_filter.mp (Finset.mem_coe.mp h₁)).1)
        (Finset.mem_coe.mpr (mem_filter.mp (Finset.mem_coe.mp h₂)).1)
        hne), rfl⟩
    have hℓlines : ℓ ∈ lines := (mem_filter.mp hℓ).1
    have hnot := (mem_filter.mp hℓ).2
    rcases hline ℓ hℓlines with hP | hQ | hR
    · exact absurd hP hnot.1
    · exact absurd hQ hnot.2
    · exact hR

/-! ## 3. 吸收块 `Q_P/Q_Q/Q_R` 与唯一角点实例化 -/

/-- 吸收块：同轴臂 + 同轴中心线（§1 `Q_D`）。 -/
def absP (Y cP : Finset (Sq p q r)) : Finset (Sq p q r) :=
  armP Y ∪ cP

def absQ (Y cQ : Finset (Sq p q r)) : Finset (Sq p q r) :=
  armQ Y ∪ cQ

def absR (Y cR : Finset (Sq p q r)) : Finset (Sq p q r) :=
  armR Y ∪ cR

theorem centerCube_subset {Y : Finset (Sq p q r)} :
    centerCube Y ⊆ Y :=
  Finset.filter_subset _ _

theorem armP_subset {Y : Finset (Sq p q r)} : armP Y ⊆ Y :=
  Finset.filter_subset _ _

theorem armQ_subset {Y : Finset (Sq p q r)} : armQ Y ⊆ Y :=
  Finset.filter_subset _ _

theorem armR_subset {Y : Finset (Sq p q r)} : armR Y ⊆ Y :=
  Finset.filter_subset _ _

/-- 中心块入口在本轴低位不同时消失（线并逐线几何和）。 -/
theorem entry_centerP_eq_zero {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (habs : CenterAbsorption Y cP cQ cR)
    {x z : Sq p q r} (hz : z ∈ X) (hP : lowP x ≠ lowP z) :
    entry X cP x z = 0 := by
  obtain ⟨lines, hline, hdisj, rfl⟩ := habs.hlinesP
  rw [entry_biUnion hdisj hz]
  apply Finset.sum_eq_zero
  intro ℓ hℓ
  obtain ⟨w, rfl⟩ := hline ℓ hℓ
  have hsub : lineP w ⊆ centerCube Y :=
    (Finset.subset_biUnion_of_mem id hℓ).trans habs.hsubP
  have hw0 : shiftTopP w 0 ∈ centerCube Y :=
    hsub (mem_image.mpr ⟨0, mem_range.mpr hp.pos, rfl⟩)
  have hw : lowP w = 0 := by
    have h := (SquareBatch61B4.low_eq_zero_of_mem_centerCube hw0).1
    rwa [lowP_shiftTopP hp.pos w hp.pos] at h
  exact entry_lineP_eq_zero hp hz hw hP

theorem entry_centerQ_eq_zero {X Y cP cQ cR : Finset (Sq p q r)}
    (hq : q.Prime) (habs : CenterAbsorption Y cP cQ cR)
    {x z : Sq p q r} (hz : z ∈ X) (hQ : lowQ x ≠ lowQ z) :
    entry X cQ x z = 0 := by
  obtain ⟨lines, hline, hdisj, rfl⟩ := habs.hlinesQ
  rw [entry_biUnion hdisj hz]
  apply Finset.sum_eq_zero
  intro ℓ hℓ
  obtain ⟨w, rfl⟩ := hline ℓ hℓ
  have hsub : lineQ w ⊆ centerCube Y :=
    (Finset.subset_biUnion_of_mem id hℓ).trans habs.hsubQ
  have hw0 : shiftTopQ w 0 ∈ centerCube Y :=
    hsub (mem_image.mpr ⟨0, mem_range.mpr hq.pos, rfl⟩)
  have hw : lowQ w = 0 := by
    have h := (SquareBatch61B4.low_eq_zero_of_mem_centerCube hw0).2.1
    rwa [lowQ_shiftTopQ hq.pos w hq.pos] at h
  exact entry_lineQ_eq_zero hq hz hw hQ

theorem entry_centerR_eq_zero {X Y cP cQ cR : Finset (Sq p q r)}
    (hr : r.Prime) (habs : CenterAbsorption Y cP cQ cR)
    {x z : Sq p q r} (hz : z ∈ X) (hR : lowR x ≠ lowR z) :
    entry X cR x z = 0 := by
  obtain ⟨lines, hline, hdisj, rfl⟩ := habs.hlinesR
  rw [entry_biUnion hdisj hz]
  apply Finset.sum_eq_zero
  intro ℓ hℓ
  obtain ⟨w, rfl⟩ := hline ℓ hℓ
  have hsub : lineR w ⊆ centerCube Y :=
    (Finset.subset_biUnion_of_mem id hℓ).trans habs.hsubR
  have hw0 : shiftTopR w 0 ∈ centerCube Y :=
    hsub (mem_image.mpr ⟨0, mem_range.mpr hr.pos, rfl⟩)
  have hw : lowR w = 0 := by
    have h := (SquareBatch61B4.low_eq_zero_of_mem_centerCube hw0).2.2
    rwa [lowR_shiftTopR hr.pos w hr.pos] at h
  exact entry_lineR_eq_zero hr hz hw hR

/-- **吸收三块满足通用三块抽象**（§1 `Q_D` 本体）：
分拆 `Y`、两两正交、本轴低位保留。中心相位不假设
为零——保留性来自同轴中心线的 DFT 几何和。 -/
theorem absBlocks_of_centerAbsorption {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) :
    AbsBlocks X Y (absP Y cP) (absQ Y cQ) (absR Y cR)
      lowP lowQ lowR := by
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY
  have hdisj_armP_cP : Disjoint (armP Y) cP :=
    Disjoint.mono (le_refl _) habs.hsubP SquareBatch11C.disjoint_center_armP.symm
  have hdisj_armQ_cQ : Disjoint (armQ Y) cQ :=
    Disjoint.mono (le_refl _) habs.hsubQ SquareBatch11C.disjoint_center_armQ.symm
  have hdisj_armR_cR : Disjoint (armR Y) cR :=
    Disjoint.mono (le_refl _) habs.hsubR SquareBatch11C.disjoint_center_armR.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset armP_subset
      (habs.hsubP.trans centerCube_subset)
  · exact Finset.union_subset armQ_subset
      (habs.hsubQ.trans centerCube_subset)
  · exact Finset.union_subset armR_subset
      (habs.hsubR.trans centerCube_subset)
  · rw [absP, absQ, Finset.disjoint_union_left,
      Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨SquareBatch2B.disjoint_armP_armQ,
      Disjoint.mono (le_refl _) habs.hsubQ
        SquareBatch11C.disjoint_center_armP.symm⟩,
      Disjoint.mono habs.hsubP (le_refl _)
        SquareBatch11C.disjoint_center_armQ,
      habs.hdisjPQ⟩
  · rw [absP, absR, Finset.disjoint_union_left,
      Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨SquareBatch2B.disjoint_armP_armR,
      Disjoint.mono (le_refl _) habs.hsubR
        SquareBatch11C.disjoint_center_armP.symm⟩,
      Disjoint.mono habs.hsubP (le_refl _)
        SquareBatch11C.disjoint_center_armR,
      habs.hdisjPR⟩
  · rw [absQ, absR, Finset.disjoint_union_left,
      Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨SquareBatch2B.disjoint_armQ_armR,
      Disjoint.mono (le_refl _) habs.hsubR
        SquareBatch11C.disjoint_center_armQ.symm⟩,
      Disjoint.mono habs.hsubQ (le_refl _)
        SquareBatch11C.disjoint_center_armR,
      habs.hdisjQR⟩
  · ext y
    have hstar := SquareBatch11C.star_partition hY
    have hy : y ∈ Y ↔ y ∈ centerCube Y ∨ y ∈ armP Y ∨
        y ∈ armQ Y ∨ y ∈ armR Y := by
      have h := congrArg (fun S => y ∈ S) hstar
      simp only [mem_union] at h
      tauto
    have hcen : y ∈ centerCube Y ↔
        y ∈ cP ∨ y ∈ cQ ∨ y ∈ cR := by
      have h := congrArg (fun S => y ∈ S) habs.hunion
      simp only [mem_union] at h
      tauto
    simp only [absP, absQ, absR, mem_union]
    constructor
    · rintro (((h | h) | (h | h)) | (h | h))
      · exact hy.mpr (Or.inr (Or.inl h))
      · exact hy.mpr (Or.inl (hcen.mpr (Or.inl h)))
      · exact hy.mpr (Or.inr (Or.inr (Or.inl h)))
      · exact hy.mpr (Or.inl (hcen.mpr (Or.inr (Or.inl h))))
      · exact hy.mpr (Or.inr (Or.inr (Or.inr h)))
      · exact hy.mpr (Or.inl (hcen.mpr (Or.inr (Or.inr h))))
    · intro hyY
      rcases hy.mp hyY with h | h | h | h
      · rcases hcen.mp h with h | h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
  · intro x hx z hz hP
    have h1 : entry X (armP Y) x z = 0 := hproj.2.1 x hx z hz hP
    rw [absP, entry_union_disjoint hdisj_armP_cP, h1,
      entry_centerP_eq_zero hp habs hz hP, add_zero]
  · intro x hx z hz hQ
    have h1 : entry X (armQ Y) x z = 0 := hproj.2.2.1 x hx z hz hQ
    rw [absQ, entry_union_disjoint hdisj_armQ_cQ, h1,
      entry_centerQ_eq_zero hq habs hz hQ, add_zero]
  · intro x hx z hz hR
    have h1 : entry X (armR Y) x z = 0 := hproj.2.2.2.1 x hx z hz hR
    rw [absR, entry_union_disjoint hdisj_armR_cR, h1,
      entry_centerR_eq_zero hr habs hz hR, add_zero]

/-- 三块抽象的轴置换（交换前两轴）。 -/
theorem AbsBlocks.swapAB {X Y A B C : Finset (Sq p q r)}
    {f g h : Sq p q r → ℕ} (habs : AbsBlocks X Y A B C f g h) :
    AbsBlocks X Y B A C g f h where
  hA := habs.hB
  hB := habs.hA
  hC := habs.hC
  hdisjAB := habs.hdisjAB.symm
  hdisjAC := habs.hdisjBC
  hdisjBC := habs.hdisjAC
  hunion := by
    rw [Finset.union_comm B A]
    exact habs.hunion
  hoffA := habs.hoffB
  hoffB := habs.hoffA
  hoffC := habs.hoffC

/-- 三块抽象的轴置换（交换后两轴）。 -/
theorem AbsBlocks.swapBC {X Y A B C : Finset (Sq p q r)}
    {f g h : Sq p q r → ℕ} (habs : AbsBlocks X Y A B C f g h) :
    AbsBlocks X Y A C B f h g where
  hA := habs.hA
  hB := habs.hC
  hC := habs.hB
  hdisjAB := habs.hdisjAC
  hdisjAC := habs.hdisjAB
  hdisjBC := habs.hdisjBC.symm
  hunion := by
    rw [← habs.hunion]
    ext y
    simp only [mem_union]
    tauto
  hoffA := habs.hoffA
  hoffB := habs.hoffC
  hoffC := habs.hoffB

/-- 三块抽象的轴轮换。 -/
theorem AbsBlocks.rotate {X Y A B C : Finset (Sq p q r)}
    {f g h : Sq p q r → ℕ} (habs : AbsBlocks X Y A B C f g h) :
    AbsBlocks X Y B C A g h f where
  hA := habs.hB
  hB := habs.hC
  hC := habs.hA
  hdisjAB := habs.hdisjBC
  hdisjAC := habs.hdisjAB.symm
  hdisjBC := habs.hdisjAC.symm
  hunion := by
    rw [← habs.hunion]
    ext y
    simp only [mem_union]
    tauto
  hoffA := habs.hoffB
  hoffB := habs.hoffC
  hoffC := habs.hoffA

/-- **唯一角点（P 边）**：沿 P 边 incoming 的 `Q_Q`
向量被目标立方局部 `Q_P` 块湮灭（§1）。 -/
theorem incoming_annihilation_P_Q {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x ≠ lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x = lowR z) :
    ∑ w ∈ cube X (lowP x) (lowQ x) (lowR x),
        entry X (absP Y cP) x w * entry X (absQ Y cQ) w z = 0 :=
  (absBlocks_of_centerAbsorption hp hq hr hpq hpr hqr hs hY
    habs).incoming_annihilation hs hx hz hP hQ hR

/-- **唯一角点（P 边，R incoming）**。 -/
theorem incoming_annihilation_P_R {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x ≠ lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x = lowR z) :
    ∑ w ∈ cube X (lowP x) (lowQ x) (lowR x),
        entry X (absP Y cP) x w * entry X (absR Y cR) w z = 0 := by
  have h2 : AbsBlocks X Y (absP Y cP) (absR Y cR) (absQ Y cQ)
      lowP lowR lowQ :=
    (absBlocks_of_centerAbsorption hp hq hr hpq hpr hqr hs hY
      habs).swapBC
  have h := h2.incoming_annihilation hs hx hz hP hR hQ
  convert h using 2
  ext w
  simp only [cube, mem_filter]
  tauto

/-- **唯一角点（Q 边）**：沿 Q 边 incoming 的 `Q_P`
向量被局部 `Q_Q` 块湮灭。 -/
theorem incoming_annihilation_Q_P {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hQ : lowQ x ≠ lowQ z) (hP : lowP x = lowP z)
    (hR : lowR x = lowR z) :
    ∑ w ∈ cube X (lowP x) (lowQ x) (lowR x),
        entry X (absQ Y cQ) x w * entry X (absP Y cP) w z = 0 := by
  have h2 : AbsBlocks X Y (absQ Y cQ) (absP Y cP) (absR Y cR)
      lowQ lowP lowR :=
    (absBlocks_of_centerAbsorption hp hq hr hpq hpr hqr hs hY
      habs).swapAB
  have h := h2.incoming_annihilation hs hx hz hQ hP hR
  -- filter 条件顺序 (lowQ,lowP,lowR) 与 cube (lowP,lowQ,lowR) 同集
  convert h using 2
  ext w
  simp only [cube, mem_filter]
  tauto

/-- **唯一角点（R 边）**：沿 R 边 incoming 的 `Q_P`
向量被局部 `Q_R` 块湮灭。 -/
theorem incoming_annihilation_R_P {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hR : lowR x ≠ lowR z) (hP : lowP x = lowP z)
    (hQ : lowQ x = lowQ z) :
    ∑ w ∈ cube X (lowP x) (lowQ x) (lowR x),
        entry X (absR Y cR) x w * entry X (absP Y cP) w z = 0 := by
  have h2 : AbsBlocks X Y (absR Y cR) (absP Y cP) (absQ Y cQ)
      lowR lowP lowQ :=
    (absBlocks_of_centerAbsorption hp hq hr hpq hpr hqr hs hY
      habs).rotate.rotate
  have h := h2.incoming_annihilation hs hx hz hR hP hQ
  convert h using 2
  ext w
  simp only [cube, mem_filter]
  tauto

/-! ## 4. mode-axis：吸收块局部形只依赖本轴顶位 -/

/-- 中心点相位只依赖对方低位三元组。 -/
theorem productChar_eq_of_low_eq_of_mem_center
    {Y : Finset (Sq p q r)} {x x' y : Sq p q r}
    (hy : y ∈ centerCube Y)
    (hP : lowP x = lowP x') (hQ : lowQ x = lowQ x')
    (hR : lowR x = lowR x') :
    productChar x y = productChar x' y := by
  obtain ⟨hyP, hyQ, hyR⟩ :=
    SquareBatch61B4.low_eq_zero_of_mem_centerCube hy
  have h1 : ∀ u : Sq p q r, ZMod.stdAddChar (u.1 * y.1) =
      (ZMod.stdAddChar (1 : ZMod p)) ^ (topP y * lowP u) := by
    intro u
    have hy1 : y.1 = ((p * topP y : ℕ) : ZMod (p ^ 2)) := by
      rw [coordP_eq_cast y, hyP]
      simp
    rw [hy1, mul_comm, stdAddChar_top_mul]
    rfl
  have h2 : ∀ u : Sq p q r, ZMod.stdAddChar (u.2.1 * y.2.1) =
      (ZMod.stdAddChar (1 : ZMod q)) ^ (topQ y * lowQ u) := by
    intro u
    have hy2 : y.2.1 = ((q * topQ y : ℕ) : ZMod (q ^ 2)) := by
      rw [coordQ_eq_cast y, hyQ]
      simp
    rw [hy2, mul_comm, stdAddChar_top_mul]
    rfl
  have h3 : ∀ u : Sq p q r, ZMod.stdAddChar (u.2.2 * y.2.2) =
      (ZMod.stdAddChar (1 : ZMod r)) ^ (topR y * lowR u) := by
    intro u
    have hy3 : y.2.2 = ((r * topR y : ℕ) : ZMod (r ^ 2)) := by
      rw [coordR_eq_cast y, hyR]
      simp
    rw [hy3, mul_comm, stdAddChar_top_mul]
    rfl
  unfold productChar
  rw [h1 x, h1 x', h2 x, h2 x', h3 x, h3 x', hP, hQ, hR]

/-- 中心子块入口在立方内常数（吸收中心列常数性，§1）。 -/
theorem entry_center_subset_const {X Y A : Finset (Sq p q r)}
    (hA : A ⊆ centerCube Y) {x x' z : Sq p q r}
    (hP : lowP x = lowP x') (hQ : lowQ x = lowQ x')
    (hR : lowR x = lowR x') :
    entry X A x z = entry X A x' z :=
  SquareBatch2B.proj_eq_of_char_eq
    (fun y hy => productChar_eq_of_low_eq_of_mem_center
      (hA hy) hP hQ hR)

/-- **mode-axis P**：`Q_P` 入口在立方内只依赖 `topP`
（臂部 ProjData 常数性 + 中心部立方常数）。 -/
theorem entry_absP_eq_of_cube_topP_eq {X Y cP : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcP : cP ⊆ centerCube Y)
    {x x' z : Sq p q r}
    (hP : lowP x = lowP x') (hQ : lowQ x = lowQ x')
    (hR : lowR x = lowR x') (ht : topP x = topP x') :
    entry X (absP Y cP) x z = entry X (absP Y cP) x' z := by
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY
  have hdisj : Disjoint (armP Y) cP :=
    Disjoint.mono (le_refl _) hcP
      SquareBatch11C.disjoint_center_armP.symm
  have h1 : entry X (armP Y) x z = entry X (armP Y) x' z :=
    hproj.2.2.2.2.1 (ind {z}) x x' hP hQ hR ht
  rw [absP, entry_union_disjoint hdisj, entry_union_disjoint hdisj,
    h1, entry_center_subset_const hcP hP hQ hR]

/-- **mode-axis Q**。 -/
theorem entry_absQ_eq_of_cube_topQ_eq {X Y cQ : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcQ : cQ ⊆ centerCube Y)
    {x x' z : Sq p q r}
    (hP : lowP x = lowP x') (hQ : lowQ x = lowQ x')
    (hR : lowR x = lowR x') (ht : topQ x = topQ x') :
    entry X (absQ Y cQ) x z = entry X (absQ Y cQ) x' z := by
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY
  have hdisj : Disjoint (armQ Y) cQ :=
    Disjoint.mono (le_refl _) hcQ
      SquareBatch11C.disjoint_center_armQ.symm
  have h1 : entry X (armQ Y) x z = entry X (armQ Y) x' z :=
    hproj.2.2.2.2.2.1 (ind {z}) x x' hP hQ hR ht
  rw [absQ, entry_union_disjoint hdisj, entry_union_disjoint hdisj,
    h1, entry_center_subset_const hcQ hP hQ hR]

/-- **mode-axis R**。 -/
theorem entry_absR_eq_of_cube_topR_eq {X Y cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcR : cR ⊆ centerCube Y)
    {x x' z : Sq p q r}
    (hP : lowP x = lowP x') (hQ : lowQ x = lowQ x')
    (hR : lowR x = lowR x') (ht : topR x = topR x') :
    entry X (absR Y cR) x z = entry X (absR Y cR) x' z := by
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY
  have hdisj : Disjoint (armR Y) cR :=
    Disjoint.mono (le_refl _) hcR
      SquareBatch11C.disjoint_center_armR.symm
  have h1 : entry X (armR Y) x z = entry X (armR Y) x' z :=
    hproj.2.2.2.2.2.2.1 (ind {z}) x x' hP hQ hR ht
  rw [absR, entry_union_disjoint hdisj, entry_union_disjoint hdisj,
    h1, entry_center_subset_const hcR hP hQ hR]

/-! ## 5. 常数对角行和与 tetra 方程 -/

/-- 匹配立方行和（通用）：对角 `α`、off-diagonal `β`、
中心常数 `γ`，顶位单射 ⇒ 行和 `α + (k-1)β + kγ`。 -/
theorem row_sum_of_matching {s : Finset (Sq p q r)}
    {x : Sq p q r} (hx : x ∈ s) {top : Sq p q r → ℕ}
    (hinj : ∀ w ∈ s, w ≠ x → top w ≠ top x)
    {α β γ : ℂ} {E : Sq p q r → ℂ}
    (hE : ∀ w ∈ s, E w = (if top w = top x then α else β) + γ) :
    ∑ w ∈ s, E w = α + ((s.card : ℂ) - 1) * β + s.card * γ := by
  classical
  rw [Finset.sum_congr rfl hE, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ w ∈ s, (if top w = top x then α else β) =
      α + ((s.card : ℂ) - 1) * β := by
    rw [← Finset.add_sum_erase s _ hx]
    rw [if_pos rfl]
    rw [Finset.sum_congr rfl (g := fun _ => β)
      (fun w hw => if_neg (hinj w (Finset.mem_of_mem_erase hw)
        (Finset.ne_of_mem_erase hw))),
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx]
    have hk : 1 ≤ s.card := Finset.card_pos.mpr ⟨x, hx⟩
    have hcast : ((s.card - 1 : ℕ) : ℂ) = (s.card : ℂ) - 1 := by
      rw [Nat.cast_sub hk]
      simp
    rw [hcast]
  rw [hsplit]

/-- tetra 行和（通用）：4 点、顶纤维恰 2 ⇒
行和 `2α + 2β + 4γ`。 -/
theorem row_sum_of_tetra {s : Finset (Sq p q r)}
    {x : Sq p q r} (hx : x ∈ s) {top : Sq p q r → ℕ}
    (hcard : s.card = 4)
    (hfiber : (s.filter (fun w => top w = top x)).card = 2)
    {α β γ : ℂ} {E : Sq p q r → ℂ}
    (hE : ∀ w ∈ s, E w = (if top w = top x then α else β) + γ) :
    ∑ w ∈ s, E w = 2 * α + 2 * β + 4 * γ := by
  classical
  rw [Finset.sum_congr rfl hE]
  have h := Finset.sum_filter_add_sum_filter_not s
    (fun w => top w = top x) (fun w => (if top w = top x then α
      else β) + γ)
  have h1 : ∑ w ∈ s.filter (fun w => top w = top x),
      ((if top w = top x then α else β) + γ) = 2 * (α + γ) := by
    rw [Finset.sum_congr rfl (g := fun _ => α + γ)
      (fun w hw => by rw [if_pos (Finset.mem_filter.mp hw).2]),
      Finset.sum_const, hfiber, nsmul_eq_mul]
    norm_num
  have h2 : ∑ w ∈ s.filter (fun w => ¬ top w = top x),
      ((if top w = top x then α else β) + γ) = 2 * (β + γ) := by
    have hcard2 : (s.filter (fun w => ¬ top w = top x)).card = 2 := by
      have := Finset.card_filter_add_card_filter_not
        (s := s) (p := fun w => top w = top x)
      omega
    rw [Finset.sum_congr rfl (g := fun _ => β + γ)
      (fun w hw => by rw [if_neg (Finset.mem_filter.mp hw).2]),
      Finset.sum_const, hcard2, nsmul_eq_mul]
    norm_num
  rw [← h, h1, h2]
  ring

/-- 立方内点低位与立方标签一致。 -/
theorem lows_of_mem_cube {X : Finset (Sq p q r)} {a b c : ℕ}
    {w : Sq p q r} (hw : w ∈ cube X a b c) :
    w ∈ X ∧ lowP w = a ∧ lowQ w = b ∧ lowR w = c :=
  Finset.mem_filter.mp hw

/-- **常数对角 P**（§1 末段）：匹配立方（顶 P 单射、
大小 `k`）上 `Q_P` 常数行和
`((p-k)·a₀ + k·z_P)/N`，`z_P = |cP|` 吸收中心 P 线
质量；`a₀ > 0, 1 ≤ k ≤ p` 时为零 iff `k = p ∧ z_P = 0`。
这正是 §1「smaller active prime 且中心质量零」的
局部判据本体。 -/
theorem const_diag_P {X Y cP : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcP : cP ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harm : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ cube X a b c)
    (hinj : ∀ w ∈ cube X a b c, w ≠ x → topP w ≠ topP x) :
    ∑ w ∈ cube X a b c, entry X (absP Y cP) x w =
      (((p : ℂ) - (cube X a b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (cube X a b c).card * cP.card) / (X.card : ℂ) := by
  classical
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  have hdisj : Disjoint (armP Y) cP :=
    Disjoint.mono (le_refl _) hcP
      SquareBatch11C.disjoint_center_armP.symm
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hxX⟩).ne'
  have hE : ∀ w ∈ cube X a b c, entry X (absP Y cP) x w =
      (if topP w = topP x then ((armP Y).card : ℂ) / X.card
       else (X.card : ℂ)⁻¹ *
         (-(SquareStar.aCount (Y.image SquareStar.ePt) 0 : ℂ))) +
      (cP.card : ℂ) / X.card := by
    intro w hw
    obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
    have harm_entry := SquareBatch61B4.entry_armP_cube hp hq hr hpq
      hpr hqr hs hY huni hwX (hxP.trans hwP.symm)
      (hxQ.trans hwQ.symm) (hxR.trans hwR.symm)
    have hc_entry : entry X cP x w = (cP.card : ℂ) / X.card := by
      rw [entry_center_subset_const hcP (hxP.trans hwP.symm)
        (hxQ.trans hwQ.symm) (hxR.trans hwR.symm)]
      exact SquareBatch58B2.entry_diag hwX
    show entry X (armP Y ∪ cP) x w = _
    rw [entry_union_disjoint hdisj, harm_entry, hc_entry]
    by_cases ht : topP w = topP x
    · rw [if_pos ht, if_pos ht.symm]
    · rw [if_neg ht, if_neg (fun e => ht e.symm)]
  rw [row_sum_of_matching hx hinj hE]
  have hp1 : 1 ≤ p := hp.pos
  have harmC : ((armP Y).card : ℂ) =
      ((p : ℂ) - 1) *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    rw [harm, Nat.cast_mul, Nat.cast_sub hp1]
    simp
  rw [harmC]
  field_simp
  ring

/-- 常数对角 P 为零的判据（§1：`k = p ∧ z_P = 0`）。 -/
theorem const_diag_P_eq_zero_iff {X Y cP : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcP : cP ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harm : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ cube X a b c)
    (hinj : ∀ w ∈ cube X a b c, w ≠ x → topP w ≠ topP x)
    (hkp : (cube X a b c).card ≤ p) :
    (∑ w ∈ cube X a b c, entry X (absP Y cP) x w = 0) ↔
      (cube X a b c).card = p ∧ cP.card = 0 := by
  obtain ⟨hxX, -, -, -⟩ := lows_of_mem_cube hx
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hxX⟩).ne'
  rw [const_diag_P hp hq hr hpq hpr hqr hs hY hcP huni harm hx hinj,
    div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · -- ((p-k)a0 + kz : ℂ) = 0，实部非负 ⇒ 两项皆零
      have hk1 : 1 ≤ (cube X a b c).card :=
        Finset.card_pos.mpr ⟨x, hx⟩
      have hnat : (p - (cube X a b c).card) *
            SquareStar.aCount (Y.image SquareStar.ePt) 0 +
          (cube X a b c).card * cP.card = 0 := by
        have hcast : (((p - (cube X a b c).card) *
              SquareStar.aCount (Y.image SquareStar.ePt) 0 +
            (cube X a b c).card * cP.card : ℕ) : ℂ) = 0 := by
          push_cast [Nat.cast_sub hkp]
          linear_combination h
        exact_mod_cast hcast
      have h1 := Nat.add_eq_zero.mp hnat
      constructor
      · rcases Nat.mul_eq_zero.mp h1.1 with h2 | h2
        · omega
        · omega
      · rcases Nat.mul_eq_zero.mp h1.2 with h2 | h2
        · omega
        · exact h2
    · exact absurd h hN
  · rintro ⟨hk, hz⟩
    left
    rw [hk, hz]
    simp


/-- 常数对角通用形（Q/R 轴实例化用）：臂入口局部形 +
中心常数 ⇒ 行和 `((D-k)a + k z)/N`。 -/
theorem const_diag_of_entry_form {X Y arm c : Finset (Sq p q r)}
    {D a : ℕ} {top : Sq p q r → ℕ}
    (hdisj : Disjoint arm c) (hc : c ⊆ centerCube Y)
    (harm : arm.card = (D - 1) * a) (hD : 1 ≤ D)
    {a' b' c' : ℕ} {x : Sq p q r} (hx : x ∈ cube X a' b' c')
    (hinj : ∀ w ∈ cube X a' b' c', w ≠ x → top w ≠ top x)
    (harm_entry : ∀ w ∈ cube X a' b' c',
      entry X arm x w =
        if top x = top w then (arm.card : ℂ) / X.card
        else (X.card : ℂ)⁻¹ * (-(a : ℂ))) :
    ∑ w ∈ cube X a' b' c', entry X (arm ∪ c) x w =
      (((D : ℂ) - (cube X a' b' c').card) * a +
        (cube X a' b' c').card * c.card) / (X.card : ℂ) := by
  classical
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hxX⟩).ne'
  have hE : ∀ w ∈ cube X a' b' c', entry X (arm ∪ c) x w =
      (if top w = top x then (arm.card : ℂ) / X.card
       else (X.card : ℂ)⁻¹ * (-(a : ℂ))) +
      (c.card : ℂ) / X.card := by
    intro w hw
    obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
    have hc_entry : entry X c x w = (c.card : ℂ) / X.card := by
      rw [entry_center_subset_const hc (hxP.trans hwP.symm)
        (hxQ.trans hwQ.symm) (hxR.trans hwR.symm)]
      exact SquareBatch58B2.entry_diag hwX
    rw [entry_union_disjoint hdisj, harm_entry w hw, hc_entry]
    by_cases ht : top w = top x
    · rw [if_pos ht, if_pos ht.symm]
    · rw [if_neg ht, if_neg (fun e => ht e.symm)]
  rw [row_sum_of_matching hx hinj hE]
  have harmC : ((arm.card : ℂ)) = ((D : ℂ) - 1) * a := by
    rw [harm, Nat.cast_mul, Nat.cast_sub hD]
    simp
  rw [harmC]
  field_simp
  ring

/-- **常数对角 Q**（§1 末段 Q 轴）。 -/
theorem const_diag_Q {X Y cQ : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcQ : cQ ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harm : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ cube X a b c)
    (hinj : ∀ w ∈ cube X a b c, w ≠ x → topQ w ≠ topQ x) :
    ∑ w ∈ cube X a b c, entry X (absQ Y cQ) x w =
      (((q : ℂ) - (cube X a b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (cube X a b c).card * cQ.card) / (X.card : ℂ) := by
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  exact const_diag_of_entry_form
    (Disjoint.mono (le_refl _) hcQ
      SquareBatch11C.disjoint_center_armQ.symm) hcQ harm hq.pos hx
    hinj (fun w hw => by
      obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
      exact SquareBatch61B4.entry_armQ_cube hp hq hr hpq hpr hqr
        hs hY huni hwX (hxP.trans hwP.symm) (hxQ.trans hwQ.symm)
        (hxR.trans hwR.symm))

/-- **常数对角 R**（§1 末段 R 轴）。 -/
theorem const_diag_R {X Y cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcR : cR ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harm : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ cube X a b c)
    (hinj : ∀ w ∈ cube X a b c, w ≠ x → topR w ≠ topR x) :
    ∑ w ∈ cube X a b c, entry X (absR Y cR) x w =
      (((r : ℂ) - (cube X a b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        (cube X a b c).card * cR.card) / (X.card : ℂ) := by
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  exact const_diag_of_entry_form
    (Disjoint.mono (le_refl _) hcR
      SquareBatch11C.disjoint_center_armR.symm) hcR harm hr.pos hx
    hinj (fun w hw => by
      obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
      exact SquareBatch61B4.entry_armR_cube hp hq hr hpq hpr hqr
        hs hY huni hwX (hxP.trans hwP.symm) (hxQ.trans hwQ.symm)
        (hxR.trans hwR.symm))

/-- **tetra 方程通用形**（§1）：4 点立方、顶纤维 2+2、
`2·D·a = N` ⇒ 常数行和 `1 - 2/D + 4z/N`，
`z` 吸收中心同轴线质量。 -/
theorem tetra_row_of_entry_form {X Y arm c : Finset (Sq p q r)}
    {D a : ℕ} {top : Sq p q r → ℕ}
    (hdisj : Disjoint arm c) (hc : c ⊆ centerCube Y)
    (harm : arm.card = (D - 1) * a) (hD : 1 ≤ D)
    (hmask : 2 * (D * a) = X.card)
    {a' b' c' : ℕ} {x : Sq p q r} (hx : x ∈ cube X a' b' c')
    (hcard : (cube X a' b' c').card = 4)
    (hfiber : ((cube X a' b' c').filter
      (fun w => top w = top x)).card = 2)
    (harm_entry : ∀ w ∈ cube X a' b' c',
      entry X arm x w =
        if top x = top w then (arm.card : ℂ) / X.card
        else (X.card : ℂ)⁻¹ * (-(a : ℂ))) :
    ∑ w ∈ cube X a' b' c', entry X (arm ∪ c) x w =
      1 - 2 / (D : ℂ) + 4 * c.card / (X.card : ℂ) := by
  classical
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hxX⟩).ne'
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have ha0 : (a : ℂ) ≠ 0 := by
    intro h
    have : a = 0 := by exact_mod_cast h
    rw [this] at hmask
    simp at hmask
    exact (Finset.card_pos.mpr ⟨x, hxX⟩).ne' hmask.symm
  have hE : ∀ w ∈ cube X a' b' c', entry X (arm ∪ c) x w =
      (if top w = top x then (arm.card : ℂ) / X.card
       else (X.card : ℂ)⁻¹ * (-(a : ℂ))) +
      (c.card : ℂ) / X.card := by
    intro w hw
    obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
    have hc_entry : entry X c x w = (c.card : ℂ) / X.card := by
      rw [entry_center_subset_const hc (hxP.trans hwP.symm)
        (hxQ.trans hwQ.symm) (hxR.trans hwR.symm)]
      exact SquareBatch58B2.entry_diag hwX
    rw [entry_union_disjoint hdisj, harm_entry w hw, hc_entry]
    by_cases ht : top w = top x
    · rw [if_pos ht, if_pos ht.symm]
    · rw [if_neg ht, if_neg (fun e => ht e.symm)]
  rw [row_sum_of_tetra hx hcard hfiber hE]
  have harmC : ((arm.card : ℂ)) = ((D : ℂ) - 1) * a := by
    rw [harm, Nat.cast_mul, Nat.cast_sub hD]
    simp
  have hNC : (X.card : ℂ) = 2 * D * a := by
    have h : ((2 * (D * a) : ℕ) : ℂ) = (X.card : ℂ) := by
      exact_mod_cast hmask
    push_cast at h
    linear_combination -h
  rw [harmC, hNC]
  field_simp
  ring

/-- **tetra 方程 P 轴**（§1，`p·a₀ = N/2`）。 -/
theorem tetra_row_P {X Y cP : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcP : cP ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harm : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (hmask : 2 * (p *
      SquareStar.aCount (Y.image SquareStar.ePt) 0) = X.card)
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ cube X a b c)
    (hcard : (cube X a b c).card = 4)
    (hfiber : ((cube X a b c).filter
      (fun w => topP w = topP x)).card = 2) :
    ∑ w ∈ cube X a b c, entry X (absP Y cP) x w =
      1 - 2 / (p : ℂ) + 4 * cP.card / (X.card : ℂ) := by
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  exact tetra_row_of_entry_form
    (Disjoint.mono (le_refl _) hcP
      SquareBatch11C.disjoint_center_armP.symm) hcP harm hp.pos
    hmask hx hcard hfiber (fun w hw => by
      obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
      exact SquareBatch61B4.entry_armP_cube hp hq hr hpq hpr hqr
        hs hY huni hwX (hxP.trans hwP.symm) (hxQ.trans hwQ.symm)
        (hxR.trans hwR.symm))

/-- **tetra 二元轴无常数核**（§1）：`p = 2` 且吸收
中心二元线质量 `z₂ > 0` 时常数行和 `4z₂/N ≠ 0`。 -/
theorem tetra_row_P_binary_ne_zero {X Y cP : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcP : cP ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harm : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (hmask : 2 * (p *
      SquareStar.aCount (Y.image SquareStar.ePt) 0) = X.card)
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ cube X a b c)
    (hcard : (cube X a b c).card = 4)
    (hfiber : ((cube X a b c).filter
      (fun w => topP w = topP x)).card = 2)
    (hp2 : p = 2) (hz : 0 < cP.card) :
    ∑ w ∈ cube X a b c, entry X (absP Y cP) x w ≠ 0 := by
  obtain ⟨hxX, -, -, -⟩ := lows_of_mem_cube hx
  rw [tetra_row_P hp hq hr hpq hpr hqr hs hY hcP huni harm hmask
    hx hcard hfiber]
  have h1 : 2 / (p : ℂ) = 1 := by rw [hp2]; norm_num
  rw [h1]
  norm_num
  constructor
  · intro h
    rw [h] at hz
    simp at hz
  · intro h
    rw [h] at hxX
    simp at hxX

/-! ## 6. singleton one-point receiver -/

/-- **singleton receiver 通用形**：目标立方单点 `{x}`、
沿 `f` 边 incoming ⇒ `B` 入口本身为零（湮灭和只剩
一项且 `A` 对角 `|A|/N > 0`）。无 selected 比较。 -/
theorem AbsBlocks.singleton_receiver
    {X Y A B C : Finset (Sq p q r)} {f g h : Sq p q r → ℕ}
    (hs : IsSpectralPair X Y) (habs : AbsBlocks X Y A B C f g h)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hf : f x ≠ f z) (hg : g x = g z) (hh : h x = h z)
    (hsingle : X.filter (fun w => f w = f x ∧ g w = g x ∧
      h w = h x) = {x})
    (hA : 0 < A.card) :
    entry X B x z = 0 := by
  have hsum := habs.incoming_annihilation hs hx hz hf hg hh
  rw [hsingle, Finset.sum_singleton] at hsum
  have hdiag : entry X A x x = (A.card : ℂ) / X.card :=
    SquareBatch58B2.entry_diag hx
  rw [hdiag] at hsum
  have hne : (A.card : ℂ) / X.card ≠ 0 := by
    apply div_ne_zero
    · exact_mod_cast hA.ne'
    · exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  exact (mul_eq_zero.mp hsum).resolve_left hne

/-- **singleton receiver（P 边）**：单点立方沿 P 边
incoming 的 `Q_Q`/`Q_R` 入口为零（§1 末/NoneType
一 点投影接收器）。 -/
theorem singleton_receiver_P {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x ≠ lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x = lowR z)
    (hsingle : cube X (lowP x) (lowQ x) (lowR x) = {x})
    (hA : 0 < (absP Y cP).card) :
    entry X (absQ Y cQ) x z = 0 ∧ entry X (absR Y cR) x z = 0 := by
  have hblocks := absBlocks_of_centerAbsorption hp hq hr hpq hpr
    hqr hs hY habs
  constructor
  · exact hblocks.singleton_receiver hs hx hz hP hQ hR hsingle hA
  · exact hblocks.swapBC.singleton_receiver hs hx hz hP hR hQ
      (by
        have h := hsingle
        convert h using 1
        ext w
        simp only [cube, mem_filter]
        tauto) hA

/-! ## 7. line-axis `C = 0` where forced 与二分接合 -/

/-- **line-axis `C = 0` where forced**（§5 公共中间轴）：
中心全 R 线（`cP = cQ = ∅`）时 inactive R 中心相位
真为零——线并几何和，不是 blanket 假设。一般吸收
（`cP/cQ` 非空）不声称 `C = 0`，selected 缺陷由
61B4 公式精确刻画。 -/
theorem centerPhase_eq_zero_of_absR_only
    {Y cP cQ cR : Finset (Sq p q r)}
    (hr : r.Prime) (habs : CenterAbsorption Y cP cQ cR)
    (hcP : cP = ∅) (hcQ : cQ = ∅)
    {x z : Sq p q r}
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x ≠ lowR z) :
    SquareBatch61B4.centerPhase Y x z = 0 := by
  obtain ⟨lines, hline, hdisj, hcR⟩ := habs.hlinesR
  apply SquareBatch61B4.centerPhase_eq_zero_of_R_lines hr hP hQ hR
  refine ⟨lines, hline, hdisj, ?_⟩
  have h := habs.hunion
  rw [hcP, hcQ] at h
  simp only [Finset.empty_union] at h
  rw [← h, hcR]

/-- **二分接合（中心全 R 线支）**：§5 公共中间轴中心
全 C 线时，61B4 二分结论完整恢复（`hselected` 由
line-axis `C = 0` 真供给）。 -/
theorem dichotomy_of_absR_only {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (hcP : cP = ∅) (hcQ : cQ = ∅)
    (hcenter : 0 < (centerCube Y).card)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopR : topR c = topR m)
    (htopP : topP c ≠ topP m) (htopQ : topQ c ≠ topQ m)
    (hmate : ∀ x ∈ X, lowP x = lowP c → lowR x = lowR c →
      lowQ x = lowQ c → x = c ∨ x = m) :
    ((∀ x ∈ X, proj X (armP Y)
        (SquareBatch59B2.pairVec c m) x =
        SquareBatch59B2.pairVec c m x) ∨
      (∀ x ∈ X, proj X (armQ Y)
        (SquareBatch59B2.pairVec c m) x =
        SquareBatch59B2.pairVec c m x)) ∧
    (1 / 2 ≤ ((armP Y).card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ ((armQ Y).card : ℝ) / (X.card : ℝ)) ∧
    ((armR Y).card : ℝ) / (X.card : ℝ) < 1 / 2 ∧
    ((centerCube Y).card : ℝ) / (X.card : ℝ) < 1 / 2 :=
  SquareBatch61B4.dichotomy_of_centerPhase_vanishing_R hp hq hr
    hpq hpr hqr hs hY hcenter hc hm hcm hlowP hlowQ hlowR htopR
    htopP htopQ
    (fun x _ hPx hQx hRx =>
      centerPhase_eq_zero_of_absR_only hr habs hcP hcQ hPx hQx hRx)
    hmate

/-! ## 8. 真调用例（含 2）与验收 -/

/-- 例（含 `(2,3,5)`）：吸收分拆存在性真调用。 -/
theorem example_absorption_235 {Y : Finset (Sq 2 3 5)}
    (hcenter : LineUnion (centerCube Y)) :
    ∃ cP cQ cR : Finset (Sq 2 3 5),
      CenterAbsorption Y cP cQ cR :=
  exists_centerAbsorption (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hcenter

/-- 例（含 `(2,3,5)`）：唯一角点 P 边湮灭真调用。 -/
theorem example_incoming_235 {X Y cP cQ cR : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {x z : Sq 2 3 5} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x ≠ lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x = lowR z) :
    ∑ w ∈ cube X (lowP x) (lowQ x) (lowR x),
        entry X (absP Y cP) x w * entry X (absQ Y cQ) w z = 0 :=
  incoming_annihilation_P_Q (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs hY
    habs hx hz hP hQ hR

/-- 例（含 `(2,3,5)`）：singleton receiver 真调用。 -/
theorem example_singleton_235 {X Y cP cQ cR : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {x z : Sq 2 3 5} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x ≠ lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x = lowR z)
    (hsingle : cube X (lowP x) (lowQ x) (lowR x) = {x})
    (hA : 0 < (absP Y cP).card) :
    entry X (absQ Y cQ) x z = 0 :=
  (singleton_receiver_P (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hY habs hx hz hP
    hQ hR hsingle hA).1

/-- 例（含 `(2,3,5)`）：tetra 二元轴无常数核真调用。 -/
theorem example_tetra_binary_235 {X Y cP : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcP : cP ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harm : (armP Y).card =
      (2 - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (hmask : 2 * (2 *
      SquareStar.aCount (Y.image SquareStar.ePt) 0) = X.card)
    {a b c : ℕ} {x : Sq 2 3 5} (hx : x ∈ cube X a b c)
    (hcard : (cube X a b c).card = 4)
    (hfiber : ((cube X a b c).filter
      (fun w => topP w = topP x)).card = 2)
    (hz : 0 < cP.card) :
    ∑ w ∈ cube X a b c, entry X (absP Y cP) x w ≠ 0 :=
  tetra_row_P_binary_ne_zero (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs hY
    hcP huni harm hmask hx hcard hfiber rfl hz

#check @AbsBlocks.incoming_annihilation
#check @AbsBlocks.entry_B_eq_zero_of_fh_ne
#check @entry_lineP_eq_zero
#check @entry_lineQ_eq_zero
#check @entry_lineR_eq_zero
#check @exists_centerAbsorption
#check @absBlocks_of_centerAbsorption
#check @incoming_annihilation_P_Q
#check @incoming_annihilation_P_R
#check @incoming_annihilation_Q_P
#check @incoming_annihilation_R_P
#check @entry_absP_eq_of_cube_topP_eq
#check @entry_absQ_eq_of_cube_topQ_eq
#check @entry_absR_eq_of_cube_topR_eq
#check @const_diag_P
#check @const_diag_P_eq_zero_iff
#check @const_diag_Q
#check @const_diag_R
#check @tetra_row_P
#check @tetra_row_P_binary_ne_zero
#check @AbsBlocks.singleton_receiver
#check @singleton_receiver_P
#check @centerPhase_eq_zero_of_absR_only
#check @dichotomy_of_absR_only
#check @example_absorption_235
#check @example_incoming_235
#check @example_singleton_235
#check @example_tetra_binary_235

#print axioms AbsBlocks.incoming_annihilation
#print axioms AbsBlocks.entry_B_eq_zero_of_fh_ne
#print axioms entry_lineP_eq_zero
#print axioms entry_lineQ_eq_zero
#print axioms entry_lineR_eq_zero
#print axioms exists_centerAbsorption
#print axioms absBlocks_of_centerAbsorption
#print axioms incoming_annihilation_P_Q
#print axioms incoming_annihilation_P_R
#print axioms incoming_annihilation_Q_P
#print axioms incoming_annihilation_R_P
#print axioms entry_absP_eq_of_cube_topP_eq
#print axioms entry_absQ_eq_of_cube_topQ_eq
#print axioms entry_absR_eq_of_cube_topR_eq
#print axioms const_diag_P
#print axioms const_diag_P_eq_zero_iff
#print axioms const_diag_Q
#print axioms const_diag_R
#print axioms tetra_row_P
#print axioms tetra_row_P_binary_ne_zero
#print axioms AbsBlocks.singleton_receiver
#print axioms singleton_receiver_P
#print axioms centerPhase_eq_zero_of_absR_only
#print axioms dichotomy_of_absR_only
#print axioms example_absorption_235
#print axioms example_incoming_235
#print axioms example_singleton_235
#print axioms example_tetra_binary_235


end PaqBRC.SquareBatch62B4
