module

public import PaqBRC.ReverseV7

@[expose] public section

/-!
# 三平方 batch40C：反向 gateway 小项——真实铺砌 → Boolean / ℤ 群环常数 mask

对应仓库 `coordination/MUSE.md` batch40 节 40C（对方 commit
`d8a2857`，基线 batch39 `5ebed5e`）。范围严格限于模型转换适配器：

* 输入是仓内已有的真实普通有限铺砌：`ReverseV7.TilesPair A B`
  （和映射 `A × B → G` 双射）、`ReflectDigit.Tiles A`
  （`ZMod N` 上存在补集的唯一平移铺砌）、以及经仓内 CRT 桥
  `ReverseT2.tiles_cyclicRep_iff`（点侧 `CRTBridge.crtPhi₃`，
  即 Mathlib CRT 的三轴打包）搬运的 `CRTBox.Tiles X`。
* 输出是 Boolean 指示函数的卷积恒等式与整数群环等式
  `elem A * elem B = oneG`，其中 `elem A ∈ AddMonoidAlgebra ℤ G`
  是 `A` 的 0/1 指示元，`oneG = ∑ g, single g 1` 是常数 mask
  （每系数恰为 1）。系数层面即 `(elem A).coeff = intInd A`、
  `(elem A * elem B).coeff z = 1` 对一切 `z`。

## 与既有工作的关系（不重复）

仓内此前没有 `AddMonoidAlgebra ℤ` 版的 `A * B = 1_G` 适配器：
`ReverseV7` 的群环论证在 `AddMonoidAlgebra (ZMod ℓ) G` 中做
Frobenius 膨胀（`αβ = J` 只在该证明内部以 `set` 局部出现，
未导出为定理），mask 侧是多项式 `ReverseT2.mask` 与求值和。
本模块只补 ℤ 系数、常数 mask 的字面适配器这一缺口，复用
`TilesPair` / `exists_tilesPair_of_tiles` / `tiles_cyclicRep_iff`
的已证签名，不重证它们。

## 模型转换与 T2 supply 分离（如实登记）

本适配器**不**产生任何 (T2) 输入：`elem_mul_elem_of_tilesPair`
与 CRT 版结论里没有 `FiniteT2'`、没有 mask 分圆整除、没有
Łaba–Londner grid。`spectral_of_crt_tiles_and_finiteT2'` 把两条
线并排登记：左件是本适配器的群环等式（只用铺砌），右件是
仓内已证的修正版构造
`ReverseT2.exists_spectralPair_of_finiteT1_finiteT2'`
（`FiniteT1` 由 `ReverseT1.finiteT1_of_tiles` 从铺砌供给，
`FiniteT2'` 必须由外部 supply 作为显式假设传入，本模块不
发明、不弱化它）。公开的
`CyclicT2Completion.actual_cyclic_tiling_T2` 仅作 scope 参考：
工具链不同且无复制许可，未 vendoring、未照抄其证明。

## 未证 / 边界

* 三平方顶层反向未闭合，本模块不标过 Lean；`FiniteT2'` 的
  供给（splitting 硬核等）不在本批范围。
* 不改原定义与顶层签名，不加假设（`FiniteT2'` 假设只出现在
  明示的分离接口定理里，且是原样传入、未被适配器消费）。
-/

namespace PaqBRC.SquareBatch40C

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## Boolean / 整数指示函数与群环元 -/

/-- 有限集的 Boolean 指示函数。 -/
def boolInd (A : Finset G) : G → Bool :=
  fun g => decide (g ∈ A)

/-- 有限集的整数指示函数（0/1 值）。 -/
def intInd (A : Finset G) : G → ℤ :=
  fun g => if g ∈ A then 1 else 0

theorem intInd_eq_boolInd (A : Finset G) (g : G) :
    intInd A g = if boolInd A g then 1 else 0 := by
  by_cases hg : g ∈ A <;> simp [intInd, boolInd, hg]

theorem boolInd_eq_true_iff {A : Finset G} {g : G} :
    boolInd A g = true ↔ g ∈ A := by
  simp [boolInd]

/-- `A` 在整数群环 `AddMonoidAlgebra ℤ G` 中的 0/1 指示元。 -/
noncomputable def elem (A : Finset G) : AddMonoidAlgebra ℤ G :=
  ∑ a ∈ A, AddMonoidAlgebra.single a 1

/-- 常数 mask `1_G = ∑ g, single g 1`：每系数恰为 1。 -/
noncomputable def oneG : AddMonoidAlgebra ℤ G :=
  ∑ g : G, AddMonoidAlgebra.single g 1

theorem coeff_elem (A : Finset G) (g : G) :
    (elem A).coeff g = intInd A g := by
  classical
  rw [elem, AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_ite_eq' A g (fun _ => (1 : ℤ))]
  rfl

theorem coeff_oneG (g : G) : (oneG : AddMonoidAlgebra ℤ G).coeff g = 1 := by
  classical
  rw [oneG, AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_ite_eq' Finset.univ g (fun _ => (1 : ℤ))]
  simp

/-! ## 主适配器：真实铺砌对 → `elem A * elem B = oneG` -/

/-- **40C 主适配器**：真实普通有限铺砌对 `TilesPair A B`
（和映射双射）给出整数群环等式 `elem A * elem B = oneG`
（常数 mask）。只做模型转换，不含任何 (T2) 输入。 -/
theorem elem_mul_elem_of_tilesPair {A B : Finset G}
    (h : ReverseV7.TilesPair A B) :
    elem A * elem B = oneG := by
  classical
  have hprod : elem A * elem B
      = ∑ p ∈ A ×ˢ B, AddMonoidAlgebra.single (p.1 + p.2) (1 : ℤ) := by
    rw [elem, elem, Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p _
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
  rw [hprod, oneG]
  apply Finset.sum_bij (fun p _ => p.1 + p.2)
  · intro p _
    exact Finset.mem_univ _
  · intro p hp p' hp' heq
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hp'
    have hinj := h.injective
      (a₁ := ((⟨p.1, ha⟩ : A), (⟨p.2, hb⟩ : B)))
      (a₂ := ((⟨p'.1, ha'⟩ : A), (⟨p'.2, hb'⟩ : B))) heq
    exact Prod.ext (congrArg (fun q : A × B => q.1.val) hinj)
      (congrArg (fun q : A × B => q.2.val) hinj)
  · intro z _
    obtain ⟨⟨a, b⟩, hab⟩ := h.surjective z
    exact ⟨(a.val, b.val),
      Finset.mem_product.mpr ⟨a.property, b.property⟩, hab⟩
  · intro p _
    rfl

/-- 系数形式：铺砌时乘积每系数恰为 1（常数 mask）。 -/
theorem coeff_elem_mul_elem_of_tilesPair {A B : Finset G}
    (h : ReverseV7.TilesPair A B) (z : G) :
    (elem A * elem B).coeff z = 1 := by
  rw [elem_mul_elem_of_tilesPair h]
  exact coeff_oneG z

/-- Boolean 卷积形式：每 `z` 恰有一个 `a` 使 `a ∈ A` 且
`z - a ∈ B`，以 Boolean 指示函数写成整数和恒为 1。 -/
theorem sum_boolInd_convolution_of_tilesPair {A B : Finset G}
    (h : ReverseV7.TilesPair A B) (z : G) :
    ∑ a : G, (if boolInd A a && boolInd B (z - a) then (1 : ℤ) else 0)
      = 1 := by
  classical
  obtain ⟨⟨a₀, b₀⟩, hab⟩ := h.surjective z
  refine (Finset.sum_eq_single a₀.val ?_ ?_).trans ?_
  · intro a _ haa
    by_cases haA : a ∈ A
    · by_cases hbB : z - a ∈ B
      · exfalso
        apply haa
        have hab' : a₀.val + b₀.val = z := hab
        have hsum : a + (z - a) = a₀.val + b₀.val := by
          rw [hab']; abel
        have hinj := h.injective
          (a₁ := ((⟨a, haA⟩ : A), (⟨z - a, hbB⟩ : B)))
          (a₂ := (a₀, b₀)) hsum
        exact congrArg (fun q : A × B => q.1.val) hinj
      · simp [boolInd, hbB]
    · simp [boolInd, haA]
  · simp
  · have hab' : a₀.val + b₀.val = z := hab
    have hb : z - a₀.val = b₀.val := by
      rw [← hab']
      exact add_sub_cancel_left a₀.val b₀.val
    simp [boolInd, a₀.property, hb, b₀.property]

/-! ## `ZMod N` 特化：普通循环铺砌 → 群环等式 -/

/-- `ZMod N` 上真实普通有限铺砌（存在补集、唯一分解）给出
显式有限补集 `B` 与整数群环等式
`elem A * elem B = oneG` in `AddMonoidAlgebra ℤ (ZMod N)`，
且两边非空。补集有限化复用
`ReverseV7.exists_tilesPair_of_tiles`。 -/
theorem exists_elem_mul_eq_oneG_of_tiles_zmod {N : ℕ} [NeZero N]
    {A : Finset (ZMod N)} (h : ReflectDigit.Tiles A) :
    ∃ B : Finset (ZMod N), ReverseV7.TilesPair A B
      ∧ elem A * elem B = oneG ∧ A.Nonempty ∧ B.Nonempty := by
  obtain ⟨B, hB⟩ := ReverseV7.exists_tilesPair_of_tiles h
  exact ⟨B, hB, elem_mul_elem_of_tilesPair hB,
    ReverseV7.nonempty_of_tilesPair hB,
    ReverseV7.nonempty_of_tilesPair (ReverseV7.tilesPair_symm hB)⟩

/-! ## CRT 特化：三轴 CRT 铺砌 → 循环群环等式（复用仓内 CRT 桥） -/

/-- 三轴 CRT 群的真实铺砌 `CRTBox.Tiles X`，经仓内 CRT 桥
`ReverseT2.tiles_cyclicRep_iff`（点侧 `crtPhi₃`）搬到循环群
`ZMod (p^a * q^b * r^c)` 后，给出代表元集 `cyclicRep … X`
的显式补集与群环等式 `elem (cyclicRep … X) * elem B = oneG`。
纯模型转换：结论不含 `FiniteT2'` 或任何 (T2) 内容。 -/
theorem exists_cyclic_elem_mul_eq_oneG_of_crt_tiles
    {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (h : CRTBox.Tiles X) :
    ∃ B : Finset (ZMod (p ^ a * q ^ b * r ^ c)),
      ReverseV7.TilesPair (ReverseT2.cyclicRep hp hq hr hpq hpr hqr X) B
        ∧ elem (ReverseT2.cyclicRep hp hq hr hpq hpr hqr X) * elem B
            = oneG
        ∧ (ReverseT2.cyclicRep hp hq hr hpq hpr hqr X).Nonempty
        ∧ B.Nonempty :=
  exists_elem_mul_eq_oneG_of_tiles_zmod
    ((ReverseT2.tiles_cyclicRep_iff hp hq hr hpq hpr hqr X).mp h)

/-! ## 分离接口：适配器（只用铺砌）与 T2 supply（外部假设）并排 -/

/-- 模型转换与 T2 supply 分离登记：CRT 铺砌单独给出左件的
群环常数-mask 等式；右件的谱集只在外部供给修正版
`ReverseT2.FiniteT2' X` 后由仓内已证构造
`exists_spectralPair_of_finiteT1_finiteT2'` 给出
（`FiniteT1` 由铺砌经 `finiteT1_of_tiles` 供给）。
适配器不发明、不消费 `FiniteT2'` 输入；本定理不声称顶层
反向闭合——`FiniteT2'` 的供给仍是外部硬核。 -/
theorem adapter_and_spectral_of_crt_tiles_and_finiteT2'
    {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)}
    (h : CRTBox.Tiles X) (hT2 : ReverseT2.FiniteT2' X) :
    (∃ B : Finset (ZMod (p ^ a * q ^ b * r ^ c)),
      ReverseV7.TilesPair (ReverseT2.cyclicRep hp hq hr hpq hpr hqr X) B
        ∧ elem (ReverseT2.cyclicRep hp hq hr hpq hpr hqr X) * elem B
            = oneG
        ∧ (ReverseT2.cyclicRep hp hq hr hpq hpr hqr X).Nonempty
        ∧ B.Nonempty)
    ∧ ∃ Y : Finset (CRTBox.Crt p q r a b c),
        Y.Nonempty ∧ IsSpectralPair X Y :=
  ⟨exists_cyclic_elem_mul_eq_oneG_of_crt_tiles hp hq hr hpq hpr hqr h,
    ReverseT2.exists_spectralPair_of_finiteT1_finiteT2' hp hq hr
      (ReverseT1.finiteT1_of_tiles hp hq hr hpq hpr hqr h) hT2⟩

/-! ## 真例（非空、真调用）：`ZMod 6` 中 `{0,2,4} ⊕ {0,1}` -/

/-- 真例铺砌对：偶剩余 `{0,2,4}` 与 `{0,1}` 在 `ZMod 6`
中唯一分解一切元素。 -/
theorem example_tilesPair :
    ReverseV7.TilesPair ({0, 2, 4} : Finset (ZMod 6))
      ({0, 1} : Finset (ZMod 6)) := by
  show Function.Bijective _
  constructor <;> decide

/-- 真例真调用主适配器：群环等式、系数、Boolean 卷积与
非空性同时成立（`|A| = 3`，`|B| = 2`，`3 * 2 = 6`）。 -/
theorem example_adapter :
    elem ({0, 2, 4} : Finset (ZMod 6)) * elem ({0, 1} : Finset (ZMod 6))
        = oneG
      ∧ (elem ({0, 2, 4} : Finset (ZMod 6))
          * elem ({0, 1} : Finset (ZMod 6))).coeff 5 = 1
      ∧ (∑ a : ZMod 6,
          (if boolInd ({0, 2, 4} : Finset (ZMod 6)) a
              && boolInd ({0, 1} : Finset (ZMod 6)) (3 - a)
            then (1 : ℤ) else 0)) = 1
      ∧ ({0, 2, 4} : Finset (ZMod 6)).Nonempty
      ∧ ({0, 1} : Finset (ZMod 6)).Nonempty := by
  refine ⟨elem_mul_elem_of_tilesPair example_tilesPair,
    coeff_elem_mul_elem_of_tilesPair example_tilesPair 5,
    sum_boolInd_convolution_of_tilesPair example_tilesPair 3,
    ?_, ?_⟩ <;> decide

#print axioms elem_mul_elem_of_tilesPair
#print axioms sum_boolInd_convolution_of_tilesPair
#print axioms exists_elem_mul_eq_oneG_of_tiles_zmod
#print axioms exists_cyclic_elem_mul_eq_oneG_of_crt_tiles
#print axioms adapter_and_spectral_of_crt_tiles_and_finiteT2'
#print axioms example_adapter

end PaqBRC.SquareBatch40C
