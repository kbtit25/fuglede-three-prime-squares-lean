module

public import PaqBRC.SquareBatch40C
public import PaqBRC.SquareBatch2D

@[expose] public section

/-!
# 三平方 batch52 项 52M3：反向——独立路线最小可复用块与最弱充分签名

派单：batch52（对方 commit `f600354`，基线 batch51 `a415bd1`）52M3。
依据：仓库 `coordination/BATCH51_REVERSE_AUDIT.md`（51C 反向接线审计）
与 Batch40C 已编适配（`SquareBatch40C.elem`/`oneG`/
`exists_cyclic_elem_mul_eq_oneG_of_crt_tiles`）。

## 许可/工具链状态（如实登记，不冒称现成已接）

审计结论不变：公开 `actual_cyclic_tiling_T2` 的 formal Lean 源码
**无许可授予**（仅手稿 CC BY 4.0），且钉 Lean/Mathlib 4.23.0，
与本工程 4.35.0 不兼容（`.coeff` API 已破裂）。本批**没有**找到
现有明确许可、能实际给出 `UpstreamSpec52` 的已证明依赖；未复制
任何外部源码进工程，未运行来源不明的脚本，未向外部发稿或联系
作者。`UpstreamSpec52` 只是用我方术语重述的**陈述级黑盒规格**，
在本模块中始终是显式假设（`hspec`），不是已证条目，不吞入
axiom、不靠类型改名冒充。

## 本批实际交付（独立书面证明所需最小 Lean 可复用块）

通用核心（§1，签名不引用三平方定义；核心不依赖平方应用）：

* `PolyT2Spec52` / `maskPolySpec52` / `UpstreamSpec52`：CM (T2)
  必要性的陈述级规格（任意非空素数族、任意正层级）。
* `prime_dvd_card52`、`prod_prime_dvd_card52`：纯素数幂分圆因子
  整除 mask ⇒ 对应素数（两两不同三素数时其乘积）整除基数。
  这是 (T1) 侧计数论证与 CM 纸面证明共用的求值于 1 机制
  （`Φ_{s^k}(1)=s`，复用 `ReverseT1.eval_one_cyclotomic_prime_pow'`
  与 `SupportTiling.cyclotomic_isRelPrime_int`）。
* `card_mul_card_of_tilesPair52`：铺砌对基数乘积 = 群阶。
* `char_sum_mul_eq_zero52`：非平凡单位根处两铺砌因子特征和乘积
  为零（CM 纸面证明的第一步：每个非平凡频率至少一侧消失）；
  `char_sum_eq_zero_or_eq_zero52` 为其析取形式。
* `eq_elem_filter_of_boolean52`：Boolean 群环元 = 其支持集的
  `elem`，把黑盒规格的输入化回有限集语言。
* `maskT2Three_of_polyT2Spec52`：完整 (T2) 特化到三素数 mask 版
  （51C 探针的我方自写适配，现入工程；只用陈述，不含上游证明）。

平方应用（§2，依赖方向：应用消费通用核心，核心不反向依赖）：

* `BoundedMaskT2Three52`：层级 `α,β,γ ≤ 2` 的有界三素数 mask
  (T2)。`FiniteT2'`（a=b=c=2）只消费有界层级，故
  `finiteT2'_of_bounded52` 直接由既有纯层级桥 + 混合桥导出，
  不需要无界 `MaskT2Three`。
* `SquareCyclicT2Spec52 p q r`：**本批交出的最小真实签名**——
  只要求 `N = p²q²r²`、只要求 `A` 一侧、只要求三素数、层级
  ≤ 2 的有界 (T2)，输入为有限集铺砌对的群环等式
  `elem A * elem B = oneG`。它严格弱于 `UpstreamSpec52`
  （`spec52_of_upstreamSpec52` 已证该方向；反方向不声称）。
* `squareReverseSupply_of_spec52` / `square_reverse_of_spec52`：
  该最小签名 ⇒ `SquareBatch2D.SquareReverseSupply p q r` ⇒
  三平方反向（CRT 形），条件性明确写在签名里。
* `squareReverseSupply_of_upstreamSpec52` /
  `square_reverse_of_upstreamSpec52`：经最小签名链式导出，
  同样条件于 `hspec : UpstreamSpec52`。

## 供给残余（未证，不标反向顶层过 Lean）

`SquareCyclicT2Spec52`（等价地其上游 `UpstreamSpec52`）**仍为
精确签名、未真证**：它就是 CM (T2) 必要性在三平方情形的本体，
独立形式化是整篇量级（审计 §6：上游传递闭包 30 模块/4735 行
量级），本批不声称整篇替代已完成，也不重建旧平方 casework。
三平方顶层反向仍条件于该供给；纸稿前提原样，未加新素数/大小
限制（`p q r` 仅两两不同素数，无排序、无门槛，含 2）。
Terra A/B 独占块未碰。paper/Lean 编号：CM (T2) 必要性 =
`PolyT2Spec52`；三平方特化 = `SquareCyclicT2Spec52`；
既有供给 = `SquareBatch2D.SquareReverseSupply`（batch2D）；
适配器 = Batch40C；审计 = 51C。
-/

namespace PaqBRC.SquareBatch52C

open Polynomial Finset

/-! ## §1 通用核心（不引用三平方定义） -/

/-- 完整多项式 (T2)，陈述形式：任意非空有限素数族、正层级，
纯素数幂分圆因子整除 `P` ⇒ 乘积层级分圆因子整除 `P`。
对应 CM (T2) 必要性的多项式表述。 -/
abbrev PolyT2Spec52 (P : ℤ[X]) : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), S.Nonempty →
    (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
    (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ P) →
    cyclotomic (∏ q ∈ S, q ^ e q) ℤ ∣ P

/-- 群环元的典范 mask 多项式 `∑ x, C (f.coeff x) * X ^ x.val`，
陈述形式（我方术语，`.coeff` 版适配 4.35 API）。 -/
noncomputable def maskPolySpec52 {N : ℕ} [NeZero N]
    (f : AddMonoidAlgebra ℤ (ZMod N)) : ℤ[X] :=
  ∑ x : ZMod N, C (f.coeff x) * X ^ x.val

/-- 上游定理的黑盒规格（陈述级重述，非已证条目）：Boolean 群环
元乘积为常数 mask `SquareBatch40C.oneG`（逐系数 1）时，两因子
的典范 mask 多项式都满足完整 (T2)。许可/版本阻碍见文件头；
凡接受本规格为假设的结论一律标条件。 -/
abbrev UpstreamSpec52 : Prop :=
  ∀ {N : ℕ} [NeZero N] (A B : AddMonoidAlgebra ℤ (ZMod N)),
    (∀ x, A.coeff x = 0 ∨ A.coeff x = 1) →
    (∀ x, B.coeff x = 0 ∨ B.coeff x = 1) →
    A * B = SquareBatch40C.oneG →
    PolyT2Spec52 (maskPolySpec52 A) ∧ PolyT2Spec52 (maskPolySpec52 B)

/-- `elem A` 的系数是 Boolean 的（40C `coeff_elem` 的直接推论）。 -/
theorem elem_boolean52 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (x : G) :
    (SquareBatch40C.elem A).coeff x = 0
      ∨ (SquareBatch40C.elem A).coeff x = 1 := by
  have h := SquareBatch40C.coeff_elem A x
  unfold SquareBatch40C.intInd at h
  by_cases hx : x ∈ A <;> simp [hx] at h ⊢ <;> tauto

/-- Boolean 群环元等于其支持集的 `elem`：黑盒规格的输入可化回
有限集语言，独立证明只需处理有限集铺砌对。 -/
theorem eq_elem_filter_of_boolean52 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (A : AddMonoidAlgebra ℤ G)
    (hA : ∀ x, A.coeff x = 0 ∨ A.coeff x = 1) :
    A = SquareBatch40C.elem (Finset.univ.filter (fun x => A.coeff x = 1)) := by
  classical
  ext x
  rw [SquareBatch40C.coeff_elem]
  unfold SquareBatch40C.intInd
  by_cases hx : A.coeff x = 1
  · rw [if_pos (by simp [hx]), hx]
  · have h0 : A.coeff x = 0 := (hA x).resolve_right hx
    rw [if_neg (by simp [hx]), h0]

/-- 典范 mask 多项式在 `elem A` 上等于代表元 mask
`ReverseT2.mask A`（全群系数和 = 代表元集和）。 -/
theorem maskPolySpec_elem52 {N : ℕ} [NeZero N] (A : Finset (ZMod N)) :
    maskPolySpec52 (SquareBatch40C.elem A) = ReverseT2.mask A := by
  classical
  unfold maskPolySpec52 ReverseT2.mask
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun x _ hx => by
    have h := SquareBatch40C.coeff_elem A x
    unfold SquareBatch40C.intInd at h
    rw [if_neg hx] at h
    rw [h]
    simp)]
  apply Finset.sum_congr rfl
  intro x hx
  have h := SquareBatch40C.coeff_elem A x
  unfold SquareBatch40C.intInd at h
  rw [if_pos hx] at h
  rw [h]
  simp

/-- 纯素数幂分圆因子整除 mask ⇒ 素数整除基数（求值于 1：
`Φ_{p^α}(1) = p`，`mask A` 在 1 处为 `|A|`）。 -/
theorem prime_dvd_card52 {M p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    {A : Finset (ZMod M)}
    (h : cyclotomic (p ^ α) ℤ ∣ ReverseT2.mask A) : p ∣ A.card := by
  obtain ⟨f, hf⟩ := h
  have heval : (p : ℤ) ∣ (A.card : ℤ) := by
    refine ⟨f.eval 1, ?_⟩
    have h1 : (ReverseT2.mask A).eval 1 = A.card :=
      ReverseT2.mask_eval_one A
    rw [hf] at h1
    rw [eval_mul, ReverseT1.eval_one_cyclotomic_prime_pow' hp hα] at h1
    rw [← h1]
  exact Int.natCast_dvd_natCast.mp heval

/-- 三个两两不同素数的纯层级分圆因子同时整除 mask ⇒ 三素数
乘积整除基数（不同分圆因子互素，乘积整除 mask，再求值于 1）。
(T1) 计数与 CM 纸面论证共用的可复用块。 -/
theorem prod_prime_dvd_card52 {M p q r α β γ : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hγ : 1 ≤ γ)
    {A : Finset (ZMod M)}
    (h1 : cyclotomic (p ^ α) ℤ ∣ ReverseT2.mask A)
    (h2 : cyclotomic (q ^ β) ℤ ∣ ReverseT2.mask A)
    (h3 : cyclotomic (r ^ γ) ℤ ∣ ReverseT2.mask A) :
    p * q * r ∣ A.card := by
  have hcop_pq : IsRelPrime (cyclotomic (p ^ α) ℤ)
      (cyclotomic (q ^ β) ℤ) :=
    SupportTiling.cyclotomic_isRelPrime_int (pow_pos hp.pos α)
      (pow_pos hq.pos β)
      (ReverseT2.prime_pow_ne_prime_pow hp hq hpq hα)
  have hcop_pr : IsRelPrime (cyclotomic (p ^ α) ℤ)
      (cyclotomic (r ^ γ) ℤ) :=
    SupportTiling.cyclotomic_isRelPrime_int (pow_pos hp.pos α)
      (pow_pos hr.pos γ)
      (ReverseT2.prime_pow_ne_prime_pow hp hr hpr hα)
  have hcop_qr : IsRelPrime (cyclotomic (q ^ β) ℤ)
      (cyclotomic (r ^ γ) ℤ) :=
    SupportTiling.cyclotomic_isRelPrime_int (pow_pos hq.pos β)
      (pow_pos hr.pos γ)
      (ReverseT2.prime_pow_ne_prime_pow hq hr hqr hβ)
  have hprod : cyclotomic (p ^ α) ℤ * cyclotomic (q ^ β) ℤ
      * cyclotomic (r ^ γ) ℤ ∣ ReverseT2.mask A :=
    (hcop_pr.mul_left hcop_qr).mul_dvd
      (hcop_pq.mul_dvd h1 h2) h3
  obtain ⟨f, hf⟩ := hprod
  have heval : ((p * q * r : ℕ) : ℤ) ∣ (A.card : ℤ) := by
    refine ⟨f.eval 1, ?_⟩
    have h1' : (ReverseT2.mask A).eval 1 = A.card :=
      ReverseT2.mask_eval_one A
    rw [hf] at h1'
    rw [eval_mul, eval_mul, eval_mul,
      ReverseT1.eval_one_cyclotomic_prime_pow' hp hα,
      ReverseT1.eval_one_cyclotomic_prime_pow' hq hβ,
      ReverseT1.eval_one_cyclotomic_prime_pow' hr hγ] at h1'
    rw [← h1']
    push_cast
    ring
  exact Int.natCast_dvd_natCast.mp heval

/-- 铺砌对基数乘积等于群阶（和映射双射计数）。 -/
theorem card_mul_card_of_tilesPair52 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A B : Finset G}
    (h : ReverseV7.TilesPair A B) :
    A.card * B.card = Fintype.card G := by
  have hcard := Fintype.card_of_bijective h
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

/-- CM 纸面证明第一步（通用版）：非平凡单位根 `ζ`（`ζ^N = 1`、
`ζ ≠ 1`）处，铺砌对两因子的特征和乘积为零。经
`AddChar.zmodChar` 化为非平凡加性特征在全群求和为零。 -/
theorem char_sum_mul_eq_zero52 {N : ℕ} [NeZero N]
    {A B : Finset (ZMod N)} (h : ReverseV7.TilesPair A B)
    {ζ : ℂ} (hζ : ζ ^ N = 1) (hζ1 : ζ ≠ 1) :
    (∑ a ∈ A, ζ ^ a.val) * (∑ b ∈ B, ζ ^ b.val) = 0 := by
  classical
  set χ : AddChar (ZMod N) ℂ := AddChar.zmodChar N hζ with hχ
  have hN : 1 < N := by
    rcases Nat.lt_or_ge N 2 with hlt | hge
    · interval_cases N
      · exact absurd rfl (NeZero.ne 0)
      · rw [pow_one] at hζ
        exact absurd hζ hζ1
    · exact hge
  have hχ1 : χ ≠ 1 := by
    intro hχeq
    have h1 : χ 1 = 1 := by rw [hχeq]; rfl
    rw [hχ, AddChar.zmodChar_apply] at h1
    haveI : Fact (1 < N) := ⟨hN⟩
    rw [ZMod.val_one, pow_one] at h1
    exact hζ1 h1
  have hsum : ∀ S : Finset (ZMod N), ∑ a ∈ S, ζ ^ a.val = ∑ a ∈ S, χ a :=
    fun S => Finset.sum_congr rfl (fun a _ => by
      rw [hχ, AddChar.zmodChar_apply])
  rw [hsum A, hsum B, Finset.sum_mul_sum]
  have hbij : ∑ i ∈ A, ∑ j ∈ B, χ i * χ j = ∑ g : ZMod N, χ g := by
    rw [← Finset.sum_product']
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
      exact (AddChar.map_add_eq_mul χ p.1 p.2).symm
  rw [hbij]
  exact AddChar.sum_eq_zero_of_ne_one hχ1

/-- 析取形式：每个非平凡频率至少一侧特征和消失。 -/
theorem char_sum_eq_zero_or_eq_zero52 {N : ℕ} [NeZero N]
    {A B : Finset (ZMod N)} (h : ReverseV7.TilesPair A B)
    {ζ : ℂ} (hζ : ζ ^ N = 1) (hζ1 : ζ ≠ 1) :
    (∑ a ∈ A, ζ ^ a.val) = 0 ∨ (∑ b ∈ B, ζ ^ b.val) = 0 :=
  mul_eq_zero.mp (char_sum_mul_eq_zero52 h hζ hζ1)

/-- 完整多项式 (T2) 特化到三素数 mask 版 `ReverseT2.MaskT2Three`：
取正层级轴的子族，两两不同保证选中阶为 `p^α q^β r^γ`；
不需要层级界。51C 探针的我方自写适配（只用陈述）。 -/
theorem maskT2Three_of_polyT2Spec52 {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {M : ℕ} {A : Finset (ZMod M)}
    (h : PolyT2Spec52 (ReverseT2.mask A)) :
    ReverseT2.MaskT2Three p q r A := by
  intro α β γ hα hβ hγ hpos
  set e : ℕ → ℕ := fun s => if s = p then α else if s = q then β else γ
    with he
  have hep : e p = α := by simp [he]
  have heq : e q = β := by simp [he, hpq.symm]
  have her : e r = γ := by simp [he, hpr.symm, hqr.symm]
  set S : Finset ℕ := ({p, q, r} : Finset ℕ).filter (fun s => 0 < e s)
    with hS
  have hmem : ∀ s ∈ S, s = p ∨ s = q ∨ s = r := by
    intro s hs
    simp only [hS, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton] at hs
    tauto
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h1 : ¬ (0 < e p) := by
      intro hlt
      have hmem' : p ∈ S := by simp [hS, hlt]
      rw [hne] at hmem'
      simp at hmem'
    have h2 : ¬ (0 < e q) := by
      intro hlt
      have hmem' : q ∈ S := by simp [hS, hlt]
      rw [hne] at hmem'
      simp at hmem'
    have h3 : ¬ (0 < e r) := by
      intro hlt
      have hmem' : r ∈ S := by simp [hS, hlt]
      rw [hne] at hmem'
      simp at hmem'
    rw [hep] at h1; rw [heq] at h2; rw [her] at h3
    omega
  have hprime : ∀ s ∈ S, s.Prime := by
    intro s hs
    rcases hmem s hs with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hr
  have hpos' : ∀ s ∈ S, 0 < e s := by
    intro s hs
    simp only [hS, Finset.mem_filter] at hs
    exact hs.2
  have hdvd : ∀ s ∈ S, cyclotomic (s ^ e s) ℤ ∣ ReverseT2.mask A := by
    intro s hs
    rcases hmem s hs with rfl | rfl | rfl
    · rw [hep]
      rcases hα with h0 | h0
      · have := hpos' _ hs; rw [hep, h0] at this; omega
      · exact h0
    · rw [heq]
      rcases hβ with h0 | h0
      · have := hpos' _ hs; rw [heq, h0] at this; omega
      · exact h0
    · rw [her]
      rcases hγ with h0 | h0
      · have := hpos' _ hs; rw [her, h0] at this; omega
      · exact h0
  have hprod : (∏ s ∈ S, s ^ e s) = p ^ α * q ^ β * r ^ γ := by
    have hsub : S ⊆ ({p, q, r} : Finset ℕ) := Finset.filter_subset _ _
    rw [Finset.prod_subset hsub (fun s hs hsS => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      have hne : ¬ (0 < e s) := by
        intro hlt
        exact hsS (by simp [hS, hs, hlt])
      rcases hs with rfl | rfl | rfl <;> simp_all)]
    rw [Finset.prod_insert (by simp [hpq, hpr]),
      Finset.prod_insert (by simp [hqr]), Finset.prod_singleton,
      hep, heq, her]
    ring
  have hmain := h S e hSne hprime hpos' hdvd
  rwa [hprod] at hmain

/-! ## §2 平方应用：有界层级、最小签名与条件适配 -/

/-- 有界三素数 mask (T2)：层级 `α,β,γ ≤ 2`（三平方轴指数）。
`FiniteT2'`（a=b=c=2）只消费有界层级，故独立证明只需给出
这一有界版，不必先证无界 `MaskT2Three`。 -/
def BoundedMaskT2Three52 (p q r : ℕ) {M : ℕ}
    (A : Finset (ZMod M)) : Prop :=
  ∀ α β γ : ℕ, α ≤ 2 → β ≤ 2 → γ ≤ 2 →
    (α = 0 ∨ cyclotomic (p ^ α) ℤ ∣ ReverseT2.mask A) →
    (β = 0 ∨ cyclotomic (q ^ β) ℤ ∣ ReverseT2.mask A) →
    (γ = 0 ∨ cyclotomic (r ^ γ) ℤ ∣ ReverseT2.mask A) →
    0 < α + β + γ →
    cyclotomic (p ^ α * q ^ β * r ^ γ) ℤ ∣ ReverseT2.mask A

/-- 无界版蕴含有界版（平凡弱化，登记依赖方向）。 -/
theorem bounded_of_maskT2Three52 {p q r M : ℕ}
    {A : Finset (ZMod M)} (h : ReverseT2.MaskT2Three p q r A) :
    BoundedMaskT2Three52 p q r A :=
  fun α β γ _ _ _ hα hβ hγ hpos => h α β γ hα hβ hγ hpos

/-- 完整 (T2) 蕴含有界三素数版（经无界特化）。 -/
theorem bounded_of_polyT2Spec52 {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {M : ℕ} {A : Finset (ZMod M)}
    (h : PolyT2Spec52 (ReverseT2.mask A)) :
    BoundedMaskT2Three52 p q r A :=
  bounded_of_maskT2Three52
    (maskT2Three_of_polyT2Spec52 hp hq hr hpq hpr hqr h)

/-- 有界 mask (T2) ⇒ `FiniteT2'`（三平方 a=b=c=2）：复用既有
纯层级桥（第 2 条）与混合桥（第 3 条），与
`maskT2Three_cyclicRep_iff_finiteT2'` 的正向同路，但输入只需
有界层级——这是把供给压到最小签名的关键一步。 -/
theorem finiteT2'_of_bounded52 {p q r : ℕ} [NeZero p] [NeZero q]
    [NeZero r] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (SquareBranches.Sq p q r)}
    (_hTiles : CRTBox.Tiles X)
    (hB : BoundedMaskT2Three52 p q r
      (ReverseT2.cyclicRep hp hq hr hpq hpr hqr X)) :
    ReverseT2.FiniteT2' (a := 2) (b := 2) (c := 2) X := by
  intro α β γ hα hβ hγ hPureα hPureβ hPureγ hpos y hy1 hy2 hy3
  have hdvdα : α = 0 ∨ cyclotomic (p ^ α) ℤ
      ∣ ReverseT2.mask (ReverseT2.cyclicRep hp hq hr hpq hpr hqr X) := by
    rcases hPureα with rfl | hPure
    · exact Or.inl rfl
    · rcases Nat.eq_zero_or_pos α with rfl | hα1
      · exact Or.inl rfl
      · exact Or.inr
          ((ReverseT2.cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_fst
            hp hq hr hpq hpr hqr hα1 hα).mpr hPure)
  have hdvdβ : β = 0 ∨ cyclotomic (q ^ β) ℤ
      ∣ ReverseT2.mask (ReverseT2.cyclicRep hp hq hr hpq hpr hqr X) := by
    rcases hPureβ with rfl | hPure
    · exact Or.inl rfl
    · rcases Nat.eq_zero_or_pos β with rfl | hβ1
      · exact Or.inl rfl
      · exact Or.inr
          ((ReverseT2.cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_snd
            hp hq hr hpq hpr hqr hβ1 hβ).mpr hPure)
  have hdvdγ : γ = 0 ∨ cyclotomic (r ^ γ) ℤ
      ∣ ReverseT2.mask (ReverseT2.cyclicRep hp hq hr hpq hpr hqr X) := by
    rcases hPureγ with rfl | hPure
    · exact Or.inl rfl
    · rcases Nat.eq_zero_or_pos γ with rfl | hγ1
      · exact Or.inl rfl
      · exact Or.inr
          ((ReverseT2.cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_thd
            hp hq hr hpq hpr hqr hγ1 hγ).mpr hPure)
  have hdvd_mixed := hB α β γ hα hβ hγ hdvdα hdvdβ hdvdγ hpos
  exact (ReverseT2.cyclotomic_dvd_mask_cyclicRep_iff_forall_fourier
    hp hq hr hpq hpr hqr hα hβ hγ).mp hdvd_mixed y hy1 hy2 hy3

/-- **最小真实签名**（本批供给残余，精确表述、未真证）：只要求
`N = p²q²r²`、有限集铺砌对群环等式、`A` 一侧、三素数、层级
≤ 2 的有界 (T2)。独立形式化只需证这一条即可闭合三平方反向；
它不要求任意 `N`、任意素数族、任意层级或 `B` 一侧。 -/
abbrev SquareCyclicT2Spec52 (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] : Prop :=
  ∀ A B : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
    SquareBatch40C.elem A * SquareBatch40C.elem B
        = SquareBatch40C.oneG →
    BoundedMaskT2Three52 p q r A

/-- 最小签名 ⇒ 三平方反向供给（条件于 `hspec`，经 40C 适配 +
有界桥）。`hspec` 是显式假设，本定理不标无条件。 -/
theorem squareReverseSupply_of_spec52 {p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hspec : SquareCyclicT2Spec52 p q r) :
    SquareBatch2D.SquareReverseSupply p q r := by
  intro X _hX hTiles
  obtain ⟨B, _hpair, hmul, _hA, _hB⟩ :=
    SquareBatch40C.exists_cyclic_elem_mul_eq_oneG_of_crt_tiles
      hp hq hr hpq hpr hqr hTiles
  exact finiteT2'_of_bounded52 hp hq hr hpq hpr hqr hTiles
    (hspec _ B hmul)

/-- 最小签名 ⇒ 三平方反向（CRT 形，条件于 `hspec`）。 -/
theorem square_reverse_of_spec52 {p q r : ℕ} [NeZero p] [NeZero q]
    [NeZero r] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hspec : SquareCyclicT2Spec52 p q r)
    {X : Finset (SquareBranches.Sq p q r)} (hX : X.Nonempty)
    (hTiles : SquareMissing.TilesG X) :
    ∃ Y : Finset (SquareBranches.Sq p q r),
      Y.Nonempty ∧ IsSpectralPair X Y :=
  SquareBatch2D.square_reverse_of_supply hp hq hr hpq hpr hqr
    (squareReverseSupply_of_spec52 hp hq hr hpq hpr hqr hspec)
    hX hTiles

/-- 黑盒规格蕴含最小签名（弱化方向已证；反方向不声称）：
特化 `N = p²q²r²`、取 `A` 一侧、完整 (T2) 压到有界三素数版。 -/
theorem spec52_of_upstreamSpec52 {p q r : ℕ} [NeZero p] [NeZero q]
    [NeZero r] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hspec : UpstreamSpec52) : SquareCyclicT2Spec52 p q r := by
  intro A B hmul
  haveI : NeZero (p ^ 2 * q ^ 2 * r ^ 2) :=
    ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (NeZero.ne p))
      (pow_ne_zero 2 (NeZero.ne q))) (pow_ne_zero 2 (NeZero.ne r))⟩
  have hT2 := (hspec (SquareBatch40C.elem A) (SquareBatch40C.elem B)
    (elem_boolean52 A) (elem_boolean52 B) hmul).1
  rw [maskPolySpec_elem52] at hT2
  exact bounded_of_polyT2Spec52 hp hq hr hpq hpr hqr hT2

/-- 黑盒规格 ⇒ 三平方反向供给（经最小签名链式导出，
条件于 `hspec : UpstreamSpec52`，不标无条件反向）。 -/
theorem squareReverseSupply_of_upstreamSpec52 {p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hspec : UpstreamSpec52) :
    SquareBatch2D.SquareReverseSupply p q r :=
  squareReverseSupply_of_spec52 hp hq hr hpq hpr hqr
    (spec52_of_upstreamSpec52 hp hq hr hpq hpr hqr hspec)

/-- 黑盒规格 ⇒ 三平方反向（CRT 形，条件于 `hspec`）。 -/
theorem square_reverse_of_upstreamSpec52 {p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hspec : UpstreamSpec52)
    {X : Finset (SquareBranches.Sq p q r)} (hX : X.Nonempty)
    (hTiles : SquareMissing.TilesG X) :
    ∃ Y : Finset (SquareBranches.Sq p q r),
      Y.Nonempty ∧ IsSpectralPair X Y :=
  square_reverse_of_spec52 hp hq hr hpq hpr hqr
    (spec52_of_upstreamSpec52 hp hq hr hpq hpr hqr hspec)
    hX hTiles

/-! ## 真例（真调用通用核心，非抽象 fixture） -/

/-- 真例：`ZMod 6` 铺砌对 `{0,2,4} ⊕ {0,1}`（40C 真例）基数
乘积 `3 * 2 = 6`，且 `ζ = -1` 处特征和乘积为零
（`A` 侧和为 3、`B` 侧和为 0）。 -/
theorem example52 :
    ({0, 2, 4} : Finset (ZMod 6)).card
        * ({0, 1} : Finset (ZMod 6)).card = 6
      ∧ (∑ a ∈ ({0, 2, 4} : Finset (ZMod 6)), (-1 : ℂ) ^ a.val)
          * (∑ b ∈ ({0, 1} : Finset (ZMod 6)), (-1 : ℂ) ^ b.val)
        = 0 := by
  refine ⟨?_, char_sum_mul_eq_zero52 SquareBatch40C.example_tilesPair
    (by norm_num) (by norm_num)⟩
  have h := card_mul_card_of_tilesPair52
    SquareBatch40C.example_tilesPair
  rwa [ZMod.card 6] at h

#check @UpstreamSpec52
#check @SquareCyclicT2Spec52
#check @prime_dvd_card52
#check @prod_prime_dvd_card52
#check @char_sum_mul_eq_zero52
#check @finiteT2'_of_bounded52
#check @squareReverseSupply_of_spec52
#check @spec52_of_upstreamSpec52
#check @square_reverse_of_upstreamSpec52
#print axioms prime_dvd_card52
#print axioms prod_prime_dvd_card52
#print axioms card_mul_card_of_tilesPair52
#print axioms char_sum_mul_eq_zero52
#print axioms eq_elem_filter_of_boolean52
#print axioms maskT2Three_of_polyT2Spec52
#print axioms finiteT2'_of_bounded52
#print axioms squareReverseSupply_of_spec52
#print axioms spec52_of_upstreamSpec52
#print axioms square_reverse_of_upstreamSpec52
#print axioms example52

end PaqBRC.SquareBatch52C
