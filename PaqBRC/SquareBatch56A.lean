module

public import PaqBRC.SquareBatch55C
public import PaqBRC.SquareBatch55A

@[expose] public section

/-!
# 三平方 batch56 项 56A：Bell 六点共补集（§10.1–§10.4）

派单：batch56（对方 commit `c909df7`，基线 batch55 `445d836`）56A。
文献：Alexander Okezue Bell, *Spectral unions of intervals with few
rational relation tile the real line*, arXiv:2611.00307v1，§10.1–§10.4
（Lemma 10.3/10.4/10.6/10.8–10.10、Theorem 10.7/10.11/10.13/10.14/10.16、
Remark 10.15 的 N=36 例）。本文件独立形式化，不复制外部代码。

## 诚实边界（先行登记）

Bell §10 的上游承重输入是 Lemma 10.3 的六元消失多重集分类，
其证明引用 Poonen–Rubinstein 最小消失关系表（权重 ≤ 6 的最小
关系只有 R2、R3、R5、R7 与 (R5:R3)）。该分类不在 Mathlib、
也不在本工程既有模块中；Theorem 10.7（排除 kind (III)）、
Lemma 10.8–10.10 与 Theorem 10.11（二分：伙伴有周期 N/2 或
N/3）全部依赖它。**精确最小卡点**即 Lemma 10.3 本体：
六个单位根（阶整除 N）消失和必为三对对径点、两个三角形、
kind (6) 或 kind (III) 之一。本批不把该分类写成 axiom/未证
Prop 供应冒充已证；按派单 staged proof 的许可，下游做成
条件接收器：二分形状 + 一致纯阶标记（Thm 10.13 结论形）
⇒ 数字补集 B(α,β) 铺砌一切伙伴（Thm 10.14/Remark 10.15
的接收形），并真证周期形状的字符和因子分解（Thm 10.13
证明的两个 case 的方程骨架）与 N=36 双周期真例。
Odd23 基数 6 分支的无条件替换因此仍未闭合，残余
`{6, 3p, 6p}` 不变；`{3p,6p}` aperiodic 与 BinaryClose
`qr,2qr` 与本项无关、未动。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch56A

open Finset
open PaqBRC.SquareMissing

/-! ## §1 循环谱对接口与行消失（Bell Def 10.1 的行条件） -/

/-- 循环群字符核：`χ x y = ζ_N^{xy}`。 -/
noncomputable def cycChar {N : ℕ} [NeZero N] (x y : ZMod N) : ℂ :=
  ZMod.stdAddChar (x * y)

/-- 循环谱对：固定岸 `S`、伙伴 `A`，与工程 `IsSpectralTable`
同一形状（列正交）。 -/
abbrev IsCyclicSpectralPair {N : ℕ} [NeZero N]
    (S A : Finset (ZMod N)) : Prop :=
  IsSpectralTable cycChar S A

theorem star_cycChar_mul {N : ℕ} [NeZero N] (u v : ZMod N) :
    star (ZMod.stdAddChar u) * ZMod.stdAddChar v
      = ZMod.stdAddChar (v - u) := by
  have hnorm : star (ZMod.stdAddChar u) * ZMod.stdAddChar u = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    simp [ZMod.stdAddChar_apply, Circle.norm_coe]
  calc star (ZMod.stdAddChar u) * ZMod.stdAddChar v
      = star (ZMod.stdAddChar u) * ZMod.stdAddChar (u + (v - u)) := by
        rw [add_sub_cancel]
    _ = ZMod.stdAddChar (v - u) := by
        rw [AddChar.map_add_eq_mul, ← mul_assoc, hnorm, one_mul]

/-- **行消失**：固定岸字符和在伙伴非零差上消失
（Bell Def 10.1 行条件的一侧；对称侧 `μ̂_A(l) = 0 ∀ l ∈ L`
需转置论证，是上游的一部分，不在此冒充）。 -/
theorem shore_char_sum_eq_zero {N : ℕ} [NeZero N]
    {S A : Finset (ZMod N)} (hs : IsCyclicSpectralPair S A)
    {a a' : ZMod N} (haA : a ∈ A) (ha'A : a' ∈ A) (hne : a ≠ a') :
    ∑ s ∈ S, cycChar (a' - a) s = 0 := by
  have hg := hs.orthogonal a haA a' ha'A hne
  unfold Selector.gram at hg
  rw [← hg]
  apply Finset.sum_congr rfl
  intro s _
  unfold cycChar
  rw [star_cycChar_mul]
  congr 1
  ring

/-! ## §2 周期形状的字符和因子分解（Thm 10.13 两 case 骨架）

周期 N/3 的伙伴形如 `{0,d} + T₃`，周期 N/2 的形如
`{0,d₁,d₂} + T₂`（平移归一后）。下面两条是 Bell
Thm 10.13 证明中 `μ̂_A(l)` 因子分解的字面形式：
三角因子在 `3 ∤ l` 时消失、对径方程在 `l ∈ L₃` 时迫使
`ld = N/2`；对径因子在 `l` 奇时消失、等边方程在
`l ∈ L₂` 时迫使 `{ld₁, ld₂} = {N/3, 2N/3}`。
方程的求解（valuation 读数）依赖 `l, d` 的具体阶，
在此以精确方程形式登记，不冒充 valuation 结论。 -/

/-- 三角周期形状的字符和因子分解：
`A = D ∪ (D + t) ∪ (D + 2t)` 两两不交时
`μ̂_A(l) = μ̂_D(l) · (1 + ζ^{lt} + ζ^{2lt})`。 -/
theorem char_sum_triangle_period {N : ℕ} [NeZero N]
    {D : Finset (ZMod N)} {t l : ZMod N}
    (h1 : Disjoint D (D.image (· + t)))
    (h2 : Disjoint (D ∪ D.image (· + t)) (D.image (· + 2 * t))) :
    ∑ a ∈ D ∪ D.image (· + t) ∪ D.image (· + 2 * t), cycChar l a
      = (∑ d ∈ D, cycChar l d)
        * (1 + cycChar l t + cycChar l (2 * t)) := by
  have hshift : ∀ c : ZMod N,
      ∑ a ∈ D.image (· + c), cycChar l a
        = (∑ d ∈ D, cycChar l d) * cycChar l c := by
    intro c
    rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h),
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    unfold cycChar
    rw [mul_add, AddChar.map_add_eq_mul]
  rw [Finset.sum_union h2, Finset.sum_union h1, hshift t, hshift (2 * t)]
  ring

/-- 对径周期形状的字符和因子分解：
`A = D ∪ (D + t)` 不交时
`μ̂_A(l) = μ̂_D(l) · (1 + ζ^{lt})`。 -/
theorem char_sum_antipodal_period {N : ℕ} [NeZero N]
    {D : Finset (ZMod N)} {t l : ZMod N}
    (h1 : Disjoint D (D.image (· + t))) :
    ∑ a ∈ D ∪ D.image (· + t), cycChar l a
      = (∑ d ∈ D, cycChar l d) * (1 + cycChar l t) := by
  have hshift : ∑ a ∈ D.image (· + t), cycChar l a
      = (∑ d ∈ D, cycChar l d) * cycChar l t := by
    rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h),
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    unfold cycChar
    rw [mul_add, AddChar.map_add_eq_mul]
  rw [Finset.sum_union h1, hshift]
  ring

/-- 对径方程：`1 + ζ^u = 0` 且 `u` 的阶整除 2 的幂时
`ζ^u = -1`（字面形式；valuation 读数 `v₂(d) = j-1`
是 Thm 10.13 中由 `u = ld` 的阶读出的，不在此冒充）。 -/
theorem cycChar_eq_neg_one_of_add_eq_zero {N : ℕ} [NeZero N]
    {l t : ZMod N} (h : 1 + cycChar l t = 0) :
    cycChar l t = -1 := by
  have := congrArg (· - 1) h
  simpa using this

/-! ## §3 条件接收器：二分形状 + 一致标记 ⇒ 共补集

Thm 10.14 的补集 `B(α,β)` 只依赖一致纯阶 `(2^α, 3^β)`。
接收器以打包证书（53C）为消费端：候选补集 `C'` 若满足
证书条件（基数乘积 + `Ŝ` 在 `C'-C'` 非零元上非零），
则同一 `C'` 铺砌一切伙伴——这正是 Thm 10.13 一致标记
喂给 Thm 10.14 后需要核销的全部内容；标记一致性本身
（Thm 10.13）与二分（Thm 10.11）是上游卡点，见文件头。 -/

/-- **六点条件接收器（Red 形）**：固定六点岸 `S ⊆ Red 2 3 p`
若有打包证书（Bell `B(α,β)` 的候选形），则同一补集铺砌
一切真伙伴。证书存在性 = Thm 10.13/10.14 上游，未证。 -/
theorem exists_common_six_of_certificate {p : ℕ} [NeZero p]
    {S : Finset (Red 2 3 p)} (_hS : S.card = 6)
    (hcert : SquareBatch53C.HasPackingCertificate53 S) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C' :=
  SquareBatch53C.exists_common_of_certificate hcert

/-- **Odd23 基数 6 条件核销**：与 55A 残余缩减合并的接收形——
基数 6 岸有证书时，Odd23 残余由 `{6,3p,6p}` 缩到
`{3p,6p}`（其余基数走 55A）。证书存在性仍是上游卡点，
不标无条件。 -/
theorem exists_common_odd23_of_card_ne_3p_6p_of_certificate
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (hres : S.card ≠ 3 * p ∧ S.card ≠ 6 * p)
    (hcert6 : S.card = 6 →
      SquareBatch53C.HasPackingCertificate53 S) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C' := by
  by_cases h6 : S.card = 6
  · exact exists_common_six_of_certificate h6 (hcert6 h6)
  · exact SquareBatch55A.exists_common_odd23_of_card_not_residual55
      hp hp2 hp3 hS ⟨h6, hres.1, hres.2⟩

/-! ## §4 N=36 双周期真例（Bell Remark 10.15）

`S' = {0,1,8,9,17,28} ⊆ Z₃₆` primitive，两种周期伙伴
同时出现：周期 12（N/3）的 `{0,2}+{0,12,24}` 与周期 18
（N/2）的 `{0,3,6}+{0,18}`，同一补集
`B(2,2) = {0,1,9,20,28,29}` 铺砌两者。谱性经字符和
因子分解真证（不是抽象 fixture）：A₁ 和
`(1+u²)(1+u¹²+u²⁴)`，A₂ 和 `(1+u¹⁸)(1+u³+u⁶)`，
`u = ζ₃₆^l`，`l` 跑遍 `S'-S'` 非零差。 -/

def S36 : Finset (ZMod 36) := {0, 1, 8, 9, 17, 28}
def A36₁ : Finset (ZMod 36) := {0, 2, 12, 14, 24, 26}
def A36₂ : Finset (ZMod 36) := {0, 3, 6, 18, 21, 24}
def C36 : Finset (ZMod 36) := {0, 1, 9, 20, 28, 29}

theorem card_S36 : S36.card = 6 := by decide
theorem card_A36₁ : A36₁.card = 6 := by decide
theorem card_A36₂ : A36₂.card = 6 := by decide
theorem card_C36 : C36.card = 6 := by decide

/-- `S36` primitive：差 `1 - 0 = 1` 生成 `Z₃₆`。 -/
theorem primitive_S36 : SquareBatch55C.IsPrimitive55 S36 := by
  rw [SquareBatch55C.IsPrimitive55, AddSubgroup.eq_top_iff']
  intro h
  have h1 : (1 : ZMod 36) ∈ AddSubgroup.closure
      {d | ∃ x ∈ S36, ∃ y ∈ S36, x - y = d} :=
    AddSubgroup.subset_closure ⟨1, by decide, 0, by decide, by decide⟩
  have : h = (h.val : ℤ) • (1 : ZMod 36) := by
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one]
  rw [this]
  exact AddSubgroup.zsmul_mem _ h1 _

/-- A₁ 有周期 12 = N/3。 -/
theorem period_A36₁ : ∀ a : ZMod 36, a ∈ A36₁ ↔ a + 12 ∈ A36₁ := by
  decide

/-- A₂ 有周期 18 = N/2。 -/
theorem period_A36₂ : ∀ a : ZMod 36, a ∈ A36₂ ↔ a + 18 ∈ A36₂ := by
  decide

private lemma chi_mul_nat36 (l : ZMod 36) (n : ℕ) :
    ZMod.stdAddChar (l * (n : ZMod 36)) = (ZMod.stdAddChar l) ^ n := by
  rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

private lemma chi_ne_one36 {x : ZMod 36} (hx : x ≠ 0) :
    ZMod.stdAddChar x ≠ 1 := by
  intro h
  apply hx
  apply ZMod.injective_stdAddChar
  rw [h]
  simp

private lemma chi18_36 : ZMod.stdAddChar (18 : ZMod 36) = -1 := by
  have h2 : (ZMod.stdAddChar (18 : ZMod 36)) ^ 2 = 1 := by
    rw [← chi_mul_nat36,
      show (18 : ZMod 36) * ((2 : ℕ) : ZMod 36) = 0 by decide]
    simp
  rcases sq_eq_one_iff.mp h2 with h | h
  · exact absurd h (chi_ne_one36 (by decide))
  · exact h

private lemma one_add_add_sq36 {w : ℂ} (h3 : w ^ 3 = 1) (h1 : w ≠ 1) :
    1 + w + w ^ 2 = 0 := by
  have h : (w - 1) * (1 + w + w ^ 2) = 0 := by
    have he : (w - 1) * (1 + w + w ^ 2) = w ^ 3 - 1 := by ring
    rw [he, h3, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) h1
  · exact h

private lemma one_add_chi_sq_eq_zero36 {l : ZMod 36} (h : l * 2 = 18) :
    1 + (ZMod.stdAddChar l) ^ 2 = 0 := by
  have hχ : (ZMod.stdAddChar l) ^ 2 = -1 := by
    rw [← chi_mul_nat36]
    have h' : l * ((2 : ℕ) : ZMod 36) = 18 := by simpa using h
    rw [h']
    exact chi18_36
  rw [hχ]
  norm_num

private lemma one_add_chi_pow18_eq_zero36 {l : ZMod 36}
    (h : l * 18 = 18) :
    1 + (ZMod.stdAddChar l) ^ 18 = 0 := by
  have hχ : (ZMod.stdAddChar l) ^ 18 = -1 := by
    rw [← chi_mul_nat36]
    have h' : l * ((18 : ℕ) : ZMod 36) = 18 := by simpa using h
    rw [h']
    exact chi18_36
  rw [hχ]
  norm_num

private lemma one_add_chi_pow12_24_36 {l : ZMod 36}
    (h36 : l * 36 = 0) (hne : l * 12 ≠ 0) :
    1 + (ZMod.stdAddChar l) ^ 12
      + (ZMod.stdAddChar l) ^ 24 = 0 := by
  have h24 : (ZMod.stdAddChar l) ^ 24
      = ((ZMod.stdAddChar l) ^ 12) ^ 2 := by ring
  rw [h24]
  apply one_add_add_sq36
  · rw [← pow_mul]
    show (ZMod.stdAddChar l) ^ 36 = 1
    rw [← chi_mul_nat36]
    have h' : l * ((36 : ℕ) : ZMod 36) = 0 := by simpa using h36
    rw [h']
    simp
  · rw [← chi_mul_nat36]
    apply chi_ne_one36
    simpa using hne

private lemma one_add_chi_pow3_6_36 {l : ZMod 36}
    (h9 : l * 9 = 0) (hne : l * 3 ≠ 0) :
    1 + (ZMod.stdAddChar l) ^ 3 + (ZMod.stdAddChar l) ^ 6 = 0 := by
  have h6 : (ZMod.stdAddChar l) ^ 6
      = ((ZMod.stdAddChar l) ^ 3) ^ 2 := by ring
  rw [h6]
  apply one_add_add_sq36
  · rw [← pow_mul]
    show (ZMod.stdAddChar l) ^ 9 = 1
    rw [← chi_mul_nat36]
    have h' : l * ((9 : ℕ) : ZMod 36) = 0 := by simpa using h9
    rw [h']
    simp
  · rw [← chi_mul_nat36]
    apply chi_ne_one36
    simpa using hne

private lemma sum_A36₁_factor (l : ZMod 36) :
    ∑ a ∈ A36₁, ZMod.stdAddChar (l * a) =
      (1 + (ZMod.stdAddChar l) ^ 2) *
        (1 + (ZMod.stdAddChar l) ^ 12
          + (ZMod.stdAddChar l) ^ 24) := by
  simp only [A36₁,
    Finset.sum_insert (by decide :
      (0 : ZMod 36) ∉ ({2, 12, 14, 24, 26} : Finset (ZMod 36))),
    Finset.sum_insert (by decide :
      (2 : ZMod 36) ∉ ({12, 14, 24, 26} : Finset (ZMod 36))),
    Finset.sum_insert (by decide :
      (12 : ZMod 36) ∉ ({14, 24, 26} : Finset (ZMod 36))),
    Finset.sum_insert (by decide :
      (14 : ZMod 36) ∉ ({24, 26} : Finset (ZMod 36))),
    Finset.sum_insert (by decide :
      (24 : ZMod 36) ∉ ({26} : Finset (ZMod 36))),
    Finset.sum_singleton]
  rw [show ZMod.stdAddChar (l * 0) = 1 by simp,
    show ZMod.stdAddChar (l * 2) = (ZMod.stdAddChar l) ^ 2 by
      simpa using chi_mul_nat36 l 2,
    show ZMod.stdAddChar (l * 12) = (ZMod.stdAddChar l) ^ 12 by
      simpa using chi_mul_nat36 l 12,
    show ZMod.stdAddChar (l * 14) = (ZMod.stdAddChar l) ^ 14 by
      simpa using chi_mul_nat36 l 14,
    show ZMod.stdAddChar (l * 24) = (ZMod.stdAddChar l) ^ 24 by
      simpa using chi_mul_nat36 l 24,
    show ZMod.stdAddChar (l * 26) = (ZMod.stdAddChar l) ^ 26 by
      simpa using chi_mul_nat36 l 26]
  ring

private lemma sum_A36₂_factor (l : ZMod 36) :
    ∑ a ∈ A36₂, ZMod.stdAddChar (l * a) =
      (1 + (ZMod.stdAddChar l) ^ 18) *
        (1 + (ZMod.stdAddChar l) ^ 3
          + (ZMod.stdAddChar l) ^ 6) := by
  simp only [A36₂,
    Finset.sum_insert (by decide :
      (0 : ZMod 36) ∉ ({3, 6, 18, 21, 24} : Finset (ZMod 36))),
    Finset.sum_insert (by decide :
      (3 : ZMod 36) ∉ ({6, 18, 21, 24} : Finset (ZMod 36))),
    Finset.sum_insert (by decide :
      (6 : ZMod 36) ∉ ({18, 21, 24} : Finset (ZMod 36))),
    Finset.sum_insert (by decide :
      (18 : ZMod 36) ∉ ({21, 24} : Finset (ZMod 36))),
    Finset.sum_insert (by decide :
      (21 : ZMod 36) ∉ ({24} : Finset (ZMod 36))),
    Finset.sum_singleton]
  rw [show ZMod.stdAddChar (l * 0) = 1 by simp,
    show ZMod.stdAddChar (l * 3) = (ZMod.stdAddChar l) ^ 3 by
      simpa using chi_mul_nat36 l 3,
    show ZMod.stdAddChar (l * 6) = (ZMod.stdAddChar l) ^ 6 by
      simpa using chi_mul_nat36 l 6,
    show ZMod.stdAddChar (l * 18) = (ZMod.stdAddChar l) ^ 18 by
      simpa using chi_mul_nat36 l 18,
    show ZMod.stdAddChar (l * 21) = (ZMod.stdAddChar l) ^ 21 by
      simpa using chi_mul_nat36 l 21,
    show ZMod.stdAddChar (l * 24) = (ZMod.stdAddChar l) ^ 24 by
      simpa using chi_mul_nat36 l 24]
  ring

private lemma mem_diff36 {x y : ZMod 36} (hx : x ∈ S36) (hy : y ∈ S36) :
    x - y ∈ ({0, 1, 7, 8, 9, 11, 16, 17, 19, 20, 25, 27, 28, 29, 35} :
      Finset (ZMod 36)) := by
  simp only [S36, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 0 in
theorem char_sum_A36₁ {x y : ZMod 36}
    (hx : x ∈ S36) (hy : y ∈ S36) (hxy : x ≠ y) :
    ∑ a ∈ A36₁, ZMod.stdAddChar ((x - y) * a) = 0 := by
  have hdiff := mem_diff36 hx hy
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiff
  rcases hdiff with h | h | h | h | h | h | h | h | h | h | h | h
    | h | h | h
  · exact (hne h).elim
  all_goals
    rw [h, sum_A36₁_factor, mul_eq_zero]
    first
      | (left; apply one_add_chi_sq_eq_zero36; decide)
      | (right; (refine one_add_chi_pow12_24_36 ?_ ?_ <;> decide))

set_option maxHeartbeats 0 in
theorem char_sum_A36₂ {x y : ZMod 36}
    (hx : x ∈ S36) (hy : y ∈ S36) (hxy : x ≠ y) :
    ∑ a ∈ A36₂, ZMod.stdAddChar ((x - y) * a) = 0 := by
  have hdiff := mem_diff36 hx hy
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiff
  rcases hdiff with h | h | h | h | h | h | h | h | h | h | h | h
    | h | h | h
  · exact (hne h).elim
  all_goals
    rw [h, sum_A36₂_factor, mul_eq_zero]
    first
      | (left; apply one_add_chi_pow18_eq_zero36; decide)
      | (right; (refine one_add_chi_pow3_6_36 ?_ ?_ <;> decide))

/-- A₁ 是 `S36` 的真谱伙伴（周期 N/3 形）。 -/
theorem spectral_A36₁ : IsCyclicSpectralPair A36₁ S36 := by
  refine ⟨by rw [card_A36₁, card_S36], fun x hx y hy hxy => ?_⟩
  unfold Selector.gram
  have h := char_sum_A36₁ hy hx (Ne.symm hxy)
  rw [← h]
  apply Finset.sum_congr rfl
  intro a _
  unfold cycChar
  rw [star_cycChar_mul]
  congr 1
  ring

/-- A₂ 是 `S36` 的真谱伙伴（周期 N/2 形）。 -/
theorem spectral_A36₂ : IsCyclicSpectralPair A36₂ S36 := by
  refine ⟨by rw [card_A36₂, card_S36], fun x hx y hy hxy => ?_⟩
  unfold Selector.gram
  have h := char_sum_A36₂ hy hx (Ne.symm hxy)
  rw [← h]
  apply Finset.sum_congr rfl
  intro a _
  unfold cycChar
  rw [star_cycChar_mul]
  congr 1
  ring

set_option maxHeartbeats 0 in
theorem tiles_A36₁ : TilesWith A36₁ ↑C36 := by
  apply SquareBatch13C.tilesWith_of_injective_card
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ ⟨⟨a', ha'⟩, ⟨c', hc'⟩⟩ h
    simp only [A36₁, C36, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at ha ha' hc hc'
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (simp at h; exact absurd h (by decide))
  · simp only [A36₁, C36, Nat.card_eq_fintype_card, Fintype.card_coe,
      Set.toFinset_card]; decide

set_option maxHeartbeats 0 in
theorem tiles_A36₂ : TilesWith A36₂ ↑C36 := by
  apply SquareBatch13C.tilesWith_of_injective_card
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ ⟨⟨a', ha'⟩, ⟨c', hc'⟩⟩ h
    simp only [A36₂, C36, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at ha ha' hc hc'
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (simp at h; exact absurd h (by decide))
  · simp only [A36₂, C36, Nat.card_eq_fintype_card, Fintype.card_coe,
      Set.toFinset_card]; decide

/-- **N=36 双周期汇总真例**：primitive 六点岸、两种周期
伙伴同现、同一补集 `C36` 铺砌两者。 -/
theorem example36_both_periods :
    S36.card = 6 ∧ SquareBatch55C.IsPrimitive55 S36 ∧
    IsCyclicSpectralPair A36₁ S36 ∧
    IsCyclicSpectralPair A36₂ S36 ∧
    (∀ a : ZMod 36, a ∈ A36₁ ↔ a + 12 ∈ A36₁) ∧
    (∀ a : ZMod 36, a ∈ A36₂ ↔ a + 18 ∈ A36₂) ∧
    TilesWith A36₁ ↑C36 ∧ TilesWith A36₂ ↑C36 :=
  ⟨card_S36, primitive_S36, spectral_A36₁, spectral_A36₂,
    period_A36₁, period_A36₂, tiles_A36₁, tiles_A36₂⟩

/-! ## 验收登记

* 已真证：循环行消失、三角/对径周期形状字符和因子分解、
  条件接收器（证书 ⇒ 共补集；Odd23 基数 6 条件核销）、
  N=36 双周期真例（primitive、两伙伴谱性、同一补集铺砌）。
* 未证（最小卡点）：Bell Lemma 10.3 六元消失分类
  （Poonen–Rubinstein 最小关系表），及其下游 Thm 10.7
  排除 kind (III)、Lemma 10.8–10.10、Thm 10.11 二分、
  Thm 10.13 一致纯阶、Thm 10.14 补集证书存在性。
  故 primitive 六点共补集本体与 Odd23 基数 6 无条件
  替换仍未闭合；残余 `{6,3p,6p}` 不变。
* 顶层双向仍条件，不标过 Lean。
-/

#check @shore_char_sum_eq_zero
#check @char_sum_triangle_period
#check @char_sum_antipodal_period
#check @exists_common_six_of_certificate
#check @exists_common_odd23_of_card_ne_3p_6p_of_certificate
#check @example36_both_periods
#print axioms shore_char_sum_eq_zero
#print axioms char_sum_triangle_period
#print axioms char_sum_antipodal_period
#print axioms exists_common_six_of_certificate
#print axioms exists_common_odd23_of_card_ne_3p_6p_of_certificate
#print axioms example36_both_periods

end PaqBRC.SquareBatch56A
