module

public import PaqBRC.SquareBatch56A

@[expose] public section

/-!
# 三平方 batch58 项 58A 子路2：周期形状 ⇒ 共补集的加强接收器

派单：batch58 58A 子路2。基线消费：56A
（`char_sum_triangle_period` / `char_sum_antipodal_period` /
`exists_common_six_of_certificate` /
`exists_common_odd23_of_card_ne_3p_6p_of_certificate` /
N=36 双周期真例）、53C `PackingCertificate53` /
`HasPackingCertificate53` / `tilesWith_of_certificate`、
55A `cube_rigidity`。57A `six_classification` 已把六元消失
分类闭合（Bell Lemma 10.3 本体），但其下游 Thm 10.7 排除、
Thm 10.11 伙伴周期二分、Thm 10.13 一致纯阶标记、
Thm 10.14 补集 `B(α,β)` 证书存在性仍未证——本文件不冒充
其中任何一条，只把「周期形状」这一段做成精确真证的接收器。

## 本文件真证内容

1. **周期形状分类**（`ZMod N` 内，§1）：六点集（一般地
   `|A| = 3k`）有周期 `t`（`t+t+t = 0`、`t ≠ 0`）⇒
   `A = D ∪ (D+t) ∪ (D+2t)`，`|D| = k`，三块两两不交；
   `|A| = 2k` 有周期 `t`（`t+t = 0`、`t ≠ 0`）⇒
   `A = D ∪ (D+t)`，`|D| = k`，两块不交。横截集 `D` 取
   每条 `+t` 轨道中 `val` 极小元，真构造、非选择公理存在性
   冒充。六点特例：三角周期 `|D| = 2`、对径周期 `|D| = 3`。
2. **纯阶标记读数**（§2）：三角周期伙伴 `A = D∪(D+t)∪(D+2t)`
   在固定岸差 `l` 处字符和为零时，精确二分
   `∑_{d∈D} χ_l(d) = 0 ∨ 1 + ζ + ζ² = 0`（`ζ = χ_l(t)`，
   56A 因子分解的 `mul_eq_zero` 读数，做成 iff）；标记不在
   原始三次根方向（`1+ζ+ζ² ≠ 0`）时基底和为零，`|D| = 2`
   时即对径方程 `χ_l(d₂) = -χ_l(d₁)`、等价
   `χ_l(d₂-d₁) = -1`。当 `t+t+t = 0` 时 `ζ³ = 1`，故
   `1+ζ+ζ² ≠ 0 ↔ ζ = 1`（标记方向的纯阶刻画：非原始方向
   恰为 `l` 湮灭 `t`）。对径周期伙伴 `A = D∪(D+t)` 同理：
   二分 `∑_{d∈D} χ_l(d) = 0 ∨ 1 + ζ = 0`；`ζ ≠ -1` 时
   基底和为零，`|D| = 3` 时由 55A `cube_rigidity` 得三值
   恰为陪集 `u, αu, α²u`（`α²+α+1 = 0`）且两两不同；
   `t+t = 0` 时 `1+ζ ≠ 0 ↔ ζ = 1`。
3. **一致标记 ⇒ 证书的接收器加强**（§3）：候选补集以显式
   有限集 `C'` 给出且满足 53C `PackingCertificate53 S C'`
   时，**该 `C'` 本身**铺砌一切真伙伴（不只是存在某个
   共补集）；Odd23 `|S| = 6` 分支以显式证书形消费 56A
   接收器闭合（`{3p,6p}` 仍走 55A 非残余核销）。
4. **N=36 双周期真例消费**（§4）：`A36₁`（周期 12）与
   `A36₂`（周期 18）分别套 §1 分类得基底基数 2 / 3 的
   周期形状；显式基底 `{0,2}` / `{0,3,6}` 形状等式；
   `l = 1` 处两伙伴字符和为零且都落在周期因子方向
   （三角因子 / 对径因子为零）而基底和非零——标记读数
   的真例；同一补集 `C36` 铺砌两伙伴（56A）汇总。
   `C36` 的 Red 坐标对应需 `Red 2 3 p` 中 `4·9·p = 36`，
   即 `p = 1` 退化，故按派单备选走 N=36 真例消费，
   不做退化 Red 对应。

## 残余登记（未证，不冒充）

* Bell Thm 10.7（排除 exotic/kind (III)）、Lemma 10.8–10.10、
  Thm 10.11（伙伴必有周期 `N/2` 或 `N/3` 的二分）、
  Thm 10.13（一切伙伴一致纯阶标记）、Thm 10.14
  （`B(α,β)` 证书存在性）仍未证；本文件的周期形状与
  标记读数是这些定理证明内部的方程骨架，证书存在性
  仍是上游卡点。primitive 六点共补集本体与 Odd23
  基数 6 无条件替换仍未闭合，残余 `{6,3p,6p}` 不变；
  `{3p,6p}` aperiodic 与 BinaryClose `qr,2qr` 未动。
* 顶层双向仍条件，不标过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch58A2

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch56A

/-! ## §0 `cycChar` 基本事实 -/

theorem cycChar_norm {N : ℕ} [NeZero N] (l a : ZMod N) :
    ‖cycChar l a‖ = 1 := by
  unfold cycChar
  simp [ZMod.stdAddChar_apply, Circle.norm_coe]

theorem cycChar_ne_zero {N : ℕ} [NeZero N] (l a : ZMod N) :
    cycChar l a ≠ 0 := by
  intro h
  have hnorm := cycChar_norm l a
  rw [h] at hnorm
  simp at hnorm

/-- `χ_l(a + t) = χ_l(a) · χ_l(t)`。 -/
theorem cycChar_add_right {N : ℕ} [NeZero N] (l a t : ZMod N) :
    cycChar l (a + t) = cycChar l a * cycChar l t := by
  unfold cycChar
  rw [mul_add, AddChar.map_add_eq_mul]

/-- `χ_l(2t) = χ_l(t)²`。 -/
theorem cycChar_two_mul {N : ℕ} [NeZero N] (l t : ZMod N) :
    cycChar l (2 * t) = (cycChar l t) ^ 2 := by
  rw [show (2 : ZMod N) * t = t + t by ring, cycChar_add_right, pow_two]

/-- `(χ_l t)ⁿ = χ_l(n • t)`。 -/
theorem cycChar_pow {N : ℕ} [NeZero N] (l t : ZMod N) (n : ℕ) :
    (cycChar l t) ^ n = cycChar l (n • t) := by
  unfold cycChar
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  rw [nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-! ## §1 周期形状分类（`ZMod N` 内真证）

横截集取每条 `+t` 轨道的 `val` 极小元。轨道三元
`{a, a+t, a+2t}`（`t+t+t = 0`、`t ≠ 0`）两两不同，
极小元唯一；`A` 周期不变 ⇒ `A` 是极小元集 `D` 的
三块平移并，基数计数给 `|D|`。对径情形同理。 -/

/-- 三角轨道极小元谓词：`a` 是 `{a, a+t, a+2t}` 中
`val` 极小者。 -/
def IsMin3 {N : ℕ} (t a : ZMod N) : Prop :=
  a.val ≤ (a + t).val ∧ a.val ≤ (a + 2 * t).val

instance {N : ℕ} (t : ZMod N) : DecidablePred (IsMin3 t) :=
  fun a => inferInstanceAs (Decidable (_ ∧ _))

/-- 对径轨道极小元谓词。 -/
def IsMin2 {N : ℕ} (t a : ZMod N) : Prop :=
  a.val ≤ (a + t).val

instance {N : ℕ} (t : ZMod N) : DecidablePred (IsMin2 t) :=
  fun a => inferInstanceAs (Decidable (_ ≤ _))

private lemma val_inj58 {N : ℕ} [NeZero N] {a b : ZMod N}
    (h : a.val = b.val) : a = b := by
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h]

/-- **三角周期形状分类**：`|A| = 3k`、`A` 有周期 `t`
（`t+t+t = 0`、`t ≠ 0`）⇒ `A = D ∪ (D+t) ∪ (D+2t)`，
`|D| = k`，三块两两不交（不交性恰为 56A
`char_sum_triangle_period` 的假设形）。 -/
theorem exists_triangle_period_shape {N : ℕ} [NeZero N]
    {A : Finset (ZMod N)} {t : ZMod N} {k : ℕ}
    (hA : A.card = 3 * k)
    (h3 : t + t + t = 0) (ht : t ≠ 0)
    (hper : ∀ a : ZMod N, a ∈ A ↔ a + t ∈ A) :
    ∃ D : Finset (ZMod N), D.card = k ∧
      A = D ∪ D.image (· + t) ∪ D.image (· + 2 * t) ∧
      Disjoint D (D.image (· + t)) ∧
      Disjoint (D ∪ D.image (· + t)) (D.image (· + 2 * t)) := by
  -- 移位恒等式
  have h2t : (2 : ZMod N) * t = t + t := by ring
  have hshift3 : ∀ a : ZMod N, a + t + t + t = a := by
    intro a
    have : a + t + t + t = a + (t + t + t) := by ring
    rw [this, h3, add_zero]
  have h2t_ne : t + t ≠ 0 := by
    intro h
    apply ht
    have := hshift3 0
    simp only [zero_add] at this
    rw [show t + t + t = (t + t) + t by ring, h, zero_add] at this
    exact this
  -- 周期迭代
  have hper2 : ∀ a : ZMod N, a ∈ A ↔ a + 2 * t ∈ A := by
    intro a
    rw [h2t, ← add_assoc]
    exact (hper a).trans (hper (a + t))
  -- 每条轨道有极小元，且原点是极小元的移位
  have hexmin : ∀ a : ZMod N, ∃ m : ZMod N, IsMin3 t m ∧
      (m = a ∨ m = a + t ∨ m = a + 2 * t) ∧
      (a = m ∨ a = m + t ∨ a = m + 2 * t) := by
    intro a
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image
      ({a, a + t, a + 2 * t} : Finset (ZMod N)) ZMod.val
      ⟨a, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : ∀ b ∈ ({a, a + t, a + 2 * t} : Finset (ZMod N)),
        m.val ≤ b.val := hmin
    have hle_a : m.val ≤ a.val := hle a (by simp)
    have hle_at : m.val ≤ (a + t).val := hle (a + t) (by simp)
    have hle_a2t : m.val ≤ (a + 2 * t).val := hle (a + 2 * t) (by simp)
    rcases hm with rfl | rfl | rfl
    · exact ⟨m, ⟨hle_at, hle_a2t⟩, Or.inl rfl, Or.inl rfl⟩
    · refine ⟨a + t, ⟨?_, ?_⟩, Or.inr (Or.inl rfl),
        Or.inr (Or.inr ?_)⟩
      · have e : a + t + t = a + 2 * t := by rw [h2t]; ring
        rw [e]; exact hle_a2t
      · have e : a + t + 2 * t = a := by
          rw [h2t]; have := hshift3 a; linear_combination this
        rw [e]; exact hle_a
      · have e : a + t + 2 * t = a := by
          rw [h2t]; have := hshift3 a; linear_combination this
        rw [e]
    · refine ⟨a + 2 * t, ⟨?_, ?_⟩, Or.inr (Or.inr rfl),
        Or.inr (Or.inl ?_)⟩
      · have e : a + 2 * t + t = a := by
          rw [h2t]; have := hshift3 a; linear_combination this
        rw [e]; exact hle_a
      · have e : a + 2 * t + 2 * t = a + t := by
          rw [h2t]; have := hshift3 a; linear_combination this
        rw [e]; exact hle_at
      · have e : a + 2 * t + t = a := by
          rw [h2t]; have := hshift3 a; linear_combination this
        rw [e]
  -- 极小元唯一：同轨道两极小元相等
  have huniq : ∀ m m' : ZMod N, IsMin3 t m → IsMin3 t m' →
      (m' = m ∨ m' = m + t ∨ m' = m + 2 * t) → m' = m := by
    intro m m' hm hm' horbit
    have hle1 : m.val ≤ m'.val := by
      rcases horbit with rfl | rfl | rfl
      · exact le_rfl
      · exact hm.1
      · exact hm.2
    have hle2 : m'.val ≤ m.val := by
      rcases horbit with rfl | rfl | rfl
      · exact le_rfl
      · have e : m + t + 2 * t = m := by
          rw [h2t]; have := hshift3 m; linear_combination this
        have := hm'.2
        rw [e] at this
        exact this
      · have e : m + 2 * t + t = m := by
          rw [h2t]; have := hshift3 m; linear_combination this
        have := hm'.1
        rw [e] at this
        exact this
    exact val_inj58 (le_antisymm hle2 hle1)
  set D := A.filter (IsMin3 t) with hDdef
  have hDsub : ∀ d ∈ D, d ∈ A ∧ IsMin3 t d := by
    intro d hd
    rw [hDdef, Finset.mem_filter] at hd
    exact hd
  have hshape : A = D ∪ D.image (· + t) ∪ D.image (· + 2 * t) := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, hmmin, hmorb, hxorb⟩ := hexmin x
      have hmA : m ∈ A := by
        rcases hmorb with rfl | rfl | rfl
        · exact hx
        · exact (hper x).mp hx
        · exact (hper2 x).mp hx
      have hmD : m ∈ D := by
        rw [hDdef, Finset.mem_filter]
        exact ⟨hmA, hmmin⟩
      rcases hxorb with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hmD)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨m, hmD, rfl⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨m, hmD, rfl⟩)
    · intro hx
      simp only [Finset.mem_union, Finset.mem_image] at hx
      rcases hx with (hx | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
      · exact (hDsub x hx).1
      · exact (hper d).mp (hDsub d hd).1
      · exact (hper2 d).mp (hDsub d hd).1
  have hdisj1 : Disjoint D (D.image (· + t)) := by
    rw [Finset.disjoint_left]
    rintro x hxD hximg
    obtain ⟨d, hdD, rfl⟩ := Finset.mem_image.mp hximg
    have hEq : d + t = d :=
      huniq d (d + t) (hDsub d hdD).2 (hDsub (d + t) hxD).2
        (Or.inr (Or.inl rfl))
    apply ht
    have := congrArg (· - d) hEq
    simpa using this
  have hdisj2 : Disjoint (D ∪ D.image (· + t))
      (D.image (· + 2 * t)) := by
    rw [Finset.disjoint_left]
    rintro x hx hximg
    obtain ⟨d, hdD, rfl⟩ := Finset.mem_image.mp hximg
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxD | ⟨d', hd'D, hd'eq⟩
    · have hEq : d + 2 * t = d :=
        huniq d (d + 2 * t) (hDsub d hdD).2 (hDsub (d + 2 * t) hxD).2
          (Or.inr (Or.inr rfl))
      apply h2t_ne
      have h1 : (2 : ZMod N) * t = 0 := by
        have := congrArg (· - d) hEq
        simpa using this
      rw [h2t] at h1
      exact h1
    · -- d' + t = d + 2t ⇒ d' = d + t，与极小元唯一矛盾
      have hd' : d' = d + t := by
        have h1 : d' + t = d + t + t := by
          rw [hd'eq, h2t]; ring
        exact add_right_cancel h1
      have hEq : d' = d :=
        huniq d d' (hDsub d hdD).2 (hDsub d' hd'D).2
          (Or.inr (Or.inl hd'))
      rw [hEq] at hd'
      apply ht
      have := congrArg (· - d) hd'.symm
      simpa using this
  have hcardD : D.card = k := by
    have hinj : ∀ c : ZMod N,
        Function.Injective (· + c : ZMod N → ZMod N) :=
      fun c a b h => add_right_cancel h
    have hcount : A.card = D.card + D.card + D.card := by
      rw [hshape, Finset.card_union_of_disjoint hdisj2,
        Finset.card_union_of_disjoint hdisj1,
        Finset.card_image_of_injective _ (hinj t),
        Finset.card_image_of_injective _ (hinj (2 * t))]
    omega
  exact ⟨D, hcardD, hshape, hdisj1, hdisj2⟩

/-- **六点三角周期形状**：`|A| = 6`、周期 `t`
（`t+t+t = 0`、`t ≠ 0`）⇒ `A = D ∪ (D+t) ∪ (D+2t)`，
`|D| = 2`，三块两两不交。 -/
theorem exists_triangle_period_shape_card_six {N : ℕ} [NeZero N]
    {A : Finset (ZMod N)} {t : ZMod N}
    (hA : A.card = 6)
    (h3 : t + t + t = 0) (ht : t ≠ 0)
    (hper : ∀ a : ZMod N, a ∈ A ↔ a + t ∈ A) :
    ∃ D : Finset (ZMod N), D.card = 2 ∧
      A = D ∪ D.image (· + t) ∪ D.image (· + 2 * t) ∧
      Disjoint D (D.image (· + t)) ∧
      Disjoint (D ∪ D.image (· + t)) (D.image (· + 2 * t)) :=
  exists_triangle_period_shape (k := 2) hA h3 ht hper

/-- **对径周期形状分类**：`|A| = 2k`、`A` 有周期 `t`
（`t+t = 0`、`t ≠ 0`）⇒ `A = D ∪ (D+t)`，`|D| = k`，
两块不交（56A `char_sum_antipodal_period` 的假设形）。 -/
theorem exists_antipodal_period_shape {N : ℕ} [NeZero N]
    {A : Finset (ZMod N)} {t : ZMod N} {k : ℕ}
    (hA : A.card = 2 * k)
    (h2 : t + t = 0) (ht : t ≠ 0)
    (hper : ∀ a : ZMod N, a ∈ A ↔ a + t ∈ A) :
    ∃ D : Finset (ZMod N), D.card = k ∧
      A = D ∪ D.image (· + t) ∧
      Disjoint D (D.image (· + t)) := by
  have hshift2 : ∀ a : ZMod N, a + t + t = a := by
    intro a
    have : a + t + t = a + (t + t) := by ring
    rw [this, h2, add_zero]
  have hexmin : ∀ a : ZMod N, ∃ m : ZMod N, IsMin2 t m ∧
      (m = a ∨ m = a + t) ∧ (a = m ∨ a = m + t) := by
    intro a
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image
      ({a, a + t} : Finset (ZMod N)) ZMod.val ⟨a, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle_a : m.val ≤ a.val := hmin a (by simp)
    have hle_at : m.val ≤ (a + t).val := hmin (a + t) (by simp)
    rcases hm with rfl | rfl
    · exact ⟨m, hle_at, Or.inl rfl, Or.inl rfl⟩
    · refine ⟨a + t, ?_, Or.inr rfl, Or.inr ?_⟩
      · show (a + t).val ≤ (a + t + t).val
        rw [hshift2 a]; exact hle_a
      · rw [hshift2 a]
  have huniq : ∀ m m' : ZMod N, IsMin2 t m → IsMin2 t m' →
      (m' = m ∨ m' = m + t) → m' = m := by
    intro m m' hm hm' horbit
    have hle1 : m.val ≤ m'.val := by
      rcases horbit with rfl | rfl
      · exact le_rfl
      · exact hm
    have hle2 : m'.val ≤ m.val := by
      rcases horbit with rfl | rfl
      · exact le_rfl
      · have this : (m + t).val ≤ (m + t + t).val := hm'
        rw [hshift2 m] at this
        exact this
    exact val_inj58 (le_antisymm hle2 hle1)
  set D := A.filter (IsMin2 t) with hDdef
  have hDsub : ∀ d ∈ D, d ∈ A ∧ IsMin2 t d := by
    intro d hd
    rw [hDdef, Finset.mem_filter] at hd
    exact hd
  have hshape : A = D ∪ D.image (· + t) := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, hmmin, hmorb, hxorb⟩ := hexmin x
      have hmA : m ∈ A := by
        rcases hmorb with rfl | rfl
        · exact hx
        · exact (hper x).mp hx
      have hmD : m ∈ D := by
        rw [hDdef, Finset.mem_filter]
        exact ⟨hmA, hmmin⟩
      rcases hxorb with rfl | rfl
      · exact Finset.mem_union_left _ hmD
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨m, hmD, rfl⟩)
    · intro hx
      simp only [Finset.mem_union, Finset.mem_image] at hx
      rcases hx with hx | ⟨d, hd, rfl⟩
      · exact (hDsub x hx).1
      · exact (hper d).mp (hDsub d hd).1
  have hdisj : Disjoint D (D.image (· + t)) := by
    rw [Finset.disjoint_left]
    rintro x hxD hximg
    obtain ⟨d, hdD, rfl⟩ := Finset.mem_image.mp hximg
    have hEq : d + t = d :=
      huniq d (d + t) (hDsub d hdD).2 (hDsub (d + t) hxD).2
        (Or.inr rfl)
    apply ht
    have := congrArg (· - d) hEq
    simpa using this
  have hcardD : D.card = k := by
    have hinj : Function.Injective (· + t : ZMod N → ZMod N) :=
      fun a b h => add_right_cancel h
    have hcount : A.card = D.card + D.card := by
      rw [hshape, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hinj]
    omega
  exact ⟨D, hcardD, hshape, hdisj⟩

/-- **六点对径周期形状**：`|A| = 6`、周期 `t`
（`t+t = 0`、`t ≠ 0`）⇒ `A = D ∪ (D+t)`，`|D| = 3`，
两块不交。 -/
theorem exists_antipodal_period_shape_card_six {N : ℕ} [NeZero N]
    {A : Finset (ZMod N)} {t : ZMod N}
    (hA : A.card = 6)
    (h2 : t + t = 0) (ht : t ≠ 0)
    (hper : ∀ a : ZMod N, a ∈ A ↔ a + t ∈ A) :
    ∃ D : Finset (ZMod N), D.card = 3 ∧
      A = D ∪ D.image (· + t) ∧
      Disjoint D (D.image (· + t)) :=
  exists_antipodal_period_shape (k := 3) hA h2 ht hper

/-! ## §2 纯阶标记读数

固定岸差 `l` 处伙伴字符和为零（谱对行消失的伙伴侧形，
56A `shore_char_sum_eq_zero` 的转置侧读数在此以假设形
登记，不冒充转置论证）时，周期形状因子分解给出精确
二分：基底和为零，或标记 `ζ = χ_l(t)` 落在周期因子
方向。 -/

/-- **三角周期标记二分（iff 形）**：
`∑_{a∈A} χ_l(a) = 0 ↔ ∑_{d∈D} χ_l(d) = 0 ∨
1 + ζ + ζ² = 0`，`ζ = χ_l(t)`。 -/
theorem triangle_period_sum_eq_zero_iff {N : ℕ} [NeZero N]
    {D : Finset (ZMod N)} {t l : ZMod N}
    (h1 : Disjoint D (D.image (· + t)))
    (h2 : Disjoint (D ∪ D.image (· + t)) (D.image (· + 2 * t))) :
    (∑ a ∈ D ∪ D.image (· + t) ∪ D.image (· + 2 * t),
        cycChar l a) = 0 ↔
      (∑ d ∈ D, cycChar l d) = 0 ∨
        1 + cycChar l t + (cycChar l t) ^ 2 = 0 := by
  rw [char_sum_triangle_period h1 h2, cycChar_two_mul, mul_eq_zero]

/-- **三角周期伙伴标记读数**：字符和为零且标记不在
原始三次根方向（`1 + ζ + ζ² ≠ 0`）⇒ 二点基底 `D`
字符和为零。 -/
theorem triangle_period_base_sum_eq_zero {N : ℕ} [NeZero N]
    {D : Finset (ZMod N)} {t l : ZMod N}
    (h1 : Disjoint D (D.image (· + t)))
    (h2 : Disjoint (D ∪ D.image (· + t)) (D.image (· + 2 * t)))
    (hsum : (∑ a ∈ D ∪ D.image (· + t) ∪ D.image (· + 2 * t),
        cycChar l a) = 0)
    (hmark : 1 + cycChar l t + (cycChar l t) ^ 2 ≠ 0) :
    (∑ d ∈ D, cycChar l d) = 0 := by
  rcases (triangle_period_sum_eq_zero_iff h1 h2).mp hsum with h | h
  · exact h
  · exact absurd h hmark

/-- **二点基底对径方程**：`D = {d₁, d₂}`、基底和为零
⇒ `χ_l(d₂) = -χ_l(d₁)` 且 `χ_l(d₂ - d₁) = -1`
（差恰落在对径方向）。 -/
theorem two_point_antipodal_of_sum_eq_zero {N : ℕ} [NeZero N]
    {d₁ d₂ l : ZMod N} (hne : d₁ ≠ d₂)
    (hsum : (∑ d ∈ ({d₁, d₂} : Finset (ZMod N)), cycChar l d) = 0) :
    cycChar l d₂ = -cycChar l d₁ ∧ cycChar l (d₂ - d₁) = -1 := by
  rw [Finset.sum_pair hne] at hsum
  have h1 : cycChar l d₂ = -cycChar l d₁ := by
    linear_combination hsum
  refine ⟨h1, ?_⟩
  have hsplit : cycChar l d₂
      = cycChar l d₁ * cycChar l (d₂ - d₁) := by
    rw [← cycChar_add_right]
    congr 1
    abel
  rw [hsplit] at h1
  have h2 : cycChar l d₁ * cycChar l (d₂ - d₁)
      = cycChar l d₁ * (-1) := by rw [h1]; ring
  exact mul_left_cancel₀ (cycChar_ne_zero l d₁) h2

/-- **三角标记方向的纯阶刻画**：`t+t+t = 0` 时
`ζ = χ_l(t)` 满足 `ζ³ = 1`，故
`1 + ζ + ζ² ≠ 0 ↔ ζ = 1`——非原始三次根方向恰为
`l` 湮灭周期 `t`。 -/
theorem triangle_factor_ne_zero_iff {N : ℕ} [NeZero N]
    {t l : ZMod N} (h3 : t + t + t = 0) :
    (1 + cycChar l t + (cycChar l t) ^ 2 ≠ 0) ↔
      cycChar l t = 1 := by
  have hζ3 : (cycChar l t) ^ 3 = 1 := by
    rw [cycChar_pow]
    have e : (3 : ℕ) • t = 0 := by
      rw [show (3 : ℕ) • t = t + t + t by
        rw [nsmul_eq_mul]; push_cast; ring]
      exact h3
    rw [e]
    unfold cycChar
    simp
  constructor
  · intro hne
    by_contra hζ1
    apply hne
    have hfact : (cycChar l t - 1)
        * (1 + cycChar l t + (cycChar l t) ^ 2) = 0 := by
      have he : (cycChar l t - 1)
          * (1 + cycChar l t + (cycChar l t) ^ 2)
          = (cycChar l t) ^ 3 - 1 := by ring
      rw [he, hζ3, sub_self]
    rcases mul_eq_zero.mp hfact with h | h
    · exact absurd (sub_eq_zero.mp h) hζ1
    · exact h
  · intro hζ1 hzero
    rw [hζ1] at hzero
    norm_num at hzero

/-- **对径周期标记二分（iff 形）**：
`∑_{a∈A} χ_l(a) = 0 ↔ ∑_{d∈D} χ_l(d) = 0 ∨ 1 + ζ = 0`。 -/
theorem antipodal_period_sum_eq_zero_iff {N : ℕ} [NeZero N]
    {D : Finset (ZMod N)} {t l : ZMod N}
    (h1 : Disjoint D (D.image (· + t))) :
    (∑ a ∈ D ∪ D.image (· + t), cycChar l a) = 0 ↔
      (∑ d ∈ D, cycChar l d) = 0 ∨ 1 + cycChar l t = 0 := by
  rw [char_sum_antipodal_period h1, mul_eq_zero]

/-- **对径周期伙伴标记读数**：字符和为零且
`χ_l(t) ≠ -1` ⇒ 三点基底 `D` 字符和为零。 -/
theorem antipodal_period_base_sum_eq_zero {N : ℕ} [NeZero N]
    {D : Finset (ZMod N)} {t l : ZMod N}
    (h1 : Disjoint D (D.image (· + t)))
    (hsum : (∑ a ∈ D ∪ D.image (· + t), cycChar l a) = 0)
    (hmark : cycChar l t ≠ -1) :
    (∑ d ∈ D, cycChar l d) = 0 := by
  rcases (antipodal_period_sum_eq_zero_iff h1).mp hsum with h | h
  · exact h
  · exact absurd (cycChar_eq_neg_one_of_add_eq_zero h) hmark

/-- **三点基底三角形刚性**（55A `cube_rigidity` 消费）：
`D = {d₀, d₁, d₂}` 两两不同、基底和为零 ⇒ 存在
`α`（`α²+α+1 = 0`、`α ≠ 1`）使三值恰为
`u, αu, α²u` 且两两不同。 -/
theorem three_point_cube_rigidity_of_sum_eq_zero {N : ℕ} [NeZero N]
    {d₀ d₁ d₂ l : ZMod N}
    (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂)
    (hsum : (∑ d ∈ ({d₀, d₁, d₂} : Finset (ZMod N)),
        cycChar l d) = 0) :
    ∃ α : ℂ, α ^ 2 + α + 1 = 0 ∧ α ≠ 1 ∧
      cycChar l d₁ = α * cycChar l d₀ ∧
      cycChar l d₂ = α ^ 2 * cycChar l d₀ ∧
      cycChar l d₀ ≠ cycChar l d₁ ∧
      cycChar l d₀ ≠ cycChar l d₂ ∧
      cycChar l d₁ ≠ cycChar l d₂ := by
  have hsum3 : cycChar l d₀ + cycChar l d₁ + cycChar l d₂ = 0 := by
    rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h01, h02⟩),
      Finset.sum_insert (by
        simp only [Finset.mem_singleton]
        exact h12),
      Finset.sum_singleton, ← add_assoc] at hsum
    exact hsum
  exact SquareBatch55A.cube_rigidity (cycChar_norm l d₀)
    (cycChar_norm l d₁) (cycChar_norm l d₂) hsum3

/-- **对径标记方向的纯阶刻画**：`t+t = 0` 时
`ζ = χ_l(t)` 满足 `ζ² = 1`，故 `ζ ≠ -1 ↔ ζ = 1`。 -/
theorem antipodal_factor_ne_neg_one_iff {N : ℕ} [NeZero N]
    {t l : ZMod N} (h2 : t + t = 0) :
    (cycChar l t ≠ -1) ↔ cycChar l t = 1 := by
  have hζ2 : (cycChar l t) ^ 2 = 1 := by
    rw [cycChar_pow]
    have e : (2 : ℕ) • t = 0 := by
      rw [show (2 : ℕ) • t = t + t by
        rw [nsmul_eq_mul]; push_cast; ring]
      exact h2
    rw [e]
    unfold cycChar
    simp
  constructor
  · intro hne
    rcases sq_eq_one_iff.mp hζ2 with h | h
    · exact h
    · exact absurd h hne
  · intro hζ1 hneg
    rw [hζ1] at hneg
    norm_num at hneg

/-- **六点三角周期伙伴的完整标记读数**（§1 分类 +
二分合并）：`|A| = 6`、周期 `t`（三阶）、`l` 处字符和
为零 ⇒ 存在二点基底 `D` 使 `A` 为三角周期形状，且
基底和为零或标记在原始三次根方向；标记不在该方向时
基底两点满足对径方程。 -/
theorem triangle_period_partner_reading {N : ℕ} [NeZero N]
    {A : Finset (ZMod N)} {t l : ZMod N}
    (hA : A.card = 6)
    (h3 : t + t + t = 0) (ht : t ≠ 0)
    (hper : ∀ a : ZMod N, a ∈ A ↔ a + t ∈ A)
    (hsum : (∑ a ∈ A, cycChar l a) = 0) :
    ∃ D : Finset (ZMod N), D.card = 2 ∧
      A = D ∪ D.image (· + t) ∪ D.image (· + 2 * t) ∧
      ((∑ d ∈ D, cycChar l d) = 0 ∨
        1 + cycChar l t + (cycChar l t) ^ 2 = 0) ∧
      (1 + cycChar l t + (cycChar l t) ^ 2 ≠ 0 →
        ∃ d₁ d₂ : ZMod N, d₁ ≠ d₂ ∧ D = {d₁, d₂} ∧
          cycChar l d₂ = -cycChar l d₁ ∧
          cycChar l (d₂ - d₁) = -1) := by
  obtain ⟨D, hDcard, hshape, hdisj1, hdisj2⟩ :=
    exists_triangle_period_shape_card_six hA h3 ht hper
  have hsum' : (∑ a ∈ D ∪ D.image (· + t) ∪ D.image (· + 2 * t),
      cycChar l a) = 0 := by
    rw [← hshape]; exact hsum
  refine ⟨D, hDcard, hshape,
    (triangle_period_sum_eq_zero_iff hdisj1 hdisj2).mp hsum',
    fun hmark => ?_⟩
  have hbase := triangle_period_base_sum_eq_zero hdisj1 hdisj2
    hsum' hmark
  obtain ⟨d₁, d₂, hne, hDeq⟩ := Finset.card_eq_two.mp hDcard
  rw [hDeq] at hbase
  obtain ⟨hanti, hdiff⟩ :=
    two_point_antipodal_of_sum_eq_zero hne hbase
  exact ⟨d₁, d₂, hne, hDeq, hanti, hdiff⟩

/-- **六点对径周期伙伴的完整标记读数**（§1 分类 +
二分合并）：`|A| = 6`、周期 `t`（二阶）、`l` 处字符和
为零 ⇒ 存在三点基底 `D` 使 `A` 为对径周期形状，且
基底和为零或 `χ_l(t) = -1`；`χ_l(t) ≠ -1` 时基底三点
满足三角形刚性（55A `cube_rigidity`）。 -/
theorem antipodal_period_partner_reading {N : ℕ} [NeZero N]
    {A : Finset (ZMod N)} {t l : ZMod N}
    (hA : A.card = 6)
    (h2 : t + t = 0) (ht : t ≠ 0)
    (hper : ∀ a : ZMod N, a ∈ A ↔ a + t ∈ A)
    (hsum : (∑ a ∈ A, cycChar l a) = 0) :
    ∃ D : Finset (ZMod N), D.card = 3 ∧
      A = D ∪ D.image (· + t) ∧
      ((∑ d ∈ D, cycChar l d) = 0 ∨ cycChar l t = -1) ∧
      (cycChar l t ≠ -1 →
        ∃ d₀ d₁ d₂ : ZMod N,
          d₀ ≠ d₁ ∧ d₀ ≠ d₂ ∧ d₁ ≠ d₂ ∧ D = {d₀, d₁, d₂} ∧
          ∃ α : ℂ, α ^ 2 + α + 1 = 0 ∧ α ≠ 1 ∧
            cycChar l d₁ = α * cycChar l d₀ ∧
            cycChar l d₂ = α ^ 2 * cycChar l d₀) := by
  obtain ⟨D, hDcard, hshape, hdisj⟩ :=
    exists_antipodal_period_shape_card_six hA h2 ht hper
  have hsum' : (∑ a ∈ D ∪ D.image (· + t), cycChar l a) = 0 := by
    rw [← hshape]; exact hsum
  have hdich := (antipodal_period_sum_eq_zero_iff hdisj).mp hsum'
  refine ⟨D, hDcard, hshape, ?_, fun hmark => ?_⟩
  · rcases hdich with h | h
    · exact Or.inl h
    · exact Or.inr (cycChar_eq_neg_one_of_add_eq_zero h)
  · have hbase := antipodal_period_base_sum_eq_zero hdisj
      hsum' hmark
    obtain ⟨d₀, d₁, d₂, h01, h02, h12, hDeq⟩ :=
      Finset.card_eq_three.mp hDcard
    rw [hDeq] at hbase
    obtain ⟨α, hαeq, hα1, hv, hw, -, -, -⟩ :=
      three_point_cube_rigidity_of_sum_eq_zero h01 h02 h12 hbase
    exact ⟨d₀, d₁, d₂, h01, h02, h12, hDeq, α, hαeq, hα1, hv, hw⟩

/-! ## §3 一致标记 ⇒ 证书：接收器加强

Thm 10.13 一致纯阶标记喂给 Thm 10.14 后，落点是候选
补集 `B(α,β)` 满足打包证书。56A 接收器以
`HasPackingCertificate53`（存在形）消费；此处加强为
显式候选形：给定的 `C'` 本身铺砌一切真伙伴，且
Odd23 基数 6 分支以显式证书形闭合。证书存在性仍是
上游卡点（文件头登记），不在此冒充。 -/

/-- **显式候选证书接收器（Red 形）**：固定六点岸
`S ⊆ Red 2 3 p` 与显式候选补集 `C'` 满足
`PackingCertificate53 S C'` ⇒ 同一 `C'`（作为集合）
铺砌一切真伙伴。比 56A 存在形更强：补集被点名。 -/
theorem tilesWith_all_of_packingCertificate58 {p : ℕ} [NeZero p]
    {S C' : Finset (Red 2 3 p)} (_hS : S.card = 6)
    (hcert : SquareBatch53C.PackingCertificate53 S C') :
    ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
      TilesWith Y ↑C' :=
  fun Y hs => SquareBatch53C.tilesWith_of_certificate hcert hs

/-- **Odd23 基数 6 显式证书核销**：与 56A
`exists_common_odd23_of_card_ne_3p_6p_of_certificate`
同结论，但基数 6 分支的输入加强为显式候选补集
（一致标记给出的 `B(α,β)` 形）；`{3p,6p}` 仍排除在外、
其余基数走 55A。 -/
theorem exists_common_odd23_of_explicit_certificate58
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (hres : S.card ≠ 3 * p ∧ S.card ≠ 6 * p)
    (hcert6 : S.card = 6 → ∃ C' : Finset (Red 2 3 p),
      SquareBatch53C.PackingCertificate53 S C') :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C' :=
  exists_common_odd23_of_card_ne_3p_6p_of_certificate hp hp2 hp3
    hS hres (fun h6 => hcert6 h6)

/-- **双周期伙伴同补集接收形**：同一固定岸的两个伙伴
分别有三阶 / 二阶周期（Thm 10.11 二分的两类同现形，
如 N=36 例）且岸有显式证书 ⇒ 同一候选补集同时铺砌
两者。周期假设在此只登记形状、不参与铺砌——铺砌全由
证书承担，这正是 Thm 10.14 的接收结构。 -/
theorem tilesWith_both_periods_of_certificate58 {p : ℕ} [NeZero p]
    {S C' Y₁ Y₂ : Finset (Red 2 3 p)} (hS : S.card = 6)
    (hcert : SquareBatch53C.PackingCertificate53 S C')
    (hs₁ : IsSpectralPair S Y₁) (hs₂ : IsSpectralPair S Y₂)
    (_hper₁ : ∃ t : Red 2 3 p, t + t + t = 0 ∧ t ≠ 0 ∧
      ∀ a : Red 2 3 p, a ∈ Y₁ ↔ a + t ∈ Y₁)
    (_hper₂ : ∃ t : Red 2 3 p, t + t = 0 ∧ t ≠ 0 ∧
      ∀ a : Red 2 3 p, a ∈ Y₂ ↔ a + t ∈ Y₂) :
    TilesWith Y₁ ↑C' ∧ TilesWith Y₂ ↑C' :=
  ⟨tilesWith_all_of_packingCertificate58 hS hcert Y₁ hs₁,
    tilesWith_all_of_packingCertificate58 hS hcert Y₂ hs₂⟩

/-! ## §4 N=36 双周期真例消费

56A 的 `S36 / A36₁ / A36₂ / C36`：周期 12（`N/3`）与
周期 18（`N/2`）两类伙伴同现、同一补集。此处套 §1
分类与 §2 标记读数：`l = 1` 处两伙伴字符和为零
（56A `char_sum_A36₁/₂`，差 `1 - 0`），且都落在周期
因子方向而基底和非零——二分的因子侧真例，与 §2
「非因子方向 ⇒ 基底消失」互补登记。 -/

/-- `A36₁` 套三角周期分类：存在二点基底的周期形状。 -/
theorem A36₁_triangle_shape :
    ∃ D : Finset (ZMod 36), D.card = 2 ∧
      A36₁ = D ∪ D.image (· + 12) ∪ D.image (· + 2 * 12) ∧
      Disjoint D (D.image (· + 12)) ∧
      Disjoint (D ∪ D.image (· + 12)) (D.image (· + 2 * 12)) :=
  exists_triangle_period_shape_card_six card_A36₁ (by decide)
    (by decide) period_A36₁

/-- `A36₂` 套对径周期分类：存在三点基底的周期形状。 -/
theorem A36₂_antipodal_shape :
    ∃ D : Finset (ZMod 36), D.card = 3 ∧
      A36₂ = D ∪ D.image (· + 18) ∧
      Disjoint D (D.image (· + 18)) :=
  exists_antipodal_period_shape_card_six card_A36₂ (by decide)
    (by decide) period_A36₂

/-- `A36₁` 显式基底形状：`{0,2} + {0,12,24}`。 -/
theorem A36₁_explicit_shape :
    A36₁ = ({0, 2} : Finset (ZMod 36))
      ∪ ({0, 2} : Finset (ZMod 36)).image (· + 12)
      ∪ ({0, 2} : Finset (ZMod 36)).image (· + 2 * 12) := by
  decide

/-- `A36₂` 显式基底形状：`{0,3,6} + {0,18}`。 -/
theorem A36₂_explicit_shape :
    A36₂ = ({0, 3, 6} : Finset (ZMod 36))
      ∪ ({0, 3, 6} : Finset (ZMod 36)).image (· + 18) := by
  decide

private lemma stdAddChar18_36 : ZMod.stdAddChar (18 : ZMod 36) = -1 := by
  have h2 : (ZMod.stdAddChar (18 : ZMod 36)) ^ 2 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have e : (2 : ℕ) • (18 : ZMod 36) = 0 := by decide
    rw [e]
    simp
  have hne : ZMod.stdAddChar (18 : ZMod 36) ≠ 1 := by
    intro h
    have h18 : (18 : ZMod 36) = 0 :=
      ZMod.injective_stdAddChar (by rw [h]; simp)
    exact absurd h18 (by decide)
  rcases sq_eq_one_iff.mp h2 with h | h
  · exact absurd h hne
  · exact h

/-- `l = 1` 处 `A36₁` 标记读数：字符和为零、三角因子
为零（原始三次根方向）、二点基底 `{0,2}` 和非零。 -/
theorem A36₁_marking_at_one :
    (∑ a ∈ A36₁, cycChar 1 a) = 0 ∧
    1 + cycChar (1 : ZMod 36) 12 + (cycChar (1 : ZMod 36) 12) ^ 2 = 0 ∧
    (∑ d ∈ ({0, 2} : Finset (ZMod 36)), cycChar 1 d) ≠ 0 := by
  have hsum : (∑ a ∈ A36₁, cycChar 1 a) = 0 := by
    have h := char_sum_A36₁ (x := (1 : ZMod 36)) (y := (0 : ZMod 36)) (by decide)
      (by decide) (by decide)
    rw [show ((1 : ZMod 36) - 0) = 1 by decide] at h
    exact h
  refine ⟨hsum, ?_, ?_⟩
  · -- ζ = χ₁(12)，ζ³ = 1、ζ ≠ 1 ⇒ 1 + ζ + ζ² = 0
    have hζ : cycChar 1 (12 : ZMod 36)
        = ZMod.stdAddChar (12 : ZMod 36) := by
      unfold cycChar; rw [one_mul]
    have hζ3 : (cycChar 1 (12 : ZMod 36)) ^ 3 = 1 := by
      rw [cycChar_pow]
      have e : (3 : ℕ) • (12 : ZMod 36) = 0 := by decide
      rw [e]; unfold cycChar; simp
    have hζ1 : cycChar 1 (12 : ZMod 36) ≠ 1 := by
      rw [hζ]
      intro h
      have h12 : (12 : ZMod 36) = 0 :=
        ZMod.injective_stdAddChar (by rw [h]; simp)
      exact absurd h12 (by decide)
    have hfact : (cycChar 1 (12 : ZMod 36) - 1)
        * (1 + cycChar 1 (12 : ZMod 36)
          + (cycChar 1 (12 : ZMod 36)) ^ 2) = 0 := by
      have he : (cycChar 1 (12 : ZMod 36) - 1)
          * (1 + cycChar 1 (12 : ZMod 36)
            + (cycChar 1 (12 : ZMod 36)) ^ 2)
          = (cycChar 1 (12 : ZMod 36)) ^ 3 - 1 := by ring
      rw [he, hζ3, sub_self]
    rcases mul_eq_zero.mp hfact with h | h
    · exact absurd (sub_eq_zero.mp h) hζ1
    · exact h
  · -- 基底和 = 1 + stdAddChar 2 ≠ 0（否则 stdAddChar 2 = -1
    -- = stdAddChar 18，注入性矛盾）
    rw [Finset.sum_pair (by decide : (0 : ZMod 36) ≠ 2)]
    intro hzero
    have hχ0 : cycChar 1 (0 : ZMod 36) = 1 := by
      unfold cycChar; simp
    have hχ2 : cycChar 1 (2 : ZMod 36)
        = ZMod.stdAddChar (2 : ZMod 36) := by
      unfold cycChar; rw [one_mul]
    rw [hχ0, hχ2] at hzero
    have hneg : ZMod.stdAddChar (2 : ZMod 36) = -1 := by
      linear_combination hzero
    rw [← stdAddChar18_36] at hneg
    have := ZMod.injective_stdAddChar hneg
    exact absurd this (by decide)

/-- `l = 1` 处 `A36₂` 标记读数：字符和为零、对径因子
为零（`χ₁(18) = -1`）、三点基底 `{0,3,6}` 和非零。 -/
theorem A36₂_marking_at_one :
    (∑ a ∈ A36₂, cycChar 1 a) = 0 ∧
    cycChar (1 : ZMod 36) 18 = -1 ∧
    (∑ d ∈ ({0, 3, 6} : Finset (ZMod 36)), cycChar 1 d) ≠ 0 := by
  have hsum : (∑ a ∈ A36₂, cycChar 1 a) = 0 := by
    have h := char_sum_A36₂ (x := (1 : ZMod 36)) (y := (0 : ZMod 36)) (by decide)
      (by decide) (by decide)
    rw [show ((1 : ZMod 36) - 0) = 1 by decide] at h
    exact h
  refine ⟨hsum, ?_, ?_⟩
  · unfold cycChar
    rw [one_mul]
    exact stdAddChar18_36
  · -- 基底和 = 1 + u + u²，u = stdAddChar 3；为零则
    -- u³ = 1，但 u³ = stdAddChar 9 ≠ 1
    intro hzero
    have hsum3 : (1 : ℂ) + ZMod.stdAddChar (3 : ZMod 36)
        + (ZMod.stdAddChar (3 : ZMod 36)) ^ 2 = 0 := by
      have e0 : cycChar 1 (0 : ZMod 36) = 1 := by
        unfold cycChar; simp
      have e3 : cycChar 1 (3 : ZMod 36)
          = ZMod.stdAddChar (3 : ZMod 36) := by
        unfold cycChar; rw [one_mul]
      have e6 : cycChar 1 (6 : ZMod 36)
          = (ZMod.stdAddChar (3 : ZMod 36)) ^ 2 := by
        unfold cycChar
        rw [one_mul, show (6 : ZMod 36) = 2 • (3 : ZMod 36) by decide,
          AddChar.map_nsmul_eq_pow]
      rw [Finset.sum_insert (by decide :
          (0 : ZMod 36) ∉ ({3, 6} : Finset (ZMod 36))),
        Finset.sum_insert (by decide :
          (3 : ZMod 36) ∉ ({6} : Finset (ZMod 36))),
        Finset.sum_singleton, e0, e3, e6, ← add_assoc] at hzero
      exact hzero
    have hu3 : (ZMod.stdAddChar (3 : ZMod 36)) ^ 3 = 1 := by
      have he : (ZMod.stdAddChar (3 : ZMod 36)) ^ 3 - 1
          = (ZMod.stdAddChar (3 : ZMod 36) - 1)
            * (1 + ZMod.stdAddChar (3 : ZMod 36)
              + (ZMod.stdAddChar (3 : ZMod 36)) ^ 2) := by ring
      rw [hsum3, mul_zero] at he
      linear_combination he
    rw [← AddChar.map_nsmul_eq_pow] at hu3
    have e : (3 : ℕ) • (3 : ZMod 36) = 9 := by decide
    rw [e] at hu3
    have h9 : (9 : ZMod 36) = 0 :=
      ZMod.injective_stdAddChar (by rw [hu3]; simp)
    exact absurd h9 (by decide)

/-- **N=36 双周期共补集汇总（58A2 形）**：两类周期
伙伴同现、分类形状、同一补集 `C36` 铺砌两者、
`l = 1` 标记读数。 -/
theorem example36_period_shape_common58 :
    S36.card = 6 ∧ SquareBatch55C.IsPrimitive55 S36 ∧
    IsCyclicSpectralPair A36₁ S36 ∧
    IsCyclicSpectralPair A36₂ S36 ∧
    (∃ D : Finset (ZMod 36), D.card = 2 ∧
      A36₁ = D ∪ D.image (· + 12) ∪ D.image (· + 2 * 12)) ∧
    (∃ D : Finset (ZMod 36), D.card = 3 ∧
      A36₂ = D ∪ D.image (· + 18)) ∧
    TilesWith A36₁ ↑C36 ∧ TilesWith A36₂ ↑C36 := by
  obtain ⟨D₁, hD₁, hshape₁, -, -⟩ := A36₁_triangle_shape
  obtain ⟨D₂, hD₂, hshape₂, -⟩ := A36₂_antipodal_shape
  exact ⟨card_S36, primitive_S36, spectral_A36₁, spectral_A36₂,
    ⟨D₁, hD₁, hshape₁⟩, ⟨D₂, hD₂, hshape₂⟩,
    tiles_A36₁, tiles_A36₂⟩

/-! ## 验收登记

* 已真证：三角/对径周期形状分类（一般基数 `3k`/`2k`
  与六点特例，横截集真构造）、纯阶标记二分与读数
  （三角：非原始三次根方向 ⇒ 二点基底对径方程；
  对径：`ζ ≠ -1` ⇒ 三点基底三角形刚性，消费 55A
  `cube_rigidity`；两方向的纯阶刻画 `ζ = 1`）、
  显式候选证书接收器（点名 `C'` 铺砌一切伙伴）与
  Odd23 基数 6 显式证书核销、N=36 双周期真例消费
  （分类形状、显式基底、`l = 1` 因子方向标记读数、
  同一补集 `C36`）。
* 未证（残余，文件头登记）：Bell Thm 10.7 / 10.11 /
  10.13 / 10.14——伙伴周期二分、一致纯阶标记、补集
  证书存在性仍是上游卡点；primitive 六点共补集本体
  与 Odd23 基数 6 无条件替换仍未闭合，残余
  `{6,3p,6p}` 不变。
* 顶层双向仍条件，不标过 Lean。
-/

#check @exists_triangle_period_shape
#check @exists_antipodal_period_shape
#check @exists_triangle_period_shape_card_six
#check @exists_antipodal_period_shape_card_six
#check @triangle_period_sum_eq_zero_iff
#check @triangle_period_base_sum_eq_zero
#check @two_point_antipodal_of_sum_eq_zero
#check @triangle_factor_ne_zero_iff
#check @antipodal_period_sum_eq_zero_iff
#check @antipodal_period_base_sum_eq_zero
#check @three_point_cube_rigidity_of_sum_eq_zero
#check @antipodal_factor_ne_neg_one_iff
#check @triangle_period_partner_reading
#check @antipodal_period_partner_reading
#check @tilesWith_all_of_packingCertificate58
#check @exists_common_odd23_of_explicit_certificate58
#check @tilesWith_both_periods_of_certificate58
#check @A36₁_triangle_shape
#check @A36₂_antipodal_shape
#check @A36₁_marking_at_one
#check @A36₂_marking_at_one
#check @example36_period_shape_common58
#print axioms exists_triangle_period_shape
#print axioms exists_antipodal_period_shape
#print axioms triangle_period_partner_reading
#print axioms antipodal_period_partner_reading
#print axioms triangle_factor_ne_zero_iff
#print axioms antipodal_factor_ne_neg_one_iff
#print axioms tilesWith_all_of_packingCertificate58
#print axioms exists_common_odd23_of_explicit_certificate58
#print axioms tilesWith_both_periods_of_certificate58
#print axioms A36₁_marking_at_one
#print axioms A36₂_marking_at_one
#print axioms example36_period_shape_common58

end PaqBRC.SquareBatch58A2
