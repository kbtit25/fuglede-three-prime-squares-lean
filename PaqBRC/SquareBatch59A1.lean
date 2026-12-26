module

public import PaqBRC.SquareBatch58A1
public import PaqBRC.SquareBatch58A2

@[expose] public section

/-!
# 三平方 batch59 项 59A1：六点 Bell 真周期供给（Thm 10.7 exotic 排除）

派单：batch59（对方 commit `1056b1b`，基线 batch58 `dcc6457`）59A1。
文献：Alexander Okezue Bell, arXiv:2611.00307v1 §10
（Thm 10.7 / Lemmas 10.8–10.10 / Thm 10.11）。本文件独立形式化，
不复制外部代码。Bell 原文 HTML 本次抓取无可读文本，论证按派单
给出的 5-primary 投影骨架自行推导核对，不臆测原文记号
（exotic = 57A `IsExoticPattern`，即 kind (III) 的描述形）。

## 已真证（Thm 10.7 本体，`5 ∣ N` 的乘积形）

环境 `G = ZMod m × ZMod n × ZMod 5`，`5 ∤ m`、`5 ∤ n`
（含 `Red 2 3 5 = ZMod 4 × ZMod 9 × ZMod 5` 与 55C 的
`ZMod 2 × ZMod 3 × ZMod 5` 真例）。`S ⊆ G`，`|S| = 6`，
`Y` 为真实谱伙伴（`IsSpectralPair S Y`，两岸谱性经
`IsSpectralPair.symm` 全消费），**不假设 primitive**：

* `not_exotic_of_spectral59`：任一伙伴差 `y' - y`（`y ≠ y' ∈ Y`）
  处 `S` 的字符值多重集不是 exotic。`5 ∤ N` 情形 58A1 已真证，
  本文件补 `5`-轴恰为一层（`v₅ = 1`）的情形。
* `six_pattern_no_exotic59`：故每行模式只有三对对径 / 两三角形
  （58A1 `SixPatternNoExotic`）；列侧同理
  （`not_exotic_col_of_spectral59`）。
* `red235_not_exotic59`：`Red 2 3 5` 特化。
* 真例：55C `S55` 自谱对（`example55_no_exotic59`，与 55C
  subgroup pullback 共补集同捆）；56A/58A2 `N = 36` 双周期
  伙伴形状 + 同一补集（`example36_period_receiver59`）；
  周期形状接收器（`period_shape_receiver59`，消费 58A2
  横截集分类）。

## 论证骨架（真消费全伙伴比较 / 两岸谱性）

指数 `E = 6mn` 提取 5-标签：`(productChar x d)^E =
labVal d (lab x)`，`lab x = x.2.2 ∈ ZMod 5`，`d.2.2 ≠ 0` 时
`labVal d` 单射。故模式的 `E` 次幂多重集计数 = 标签计数：
对径对 ⇒ 计数皆偶，两三角形 ⇒ 计数皆被 3 整除，
exotic ⇒ 标签分布 `{2,1,1,1,1}`（一双标签 + 四单标签）。

设某行 exotic。则 `S` 标签分布 `{2,1,1,1,1}`，且每个跨标签
伙伴差的行仍 exotic（单标签计数 1 排除对径/三角形），
双点对差 `δ` 在跨标签差处字符值比为本原三次根
（`≠ 1` 且立方为 1），鸽巢迫使 `Y` 至多占 3 个标签。
单标签点差的列模式：exotic 列会给出 `Y` 四个不同标签点，
排除；故 `Y` 标签计数或皆偶或皆被 3 整除。
皆偶时 `Y` 有二点标签类，其差 `ε` 在每个跨标签 `S` 差处
字符值为 `-1`（对径配对在同标签内），三单标签点差的
加法一致性 `(-1)(-1) = -1` 矛盾。皆被 3 整除时 `Y` 有
三点标签类，其差 `ε` 在四个单标签点的两两差处字符值比
为本原三次根，鸽巢矛盾。

## 残余登记（未证，不冒充）

* **Thm 10.11 周期存在性未证**：至少一岸有二阶/三阶周期
  （`N/2` / `N/3` 周期）仍缺。最小卡点 = Bell
  Lemmas 10.8–10.10 的纯素数幂计数 / 全局 kind 一致性，
  由它推出一岸在二阶或三阶元下不变；本文件已证的逐比较
  模式二分（对径/三角形）与 58A2 周期横截形状本身推不出
  周期存在（形状分类以周期为假设）。primitive 约化
  （55C `exists_primitive_reduction`）落到抽象子群，
  不在本文件乘积形内；`v₅(N) ≥ 2` 的循环形亦未覆盖
  （标签提取用 5-轴恰一层）。
* Thm 10.13 一致纯阶标记、Thm 10.14 补集 `B(α,β)` 证书
  存在性不在本文件（59A2 并行）；primitive 六点共补集本体
  与 Odd23 基数 6 无条件替换仍未闭合，残余 `{6, 3p, 6p}`
  不变。顶层双向仍条件，不标过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch59A1

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch57A

/-! ## §0 三次根与鸽巢小引理 -/

theorem ω3_ne_neg_one : ω3 ≠ -1 := by
  intro h
  have him := congrArg Complex.im h
  rw [ω3_im] at him
  simp at him

theorem ω3_sq_ne_one : ω3 ^ 2 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [ω3_sq_im] at him
  simp at him

theorem ω3_ne_sq : ω3 ≠ ω3 ^ 2 := by
  intro h
  have h1 : ω3 * 1 = ω3 * ω3 := by
    rw [mul_one, ← pow_two, ← h]
  have hω : ω3 = 1 :=
    (mul_left_cancel₀ ω3_ne_zero h1).symm
  exact ω3_ne_one hω

/-- 立方根分类：`r³ = 1 ⇒ r ∈ {1, ω3, ω3²}`。 -/
theorem cube_root_eq_one_or {r : ℂ} (hr : r ^ 3 = 1) :
    r = 1 ∨ r = ω3 ∨ r = ω3 ^ 2 := by
  have hfact : (r - 1) * (r ^ 2 + r + 1) = 0 := by
    have he : (r - 1) * (r ^ 2 + r + 1) = r ^ 3 - 1 := by ring
    rw [he, hr, sub_self]
  rcases mul_eq_zero.mp hfact with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · have hfact2 : (r - ω3) * (r - ω3 ^ 2) = 0 := by
      linear_combination h - r * ω3_sq_add + ω3_pow_three
    rcases mul_eq_zero.mp hfact2 with h2 | h2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h2))

/-- `α² + α + 1 = 0` 的基本事实。 -/
theorem cube_prim_facts {α : ℂ} (hα : α ^ 2 + α + 1 = 0) :
    α ≠ 0 ∧ α ≠ 1 ∧ α ^ 2 ≠ 1 ∧ α ≠ α ^ 2 ∧ α ^ 3 = 1 ∧
      ∀ e : ℕ, 3 ∣ e → α ^ e = 1 := by
  have hα0 : α ≠ 0 := by
    intro e
    rw [e] at hα
    norm_num at hα
  have hα1 : α ≠ 1 := by
    intro e
    rw [e] at hα
    norm_num at hα
  have hαsq1 : α ^ 2 ≠ 1 := by
    intro e
    have hα' : α = -2 := by linear_combination hα - e
    rw [hα'] at hα
    norm_num at hα
  have hαne : α ≠ α ^ 2 := by
    intro e
    have h1 : α * 1 = α * α := by
      rw [mul_one, ← pow_two, ← e]
    exact hα1 (mul_left_cancel₀ hα0 h1).symm
  have hα3 : α ^ 3 = 1 := by
    have he : (α - 1) * (α ^ 2 + α + 1) = α ^ 3 - 1 := by ring
    rw [hα, mul_zero] at he
    exact sub_eq_zero.mp he.symm
  refine ⟨hα0, hα1, hαsq1, hαne, hα3, fun e he => ?_⟩
  obtain ⟨k, rfl⟩ := he
  rw [pow_mul, hα3, one_pow]

/-- **四点鸽巢**：四值两两比值皆为本原三次根（`≠ 1` 且
立方为 1）不可能。比值 `tᵢ/t₁`（`i = 2,3,4`）只能取
`ω3, ω3²` 两值，两者相等即比值 1。 -/
theorem four_ratio_impossible {t1 t2 t3 t4 : ℂ}
    (ht : t1 ≠ 0 ∧ t2 ≠ 0 ∧ t3 ≠ 0 ∧ t4 ≠ 0)
    (h12 : t1 / t2 ≠ 1 ∧ (t1 / t2) ^ 3 = 1)
    (h13 : t1 / t3 ≠ 1 ∧ (t1 / t3) ^ 3 = 1)
    (h14 : t1 / t4 ≠ 1 ∧ (t1 / t4) ^ 3 = 1)
    (h23 : t2 / t3 ≠ 1 ∧ (t2 / t3) ^ 3 = 1)
    (h24 : t2 / t4 ≠ 1 ∧ (t2 / t4) ^ 3 = 1)
    (h34 : t3 / t4 ≠ 1 ∧ (t3 / t4) ^ 3 = 1) : False := by
  have hmem : ∀ {u : ℂ}, u ≠ 0 →
      (t1 / u ≠ 1 ∧ (t1 / u) ^ 3 = 1) →
      u / t1 = ω3 ∨ u / t1 = ω3 ^ 2 := by
    intro u hu h
    have hinv : u / t1 = (t1 / u)⁻¹ := (inv_div t1 u).symm
    have hcube : (u / t1) ^ 3 = 1 := by
      rw [hinv, inv_pow, h.2, inv_one]
    have hne1 : u / t1 ≠ 1 := by
      intro e
      apply h.1
      rw [hinv] at e
      exact inv_eq_one.mp e
    rcases cube_root_eq_one_or hcube with e | e | e
    · exact absurd e hne1
    · exact Or.inl e
    · exact Or.inr e
  have hr2 := hmem ht.2.1 h12
  have hr3 := hmem ht.2.2.1 h13
  have hr4 := hmem ht.2.2.2 h14
  rcases hr2 with hr2 | hr2 <;> rcases hr3 with hr3 | hr3 <;>
    rcases hr4 with hr4 | hr4 <;>
    first
      | exact h23.1 (by
          rw [show t2 = t3 from
            mul_right_cancel₀ ht.1
              ((div_eq_div_iff ht.1 ht.1).mp
                (hr2.trans hr3.symm)),
            div_self ht.2.2.1])
      | exact h24.1 (by
          rw [show t2 = t4 from
            mul_right_cancel₀ ht.1
              ((div_eq_div_iff ht.1 ht.1).mp
                (hr2.trans hr4.symm)),
            div_self ht.2.2.2])
      | exact h34.1 (by
          rw [show t3 = t4 from
            mul_right_cancel₀ ht.1
              ((div_eq_div_iff ht.1 ht.1).mp
                (hr3.trans hr4.symm)),
            div_self ht.2.2.2])

/-- 本原五次根的幂在指数 `0..4` 两两不同。 -/
theorem pow_inj_of_lt_five {θ : ℂ} (h5 : θ ^ 5 = 1)
    (hθ : θ ≠ 1) {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4)
    (h : θ ^ i = θ ^ j) : i = j := by
  have hθ0 : θ ≠ 0 := by
    intro e
    rw [e] at h5
    norm_num at h5
  have key : ∀ {i j : ℕ}, i < j → j ≤ 4 → θ ^ i ≠ θ ^ j := by
    intro i j hij hj hEq
    have hsplit : θ ^ j = θ ^ i * θ ^ (j - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit] at hEq
    have h1 : θ ^ i * 1 = θ ^ i * θ ^ (j - i) := by
      rw [mul_one]
      exact hEq
    have hpow : θ ^ (j - i) = 1 :=
      (mul_left_cancel₀ (pow_ne_zero i hθ0) h1).symm
    have hdvd : 5 ∣ j - i :=
      SquareBatch58A1.five_dvd_of_pow_eq_one h5 hθ hpow
    have hle : 5 ≤ j - i :=
      Nat.le_of_dvd (by omega) hdvd
    omega
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (key hlt hj)
  · exact heq
  · exact absurd h.symm (key hgt hi)

/-- exotic 模式多重集无重复。 -/
theorem exotic_nodup {a θ : ℂ} (ha : a ≠ 0)
    (h5 : θ ^ 5 = 1) (hθ : θ ≠ 1) :
    Multiset.Nodup
      ({a * θ, a * θ ^ 2, a * θ ^ 3, a * θ ^ 4,
        a * (-ω3 ^ 2), a * (-ω3)} : Multiset ℂ) := by
  have hθ0 : θ ≠ 0 := by
    intro e
    rw [e] at h5
    norm_num at h5
  have hpow_ne : ∀ {i j : ℕ}, i ≤ 4 → j ≤ 4 → i ≠ j →
      a * θ ^ i ≠ a * θ ^ j := by
    intro i j hi hj hij hEq
    exact hij (pow_inj_of_lt_five h5 hθ hi hj
      (mul_left_cancel₀ ha hEq))
  have hcross : ∀ {i k : ℕ}, i ≤ 4 → i ≠ 0 →
      k = 1 ∨ k = 2 → a * θ ^ i ≠ a * (-(ω3 ^ k)) := by
    intro i k hi hi0 hk hEq
    have hθi : θ ^ i = -(ω3 ^ k) := mul_left_cancel₀ ha hEq
    have hcube : (θ ^ i) ^ 3 = -1 := by
      rw [hθi, Odd.neg_pow (by decide : Odd 3)]
      have hωk : (ω3 ^ k) ^ 3 = 1 := by
        rw [← pow_mul, mul_comm k 3, pow_mul, ω3_pow_three,
          one_pow]
      rw [hωk]
    have h6 : (θ ^ i) ^ 6 = 1 := by
      rw [show (θ ^ i) ^ 6 = ((θ ^ i) ^ 3) ^ 2 by ring, hcube]
      norm_num
    have hθi1 : θ ^ i = 1 := by
      have he : (θ ^ i) ^ 6 = θ ^ i := by
        rw [← pow_mul, show i * 6 = 5 * i + i by ring, pow_add,
          pow_mul, h5, one_pow, one_mul]
      rw [he] at h6
      exact h6
    have hdvd : 5 ∣ i :=
      SquareBatch58A1.five_dvd_of_pow_eq_one h5 hθ hθi1
    have hle : 5 ≤ i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdvd
    omega
  have hωne : a * (-ω3 ^ 2) ≠ a * (-ω3) := by
    intro hEq
    have h1 : ω3 ^ 2 = ω3 := by
      have h2 := mul_left_cancel₀ ha hEq
      exact neg_inj.mp h2
    exact ω3_ne_sq h1.symm
  have hpow1 : ∀ {j : ℕ}, j ≤ 4 → 1 ≠ j →
      a * θ ≠ a * θ ^ j := by
    intro j hj hj1
    simpa using hpow_ne (i := 1) (j := j) (by norm_num) hj hj1
  have hcross1 : ∀ {k : ℕ}, k = 1 ∨ k = 2 →
      a * θ ≠ a * (-(ω3 ^ k)) := by
    intro k hk
    simpa using hcross (i := 1) (k := k) (by norm_num)
      (by norm_num) hk
  have hcrossω : ∀ {i : ℕ}, i ≤ 4 → i ≠ 0 →
      a * θ ^ i ≠ a * (-ω3) := by
    intro i hi hi0
    simpa using hcross (i := i) (k := 1) hi hi0 (Or.inl rfl)
  have hcross1ω : a * θ ≠ a * (-ω3) := by
    simpa using hcross1 (k := 1) (Or.inl rfl)
  simp only [Multiset.insert_eq_cons, Multiset.nodup_cons,
    Multiset.mem_cons, Multiset.mem_singleton,
    Multiset.nodup_singleton, not_or]
  exact ⟨⟨hpow1 (by norm_num) (by norm_num),
      hpow1 (by norm_num) (by norm_num),
      hpow1 (by norm_num) (by norm_num),
      hcross1 (Or.inr rfl), hcross1ω⟩,
    ⟨hpow_ne (by norm_num) (by norm_num) (by norm_num),
      hpow_ne (by norm_num) (by norm_num) (by norm_num),
      hcross (by norm_num) (by norm_num) (Or.inr rfl),
      hcrossω (by norm_num) (by norm_num)⟩,
    ⟨hpow_ne (by norm_num) (by norm_num) (by norm_num),
      hcross (by norm_num) (by norm_num) (Or.inr rfl),
      hcrossω (by norm_num) (by norm_num)⟩,
    ⟨hcross (by norm_num) (by norm_num) (Or.inr rfl),
      hcrossω (by norm_num) (by norm_num)⟩,
    hωne, trivial⟩

/-- 两三角形模式在 `E` 次幂两值不同时无重复。 -/
theorem triangle_nodup_of_pow_ne {x y α β : ℂ} {e : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hα : α ^ 2 + α + 1 = 0) (hβ : β ^ 2 + β + 1 = 0)
    (he : 3 ∣ e) (hxy : x ^ e ≠ y ^ e) :
    Multiset.Nodup
      ({x, x * α, x * α ^ 2, y, y * β, y * β ^ 2}
        : Multiset ℂ) := by
  obtain ⟨hα0, hα1, hαsq1, hαne, -, hαe⟩ := cube_prim_facts hα
  obtain ⟨hβ0, hβ1, hβsq1, hβne, -, hβe⟩ := cube_prim_facts hβ
  have hαE : α ^ e = 1 := hαe e he
  have hβE : β ^ e = 1 := hβe e he
  have hα2E : (α ^ 2) ^ e = 1 := by
    rw [← pow_mul, mul_comm 2 e, pow_mul, hαE, one_pow]
  have hβ2E : (β ^ 2) ^ e = 1 := by
    rw [← pow_mul, mul_comm 2 e, pow_mul, hβE, one_pow]
  have hcross : ∀ {u v : ℂ}, u ^ e = x ^ e → v ^ e = y ^ e →
      u ≠ v := by
    intro u v hu hv hEq
    apply hxy
    rw [← hu, ← hv, hEq]
  have hxα : x ≠ x * α := by
    intro hEq
    have h1 : x * 1 = x * α := by rw [mul_one]; exact hEq
    exact hα1 (mul_left_cancel₀ hx h1).symm
  have hxα2 : x ≠ x * α ^ 2 := by
    intro hEq
    have h1 : x * 1 = x * α ^ 2 := by rw [mul_one]; exact hEq
    exact hαsq1 (mul_left_cancel₀ hx h1).symm
  have hαα2 : x * α ≠ x * α ^ 2 := by
    intro hEq
    exact hαne (mul_left_cancel₀ hx hEq)
  have hyβ : y ≠ y * β := by
    intro hEq
    have h1 : y * 1 = y * β := by rw [mul_one]; exact hEq
    exact hβ1 (mul_left_cancel₀ hy h1).symm
  have hyβ2 : y ≠ y * β ^ 2 := by
    intro hEq
    have h1 : y * 1 = y * β ^ 2 := by rw [mul_one]; exact hEq
    exact hβsq1 (mul_left_cancel₀ hy h1).symm
  have hββ2 : y * β ≠ y * β ^ 2 := by
    intro hEq
    exact hβne (mul_left_cancel₀ hy hEq)
  have hxE : x ^ e = x ^ e := rfl
  have hxαE : (x * α) ^ e = x ^ e := by
    rw [mul_pow, hαE, mul_one]
  have hxα2E : (x * α ^ 2) ^ e = x ^ e := by
    rw [mul_pow, hα2E, mul_one]
  have hyE : y ^ e = y ^ e := rfl
  have hyβE : (y * β) ^ e = y ^ e := by
    rw [mul_pow, hβE, mul_one]
  have hyβ2E : (y * β ^ 2) ^ e = y ^ e := by
    rw [mul_pow, hβ2E, mul_one]
  simp only [Multiset.insert_eq_cons, Multiset.nodup_cons,
    Multiset.mem_cons, Multiset.mem_singleton,
    Multiset.nodup_singleton, not_or]
  exact ⟨⟨hxα, hxα2, hcross hxE hyE, hcross hxE hyβE,
      hcross hxE hyβ2E⟩,
    ⟨hαα2, hcross hxαE hyE, hcross hxαE hyβE,
      hcross hxαE hyβ2E⟩,
    ⟨hcross hxα2E hyE, hcross hxα2E hyβE,
      hcross hxα2E hyβ2E⟩,
    ⟨hyβ, hyβ2⟩, hββ2, trivial⟩

/-! ## §1 乘积群 `ZMod m × ZMod n × ZMod 5` 的 5-标签提取 -/

section Product

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- 5-标签：第三坐标。 -/
def lab (x : ZMod m × ZMod n × ZMod 5) : ZMod 5 := x.2.2

/-- 固定差 `d` 处岸 `T` 的字符值多重集。 -/
noncomputable def vals (T : Finset (ZMod m × ZMod n × ZMod 5))
    (d : ZMod m × ZMod n × ZMod 5) : Multiset ℂ :=
  T.val.map (fun x => productChar x d)

/-- 标签值：`E = 6mn` 次幂提取出的 5-部分。 -/
noncomputable def labVal (d : ZMod m × ZMod n × ZMod 5) (ℓ : ZMod 5) : ℂ :=
  (ZMod.stdAddChar (ℓ * d.2.2)) ^ (6 * m * n)

/-- 标签计数。 -/
def labCount (T : Finset (ZMod m × ZMod n × ZMod 5))
    (ℓ : ZMod 5) : ℕ :=
  (T.filter (fun x => lab x = ℓ)).card

theorem lab_sub (x y : ZMod m × ZMod n × ZMod 5) :
    lab (x - y) = lab x - lab y := by
  simp [lab]

theorem productChar_symm59 (x y : ZMod m × ZMod n × ZMod 5) :
    productChar x y = productChar y x := by
  simp only [productChar, mul_comm]

theorem productChar_sub_left59
    (x x' d : ZMod m × ZMod n × ZMod 5) :
    productChar x d
      = productChar x' d * productChar (x - x') d := by
  conv_lhs => rw [show x = x' + (x - x') by abel]
  exact SquareBatch55A.productChar_add_left55 x' (x - x') d

theorem vals_card (T : Finset (ZMod m × ZMod n × ZMod 5))
    (d : ZMod m × ZMod n × ZMod 5) :
    (vals T d).card = T.card := by
  unfold vals
  rw [Multiset.card_map]
  rfl

theorem vals_mem_iff {T : Finset (ZMod m × ZMod n × ZMod 5)}
    {d : ZMod m × ZMod n × ZMod 5} {v : ℂ} :
    v ∈ vals T d ↔
      ∃ x ∈ T, productChar x d = v := by
  unfold vals
  simp only [Multiset.mem_map, Finset.mem_val]

/-- 行消失：伙伴差处固定岸字符和为零（多重集形）。 -/
theorem vals_sum_row {S Y : Finset (ZMod m × ZMod n × ZMod 5)}
    (hs : IsSpectralPair S Y)
    {y y' : ZMod m × ZMod n × ZMod 5}
    (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y ≠ y') :
    (vals S (y' - y)).sum = 0 := by
  have horth := hs.orthogonal y hy y' hy' hne
  have hsum : (∑ s ∈ S, productChar s (y' - y)) = 0 := by
    have h2 : Selector.gram productChar S y y'
        = ∑ s ∈ S, productChar s (y' - y) := by
      unfold Selector.gram
      exact Finset.sum_congr rfl
        (fun s _ => SquareBatch55A.star_mul_productChar55 s y y')
    rw [h2] at horth
    exact horth
  have h := hsum
  rw [Finset.sum] at h
  exact h

/-- 列消失：固定岸差处伙伴字符和为零（谱对对称侧）。 -/
theorem vals_sum_col {S Y : Finset (ZMod m × ZMod n × ZMod 5)}
    (hs : IsSpectralPair S Y)
    {s s' : ZMod m × ZMod n × ZMod 5}
    (hsS : s ∈ S) (hs'S : s' ∈ S) (hne : s ≠ s') :
    (vals Y (s' - s)).sum = 0 := by
  have horth := hs.symm.orthogonal s hsS s' hs'S hne
  have hsum : (∑ y ∈ Y, productChar y (s' - s)) = 0 := by
    have h2 : Selector.gram productChar Y s s'
        = ∑ y ∈ Y, productChar y (s' - s) := by
      unfold Selector.gram
      exact Finset.sum_congr rfl
        (fun y _ => SquareBatch55A.star_mul_productChar55 y s s')
    rw [h2] at horth
    exact horth
  have h := hsum
  rw [Finset.sum] at h
  exact h

/-- 六元消失分类（57A）套到字符值多重集。 -/
theorem vals_pattern_cases
    {T : Finset (ZMod m × ZMod n × ZMod 5)}
    {d : ZMod m × ZMod n × ZMod 5}
    (hT : T.card = 6) (hsum : (vals T d).sum = 0) :
    SquareBatch58A1.SixPatternNoExotic (vals T d)
      ∨ IsExoticPattern (vals T d) := by
  have hclass := six_classification
    (S := vals T d) (by rw [vals_card]; exact hT) hsum (by
      intro z hz
      rw [vals_mem_iff] at hz
      obtain ⟨x, -, rfl⟩ := hz
      exact ⟨m * n * 5, by
        exact mul_ne_zero (mul_ne_zero (NeZero.ne m)
          (NeZero.ne n)) (by norm_num),
        SquareBatch58A1.productChar_pow x d⟩)
  rcases hclass with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem count_vals_eq_filter_card
    (T : Finset (ZMod m × ZMod n × ZMod 5))
    (d : ZMod m × ZMod n × ZMod 5) (v : ℂ) :
    (vals T d).count v
      = (T.filter (fun x => v = productChar x d)).card := by
  classical
  unfold vals
  rw [Multiset.count_map]
  rfl

/-- 两不同点同字符值 ⇒ 该值计数至少 2。 -/
theorem two_le_count_vals
    {T : Finset (ZMod m × ZMod n × ZMod 5)}
    {d : ZMod m × ZMod n × ZMod 5} {x x' : ZMod m × ZMod n × ZMod 5}
    {v : ℂ} (hx : x ∈ T) (hx' : x' ∈ T) (hne : x ≠ x')
    (hv : productChar x d = v) (hv' : productChar x' d = v) :
    2 ≤ (vals T d).count v := by
  rw [count_vals_eq_filter_card]
  have hsub : ({x, x'} : Finset (ZMod m × ZMod n × ZMod 5))
      ⊆ T.filter (fun a => v = productChar a d) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_filter]
    rcases ha with rfl | rfl
    · exact ⟨hx, hv.symm⟩
    · exact ⟨hx', hv'.symm⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hcard
  exact hcard

theorem not_five_dvd_six_mul_mul (h5m : ¬ 5 ∣ m) (h5n : ¬ 5 ∣ n) :
    ¬ 5 ∣ 6 * m * n := by
  intro h
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp h
    with h | h
  · rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp h
      with h | h
    · norm_num at h
    · exact h5m h
  · exact h5n h

/-- `E = 6mn` 次幂提取 5-标签。 -/
theorem pow_E_productChar (x d : ZMod m × ZMod n × ZMod 5) :
    (productChar x d) ^ (6 * m * n) = labVal d (lab x) := by
  have hu : (ZMod.stdAddChar (x.1 * d.1)) ^ (6 * m * n) = 1 := by
    rw [show 6 * m * n = m * (6 * n) by ring, pow_mul,
      SquareBatch58A1.stdAddChar_pow_self, one_pow]
  have hv : (ZMod.stdAddChar (x.2.1 * d.2.1)) ^ (6 * m * n)
      = 1 := by
    rw [show 6 * m * n = n * (6 * m) by ring, pow_mul,
      SquareBatch58A1.stdAddChar_pow_self, one_pow]
  unfold productChar labVal lab
  rw [mul_pow, mul_pow, hu, hv, one_mul, one_mul]

/-- `mn` 次幂只剩 5-部分。 -/
theorem pow_mn_productChar (x d : ZMod m × ZMod n × ZMod 5) :
    (productChar x d) ^ (m * n)
      = (ZMod.stdAddChar (x.2.2 * d.2.2)) ^ (m * n) := by
  have hu : (ZMod.stdAddChar (x.1 * d.1)) ^ (m * n) = 1 := by
    rw [pow_mul, SquareBatch58A1.stdAddChar_pow_self, one_pow]
  have hv : (ZMod.stdAddChar (x.2.1 * d.2.1)) ^ (m * n) = 1 := by
    rw [mul_comm m n, pow_mul,
      SquareBatch58A1.stdAddChar_pow_self, one_pow]
  unfold productChar
  rw [mul_pow, mul_pow, hu, hv, one_mul, one_mul]

/-- 差的第三坐标非零时标签值单射。 -/
theorem labVal_inj (h5m : ¬ 5 ∣ m) (h5n : ¬ 5 ∣ n)
    {d : ZMod m × ZMod n × ZMod 5} (hd : d.2.2 ≠ 0) :
    Function.Injective (labVal d) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hc : ((6 * m * n : ℕ) : ZMod 5) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact not_five_dvd_six_mul_mul h5m h5n
  have hform : ∀ ℓ : ZMod 5,
      labVal d ℓ
        = ZMod.stdAddChar
            (((6 * m * n : ℕ) : ZMod 5) * (ℓ * d.2.2)) := by
    intro ℓ
    unfold labVal
    rw [← AddChar.map_nsmul_eq_pow]
    congr 1
    rw [nsmul_eq_mul]
  intro ℓ ℓ' h
  rw [hform, hform] at h
  have h2 := ZMod.injective_stdAddChar h
  have h3 : ℓ * d.2.2 = ℓ' * d.2.2 :=
    mul_left_cancel₀ hc h2
  exact mul_right_cancel₀ hd h3

/-- `E` 次幂多重集在标签值处的计数 = 标签计数。 -/
theorem count_pow_vals_labVal (h5m : ¬ 5 ∣ m) (h5n : ¬ 5 ∣ n)
    {T : Finset (ZMod m × ZMod n × ZMod 5)}
    {d : ZMod m × ZMod n × ZMod 5} (hd : d.2.2 ≠ 0)
    (ℓ : ZMod 5) :
    ((vals T d).map (· ^ (6 * m * n))).count (labVal d ℓ)
      = labCount T ℓ := by
  classical
  have hmap : (vals T d).map (· ^ (6 * m * n))
      = T.val.map (fun x => labVal d (lab x)) := by
    unfold vals
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro x _
    exact pow_E_productChar x d
  rw [hmap, Multiset.count_map]
  have hfilter : T.val.filter
        (fun x => labVal d ℓ = labVal d (lab x))
      = (T.filter (fun x => lab x = ℓ)).val := by
    change T.val.filter
          (fun x => labVal d ℓ = labVal d (lab x))
        = T.val.filter (fun x => lab x = ℓ)
    apply Multiset.filter_congr
    intro x _
    constructor
    · intro h
      exact (labVal_inj h5m h5n hd h).symm
    · intro h
      rw [h]
  rw [hfilter]
  rfl

/-- `E` 次幂多重集元素皆为某点标签值。 -/
theorem mem_pow_vals_lab
    {T : Finset (ZMod m × ZMod n × ZMod 5)}
    {d : ZMod m × ZMod n × ZMod 5} {v : ℂ}
    (hv : v ∈ (vals T d).map (· ^ (6 * m * n))) :
    ∃ x ∈ T, labVal d (lab x) = v := by
  rw [Multiset.mem_map] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [vals_mem_iff] at hw
  obtain ⟨x, hx, rfl⟩ := hw
  exact ⟨x, hx, (pow_E_productChar x d).symm⟩

theorem labCount_le_card (T : Finset (ZMod m × ZMod n × ZMod 5))
    (ℓ : ZMod 5) : labCount T ℓ ≤ T.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem one_le_labCount_of_mem
    {T : Finset (ZMod m × ZMod n × ZMod 5)}
    {x : ZMod m × ZMod n × ZMod 5} (hx : x ∈ T) :
    1 ≤ labCount T (lab x) := by
  unfold labCount
  exact Finset.card_pos.mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩

theorem two_labCount_add_le
    (T : Finset (ZMod m × ZMod n × ZMod 5))
    {ℓ ℓ' : ZMod 5} (hℓ : ℓ ≠ ℓ') :
    labCount T ℓ + labCount T ℓ' ≤ T.card := by
  unfold labCount
  have hdisj : Disjoint (T.filter (fun x => lab x = ℓ))
      (T.filter (fun x => lab x = ℓ')) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_filter] at hx hx'
    exact hℓ (hx.2.symm.trans hx'.2)
  have hunion : (T.filter (fun x => lab x = ℓ))
        ∪ (T.filter (fun x => lab x = ℓ')) ⊆ T :=
    Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  have hcard := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  exact hcard

/-- 标签计数 2 ⇒ 该标签恰两点。 -/
theorem labCount_eq_two_pair
    {T : Finset (ZMod m × ZMod n × ZMod 5)} {ℓ : ZMod 5}
    (h : labCount T ℓ = 2) :
    ∃ b b' : ZMod m × ZMod n × ZMod 5,
      b ∈ T ∧ b' ∈ T ∧ b ≠ b' ∧ lab b = ℓ ∧ lab b' = ℓ ∧
        ∀ z ∈ T, lab z = ℓ → z = b ∨ z = b' := by
  unfold labCount at h
  obtain ⟨b, b', hne, hfilter⟩ := Finset.card_eq_two.mp h
  have hb : b ∈ T.filter (fun x => lab x = ℓ) := by
    rw [hfilter]; simp
  have hb' : b' ∈ T.filter (fun x => lab x = ℓ) := by
    rw [hfilter]; simp
  rw [Finset.mem_filter] at hb hb'
  refine ⟨b, b', hb.1, hb'.1, hne, hb.2, hb'.2, fun z hz hzlab => ?_⟩
  have hzmem : z ∈ T.filter (fun x => lab x = ℓ) :=
    Finset.mem_filter.mpr ⟨hz, hzlab⟩
  rw [hfilter] at hzmem
  simpa using hzmem

/-! ### 模式的 `E` 次幂计数 -/

theorem even_E : Even (6 * m * n) :=
  ⟨3 * m * n, by ring⟩

theorem three_dvd_E : 3 ∣ 6 * m * n :=
  ⟨2 * m * n, by ring⟩

/-- 对径对模式：`E` 次幂计数皆偶。 -/
theorem count_pow_pairs {x y z v : ℂ} :
    Even (({x, -x, y, -y, z, -z} : Multiset ℂ).map
      (· ^ (6 * m * n)) |>.count v) := by
  have hneg : ∀ u : ℂ, (-u) ^ (6 * m * n) = u ^ (6 * m * n) :=
    fun u => even_E.neg_pow u
  have hmap : (({x, -x, y, -y, z, -z} : Multiset ℂ).map
        (· ^ (6 * m * n)))
      = {x ^ (6 * m * n), y ^ (6 * m * n), z ^ (6 * m * n)}
        + {x ^ (6 * m * n), y ^ (6 * m * n),
          z ^ (6 * m * n)} := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_add, Multiset.map_singleton, hneg,
      ← Multiset.singleton_add]
    ac_rfl
  rw [hmap, Multiset.count_add]
  exact ⟨_, rfl⟩

/-- 两三角形模式：`E` 次幂计数皆被 3 整除。 -/
theorem count_pow_triangles {x y α β v : ℂ}
    (hα : α ^ 2 + α + 1 = 0) (hβ : β ^ 2 + β + 1 = 0) :
    3 ∣ (({x, x * α, x * α ^ 2, y, y * β, y * β ^ 2}
      : Multiset ℂ).map (· ^ (6 * m * n)) |>.count v) := by
  obtain ⟨-, -, -, -, -, hαe⟩ := cube_prim_facts hα
  obtain ⟨-, -, -, -, -, hβe⟩ := cube_prim_facts hβ
  have hαE : α ^ (6 * m * n) = 1 := hαe _ three_dvd_E
  have hβE : β ^ (6 * m * n) = 1 := hβe _ three_dvd_E
  have hα2E : (α ^ 2) ^ (6 * m * n) = 1 := by
    rw [← pow_mul, mul_comm 2 (6 * m * n), pow_mul, hαE,
      one_pow]
  have hβ2E : (β ^ 2) ^ (6 * m * n) = 1 := by
    rw [← pow_mul, mul_comm 2 (6 * m * n), pow_mul, hβE,
      one_pow]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, mul_pow, hαE, hβE, hα2E, hβ2E,
    mul_one, Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> simp_all <;> omega

/-- exotic 模式的 `E` 次幂形与计数：分布 `{2,1,1,1,1}`。 -/
theorem exotic_pow_map (h5m : ¬ 5 ∣ m) (h5n : ¬ 5 ∣ n)
    {a θ : ℂ} (ha : a ≠ 0) (h5 : θ ^ 5 = 1) (hθ : θ ≠ 1) :
    ∃ β τ : ℂ, β = a ^ (6 * m * n) ∧ τ = θ ^ (6 * m * n) ∧
      β ≠ 0 ∧ τ ^ 5 = 1 ∧ τ ≠ 1 ∧
      (({a * θ, a * θ ^ 2, a * θ ^ 3, a * θ ^ 4,
          a * (-ω3 ^ 2), a * (-ω3)} : Multiset ℂ).map
        (· ^ (6 * m * n)))
        = {β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4, β, β} ∧
      (∀ i j : ℕ, i ≤ 4 → j ≤ 4 → i ≠ j →
        β * τ ^ i ≠ β * τ ^ j) ∧
      ({β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4, β, β}
        : Multiset ℂ).count β = 2 ∧
      ({β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4, β, β}
        : Multiset ℂ).count (β * τ) = 1 ∧
      ({β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4, β, β}
        : Multiset ℂ).count (β * τ ^ 2) = 1 ∧
      ({β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4, β, β}
        : Multiset ℂ).count (β * τ ^ 3) = 1 ∧
      ({β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4, β, β}
        : Multiset ℂ).count (β * τ ^ 4) = 1 := by
  set β : ℂ := a ^ (6 * m * n) with hβdef
  set τ : ℂ := θ ^ (6 * m * n) with hτdef
  have hβ0 : β ≠ 0 := pow_ne_zero _ ha
  have hτ5 : τ ^ 5 = 1 := by
    rw [hτdef, ← pow_mul, mul_comm (6 * m * n) 5, pow_mul, h5,
      one_pow]
  have hτ1 : τ ≠ 1 := by
    intro h
    rw [hτdef] at h
    exact not_five_dvd_six_mul_mul h5m h5n
      (SquareBatch58A1.five_dvd_of_pow_eq_one h5 hθ h)
  have hdistinct : ∀ i j : ℕ, i ≤ 4 → j ≤ 4 → i ≠ j →
      β * τ ^ i ≠ β * τ ^ j := by
    intro i j hi hj hij hEq
    exact hij (pow_inj_of_lt_five hτ5 hτ1 hi hj
      (mul_left_cancel₀ hβ0 hEq))
  have hωE : ∀ k : ℕ, (-(ω3 ^ k)) ^ (6 * m * n) = 1 := by
    intro k
    have h6 : (-(ω3 ^ k)) ^ 6 = 1 := by
      rw [show (-(ω3 ^ k)) ^ 6 = ((-(ω3 ^ k)) ^ 3) ^ 2 by ring,
        Odd.neg_pow (by decide : Odd 3)]
      have hωk : (ω3 ^ k) ^ 3 = 1 := by
        rw [← pow_mul, mul_comm k 3, pow_mul, ω3_pow_three,
          one_pow]
      rw [hωk]
      norm_num
    rw [show 6 * m * n = 6 * (m * n) by ring, pow_mul, h6,
      one_pow]
  have hmap : (({a * θ, a * θ ^ 2, a * θ ^ 3, a * θ ^ 4,
        a * (-ω3 ^ 2), a * (-ω3)} : Multiset ℂ).map
      (· ^ (6 * m * n)))
      = {β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4, β, β} := by
    have hterm : ∀ i : ℕ, (a * θ ^ i) ^ (6 * m * n)
        = β * τ ^ i := by
      intro i
      have hθpow : (θ ^ i) ^ (6 * m * n)
          = (θ ^ (6 * m * n)) ^ i := by
        rw [← pow_mul, mul_comm i (6 * m * n), pow_mul]
      rw [mul_pow, hθpow]
    have hterm1 : (a * θ) ^ (6 * m * n) = β * τ := by
      have h := hterm 1
      rwa [pow_one, pow_one] at h
    have htermω2 : (a * (-ω3 ^ 2)) ^ (6 * m * n) = β := by
      have e : (-ω3 ^ 2 : ℂ) = -(ω3 ^ 2) := by ring
      rw [e, mul_pow, hωE 2, mul_one]
    have htermω : (a * (-ω3)) ^ (6 * m * n) = β := by
      have e : (-ω3 : ℂ) = -(ω3 ^ 1) := by ring
      rw [e, mul_pow, hωE 1, mul_one]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, hterm1, hterm 2, hterm 3, hterm 4,
      htermω2, htermω]
  have hnodup5 : Multiset.Nodup
      ({β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4, β}
        : Multiset ℂ) := by
    have h12 : β * τ ≠ β * τ ^ 2 := by
      simpa using hdistinct 1 2 (by norm_num) (by norm_num)
        (by norm_num)
    have h13 : β * τ ≠ β * τ ^ 3 := by
      simpa using hdistinct 1 3 (by norm_num) (by norm_num)
        (by norm_num)
    have h14 : β * τ ≠ β * τ ^ 4 := by
      simpa using hdistinct 1 4 (by norm_num) (by norm_num)
        (by norm_num)
    have h10 : β * τ ≠ β := by
      simpa using hdistinct 1 0 (by norm_num) (by norm_num)
        (by norm_num)
    have h23 : β * τ ^ 2 ≠ β * τ ^ 3 :=
      hdistinct 2 3 (by norm_num) (by norm_num) (by norm_num)
    have h24 : β * τ ^ 2 ≠ β * τ ^ 4 :=
      hdistinct 2 4 (by norm_num) (by norm_num) (by norm_num)
    have h20 : β * τ ^ 2 ≠ β := by
      simpa using hdistinct 2 0 (by norm_num) (by norm_num)
        (by norm_num)
    have h34 : β * τ ^ 3 ≠ β * τ ^ 4 :=
      hdistinct 3 4 (by norm_num) (by norm_num) (by norm_num)
    have h30 : β * τ ^ 3 ≠ β := by
      simpa using hdistinct 3 0 (by norm_num) (by norm_num)
        (by norm_num)
    have h40 : β * τ ^ 4 ≠ β := by
      simpa using hdistinct 4 0 (by norm_num) (by norm_num)
        (by norm_num)
    simp only [Multiset.insert_eq_cons, Multiset.nodup_cons,
      Multiset.mem_cons, Multiset.mem_singleton,
      Multiset.nodup_singleton, not_or]
    exact ⟨⟨h12, h13, h14, h10⟩, ⟨h23, h24, h20⟩,
      ⟨h34, h30⟩, h40, trivial⟩
  have hsplit : ({β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4,
        β, β} : Multiset ℂ)
      = {β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4, β} + {β} :=
    rfl
  have hcountβ : ({β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4,
        β, β} : Multiset ℂ).count β = 2 := by
    rw [hsplit, Multiset.count_add,
      Multiset.count_eq_one_of_mem hnodup5 (by simp),
      Multiset.count_singleton_self]
  have hcounti : ∀ i : ℕ, i ≤ 4 → i ≠ 0 →
      ({β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4, β, β}
        : Multiset ℂ).count (β * τ ^ i) = 1 := by
    intro i hi hi0
    rw [hsplit, Multiset.count_add]
    have hmem : β * τ ^ i ∈
        ({β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4, β}
          : Multiset ℂ) := by
      have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      interval_cases i <;> simp
    have hne : β * τ ^ i ≠ β := by
      simpa using hdistinct i 0 hi (by norm_num) hi0
    rw [Multiset.count_eq_one_of_mem hnodup5 hmem,
      Multiset.count_singleton]
    simp [hne]
  exact ⟨β, τ, rfl, rfl, hβ0, hτ5, hτ1, hmap, hdistinct,
    hcountβ, by simpa using hcounti 1 (by norm_num) (by norm_num),
    hcounti 2 (by norm_num) (by norm_num),
    hcounti 3 (by norm_num) (by norm_num),
    hcounti 4 (by norm_num) (by norm_num)⟩

end Product
/-- 对径对多重集在取负下计数不变。 -/
theorem count_neg_pairs {x y z v : ℂ} :
    ({x, -x, y, -y, z, -z} : Multiset ℂ).count (-v)
      = ({x, -x, y, -y, z, -z} : Multiset ℂ).count v := by
  have e1 : (-v = x) ↔ v = -x := by rw [neg_eq_iff_eq_neg]
  have e2 : (-v = -x) ↔ v = x := by rw [neg_inj]
  have e3 : (-v = y) ↔ v = -y := by rw [neg_eq_iff_eq_neg]
  have e4 : (-v = -y) ↔ v = y := by rw [neg_inj]
  have e5 : (-v = z) ↔ v = -z := by rw [neg_eq_iff_eq_neg]
  have e6 : (-v = -z) ↔ v = z := by rw [neg_inj]
  simp only [Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton, e1, e2, e3, e4, e5, e6]
  ac_rfl

/-! ## §2 Thm 10.7：exotic 行排除（真谱对约束） -/

section Main

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- **Bell Thm 10.7（乘积形，`v₅ = 1`）**：六点岸 `S` 与真实
谱伙伴 `Y`，任一伙伴差处字符值多重集不是 exotic。
不假设 primitive；`5 ∤ m, n`。 -/
theorem not_exotic_of_spectral59 (h5m : ¬ 5 ∣ m) (h5n : ¬ 5 ∣ n)
    {S Y : Finset (ZMod m × ZMod n × ZMod 5)}
    (hS : S.card = 6) (hs : IsSpectralPair S Y)
    {y y' : ZMod m × ZMod n × ZMod 5}
    (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y ≠ y') :
    ¬ IsExoticPattern (vals S (y' - y)) := by
  intro hex
  obtain ⟨a, θ, ha, hθ5, hθ1, hSeq⟩ := hex
  have hYcard : Y.card = 6 := by rw [← hs.card_eq, hS]
  have hθ0 : θ ≠ 0 := by
    intro e
    rw [e] at hθ5
    norm_num at hθ5
  -- 差的第三坐标非零，否则 θ 的阶整除 mn
  have hd3 : (y' - y).2.2 ≠ 0 := by
    intro hd0
    have hmem1 : a * θ ∈ vals S (y' - y) := by
      rw [hSeq]; simp
    have hmem2 : a * θ ^ 2 ∈ vals S (y' - y) := by
      rw [hSeq]; simp
    rw [vals_mem_iff] at hmem1 hmem2
    obtain ⟨s1, -, h1⟩ := hmem1
    obtain ⟨s2, -, h2⟩ := hmem2
    have hθeq : θ = productChar (s2 - s1) (y' - y) := by
      have hEq : a * θ * θ
          = a * θ * productChar (s2 - s1) (y' - y) := by
        calc a * θ * θ = a * θ ^ 2 := by ring
          _ = productChar s2 (y' - y) := h2.symm
          _ = productChar s1 (y' - y)
              * productChar (s2 - s1) (y' - y) :=
            productChar_sub_left59 s2 s1 (y' - y)
          _ = a * θ * productChar (s2 - s1) (y' - y) := by
            rw [h1]
      exact mul_left_cancel₀ (mul_ne_zero ha hθ0) hEq
    have hpow : θ ^ (m * n) = 1 := by
      rw [hθeq, pow_mn_productChar, hd0]
      simp
    have hdvd : 5 ∣ m * n :=
      SquareBatch58A1.five_dvd_of_pow_eq_one hθ5 hθ1 hpow
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp
      hdvd with h | h
    · exact h5m h
    · exact h5n h
  have hlabY : lab y ≠ lab y' := by
    intro h
    apply hd3
    have : lab (y' - y) = 0 := by
      rw [lab_sub, h, sub_self]
    exact this
  -- exotic 行的 E 次幂形
  obtain ⟨β, τ, -, -, hβ0, hτ5, hτ1, hmap_ex, hdistinct,
    hcountβ, hcountτ1, hcountτ2, hcountτ3, hcountτ4⟩ :=
    exotic_pow_map h5m h5n ha hθ5 hθ1
  have hmap_eq : (vals S (y' - y)).map (· ^ (6 * m * n))
      = {β * τ, β * τ ^ 2, β * τ ^ 3, β * τ ^ 4, β, β} := by
    rw [hSeq]
    exact hmap_ex
  -- S 标签分布 {2,1,1,1,1}：取各标签代表点
  have hmemβ : β ∈ (vals S (y' - y)).map (· ^ (6 * m * n)) := by
    rw [hmap_eq]; simp
  have hmemτ1 : β * τ
      ∈ (vals S (y' - y)).map (· ^ (6 * m * n)) := by
    rw [hmap_eq]; simp
  have hmemτ2 : β * τ ^ 2
      ∈ (vals S (y' - y)).map (· ^ (6 * m * n)) := by
    rw [hmap_eq]; simp
  have hmemτ3 : β * τ ^ 3
      ∈ (vals S (y' - y)).map (· ^ (6 * m * n)) := by
    rw [hmap_eq]; simp
  have hmemτ4 : β * τ ^ 4
      ∈ (vals S (y' - y)).map (· ^ (6 * m * n)) := by
    rw [hmap_eq]; simp
  obtain ⟨p0, hp0S, hp0⟩ := mem_pow_vals_lab hmemβ
  obtain ⟨p1, hp1S, hp1⟩ := mem_pow_vals_lab hmemτ1
  obtain ⟨p2, hp2S, hp2⟩ := mem_pow_vals_lab hmemτ2
  obtain ⟨p3, hp3S, hp3⟩ := mem_pow_vals_lab hmemτ3
  obtain ⟨p4, hp4S, hp4⟩ := mem_pow_vals_lab hmemτ4
  -- 标签两两不同
  have hlab_ne : ∀ {u u' : ZMod m × ZMod n × ZMod 5}
      {i j : ℕ}, i ≤ 4 → j ≤ 4 → i ≠ j →
      labVal (y' - y) (lab u) = β * τ ^ i →
      labVal (y' - y) (lab u') = β * τ ^ j →
      lab u ≠ lab u' := by
    intro u u' i j hi hj hij hu hu' hlab
    apply hdistinct i j hi hj hij
    rw [← hu, ← hu', hlab]
  have hlab10 : lab p1 ≠ lab p0 := by
    apply hlab_ne (i := 1) (j := 0) (by norm_num) (by norm_num)
      (by norm_num)
    · simpa using hp1
    · simpa using hp0
  have hlab20 : lab p2 ≠ lab p0 := by
    apply hlab_ne (i := 2) (j := 0) (by norm_num) (by norm_num)
      (by norm_num)
    · exact hp2
    · simpa using hp0
  have hlab30 : lab p3 ≠ lab p0 := by
    apply hlab_ne (i := 3) (j := 0) (by norm_num) (by norm_num)
      (by norm_num)
    · exact hp3
    · simpa using hp0
  have hlab40 : lab p4 ≠ lab p0 := by
    apply hlab_ne (i := 4) (j := 0) (by norm_num) (by norm_num)
      (by norm_num)
    · exact hp4
    · simpa using hp0
  have hlab12 : lab p1 ≠ lab p2 := by
    apply hlab_ne (i := 1) (j := 2) (by norm_num) (by norm_num)
      (by norm_num)
    · simpa using hp1
    · exact hp2
  have hlab13 : lab p1 ≠ lab p3 := by
    apply hlab_ne (i := 1) (j := 3) (by norm_num) (by norm_num)
      (by norm_num)
    · simpa using hp1
    · exact hp3
  have hlab14 : lab p1 ≠ lab p4 := by
    apply hlab_ne (i := 1) (j := 4) (by norm_num) (by norm_num)
      (by norm_num)
    · simpa using hp1
    · exact hp4
  have hlab23 : lab p2 ≠ lab p3 := by
    apply hlab_ne (i := 2) (j := 3) (by norm_num) (by norm_num)
      (by norm_num) hp2 hp3
  have hlab24 : lab p2 ≠ lab p4 := by
    apply hlab_ne (i := 2) (j := 4) (by norm_num) (by norm_num)
      (by norm_num) hp2 hp4
  have hlab34 : lab p3 ≠ lab p4 := by
    apply hlab_ne (i := 3) (j := 4) (by norm_num) (by norm_num)
      (by norm_num) hp3 hp4
  -- 标签计数
  have hcount_p0 : labCount S (lab p0) = 2 := by
    rw [← count_pow_vals_labVal h5m h5n hd3 (lab p0), hp0,
      hmap_eq]
    exact hcountβ
  have hcount_p1 : labCount S (lab p1) = 1 := by
    rw [← count_pow_vals_labVal h5m h5n hd3 (lab p1), hp1,
      hmap_eq]
    exact hcountτ1
  -- 双点对
  obtain ⟨s5, s6, hs5S, hs6S, hs56ne, hlab_s5, hlab_s6,
    huniq_s⟩ := labCount_eq_two_pair hcount_p0
  -- 每个跨标签伙伴差的行仍 exotic
  have hcross_exotic : ∀ z z' : ZMod m × ZMod n × ZMod 5,
      z ∈ Y → z' ∈ Y → lab z ≠ lab z' →
      IsExoticPattern (vals S (z' - z)) := by
    intro z z' hz hz' hlab
    have hd'3 : (z' - z).2.2 ≠ 0 := by
      intro hd0
      apply hlab
      have h0 : lab (z' - z) = 0 := hd0
      rw [lab_sub, sub_eq_zero] at h0
      exact h0.symm
    rcases vals_pattern_cases hS
        (vals_sum_row hs hz hz' (fun e => hlab (by rw [e])))
      with hpat | hexotic
    · exfalso
      rcases hpat with hpairs | htri
      · obtain ⟨x, yv, zv, -, -, -, hSeqp⟩ := hpairs
        have heven : Even (labCount S (lab p1)) := by
          rw [← count_pow_vals_labVal h5m h5n hd'3 (lab p1),
            hSeqp]
          exact count_pow_pairs
        rw [hcount_p1] at heven
        obtain ⟨k, hk⟩ := heven
        omega
      · obtain ⟨x, yv, α, βv, -, -, hα, hβv, hSeqt⟩ := htri
        have hdiv : 3 ∣ labCount S (lab p1) := by
          rw [← count_pow_vals_labVal h5m h5n hd'3 (lab p1),
            hSeqt]
          exact count_pow_triangles hα hβv
        rw [hcount_p1] at hdiv
        norm_num at hdiv
    · exact hexotic
  -- 双点对差在跨标签差处比值为本原三次根
  have hcross_ratio : ∀ z z' : ZMod m × ZMod n × ZMod 5,
      z ∈ Y → z' ∈ Y → lab z ≠ lab z' →
      productChar (s5 - s6) (z' - z) ≠ 1 ∧
        (productChar (s5 - s6) (z' - z)) ^ 3 = 1 := by
    intro z z' hz hz' hlab
    have hd'3 : (z' - z).2.2 ≠ 0 := by
      intro hd0
      apply hlab
      have h0 : lab (z' - z) = 0 := hd0
      rw [lab_sub, sub_eq_zero] at h0
      exact h0.symm
    obtain ⟨a', θ', ha', hθ'5, hθ'1, hSeq'⟩ :=
      hcross_exotic z z' hz hz' hlab
    obtain ⟨β', τ', hβ'eq, hτ'eq, -, -, -, hmap_ex',
      hdistinct', hcountβ', hcountτ'1, hcountτ'2,
      hcountτ'3, hcountτ'4⟩ :=
      exotic_pow_map h5m h5n ha' hθ'5 hθ'1
    have hmap_eq' : (vals S (z' - z)).map (· ^ (6 * m * n))
        = {β' * τ', β' * τ' ^ 2, β' * τ' ^ 3, β' * τ' ^ 4,
          β', β'} := by
      rw [hSeq']
      exact hmap_ex'
    have hv5ne : productChar s5 (z' - z)
        ≠ productChar s6 (z' - z) := by
      intro hEq
      have hge : 2 ≤ (vals S (z' - z)).count
          (productChar s5 (z' - z)) :=
        two_le_count_vals hs5S hs6S hs56ne rfl hEq.symm
      rw [hSeq'] at hge
      have hle := (Multiset.nodup_iff_count_le_one.mp
        (exotic_nodup ha' hθ'5 hθ'1))
        (productChar s5 (z' - z))
      omega
    -- 双点值只能是 exotic 的两个六次根元
    have hval_mem : ∀ {s : ZMod m × ZMod n × ZMod 5},
        s ∈ S → lab s = lab p0 →
        productChar s (z' - z) = a' * (-ω3 ^ 2) ∨
          productChar s (z' - z) = a' * (-ω3) := by
      intro s hsS hlab_s
      have hmem : productChar s (z' - z) ∈ vals S (z' - z) :=
        vals_mem_iff.mpr ⟨s, hsS, rfl⟩
      rw [hSeq'] at hmem
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton]
        at hmem
      have hcount2 : ((vals S (z' - z)).map
            (· ^ (6 * m * n))).count (labVal (z' - z) (lab p0))
          = 2 := by
        rw [count_pow_vals_labVal h5m h5n hd'3 (lab p0)]
        exact hcount_p0
      have hpow_s : (productChar s (z' - z)) ^ (6 * m * n)
          = labVal (z' - z) (lab p0) := by
        rw [pow_E_productChar, hlab_s]
      rcases hmem with h | h | h | h | h | h
      · exfalso
        rw [← hpow_s, h] at hcount2
        have hterm : (a' * θ') ^ (6 * m * n) = β' * τ' := by
          rw [mul_pow, ← hβ'eq, ← hτ'eq]
        rw [hterm, hmap_eq'] at hcount2
        rw [hcountτ'1] at hcount2
        norm_num at hcount2
      · exfalso
        rw [← hpow_s, h] at hcount2
        have hterm : (a' * θ' ^ 2) ^ (6 * m * n)
            = β' * τ' ^ 2 := by
          have hθpow : (θ' ^ 2) ^ (6 * m * n)
              = (θ' ^ (6 * m * n)) ^ 2 := by
            rw [← pow_mul, mul_comm 2 (6 * m * n), pow_mul]
          rw [mul_pow, hθpow, ← hβ'eq, ← hτ'eq]
        rw [hterm, hmap_eq'] at hcount2
        rw [hcountτ'2] at hcount2
        norm_num at hcount2
      · exfalso
        rw [← hpow_s, h] at hcount2
        have hterm : (a' * θ' ^ 3) ^ (6 * m * n)
            = β' * τ' ^ 3 := by
          have hθpow : (θ' ^ 3) ^ (6 * m * n)
              = (θ' ^ (6 * m * n)) ^ 3 := by
            rw [← pow_mul, mul_comm 3 (6 * m * n), pow_mul]
          rw [mul_pow, hθpow, ← hβ'eq, ← hτ'eq]
        rw [hterm, hmap_eq'] at hcount2
        rw [hcountτ'3] at hcount2
        norm_num at hcount2
      · exfalso
        rw [← hpow_s, h] at hcount2
        have hterm : (a' * θ' ^ 4) ^ (6 * m * n)
            = β' * τ' ^ 4 := by
          have hθpow : (θ' ^ 4) ^ (6 * m * n)
              = (θ' ^ (6 * m * n)) ^ 4 := by
            rw [← pow_mul, mul_comm 4 (6 * m * n), pow_mul]
          rw [mul_pow, hθpow, ← hβ'eq, ← hτ'eq]
        rw [hterm, hmap_eq'] at hcount2
        rw [hcountτ'4] at hcount2
        norm_num at hcount2
      · exact Or.inl h
      · exact Or.inr h
    have hv5 := hval_mem hs5S hlab_s5
    have hv6 := hval_mem hs6S hlab_s6
    have hPne : productChar (s5 - s6) (z' - z) ≠ 1 := by
      intro hP
      apply hv5ne
      rw [productChar_sub_left59 s5 s6 (z' - z), hP, mul_one]
    have hcube : (productChar s5 (z' - z)) ^ 3
        = (productChar s6 (z' - z)) ^ 3 := by
      have hωcube : ∀ k : ℕ, (-(ω3 ^ k)) ^ 3 = -1 := by
        intro k
        rw [Odd.neg_pow (by decide : Odd 3), ← pow_mul,
          mul_comm k 3, pow_mul, ω3_pow_three, one_pow]
      rcases hv5 with h | h <;> rcases hv6 with h' | h' <;>
        rw [h, h'] <;>
        simp only [mul_pow,
          show (-ω3 ^ 2 : ℂ) = -(ω3 ^ 2) by ring,
          show (-ω3 : ℂ) = -(ω3 ^ 1) by ring, hωcube]
    have hPcube : (productChar (s5 - s6) (z' - z)) ^ 3 = 1 := by
      have hP : productChar (s5 - s6) (z' - z)
          = productChar s5 (z' - z)
            / productChar s6 (z' - z) := by
        rw [eq_comm, div_eq_iff
          (SquareBatch55A.productChar_ne_zero55 s6 (z' - z)),
          mul_comm]
        exact productChar_sub_left59 s5 s6 (z' - z)
      rw [hP, div_pow, hcube, div_self
        (pow_ne_zero 3
          (SquareBatch55A.productChar_ne_zero55 s6 (z' - z)))]
    exact ⟨hPne, hPcube⟩
  -- Y 至多占三个标签（鸽巢）
  have hY_no_four : ∀ z1 z2 z3 z4 : ZMod m × ZMod n × ZMod 5,
      z1 ∈ Y → z2 ∈ Y → z3 ∈ Y → z4 ∈ Y →
      lab z1 ≠ lab z2 → lab z1 ≠ lab z3 → lab z1 ≠ lab z4 →
      lab z2 ≠ lab z3 → lab z2 ≠ lab z4 → lab z3 ≠ lab z4 →
      False := by
    intro z1 z2 z3 z4 hz1 hz2 hz3 hz4 h12 h13 h14 h23 h24 h34
    have hratio : ∀ {u u' : ZMod m × ZMod n × ZMod 5},
        u ∈ Y → u' ∈ Y → lab u ≠ lab u' →
        productChar u (s5 - s6) / productChar u' (s5 - s6) ≠ 1 ∧
          (productChar u (s5 - s6)
            / productChar u' (s5 - s6)) ^ 3 = 1 := by
      intro u u' hu hu' hlab
      have hEq : productChar u (s5 - s6)
            / productChar u' (s5 - s6)
          = productChar (s5 - s6) (u - u') := by
        rw [productChar_sub_left59 u u' (s5 - s6),
          mul_div_cancel_left₀ _
            (SquareBatch55A.productChar_ne_zero55 u' (s5 - s6)),
          productChar_symm59]
      rw [hEq]
      exact hcross_ratio u' u hu' hu (Ne.symm hlab)
    exact four_ratio_impossible
      ⟨SquareBatch55A.productChar_ne_zero55 z1 (s5 - s6),
        SquareBatch55A.productChar_ne_zero55 z2 (s5 - s6),
        SquareBatch55A.productChar_ne_zero55 z3 (s5 - s6),
        SquareBatch55A.productChar_ne_zero55 z4 (s5 - s6)⟩
      (hratio hz1 hz2 h12) (hratio hz1 hz3 h13)
      (hratio hz1 hz4 h14) (hratio hz2 hz3 h23)
      (hratio hz2 hz4 h24) (hratio hz3 hz4 h34)
  -- exotic 列不可能（会给出 Y 四个不同标签点）
  have no_exotic_col : ∀ {δ : ZMod m × ZMod n × ZMod 5},
      δ.2.2 ≠ 0 → ¬ IsExoticPattern (vals Y δ) := by
    intro δ hδ hex
    obtain ⟨a', θ', ha', hθ'5, hθ'1, hSeq'⟩ := hex
    obtain ⟨β', τ', -, -, -, -, -, hmap_ex', hdistinct',
      -, -, -, -, -⟩ := exotic_pow_map h5m h5n ha' hθ'5 hθ'1
    have hmap_eq' : (vals Y δ).map (· ^ (6 * m * n))
        = {β' * τ', β' * τ' ^ 2, β' * τ' ^ 3, β' * τ' ^ 4,
          β', β'} := by
      rw [hSeq']
      exact hmap_ex'
    have hmem1 : β' * τ' ∈ (vals Y δ).map (· ^ (6 * m * n)) := by
      rw [hmap_eq']; simp
    have hmem2 : β' * τ' ^ 2
        ∈ (vals Y δ).map (· ^ (6 * m * n)) := by
      rw [hmap_eq']; simp
    have hmem3 : β' * τ' ^ 3
        ∈ (vals Y δ).map (· ^ (6 * m * n)) := by
      rw [hmap_eq']; simp
    have hmem4 : β' * τ' ^ 4
        ∈ (vals Y δ).map (· ^ (6 * m * n)) := by
      rw [hmap_eq']; simp
    obtain ⟨q1, hq1Y, hq1⟩ := mem_pow_vals_lab hmem1
    obtain ⟨q2, hq2Y, hq2⟩ := mem_pow_vals_lab hmem2
    obtain ⟨q3, hq3Y, hq3⟩ := mem_pow_vals_lab hmem3
    obtain ⟨q4, hq4Y, hq4⟩ := mem_pow_vals_lab hmem4
    have hlab_ne' : ∀ {u u' : ZMod m × ZMod n × ZMod 5}
        {i j : ℕ}, i ≤ 4 → j ≤ 4 → i ≠ j →
        labVal δ (lab u) = β' * τ' ^ i →
        labVal δ (lab u') = β' * τ' ^ j →
        lab u ≠ lab u' := by
      intro u u' i j hi hj hij hu hu' hlab
      apply hdistinct' i j hi hj hij
      rw [← hu, ← hu', hlab]
    exact hY_no_four q1 q2 q3 q4 hq1Y hq2Y hq3Y hq4Y
      (hlab_ne' (i := 1) (j := 2) (by norm_num) (by norm_num)
        (by norm_num) (by simpa using hq1) hq2)
      (hlab_ne' (i := 1) (j := 3) (by norm_num) (by norm_num)
        (by norm_num) (by simpa using hq1) hq3)
      (hlab_ne' (i := 1) (j := 4) (by norm_num) (by norm_num)
        (by norm_num) (by simpa using hq1) hq4)
      (hlab_ne' (i := 2) (j := 3) (by norm_num) (by norm_num)
        (by norm_num) hq2 hq3)
      (hlab_ne' (i := 2) (j := 4) (by norm_num) (by norm_num)
        (by norm_num) hq2 hq4)
      (hlab_ne' (i := 3) (j := 4) (by norm_num) (by norm_num)
        (by norm_num) hq3 hq4)
  -- Y 标签计数二分：皆偶或皆被 3 整除
  have hdich : (∀ ℓ : ZMod 5, Even (labCount Y ℓ))
      ∨ (∀ ℓ : ZMod 5, 3 ∣ labCount Y ℓ) := by
    have hp12ne : p1 ≠ p2 := fun e => hlab12 (by rw [e])
    have hδ3 : (p2 - p1).2.2 ≠ 0 := by
      intro hd0
      apply hlab12
      have h0 : lab (p2 - p1) = 0 := hd0
      rw [lab_sub, sub_eq_zero] at h0
      exact h0.symm
    rcases vals_pattern_cases hYcard
        (vals_sum_col hs hp1S hp2S hp12ne) with hpat | hexotic
    · rcases hpat with hpairs | htri
      · obtain ⟨x, yv, zv, -, -, -, hSeqp⟩ := hpairs
        refine Or.inl (fun ℓ => ?_)
        rw [← count_pow_vals_labVal h5m h5n hδ3 ℓ, hSeqp]
        exact count_pow_pairs
      · obtain ⟨x, yv, α, βv, -, -, hα, hβv, hSeqt⟩ := htri
        refine Or.inr (fun ℓ => ?_)
        rw [← count_pow_vals_labVal h5m h5n hδ3 ℓ, hSeqt]
        exact count_pow_triangles hα hβv
    · exact absurd hexotic (no_exotic_col hδ3)
  rcases hdich with heven | hdiv3
  · -- 皆偶：Y 有二点标签类，对径配对加法一致性矛盾
    have hcount_y_even := heven (lab y)
    have hcount_y'_even := heven (lab y')
    have hcount_y_ge : 1 ≤ labCount Y (lab y) :=
      one_le_labCount_of_mem hy
    have hcount_y'_ge : 1 ≤ labCount Y (lab y') :=
      one_le_labCount_of_mem hy'
    have hsum_le : labCount Y (lab y) + labCount Y (lab y') ≤ 6 := by
      have h := two_labCount_add_le Y hlabY
      rw [hYcard] at h
      exact h
    obtain ⟨b, b', hbY, hb'Y, hbne, hlab_bb', huniq_b,
      hcount_b⟩ :
        ∃ b b' : ZMod m × ZMod n × ZMod 5,
          b ∈ Y ∧ b' ∈ Y ∧ b ≠ b' ∧ lab b = lab b' ∧
            (∀ z ∈ Y, lab z = lab b → z = b ∨ z = b') ∧
            labCount Y (lab b) = 2 := by
      obtain ⟨ky, hky⟩ := hcount_y_even
      obtain ⟨ky', hky'⟩ := hcount_y'_even
      have hcases : labCount Y (lab y) = 2
          ∨ labCount Y (lab y') = 2 := by omega
      rcases hcases with h2 | h2
      · obtain ⟨b, b', hbY, hb'Y, hbne, hlab_b, hlab_b',
          huniq⟩ := labCount_eq_two_pair h2
        exact ⟨b, b', hbY, hb'Y, hbne,
          hlab_b.trans hlab_b'.symm,
          fun z hz hzlab => huniq z hz (hzlab.trans hlab_b),
          by rw [hlab_b]; exact h2⟩
      · obtain ⟨b, b', hbY, hb'Y, hbne, hlab_b, hlab_b',
          huniq⟩ := labCount_eq_two_pair h2
        exact ⟨b, b', hbY, hb'Y, hbne,
          hlab_b.trans hlab_b'.symm,
          fun z hz hzlab => huniq z hz (hzlab.trans hlab_b),
          by rw [hlab_b]; exact h2⟩
    -- 二点类差在每个跨标签 S 差处字符值为 -1
    have hpair : ∀ {u u' : ZMod m × ZMod n × ZMod 5},
        u ∈ S → u' ∈ S → lab u ≠ lab u' →
        productChar (b' - b) (u' - u) = -1 := by
      intro u u' hu hu' hlab
      have hδ3 : (u' - u).2.2 ≠ 0 := by
        intro hd0
        apply hlab
        have h0 : lab (u' - u) = 0 := hd0
        rw [lab_sub, sub_eq_zero] at h0
        exact h0.symm
      have hune : u ≠ u' := fun e => hlab (by rw [e])
      rcases vals_pattern_cases hYcard
          (vals_sum_col hs hu hu' hune) with hpat | hexotic
      · rcases hpat with hpairs | htri
        · obtain ⟨x, yv, zv, -, -, -, hSeqp⟩ := hpairs
          have hv0 : productChar b (u' - u) ≠ 0 :=
            SquareBatch55A.productChar_ne_zero55 b (u' - u)
          have hcount_neg : (vals Y (u' - u)).count
                (-(productChar b (u' - u)))
              = (vals Y (u' - u)).count
                (productChar b (u' - u)) := by
            rw [hSeqp]
            exact count_neg_pairs
          have hpos : 0 < (vals Y (u' - u)).count
              (productChar b (u' - u)) :=
            Multiset.count_pos.mpr
              (vals_mem_iff.mpr ⟨b, hbY, rfl⟩)
          have hpos_neg : 0 < (vals Y (u' - u)).count
              (-(productChar b (u' - u))) := by
            rw [hcount_neg]
            exact hpos
          have hmem_neg : -(productChar b (u' - u))
              ∈ vals Y (u' - u) :=
            Multiset.count_pos.mp hpos_neg
          rw [vals_mem_iff] at hmem_neg
          obtain ⟨b'', hb''Y, hval⟩ := hmem_neg
          have hlab_b'' : lab b'' = lab b := by
            apply labVal_inj h5m h5n hδ3
            rw [← pow_E_productChar, ← pow_E_productChar, hval,
              even_E.neg_pow]
          have hb''eq : b'' = b ∨ b'' = b' :=
            huniq_b b'' hb''Y hlab_b''
          have hb''ne : b'' ≠ b := by
            intro e
            subst e
            apply hv0
            linear_combination (1 / 2 : ℂ) * hval
          have hb''b' : b'' = b' := by
            rcases hb''eq with h | h
            · exact absurd h hb''ne
            · exact h
          subst hb''b'
          have hEq : productChar b (u' - u)
                * productChar (b'' - b) (u' - u)
              = productChar b (u' - u) * (-1) := by
            rw [← productChar_sub_left59 b'' b (u' - u), hval]
            ring
          exact mul_left_cancel₀ hv0 hEq
        · obtain ⟨x, yv, α, βv, -, -, hα, hβv, hSeqt⟩ := htri
          exfalso
          have hdiv : 3 ∣ labCount Y (lab b) := by
            rw [← count_pow_vals_labVal h5m h5n hδ3 (lab b),
              hSeqt]
            exact count_pow_triangles hα hβv
          rw [hcount_b] at hdiv
          norm_num at hdiv
      · exact absurd hexotic (no_exotic_col hδ3)
    have e12 : productChar (b' - b) (p2 - p1) = -1 :=
      hpair hp1S hp2S hlab12
    have e23 : productChar (b' - b) (p3 - p2) = -1 :=
      hpair hp2S hp3S hlab23
    have e13 : productChar (b' - b) (p3 - p1) = -1 :=
      hpair hp1S hp3S hlab13
    rw [show p3 - p1 = (p2 - p1) + (p3 - p2) by abel,
      SquareBatch55A.productChar_add_right55, e12, e23] at e13
    norm_num at e13
  · -- 皆被 3 整除：Y 有三点标签类，鸽巢矛盾
    have hcount_y_div := hdiv3 (lab y)
    have hcount_y_ge : 1 ≤ labCount Y (lab y) :=
      one_le_labCount_of_mem hy
    have hcount_y'_ge : 1 ≤ labCount Y (lab y') :=
      one_le_labCount_of_mem hy'
    have hsum_le : labCount Y (lab y) + labCount Y (lab y') ≤ 6 := by
      have h := two_labCount_add_le Y hlabY
      rw [hYcard] at h
      exact h
    have hcount_y : labCount Y (lab y) = 3 := by
      obtain ⟨k, hk⟩ := hcount_y_div
      omega
    obtain ⟨b, b', hbY, hb'Y, hbne, hlab_bb', hcount_b⟩ :
        ∃ b b' : ZMod m × ZMod n × ZMod 5,
          b ∈ Y ∧ b' ∈ Y ∧ b ≠ b' ∧ lab b = lab b' ∧
            labCount Y (lab b) = 3 := by
      have hcard_filter : (Y.filter (fun x => lab x = lab y)).card
          = 3 := hcount_y
      have hone : 1 < (Y.filter (fun x => lab x = lab y)).card := by
        rw [hcard_filter]; norm_num
      obtain ⟨b, b', hb, hb', hbne⟩ :=
        Finset.one_lt_card_iff.mp hone
      rw [Finset.mem_filter] at hb hb'
      exact ⟨b, b', hb.1, hb'.1, hbne, hb.2.trans hb'.2.symm,
        by rw [hb.2]; exact hcount_y⟩
    -- 三点类差在单标签点两两差处比值为本原三次根
    have htri : ∀ {u u' : ZMod m × ZMod n × ZMod 5},
        u ∈ S → u' ∈ S → lab u ≠ lab u' →
        productChar (u - u') (b' - b) ≠ 1 ∧
          (productChar (u - u') (b' - b)) ^ 3 = 1 := by
      intro u u' hu hu' hlab
      have hδ3 : (u - u').2.2 ≠ 0 := by
        intro hd0
        apply hlab
        have h0 : lab (u - u') = 0 := hd0
        rw [lab_sub, sub_eq_zero] at h0
        exact h0
      have hune : u' ≠ u := fun e => hlab (by rw [e])
      rcases vals_pattern_cases hYcard
          (vals_sum_col hs hu' hu hune) with hpat | hexotic
      · rcases hpat with hpairs | htri
        · obtain ⟨x, yv, zv, -, -, -, hSeqp⟩ := hpairs
          exfalso
          have heven : Even (labCount Y (lab b)) := by
            rw [← count_pow_vals_labVal h5m h5n hδ3 (lab b),
              hSeqp]
            exact count_pow_pairs
          rw [hcount_b] at heven
          obtain ⟨k, hk⟩ := heven
          omega
        · obtain ⟨x, yv, α, βv, hx, hyv, hα, hβv, hSeqt⟩ := htri
          obtain ⟨-, -, -, -, hα3, hαe⟩ := cube_prim_facts hα
          obtain ⟨-, -, -, -, hβ3, hβe⟩ := cube_prim_facts hβv
          have hαE : α ^ (6 * m * n) = 1 := hαe _ three_dvd_E
          have hβE : βv ^ (6 * m * n) = 1 := hβe _ three_dvd_E
          have hα2E : (α ^ 2) ^ (6 * m * n) = 1 := by
            rw [← pow_mul, mul_comm 2 (6 * m * n), pow_mul, hαE,
              one_pow]
          have hβ2E : (βv ^ 2) ^ (6 * m * n) = 1 := by
            rw [← pow_mul, mul_comm 2 (6 * m * n), pow_mul, hβE,
              one_pow]
          have hα2cube : (α ^ 2) ^ 3 = 1 := by
            rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul,
              hα3, one_pow]
          have hβ2cube : (βv ^ 2) ^ 3 = 1 := by
            rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul,
              hβ3, one_pow]
          have hmap_tri : (vals Y (u - u')).map (· ^ (6 * m * n))
              = {x ^ (6 * m * n), x ^ (6 * m * n),
                x ^ (6 * m * n), yv ^ (6 * m * n),
                yv ^ (6 * m * n), yv ^ (6 * m * n)} := by
            rw [hSeqt]
            simp only [Multiset.insert_eq_cons, Multiset.map_cons,
              Multiset.map_singleton, mul_pow, hαE, hβE, hα2E,
              hβ2E, mul_one]
          have hvE : (productChar b (u - u')) ^ (6 * m * n)
              = labVal (u - u') (lab b) := by
            rw [pow_E_productChar]
          have hv'E : (productChar b' (u - u')) ^ (6 * m * n)
              = labVal (u - u') (lab b) := by
            rw [pow_E_productChar, hlab_bb']
          have hlinked : ∀ {w : ZMod m × ZMod n × ZMod 5},
              w ∈ Y →
              ((productChar w (u - u')) ^ 3 = x ^ 3 ∧
                (productChar w (u - u')) ^ (6 * m * n)
                  = x ^ (6 * m * n)) ∨
              ((productChar w (u - u')) ^ 3 = yv ^ 3 ∧
                (productChar w (u - u')) ^ (6 * m * n)
                  = yv ^ (6 * m * n)) := by
            intro w hwY
            have hmem : productChar w (u - u')
                ∈ vals Y (u - u') :=
              vals_mem_iff.mpr ⟨w, hwY, rfl⟩
            rw [hSeqt] at hmem
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton]
              at hmem
            rcases hmem with h | h | h | h | h | h <;>
              rw [h] <;>
              simp [mul_pow, hα3, hα2cube, hαE, hα2E, hβ3,
                hβ2cube, hβE, hβ2E]
          have hxye : x ^ (6 * m * n) ≠ yv ^ (6 * m * n) := by
            intro hxy
            have hcount3 : ((vals Y (u - u')).map
                  (· ^ (6 * m * n))).count
                (labVal (u - u') (lab b)) = 3 := by
              rw [count_pow_vals_labVal h5m h5n hδ3 (lab b)]
              exact hcount_b
            rw [← hvE, hmap_tri] at hcount3
            rcases hlinked hbY with ⟨-, hvEx⟩ | ⟨-, hvEy⟩
            · rw [hvEx] at hcount3
              simp [Multiset.insert_eq_cons, Multiset.count_cons,
                hxy] at hcount3
            · rw [hvEy] at hcount3
              simp [Multiset.insert_eq_cons, Multiset.count_cons,
                ← hxy] at hcount3
          have hvne : productChar b (u - u')
              ≠ productChar b' (u - u') := by
            intro hEq
            have hge : 2 ≤ (vals Y (u - u')).count
                (productChar b (u - u')) :=
              two_le_count_vals hbY hb'Y hbne rfl hEq.symm
            rw [hSeqt] at hge
            have hle := (Multiset.nodup_iff_count_le_one.mp
              (triangle_nodup_of_pow_ne hx hyv hα hβv
                three_dvd_E hxye))
              (productChar b (u - u'))
            omega
          have hcube_eq : (productChar b' (u - u')) ^ 3
              = (productChar b (u - u')) ^ 3 := by
            rcases hlinked hbY with ⟨h3, hE⟩ | ⟨h3, hE⟩ <;>
              rcases hlinked hb'Y with ⟨h3', hE'⟩ | ⟨h3', hE'⟩
            · rw [h3', h3]
            · exfalso
              apply hxye
              rw [← hE, ← hE', hvE, hv'E]
            · exfalso
              apply hxye
              rw [← hE', ← hE, hv'E, hvE]
            · rw [h3', h3]
          have hP : productChar (u - u') (b' - b)
              = productChar b' (u - u')
                / productChar b (u - u') := by
            rw [productChar_symm59, eq_comm,
              div_eq_iff
                (SquareBatch55A.productChar_ne_zero55 b (u - u')),
              mul_comm]
            exact productChar_sub_left59 b' b (u - u')
          refine ⟨fun h1 => hvne ?_, ?_⟩
          · have h2 : productChar b' (u - u')
                / productChar b (u - u') = 1 := by
              rw [← hP]
              exact h1
            rw [div_eq_one_iff_eq
              (SquareBatch55A.productChar_ne_zero55 b (u - u'))]
              at h2
            exact h2.symm
          · rw [hP, div_pow, hcube_eq, div_self
              (pow_ne_zero 3
                (SquareBatch55A.productChar_ne_zero55 b (u - u')))]
      · exact absurd hexotic (no_exotic_col hδ3)
    have hratio : ∀ {u u' : ZMod m × ZMod n × ZMod 5},
        u ∈ S → u' ∈ S → lab u ≠ lab u' →
        productChar u (b' - b) / productChar u' (b' - b) ≠ 1 ∧
          (productChar u (b' - b)
            / productChar u' (b' - b)) ^ 3 = 1 := by
      intro u u' hu hu' hlab
      have hEq : productChar u (b' - b)
            / productChar u' (b' - b)
          = productChar (u - u') (b' - b) := by
        rw [productChar_sub_left59 u u' (b' - b),
          mul_div_cancel_left₀ _
            (SquareBatch55A.productChar_ne_zero55 u' (b' - b))]
      rw [hEq]
      exact htri hu hu' hlab
    exact four_ratio_impossible
      ⟨SquareBatch55A.productChar_ne_zero55 p1 (b' - b),
        SquareBatch55A.productChar_ne_zero55 p2 (b' - b),
        SquareBatch55A.productChar_ne_zero55 p3 (b' - b),
        SquareBatch55A.productChar_ne_zero55 p4 (b' - b)⟩
      (hratio hp1S hp2S hlab12) (hratio hp1S hp3S hlab13)
      (hratio hp1S hp4S hlab14) (hratio hp2S hp3S hlab23)
      (hratio hp2S hp4S hlab24) (hratio hp3S hp4S hlab34)

end Main

/-! ## §3 模式二分、列侧、Red 2 3 5 特化 -/

section Corollaries

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- **模式二分（`5`-轴一层）**：每行模式只有对径对 / 两三角形，
exotic 支被 Thm 10.7 删去。 -/
theorem six_pattern_no_exotic59 (h5m : ¬ 5 ∣ m) (h5n : ¬ 5 ∣ n)
    {S Y : Finset (ZMod m × ZMod n × ZMod 5)}
    (hS : S.card = 6) (hs : IsSpectralPair S Y)
    {y y' : ZMod m × ZMod n × ZMod 5}
    (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y ≠ y') :
    SquareBatch58A1.SixPatternNoExotic (vals S (y' - y)) := by
  rcases vals_pattern_cases hS (vals_sum_row hs hy hy' hne)
    with hpat | hexotic
  · exact hpat
  · exact absurd hexotic
      (not_exotic_of_spectral59 h5m h5n hS hs hy hy' hne)

/-- 列侧 exotic 排除：固定岸差处伙伴字符值非 exotic。 -/
theorem not_exotic_col_of_spectral59 (h5m : ¬ 5 ∣ m)
    (h5n : ¬ 5 ∣ n)
    {S Y : Finset (ZMod m × ZMod n × ZMod 5)}
    (hS : S.card = 6) (hs : IsSpectralPair S Y)
    {s s' : ZMod m × ZMod n × ZMod 5}
    (hsS : s ∈ S) (hs'S : s' ∈ S) (hne : s ≠ s') :
    ¬ IsExoticPattern (vals Y (s' - s)) := by
  have hYcard : Y.card = 6 := by rw [← hs.card_eq, hS]
  exact not_exotic_of_spectral59 h5m h5n hYcard hs.symm
    hsS hs'S hne

/-- **`Red 2 3 5` 特化**：六点岸真实谱伙伴的行/列皆无 exotic，
模式只有对径对 / 两三角形。 -/
theorem red235_not_exotic59
    {S Y : Finset (Red 2 3 5)}
    (hS : S.card = 6) (hs : IsSpectralPair S Y)
    {y y' : Red 2 3 5} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hne : y ≠ y') :
    ¬ IsExoticPattern (vals S (y' - y)) ∧
      SquareBatch58A1.SixPatternNoExotic (vals S (y' - y)) :=
  ⟨not_exotic_of_spectral59 (by norm_num) (by norm_num)
      hS hs hy hy' hne,
    six_pattern_no_exotic59 (by norm_num) (by norm_num)
      hS hs hy hy' hne⟩

end Corollaries

/-! ## §4 周期形状接收器（接 58A2）与真例

Thm 10.11 的周期存在性未证（文件头残余登记）；此处只登记
周期一旦存在时的横截形状接收（58A2 真证）与两类周期真例，
不把接收器冒充存在性。 -/

/-- **周期形状接收器**：循环群六点伙伴有三阶/二阶周期时，
58A2 横截集分类给出基底基数 2 / 3 的周期形状。 -/
theorem period_shape_receiver59 {N : ℕ} [NeZero N]
    {A : Finset (ZMod N)} (hA : A.card = 6) {t : ZMod N}
    (hper : ∀ a : ZMod N, a ∈ A ↔ a + t ∈ A) :
    (t + t + t = 0 → t ≠ 0 →
      ∃ D : Finset (ZMod N), D.card = 2 ∧
        A = D ∪ D.image (· + t) ∪ D.image (· + 2 * t) ∧
        Disjoint D (D.image (· + t)) ∧
        Disjoint (D ∪ D.image (· + t)) (D.image (· + 2 * t))) ∧
    (t + t = 0 → t ≠ 0 →
      ∃ D : Finset (ZMod N), D.card = 3 ∧
        A = D ∪ D.image (· + t) ∧
        Disjoint D (D.image (· + t))) :=
  ⟨fun h3 ht =>
      SquareBatch58A2.exists_triangle_period_shape_card_six
        hA h3 ht hper,
    fun h2 ht =>
      SquareBatch58A2.exists_antipodal_period_shape_card_six
        hA h2 ht hper⟩

/-- **真例 1（55C，含 5 轴）**：`S55 ⊆ ZMod 2 × ZMod 3 × ZMod 5`
自谱对，行模式无 exotic；与 55C subgroup pullback 共补集同捆。 -/
theorem example55_no_exotic59 :
    SquareBatch55C.S55.card = 6 ∧
    IsSpectralPair SquareBatch55C.S55 SquareBatch55C.S55 ∧
    (∀ y y' : ZMod 2 × ZMod 3 × ZMod 5,
      y ∈ SquareBatch55C.S55 → y' ∈ SquareBatch55C.S55 →
      y ≠ y' →
      ¬ IsExoticPattern (vals SquareBatch55C.S55 (y' - y)) ∧
        SquareBatch58A1.SixPatternNoExotic
          (vals SquareBatch55C.S55 (y' - y))) ∧
    ∃ C : Set (ZMod 2 × ZMod 3 × ZMod 5),
      ∀ Y : Finset (ZMod 2 × ZMod 3 × ZMod 5),
        IsSpectralPair SquareBatch55C.S55 Y → TilesWith Y C := by
  refine ⟨SquareBatch55C.card_S55,
    SquareBatch55C.spectral_S55_self, fun y y' hy hy' hne => ?_,
    SquareBatch55C.exists_common_S55⟩
  exact ⟨not_exotic_of_spectral59 (by norm_num) (by norm_num)
      SquareBatch55C.card_S55 SquareBatch55C.spectral_S55_self
      hy hy' hne,
    six_pattern_no_exotic59 (by norm_num) (by norm_num)
      SquareBatch55C.card_S55 SquareBatch55C.spectral_S55_self
      hy hy' hne⟩

/-- **真例 2（56A/58A2，`N = 36`）**：两类周期伙伴
（周期 `12 = N/3` 与 `18 = N/2`）同现、横截形状、同一补集。
周期存在性在此例为真，一般 Thm 10.11 仍为残余。 -/
theorem example36_period_receiver59 :
    SquareBatch56A.S36.card = 6 ∧
    SquareBatch55C.IsPrimitive55 SquareBatch56A.S36 ∧
    SquareBatch56A.IsCyclicSpectralPair
      SquareBatch56A.A36₁ SquareBatch56A.S36 ∧
    SquareBatch56A.IsCyclicSpectralPair
      SquareBatch56A.A36₂ SquareBatch56A.S36 ∧
    (∃ D : Finset (ZMod 36), D.card = 2 ∧
      SquareBatch56A.A36₁
        = D ∪ D.image (· + 12) ∪ D.image (· + 2 * 12)) ∧
    (∃ D : Finset (ZMod 36), D.card = 3 ∧
      SquareBatch56A.A36₂ = D ∪ D.image (· + 18)) ∧
    TilesWith SquareBatch56A.A36₁ ↑SquareBatch56A.C36 ∧
    TilesWith SquareBatch56A.A36₂ ↑SquareBatch56A.C36 :=
  SquareBatch58A2.example36_period_shape_common58

/-! ## 验收登记

* 已真证：`E = 6mn` 标签提取与计数（对径偶 / 三角形 3 整除 /
  exotic 分布 `{2,1,1,1,1}`）、exotic/三角形模式无重复、
  四点鸽巢、**Thm 10.7 exotic 行排除**（乘积形 `v₅ = 1`，
  无 primitive 假设，两岸谱性全消费）、模式二分、列侧排除、
  `Red 2 3 5` 特化、周期形状接收器、真例 `S55`（含 5 轴，
  接 55C pullback）与 `N = 36` 双周期（接 56A/58A2）。
* 未证（精确残余）：Thm 10.11 周期存在性——最小卡点为
  Lemmas 10.8–10.10 纯素数幂 kind 计数推出一岸二阶/三阶
  周期不变；逐比较模式二分 + 横截形状推不出存在性。
  `v₅(N) ≥ 2` 循环形、primitive 约化后抽象子群形未覆盖。
  Thm 10.13/10.14 不在本文件；Odd23 残余 `{6, 3p, 6p}` 不变。
* 顶层双向仍条件，不标过 Lean。
-/

#check @four_ratio_impossible
#check @exotic_nodup
#check @triangle_nodup_of_pow_ne
#check @labVal_inj
#check @count_pow_vals_labVal
#check @exotic_pow_map
#check @not_exotic_of_spectral59
#check @six_pattern_no_exotic59
#check @not_exotic_col_of_spectral59
#check @red235_not_exotic59
#check @period_shape_receiver59
#check @example55_no_exotic59
#check @example36_period_receiver59
#print axioms four_ratio_impossible
#print axioms exotic_nodup
#print axioms triangle_nodup_of_pow_ne
#print axioms labVal_inj
#print axioms count_pow_vals_labVal
#print axioms exotic_pow_map
#print axioms not_exotic_of_spectral59
#print axioms six_pattern_no_exotic59
#print axioms not_exotic_col_of_spectral59
#print axioms red235_not_exotic59
#print axioms period_shape_receiver59
#print axioms example55_no_exotic59
#print axioms example36_period_receiver59

end PaqBRC.SquareBatch59A1
