module

public import PaqBRC.SquareBatch58A2
public import PaqBRC.SquareBatch45B

@[expose] public section

/-!
# 三平方 batch59 项 59A2：共补集证书存在性 + 余基数真实接口

派单：batch59（对方 commit `1056b1b`，基线 batch58 `dcc6457`）59A2。
与 59A1 并行，不假定六点周期二分（Bell Thm 10.11）已核销。
文献：Alexander Okezue Bell, arXiv:2611.00307v1 §10.4
Thm 10.13（一致纯阶标记）/ Thm 10.14（数字补集 `B(α,β)`）。
本文件独立形式化，不复制外部代码；Bell 原文 HTML 本轮抓取
失败，`B(2,2)` 形状按 56A 已登记的 Remark 10.15 例
`C36 = {0,1,9,20,28,29}` 反解 CRT 数字盒并逐字验证，
不凭摘要复述未核到的逐字陈述。

## 本文件真证内容

1. **纯标记一致性（Thm 10.13 方程骨架，Red 形）**（§1）：
   `Red 2 3 p`（`p` 异于 2,3 的素数）中三阶元恰为
   `(0,3,0)/(0,6,0)`、二阶元恰为 `(2,0,0)`（逐轴分类真证）。
   故纯标记谓词 `Mark3 l`（`1+ζ+ζ²=0`，`ζ=χ((0,3,0),l)`）
   与 `Mark2 l`（`χ((2,0,0),l)=-1`）只依赖固定岸差 `l`、
   不依赖伙伴选了哪个周期元；且有坐标刻画
   `Mark3 l ↔ l.2.1 ∉ {0,3,6}`、`Mark2 l ↔ l.1 ∈ {1,3}`。
   真伙伴 `Y`（actual `IsSpectralPair S Y`）在岸差 `l` 处
   字符和为零（谱对对称 + Gram）；`Y` 三角周期时精确二分
   「二点基底和为零 ∨ Mark3 l」，对径周期时
   「三点基底和为零 ∨ Mark2 l」。标记侧与伙伴无关，
   这是 Thm 10.13 一致性的可消费方程形；「一切伙伴必有
   周期」（10.11）与「标记迫使 `Ŝ` 在 `B-B` 非零」
   （10.14 本体）仍是上游卡点，见残余登记。
2. **数字补集 `B(α,β)` 构造 / 唯一分解 / packing**（§2）：
   轴数字集 `digitAxis2 α = {x : ZMod (2^α) | x.val % 4 ∈ {0,1}}`
   （`α ≥ 2`）、`digitAxis3 β = {x : ZMod (3^β) | x.val % 9 ∈ {0,1,2}}`
   以显式参数化 `u + 4v` / `u + 9v` 给出唯一分解与基数
   `2^(α-1)` / `3^(β-1)`；`digitB α β p` 为三轴乘积
   （第三轴全群），基数 `2^(α-1)·3^(β-1)·p`。
   `α = β = 2` 时 `digitB 2 2 p = I₂ ×ˢ I₃ ×ˢ univ`，
   是数字岸 `I₂ ×ˢ I₃ ×ˢ {0}` 的打包证书（53C），故同一
   数字补集铺砌该岸一切真伙伴（唯一分解 = `TilesWith`）；
   循环形 `B(2,2) = C36` 经 CRT 映射 `9a + 28b` 逐字验证。
   一般 `α,β` 的 packing 以精确接收器给出：固定六点岸
   `Ŝ` 在 `digitB` 一切非零差上非零（Thm 10.14 需由一致
   标记推出的那一步）⇒ `digitB` 是打包证书、铺砌一切
   真伙伴。**不**恢复 54C 已证假的无条件
   `CertificateSupplyOdd23/BinaryClose`。
3. **周期子支真核销**（§3）：第三轴全纤维周期
   `S = {x | (x.1, x.2.1) ∈ S₀}` 的通用回提——伙伴按第三
   坐标切片，每片与商岸 `S₀`（嵌 `×{0}`）成真谱对
   （Gram 因子分解 + 正交计数界强迫每片基数 `= |S₀|`），
   商岸全族共补集 `C₀` 给原岸同一共补集 `C₀ × {0}`。
   应用：Odd23 `3p` 周期子支（`|S₀| = 3`，55A 三点）；
   `6p` 周期子支（`|S₀| = 6` 且商岸有打包证书，含数字岸
   实例）；BinaryClose `2qr` 周期子支（`|S₀| = qr` 数字岸
   `I_q ×ˢ I_r`，证书真证）；`qr` 本身为奇数、第三轴
   全纤维形不可能（基数偶），照实登记。
4. **余基数接口组装**（§4）：Odd23 / BinaryClose 各基数
   的已核销范围与剩余输入精确拼合——剩余恰为
   primitive 六点标记⇒证书（10.13/10.14 本体）、
   primitive aperiodic `3p/6p`、BinaryClose `qr/2qr`
   非周期子支；以显式假设接收器登记，不新设 supply Prop。

## 残余登记（未证，不冒充）

* Bell Thm 10.11（伙伴周期二分，59A1）、Thm 10.13 本体
  （一切伙伴一致标记的完整刚性）、Thm 10.14 本体
  （一致标记 ⇒ `Ŝ` 在 `B(α,β)-B(α,β)` 非零）未证；
  本文件证的是标记谓词的伙伴无关性 + 周期伙伴读数二分
  + 数字补集构造/packing 接收器。
* primitive aperiodic `3p/6p`、BinaryClose `qr/2qr`
  （非第三轴全纤维周期形）原固定岸共补集本体未证。
* 顶层双向仍条件，不标过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch59A2

open Finset
open PaqBRC.SquareMissing

/-! ## §1 纯标记一致性（Thm 10.13 方程骨架，Red 形） -/

/-- `productChar 0 l = 1`。 -/
theorem productChar_zero_left59 {m n k : ℕ} [NeZero m] [NeZero n]
    [NeZero k] (l : ZMod m × ZMod n × ZMod k) :
    productChar 0 l = 1 := by
  simp [productChar]

/-- 真伙伴字符和在固定岸差处消失：`IsSpectralPair S Y`、
`s, s' ∈ S`、`s ≠ s'` ⇒ `∑ y ∈ Y, χ(y, s' - s) = 0`
（谱对对称侧 Gram + 55A `star_mul_productChar55`）。 -/
theorem partner_char_sum_eq_zero59 {m n k : ℕ} [NeZero m] [NeZero n]
    [NeZero k] {S Y : Finset (ZMod m × ZMod n × ZMod k)}
    (hs : IsSpectralPair S Y) {s s' : ZMod m × ZMod n × ZMod k}
    (hsS : s ∈ S) (hs'S : s' ∈ S) (hne : s ≠ s') :
    (∑ y ∈ Y, productChar y (s' - s)) = 0 := by
  have hg := hs.symm.orthogonal s hsS s' hs'S hne
  unfold Selector.gram at hg
  rw [← hg]
  apply Finset.sum_congr rfl
  intro y _
  exact (SquareBatch55A.star_mul_productChar55 y s s').symm

/-- `Red 2 3 p`（`p` 异于 3 的素数）三阶元分类：
`t + t + t = 0`、`t ≠ 0` ⇒ `t = (0,3,0)` 或 `(0,6,0)`。 -/
theorem order_three_eq59 {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp3 : p ≠ 3) {t : Red 2 3 p} (h3 : t + t + t = 0)
    (ht : t ≠ 0) : t = (0, 3, 0) ∨ t = (0, 6, 0) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : t.1 + t.1 + t.1 = 0 := congrArg Prod.fst h3
  have h2 : t.2.1 + t.2.1 + t.2.1 = 0 :=
    congrArg (fun x : Red 2 3 p => x.2.1) h3
  have h3' : t.2.2 + t.2.2 + t.2.2 = 0 :=
    congrArg (fun x : Red 2 3 p => x.2.2) h3
  have ht1 : t.1 = 0 := by
    have : ∀ a : ZMod (2 ^ 2), a + a + a = 0 → a = 0 := by decide
    exact this t.1 h1
  have ht3 : t.2.2 = 0 := by
    -- 3·t.2.2 = 0 于 ZMod p，p 素 ≠ 3 ⇒ t.2.2 = 0
    have hmul : (3 : ZMod p) * t.2.2 = 0 := by
      have he : (3 : ZMod p) * t.2.2 = t.2.2 + t.2.2 + t.2.2 := by ring
      rw [he, h3']
    rcases mul_eq_zero.mp hmul with h | h
    · exfalso
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by
        exact_mod_cast h)
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd)
    · exact h
  have ht2 : t.2.1 = 3 ∨ t.2.1 = 6 := by
    have hcases : ∀ a : ZMod (3 ^ 2), a + a + a = 0 →
        a = 0 ∨ a = 3 ∨ a = 6 := by decide
    rcases hcases t.2.1 h2 with h | h | h
    · exfalso
      apply ht
      exact Prod.ext ht1 (Prod.ext h ht3)
    · exact Or.inl h
    · exact Or.inr h
  rcases ht2 with h | h
  · exact Or.inl (Prod.ext ht1 (Prod.ext h ht3))
  · exact Or.inr (Prod.ext ht1 (Prod.ext h ht3))

/-- `Red 2 3 p`（`p` 奇素数）二阶元唯一：
`t + t = 0`、`t ≠ 0` ⇒ `t = (2,0,0)`。 -/
theorem order_two_eq59 {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : p ≠ 2) {t : Red 2 3 p} (h2 : t + t = 0)
    (ht : t ≠ 0) : t = (2, 0, 0) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : t.1 + t.1 = 0 := congrArg Prod.fst h2
  have h2' : t.2.1 + t.2.1 = 0 :=
    congrArg (fun x : Red 2 3 p => x.2.1) h2
  have h3' : t.2.2 + t.2.2 = 0 :=
    congrArg (fun x : Red 2 3 p => x.2.2) h2
  have ht2 : t.2.1 = 0 := by
    have : ∀ a : ZMod (3 ^ 2), a + a = 0 → a = 0 := by decide
    exact this t.2.1 h2'
  have ht3 : t.2.2 = 0 := by
    have hmul : (2 : ZMod p) * t.2.2 = 0 := by
      have he : (2 : ZMod p) * t.2.2 = t.2.2 + t.2.2 := by ring
      rw [he, h3']
    rcases mul_eq_zero.mp hmul with h | h
    · exfalso
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by
        exact_mod_cast h)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd)
    · exact h
  have ht1 : t.1 = 2 := by
    have hcases : ∀ a : ZMod (2 ^ 2), a + a = 0 → a = 0 ∨ a = 2 := by
      decide
    rcases hcases t.1 h1 with h | h
    · exfalso
      exact ht (Prod.ext h (Prod.ext ht2 ht3))
    · exact h
  exact Prod.ext ht1 (Prod.ext ht2 ht3)

/-- 三阶纯标记：只依赖岸差 `l`（周期元取固定生成元
`(0,3,0)`；另一生成元给出同一谓词，见
`mark3_invariant59`）。 -/
def Mark3 {p : ℕ} [NeZero p] (l : Red 2 3 p) : Prop :=
  1 + productChar (0, 3, 0) l + (productChar (0, 3, 0) l) ^ 2 = 0

/-- 二阶纯标记：只依赖岸差 `l`（二阶元唯一 `(2,0,0)`）。 -/
def Mark2 {p : ℕ} [NeZero p] (l : Red 2 3 p) : Prop :=
  productChar (2, 0, 0) l = -1

/-- `χ((0,3,0), l) = stdAddChar (3 * l.2.1)`（ZMod 9 轴）。 -/
theorem productChar_030 {p : ℕ} [NeZero p] (l : Red 2 3 p) :
    productChar (0, 3, 0) l = ZMod.stdAddChar (3 * l.2.1) := by
  simp [productChar]

/-- `χ((2,0,0), l) = stdAddChar (2 * l.1)`（ZMod 4 轴）。 -/
theorem productChar_200 {p : ℕ} [NeZero p] (l : Red 2 3 p) :
    productChar (2, 0, 0) l = ZMod.stdAddChar (2 * l.1) := by
  simp [productChar]

/-- 三阶标记坐标刻画：`Mark3 l ↔ l.2.1 ∉ {0,3,6}`。 -/
theorem mark3_iff {p : ℕ} [NeZero p] (l : Red 2 3 p) :
    Mark3 l ↔ l.2.1 ∉ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by
  set ζ : ℂ := productChar (0, 3, 0) l with hζ
  have hζ3 : ζ ^ 3 = 1 := by
    have h := SquareBatch55A.productChar_add_left55
      (0, 3, 0) (0, 3, 0) l
    have h' := SquareBatch55A.productChar_add_left55
      ((0, 3, 0) + (0, 3, 0) : Red 2 3 p) (0, 3, 0) l
    have hsum : ((0, 3, 0) + (0, 3, 0) + (0, 3, 0) : Red 2 3 p) = 0 := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show (0 : ZMod (2 ^ 2)) + 0 + 0 = 0
        decide
      · show (3 : ZMod (3 ^ 2)) + 3 + 3 = 0
        decide
      · show (0 : ZMod p) + 0 + 0 = 0
        simp
    rw [hsum, productChar_zero_left59] at h'
    rw [h] at h'
    -- h' : 1 = (ζ * ζ) * ζ（ζ 未折叠）
    calc ζ ^ 3 = productChar (0, 3, 0) l *
          productChar (0, 3, 0) l * productChar (0, 3, 0) l := by
          rw [hζ]; ring
    _ = 1 := h'.symm
  have hmark_iff : Mark3 l ↔ ζ ≠ 1 := by
    constructor
    · intro hm hζ1
      unfold Mark3 at hm
      rw [← hζ, hζ1] at hm
      norm_num at hm
    · intro hne
      have hfact : (ζ - 1) * (1 + ζ + ζ ^ 2) = ζ ^ 3 - 1 := by ring
      rw [hζ3, sub_self] at hfact
      rcases mul_eq_zero.mp hfact with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · exact h
  rw [hmark_iff]
  constructor
  · intro hne hmem
    apply hne
    rw [hζ, productChar_030]
    have h3l : 3 * l.2.1 = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h <;> rw [h] <;> decide
    rw [h3l]
    simp
  · intro hnotin hζ1
    apply hnotin
    have h3l : 3 * l.2.1 = 0 := by
      have h : ZMod.stdAddChar (3 * l.2.1) =
          ZMod.stdAddChar (0 : ZMod (3 ^ 2)) := by
        rw [← productChar_030, ← hζ, hζ1]
        simp
      exact ZMod.injective_stdAddChar h
    have hcases : ∀ a : ZMod (3 ^ 2), 3 * a = 0 →
        a ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by decide
    exact hcases l.2.1 h3l

/-- 三阶标记与生成元选择无关：`(0,6,0)` 给出同一谓词
（`ζ ↦ ζ²`，`1 + ζ² + ζ⁴ = 1 + ζ + ζ²` 因 `ζ³ = 1`）。
结合 `order_three_eq59`：任一三角周期伙伴的标记侧
都是同一 `Mark3 l`。 -/
theorem mark3_invariant59 {p : ℕ} [NeZero p] (l : Red 2 3 p) :
    (1 + productChar (0, 6, 0) l + (productChar (0, 6, 0) l) ^ 2 = 0) ↔
      Mark3 l := by
  have h6 : productChar (0, 6, 0) l = (productChar (0, 3, 0) l) ^ 2 := by
    have h := SquareBatch55A.productChar_add_left55
      (0, 3, 0) (0, 3, 0) l
    have he : ((0, 3, 0) + (0, 3, 0) : Red 2 3 p) = (0, 6, 0) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show (0 : ZMod (2 ^ 2)) + 0 = 0
        decide
      · show (3 : ZMod (3 ^ 2)) + 3 = 6
        decide
      · show (0 : ZMod p) + 0 = 0
        simp
    rw [he] at h
    rw [h]
    exact (pow_two _).symm
  have hζ3 : (productChar (0, 3, 0) l) ^ 3 = 1 := by
    have h := SquareBatch55A.productChar_add_left55
      (0, 3, 0) (0, 3, 0) l
    have h' := SquareBatch55A.productChar_add_left55
      ((0, 3, 0) + (0, 3, 0) : Red 2 3 p) (0, 3, 0) l
    have hsum : ((0, 3, 0) + (0, 3, 0) + (0, 3, 0) : Red 2 3 p) = 0 := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show (0 : ZMod (2 ^ 2)) + 0 + 0 = 0
        decide
      · show (3 : ZMod (3 ^ 2)) + 3 + 3 = 0
        decide
      · show (0 : ZMod p) + 0 + 0 = 0
        simp
    rw [hsum, productChar_zero_left59, h] at h'
    calc (productChar (0, 3, 0) l) ^ 3
        = productChar (0, 3, 0) l * productChar (0, 3, 0) l *
            productChar (0, 3, 0) l := by
          ring
    _ = 1 := h'.symm
  rw [h6]
  constructor <;> intro h
  · -- 1 + ζ² + ζ⁴ = 0 ⇒ 1 + ζ + ζ² = 0（ζ⁴ = ζ）
    have h4 : ((productChar (0, 3, 0) l) ^ 2) ^ 2 =
        productChar (0, 3, 0) l := by
      rw [← pow_mul]
      calc (productChar (0, 3, 0) l) ^ (2 * 2)
          = (productChar (0, 3, 0) l) ^ 3 *
              productChar (0, 3, 0) l := by ring
      _ = productChar (0, 3, 0) l := by rw [hζ3, one_mul]
    rw [h4] at h
    show 1 + productChar (0, 3, 0) l + (productChar (0, 3, 0) l) ^ 2 = 0
    linear_combination h
  · have h4 : ((productChar (0, 3, 0) l) ^ 2) ^ 2 =
        productChar (0, 3, 0) l := by
      rw [← pow_mul]
      calc (productChar (0, 3, 0) l) ^ (2 * 2)
          = (productChar (0, 3, 0) l) ^ 3 *
              productChar (0, 3, 0) l := by ring
      _ = productChar (0, 3, 0) l := by rw [hζ3, one_mul]
    rw [h4]
    have h' : 1 + productChar (0, 3, 0) l +
        (productChar (0, 3, 0) l) ^ 2 = 0 := h
    linear_combination h'

/-- 二阶标记坐标刻画：`Mark2 l ↔ l.1 ∈ {1,3}`。 -/
theorem mark2_iff {p : ℕ} [NeZero p] (l : Red 2 3 p) :
    Mark2 l ↔ l.1 ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) := by
  set ζ : ℂ := productChar (2, 0, 0) l with hζ
  have hζ2 : ζ ^ 2 = 1 := by
    have h := SquareBatch55A.productChar_add_left55
      (2, 0, 0) (2, 0, 0) l
    have hsum : ((2, 0, 0) + (2, 0, 0) : Red 2 3 p) = 0 := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show (2 : ZMod (2 ^ 2)) + 2 = 0
        decide
      · show (0 : ZMod (3 ^ 2)) + 0 = 0
        decide
      · show (0 : ZMod p) + 0 = 0
        simp
    rw [hsum, productChar_zero_left59] at h
    rw [pow_two]
    exact h.symm
  have hmark_iff : Mark2 l ↔ ζ ≠ 1 := by
    constructor
    · intro hm hζ1
      unfold Mark2 at hm
      rw [← hζ, hζ1] at hm
      norm_num at hm
    · intro hne
      have hfact : (ζ - 1) * (ζ + 1) = ζ ^ 2 - 1 := by ring
      rw [hζ2, sub_self] at hfact
      rcases mul_eq_zero.mp hfact with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · show ζ = -1
        linear_combination h
  rw [hmark_iff]
  constructor
  · intro hne
    by_contra hnotin
    apply hne
    rw [hζ, productChar_200]
    have h2l : 2 * l.1 = 0 := by
      have hcases : ∀ a : ZMod (2 ^ 2),
          a ∉ ({1, 3} : Finset (ZMod (2 ^ 2))) → 2 * a = 0 := by decide
      exact hcases l.1 hnotin
    rw [h2l]
    simp
  · intro hmem hζ1
    have h2l : 2 * l.1 = 0 := by
      have h : ZMod.stdAddChar (2 * l.1) =
          ZMod.stdAddChar (0 : ZMod (2 ^ 2)) := by
        rw [← productChar_200, ← hζ, hζ1]
        simp
      exact ZMod.injective_stdAddChar h
    have hcases : ∀ a : ZMod (2 ^ 2), 2 * a = 0 →
        a ∉ ({1, 3} : Finset (ZMod (2 ^ 2))) := by decide
    exact hcases l.1 h2l hmem

/-- 三角周期形状字符和因子分解（Red 形）：
`Y = D ∪ (D+t) ∪ (D+2t)` 两两不交 ⇒
`∑_{y∈Y} χ(y,l) = (∑_{d∈D} χ(d,l))·(1 + χ(t,l) + χ(t,l)²)`。 -/
theorem char_sum_triangle59 {p : ℕ} [NeZero p]
    {D : Finset (Red 2 3 p)} {t l : Red 2 3 p}
    (h1 : Disjoint D (D.image (· + t)))
    (h2 : Disjoint (D ∪ D.image (· + t)) (D.image (· + (t + t)))) :
    (∑ y ∈ D ∪ D.image (· + t) ∪ D.image (· + (t + t)),
        productChar y l)
      = (∑ d ∈ D, productChar d l) *
          (1 + productChar t l + (productChar t l) ^ 2) := by
  have hshift : ∀ c : Red 2 3 p,
      (∑ y ∈ D.image (· + c), productChar y l)
        = (∑ d ∈ D, productChar d l) * productChar c l := by
    intro c
    rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h),
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [SquareBatch55A.productChar_add_left55]
  have htt : productChar (t + t) l = (productChar t l) ^ 2 := by
    rw [SquareBatch55A.productChar_add_left55]
    exact (pow_two _).symm
  rw [Finset.sum_union h2, Finset.sum_union h1, hshift t,
    hshift (t + t), htt]
  ring

/-- 对径周期形状字符和因子分解（Red 形）：
`Y = D ∪ (D+t)` 不交 ⇒
`∑_{y∈Y} χ(y,l) = (∑_{d∈D} χ(d,l))·(1 + χ(t,l))`。 -/
theorem char_sum_antipodal59 {p : ℕ} [NeZero p]
    {D : Finset (Red 2 3 p)} {t l : Red 2 3 p}
    (h1 : Disjoint D (D.image (· + t))) :
    (∑ y ∈ D ∪ D.image (· + t), productChar y l)
      = (∑ d ∈ D, productChar d l) * (1 + productChar t l) := by
  have hshift : (∑ y ∈ D.image (· + t), productChar y l)
      = (∑ d ∈ D, productChar d l) * productChar t l := by
    rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h),
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [SquareBatch55A.productChar_add_left55]
  rw [Finset.sum_union h1, hshift]
  ring

/-- **三角周期真伙伴标记读数**（Thm 10.13 一侧）：
固定岸 `S`、真伙伴 `Y` 三角周期形状（周期元 `t` 三阶）、
岸差 `l = s' - s`（`s ≠ s' ∈ S`）⇒ 二点基底和为零
或 `Mark3 l`。标记侧由 `order_three_eq59` +
`mark3_invariant59` 知与伙伴/生成元选择无关。 -/
theorem triangle_partner_marking59 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp3 : p ≠ 3)
    {S Y D : Finset (Red 2 3 p)} {t : Red 2 3 p}
    (hs : IsSpectralPair S Y)
    (hshape : Y = D ∪ D.image (· + t) ∪ D.image (· + (t + t)))
    (h1 : Disjoint D (D.image (· + t)))
    (h2 : Disjoint (D ∪ D.image (· + t)) (D.image (· + (t + t))))
    (h3 : t + t + t = 0) (ht : t ≠ 0)
    {s s' : Red 2 3 p} (hsS : s ∈ S) (hs'S : s' ∈ S)
    (hne : s ≠ s') :
    (∑ d ∈ D, productChar d (s' - s)) = 0 ∨ Mark3 (s' - s) := by
  have hsum := partner_char_sum_eq_zero59 hs hsS hs'S hne
  rw [hshape, char_sum_triangle59 h1 h2] at hsum
  rcases mul_eq_zero.mp hsum with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    rcases order_three_eq59 hp hp3 h3 ht with rfl | rfl
    · exact h
    · exact (mark3_invariant59 (s' - s)).mp h

/-- **对径周期真伙伴标记读数**（Thm 10.13 另一侧）：
真伙伴 `Y` 对径周期形状（周期元 `t` 二阶，唯一
`(2,0,0)`）、岸差 `l = s' - s` ⇒ 三点基底和为零
或 `Mark2 l`。 -/
theorem antipodal_partner_marking59 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2)
    {S Y D : Finset (Red 2 3 p)} {t : Red 2 3 p}
    (hs : IsSpectralPair S Y)
    (hshape : Y = D ∪ D.image (· + t))
    (h1 : Disjoint D (D.image (· + t)))
    (h2 : t + t = 0) (ht : t ≠ 0)
    {s s' : Red 2 3 p} (hsS : s ∈ S) (hs'S : s' ∈ S)
    (hne : s ≠ s') :
    (∑ d ∈ D, productChar d (s' - s)) = 0 ∨ Mark2 (s' - s) := by
  have hsum := partner_char_sum_eq_zero59 hs hsS hs'S hne
  rw [hshape, char_sum_antipodal59 h1] at hsum
  rcases mul_eq_zero.mp hsum with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    have ht' : t = (2, 0, 0) := order_two_eq59 hp hp2 h2 ht
    rw [ht'] at h
    show productChar (2, 0, 0) (s' - s) = -1
    linear_combination h

/-- **两类周期伙伴同现时的一致标记**（Thm 10.13 消费形）：
同一固定岸 `S` 的三角周期伙伴 `Y₁` 与对径周期伙伴 `Y₂`
在同一岸差 `l` 处同时给出二分，标记侧 `Mark3 l / Mark2 l`
只依赖 `l`（坐标刻画 `mark3_iff / mark2_iff`），
不依赖伙伴。这是 59A1 周期二分喂入后的一致性落点；
「每伙伴必属一类」不在此冒充。 -/
theorem both_periods_marking59 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S Y₁ Y₂ D₁ D₂ : Finset (Red 2 3 p)} {t₁ t₂ : Red 2 3 p}
    (hs₁ : IsSpectralPair S Y₁) (hs₂ : IsSpectralPair S Y₂)
    (hshape₁ : Y₁ = D₁ ∪ D₁.image (· + t₁) ∪
      D₁.image (· + (t₁ + t₁)))
    (h1₁ : Disjoint D₁ (D₁.image (· + t₁)))
    (h2₁ : Disjoint (D₁ ∪ D₁.image (· + t₁))
      (D₁.image (· + (t₁ + t₁))))
    (h3₁ : t₁ + t₁ + t₁ = 0) (ht₁ : t₁ ≠ 0)
    (hshape₂ : Y₂ = D₂ ∪ D₂.image (· + t₂))
    (h1₂ : Disjoint D₂ (D₂.image (· + t₂)))
    (h2₂ : t₂ + t₂ = 0) (ht₂ : t₂ ≠ 0)
    {s s' : Red 2 3 p} (hsS : s ∈ S) (hs'S : s' ∈ S)
    (hne : s ≠ s') :
    ((∑ d ∈ D₁, productChar d (s' - s)) = 0 ∨
        (s' - s).2.1 ∉ ({0, 3, 6} : Finset (ZMod (3 ^ 2)))) ∧
      ((∑ d ∈ D₂, productChar d (s' - s)) = 0 ∨
        (s' - s).1 ∈ ({1, 3} : Finset (ZMod (2 ^ 2)))) := by
  constructor
  · rcases triangle_partner_marking59 hp hp3 hs₁ hshape₁ h1₁ h2₁
        h3₁ ht₁ hsS hs'S hne with h | h
    · exact Or.inl h
    · exact Or.inr ((mark3_iff (s' - s)).mp h)
  · rcases antipodal_partner_marking59 hp hp2 hs₂ hshape₂ h1₂
        h2₂ ht₂ hsS hs'S hne with h | h
    · exact Or.inl h
    · exact Or.inr ((mark2_iff (s' - s)).mp h)

/-! ## §2 数字补集 `B(α,β)`：构造 / 唯一分解 / packing -/

/-- 二轴数字集：`{x : ZMod (2^α) | x.val % 4 ∈ {0,1}}`
的参数化形 `u + 4v`（`u ∈ {0,1}`，`v : ZMod (2^(α-2))`）。
`α = 2` 时即 `I₂ = {0,1}`；一般 `α` 是 Bell `B(α,β)`
二轴因子的字面数字集（低二位数字受限、高位自由）。 -/
def digitAxis2 (α : ℕ) : Finset (ZMod (2 ^ α)) :=
  (({0, 1} : Finset (ZMod (2 ^ α))) ×ˢ
    (Finset.univ : Finset (ZMod (2 ^ (α - 2))))).image
    (fun uv => uv.1 + 4 * ((uv.2.val : ℕ) : ZMod (2 ^ α)))

/-- 三轴数字集：`{x : ZMod (3^β) | x.val % 9 ∈ {0,1,2}}`
的参数化形 `u + 9v`（`u ∈ {0,1,2}`，`v : ZMod (3^(β-2))`）。 -/
def digitAxis3 (β : ℕ) : Finset (ZMod (3 ^ β)) :=
  (({0, 1, 2} : Finset (ZMod (3 ^ β))) ×ˢ
    (Finset.univ : Finset (ZMod (3 ^ (β - 2))))).image
    (fun uv => uv.1 + 9 * ((uv.2.val : ℕ) : ZMod (3 ^ β)))

/-- 数字补集 `B(α,β)`（Red 形第三轴全群）：
`digitAxis2 α ×ˢ digitAxis3 β ×ˢ univ`；第三轴写
range 像形（`p > 0` 时即 `univ`，免 `Fintype (ZMod p)`
实例要求）。`α = β = 2` 时为 `I₂ ×ˢ I₃ ×ˢ univ ⊆ Red 2 3 p`。 -/
def digitB (α β p : ℕ) :
    Finset (ZMod (2 ^ α) × ZMod (3 ^ β) × ZMod p) :=
  digitAxis2 α ×ˢ digitAxis3 β ×ˢ
    (Finset.range p).image (fun i : ℕ => (i : ZMod p))

/-- `(1 : ZMod n).val = 1`（`1 < n`，避开 `Fact` 实例）。 -/
theorem val_one59 {n : ℕ} (hn : 1 < n) : (1 : ZMod n).val = 1 := by
  have h := ZMod.val_natCast_of_lt (n := n) (a := 1) hn
  simpa using h

/-- `a ∈ {0,1} ⊆ ZMod n`（`1 < n`）⇒ `a.val ≤ 1`。 -/
theorem val_le_one_of_mem59 {n : ℕ} (hn : 1 < n) {a : ZMod n}
    (ha : a ∈ ({0, 1} : Finset (ZMod n))) : a.val ≤ 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · simp
  · rw [val_one59 hn]

/-- `a ∈ {0,1,2} ⊆ ZMod n`（`2 < n`）⇒ `a.val ≤ 2`。 -/
theorem val_le_two_of_mem59 {n : ℕ} (hn : 2 < n) {a : ZMod n}
    (ha : a ∈ ({0, 1, 2} : Finset (ZMod n))) : a.val ≤ 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · simp
  · rw [val_one59 (by omega)]
    norm_num
  · have h2 : ((2 : ℕ) : ZMod n).val = 2 :=
      ZMod.val_natCast_of_lt hn
    have he : (2 : ZMod n) = ((2 : ℕ) : ZMod n) := by norm_cast
    rw [he, h2]

/-- 二轴参数化值公式：`u ∈ {0,1}`、`v : ZMod (2^β)` 时
`(u + 4v.val : ZMod (2^(β+2))).val = u.val + 4 * v.val`
（无进位溢出：`u.val ≤ 1`、`v.val < 2^β`）。 -/
theorem digitAxis2_val {β : ℕ} {u : ZMod (2 ^ (β + 2))}
    (hu : u ∈ ({0, 1} : Finset (ZMod (2 ^ (β + 2)))))
    (v : ZMod (2 ^ β)) :
    (u + 4 * ((v.val : ℕ) : ZMod (2 ^ (β + 2)))).val =
      u.val + 4 * v.val := by
  have huval : u.val ≤ 1 :=
    val_le_one_of_mem59 (by
      calc 1 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (β + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)) hu
  have hvlt : v.val < 2 ^ β := ZMod.val_lt v
  have hlt : u.val + 4 * v.val < 2 ^ (β + 2) := by
    have hpow : 2 ^ (β + 2) = 4 * 2 ^ β := by ring
    omega
  have he : u + 4 * ((v.val : ℕ) : ZMod (2 ^ (β + 2))) =
      ((u.val + 4 * v.val : ℕ) : ZMod (2 ^ (β + 2))) := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    push_cast
    ring
  rw [he, ZMod.val_natCast_of_lt hlt]

/-- 二轴数字集唯一分解：参数化在 `{0,1} × ZMod (2^β)`
上单射（`val % 4` 恢复 `u`、`val / 4` 恢复 `v`）。 -/
theorem digitAxis2_injOn {β : ℕ} :
    Set.InjOn
      (fun uv : ZMod (2 ^ (β + 2)) × ZMod (2 ^ β) =>
        uv.1 + 4 * ((uv.2.val : ℕ) : ZMod (2 ^ (β + 2))))
      ↑(({0, 1} : Finset (ZMod (2 ^ (β + 2)))) ×ˢ
        (Finset.univ : Finset (ZMod (2 ^ β)))) := by
  intro uv huv uv' huv' he
  simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod,
    Set.mem_univ, and_true, Finset.mem_coe] at huv huv'
  have hval := congrArg ZMod.val he
  rw [digitAxis2_val huv uv.2, digitAxis2_val huv' uv'.2] at hval
  have h1lt : 1 < 2 ^ (β + 2) := by
    calc 1 < 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (β + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
  have huval : uv.1.val ≤ 1 := val_le_one_of_mem59 h1lt huv
  have hu'val : uv'.1.val ≤ 1 := val_le_one_of_mem59 h1lt huv'
  have hu_eq : uv.1 = uv'.1 := by
    apply ZMod.val_injective
    omega
  have hv_eq : uv.2 = uv'.2 := by
    apply ZMod.val_injective
    have h1 : uv.1.val = uv'.1.val := congrArg ZMod.val hu_eq
    omega
  exact Prod.ext hu_eq hv_eq

/-- 二轴数字集基数：`|digitAxis2 (β+2)| = 2^(β+1)`。 -/
theorem card_digitAxis2 (β : ℕ) :
    (digitAxis2 (β + 2)).card = 2 ^ (β + 1) := by
  have he : digitAxis2 (β + 2) =
      (({0, 1} : Finset (ZMod (2 ^ (β + 2)))) ×ˢ
        (Finset.univ : Finset (ZMod (2 ^ β)))).image
        (fun uv => uv.1 + 4 * ((uv.2.val : ℕ) :
          ZMod (2 ^ (β + 2)))) := rfl
  rw [he,
    Finset.card_image_of_injOn digitAxis2_injOn,
    Finset.card_product, Finset.card_univ, ZMod.card]
  have h01 : ({0, 1} : Finset (ZMod (2 ^ (β + 2)))).card = 2 := by
    rw [Finset.card_pair]
    intro h
    have hv := congrArg ZMod.val h
    have h1lt : 1 < 2 ^ (β + 2) := by
      calc 1 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (β + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [ZMod.val_zero, val_one59 h1lt] at hv
    exact one_ne_zero hv.symm
  rw [h01]
  ring

/-- 二轴数字集成员刻画：`x ∈ digitAxis2 (β+2) ↔
x.val % 4 = 0 ∨ x.val % 4 = 1`。 -/
theorem mem_digitAxis2 {β : ℕ} {x : ZMod (2 ^ (β + 2))} :
    x ∈ digitAxis2 (β + 2) ↔ x.val % 4 = 0 ∨ x.val % 4 = 1 := by
  have he : digitAxis2 (β + 2) =
      (({0, 1} : Finset (ZMod (2 ^ (β + 2)))) ×ˢ
        (Finset.univ : Finset (ZMod (2 ^ β)))).image
        (fun uv => uv.1 + 4 * ((uv.2.val : ℕ) :
          ZMod (2 ^ (β + 2)))) := rfl
  rw [he]
  constructor
  · intro hx
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at huv
    rw [digitAxis2_val huv v]
    have huval : u.val = 0 ∨ u.val = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at huv
      rcases huv with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (val_one59 (by
          calc 1 < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (β + 2) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)))
    rcases huval with h | h <;> rw [h] <;> omega
  · intro hx
    have hxlt : x.val < 2 ^ (β + 2) := ZMod.val_lt x
    have hdivlt : x.val / 4 < 2 ^ β := by
      have hpow : 2 ^ (β + 2) = 4 * 2 ^ β := by ring
      omega
    refine Finset.mem_image.mpr
      ⟨(↑(x.val % 4), ↑(x.val / 4)), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, and_true]
      rcases hx with h | h <;> rw [h] <;> simp
    · have hv1 : ((↑(x.val / 4) : ZMod (2 ^ β))).val = x.val / 4 :=
        ZMod.val_natCast_of_lt hdivlt
      rw [hv1]
      have he : ((x.val % 4 : ℕ) : ZMod (2 ^ (β + 2))) +
            4 * ((x.val / 4 : ℕ) : ZMod (2 ^ (β + 2))) =
          ((x.val % 4 + 4 * (x.val / 4) : ℕ) :
            ZMod (2 ^ (β + 2))) := by
        push_cast
        ring
      rw [he, Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- 三轴参数化值公式：`u ∈ {0,1,2}`、`v : ZMod (3^β)` 时
`(u + 9v.val : ZMod (3^(β+2))).val = u.val + 9 * v.val`。 -/
theorem digitAxis3_val {β : ℕ} {u : ZMod (3 ^ (β + 2))}
    (hu : u ∈ ({0, 1, 2} : Finset (ZMod (3 ^ (β + 2)))))
    (v : ZMod (3 ^ β)) :
    (u + 9 * ((v.val : ℕ) : ZMod (3 ^ (β + 2)))).val =
      u.val + 9 * v.val := by
  have hult : 1 < 3 ^ (β + 2) := by
    calc 1 < 3 ^ 2 := by norm_num
    _ ≤ 3 ^ (β + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have huval : u.val ≤ 2 :=
    val_le_two_of_mem59 (by
      calc 2 < 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (β + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)) hu
  have hvlt : v.val < 3 ^ β := ZMod.val_lt v
  have hlt : u.val + 9 * v.val < 3 ^ (β + 2) := by
    have hpow : 3 ^ (β + 2) = 9 * 3 ^ β := by ring
    omega
  have he : u + 9 * ((v.val : ℕ) : ZMod (3 ^ (β + 2))) =
      ((u.val + 9 * v.val : ℕ) : ZMod (3 ^ (β + 2))) := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    push_cast
    ring
  rw [he, ZMod.val_natCast_of_lt hlt]

/-- 三轴数字集唯一分解：参数化在 `{0,1,2} × ZMod (3^β)`
上单射（`val % 9` 恢复 `u`、`val / 9` 恢复 `v`）。 -/
theorem digitAxis3_injOn {β : ℕ} :
    Set.InjOn
      (fun uv : ZMod (3 ^ (β + 2)) × ZMod (3 ^ β) =>
        uv.1 + 9 * ((uv.2.val : ℕ) : ZMod (3 ^ (β + 2))))
      ↑(({0, 1, 2} : Finset (ZMod (3 ^ (β + 2)))) ×ˢ
        (Finset.univ : Finset (ZMod (3 ^ β)))) := by
  intro uv huv uv' huv' he
  simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod,
    Set.mem_univ, and_true, Finset.mem_coe] at huv huv'
  have hval := congrArg ZMod.val he
  rw [digitAxis3_val huv uv.2, digitAxis3_val huv' uv'.2] at hval
  have hult : 1 < 3 ^ (β + 2) := by
    calc 1 < 3 ^ 2 := by norm_num
    _ ≤ 3 ^ (β + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have huval : uv.1.val ≤ 2 :=
    val_le_two_of_mem59 (by
      calc 2 < 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (β + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)) huv
  have hu'val : uv'.1.val ≤ 2 :=
    val_le_two_of_mem59 (by
      calc 2 < 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (β + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)) huv'
  have hu_eq : uv.1 = uv'.1 := by
    apply ZMod.val_injective
    omega
  have hv_eq : uv.2 = uv'.2 := by
    apply ZMod.val_injective
    have h1 : uv.1.val = uv'.1.val := congrArg ZMod.val hu_eq
    omega
  exact Prod.ext hu_eq hv_eq

/-- 三轴数字集基数：`|digitAxis3 (β+2)| = 3^(β+1)`。 -/
theorem card_digitAxis3 (β : ℕ) :
    (digitAxis3 (β + 2)).card = 3 ^ (β + 1) := by
  have he : digitAxis3 (β + 2) =
      (({0, 1, 2} : Finset (ZMod (3 ^ (β + 2)))) ×ˢ
        (Finset.univ : Finset (ZMod (3 ^ β)))).image
        (fun uv => uv.1 + 9 * ((uv.2.val : ℕ) :
          ZMod (3 ^ (β + 2)))) := rfl
  rw [he,
    Finset.card_image_of_injOn digitAxis3_injOn,
    Finset.card_product, Finset.card_univ, ZMod.card]
  have h012 : ({0, 1, 2} : Finset (ZMod (3 ^ (β + 2)))).card = 3 := by
    have hlt : ∀ a : ℕ, a < 3 → a < 3 ^ (β + 2) := by
      intro a ha
      calc a < 3 := ha
      _ ≤ 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (β + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h
      have hv := congrArg ZMod.val h
      have h1 : ((1 : ℕ) : ZMod (3 ^ (β + 2))).val = 1 :=
        ZMod.val_natCast_of_lt (hlt 1 (by norm_num))
      have h2 : ((2 : ℕ) : ZMod (3 ^ (β + 2))).val = 2 :=
        ZMod.val_natCast_of_lt (hlt 2 (by norm_num))
      rw [show ((1 : ZMod (3 ^ (β + 2)))) =
            ((1 : ℕ) : ZMod (3 ^ (β + 2))) by norm_cast,
        show ((2 : ZMod (3 ^ (β + 2)))) =
            ((2 : ℕ) : ZMod (3 ^ (β + 2))) by norm_cast, h1, h2] at hv
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> intro h
      · have hv := congrArg ZMod.val h
        simp only [ZMod.val_zero] at hv
        have h1 : ((1 : ℕ) : ZMod (3 ^ (β + 2))).val = 1 :=
          ZMod.val_natCast_of_lt (hlt 1 (by norm_num))
        rw [show ((1 : ZMod (3 ^ (β + 2)))) =
              ((1 : ℕ) : ZMod (3 ^ (β + 2))) by norm_cast, h1] at hv
        omega
      · have hv := congrArg ZMod.val h
        have h2 : ((2 : ℕ) : ZMod (3 ^ (β + 2))).val = 2 :=
          ZMod.val_natCast_of_lt (hlt 2 (by norm_num))
        simp only [ZMod.val_zero] at hv
        rw [show ((2 : ZMod (3 ^ (β + 2)))) =
              ((2 : ℕ) : ZMod (3 ^ (β + 2))) by norm_cast, h2] at hv
        omega
  rw [h012]
  ring

/-- 三轴数字集成员刻画：`x ∈ digitAxis3 (β+2) ↔
x.val % 9 ∈ {0,1,2}`。 -/
theorem mem_digitAxis3 {β : ℕ} {x : ZMod (3 ^ (β + 2))} :
    x ∈ digitAxis3 (β + 2) ↔
      x.val % 9 = 0 ∨ x.val % 9 = 1 ∨ x.val % 9 = 2 := by
  have he : digitAxis3 (β + 2) =
      (({0, 1, 2} : Finset (ZMod (3 ^ (β + 2)))) ×ˢ
        (Finset.univ : Finset (ZMod (3 ^ β)))).image
        (fun uv => uv.1 + 9 * ((uv.2.val : ℕ) :
          ZMod (3 ^ (β + 2)))) := rfl
  rw [he]
  constructor
  · intro hx
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at huv
    rw [digitAxis3_val huv v]
    have hult : 1 < 3 ^ (β + 2) := by
      calc 1 < 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (β + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have huval : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at huv
      rcases huv with rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (val_one59 hult))
      · refine Or.inr (Or.inr ?_)
        have h2 : ((2 : ℕ) : ZMod (3 ^ (β + 2))).val = 2 :=
          ZMod.val_natCast_of_lt (by
            calc 2 < 3 ^ 2 := by norm_num
            _ ≤ 3 ^ (β + 2) :=
                Nat.pow_le_pow_right (by norm_num) (by omega))
        have he2 : (2 : ZMod (3 ^ (β + 2))) =
            ((2 : ℕ) : ZMod (3 ^ (β + 2))) := by norm_cast
        rw [he2, h2]
    rcases huval with h | h | h <;> rw [h] <;> omega
  · intro hx
    have hxlt : x.val < 3 ^ (β + 2) := ZMod.val_lt x
    have hdivlt : x.val / 9 < 3 ^ β := by
      have hpow : 3 ^ (β + 2) = 9 * 3 ^ β := by ring
      omega
    refine Finset.mem_image.mpr
      ⟨(↑(x.val % 9), ↑(x.val / 9)), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, and_true]
      rcases hx with h | h | h <;> rw [h] <;> simp
    · have hv1 : ((↑(x.val / 9) : ZMod (3 ^ β))).val = x.val / 9 :=
        ZMod.val_natCast_of_lt hdivlt
      rw [hv1]
      have he : ((x.val % 9 : ℕ) : ZMod (3 ^ (β + 2))) +
            9 * ((x.val / 9 : ℕ) : ZMod (3 ^ (β + 2))) =
          ((x.val % 9 + 9 * (x.val / 9) : ℕ) :
            ZMod (3 ^ (β + 2))) := by
        push_cast
        ring
      rw [he, Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- 数字补集基数：`|digitB (α+2) (β+2) p| =
2^(α+1) · 3^(β+1) · p`（六点岸的互补基数）。 -/
theorem card_digitB (α β p : ℕ) [NeZero p] :
    (digitB (α + 2) (β + 2) p).card =
      2 ^ (α + 1) * 3 ^ (β + 1) * p := by
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod p))
      ↑(Finset.range p) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have hva : ((a : ZMod p)).val = a := ZMod.val_natCast_of_lt ha
    have hvb : ((b : ZMod p)).val = b := ZMod.val_natCast_of_lt hb
    have hv := congrArg ZMod.val hab
    rw [hva, hvb] at hv
    exact hv
  unfold digitB
  rw [Finset.card_product, Finset.card_product, card_digitAxis2,
    card_digitAxis3, Finset.card_image_of_injOn hinj,
    Finset.card_range]
  ring

/-- `α = β = 2` 数字轴即区间因子：`digitAxis2 2 = I₂`、
`digitAxis3 2 = I₃`（逐字 `decide`）。 -/
theorem digitAxis2_two :
    digitAxis2 2 = SquareBatch53C.intervalFinset53 2 := by
  decide

theorem digitAxis3_two :
    digitAxis3 2 = SquareBatch53C.intervalFinset53 3 := by
  decide

/-- **`B(2,2)` 是数字岸的打包证书**（53C
`certificate_interval23` 的数字补集形）：同一数字补集
`digitB 2 2 p` 铺砌数字岸 `I₂ ×ˢ I₃ ×ˢ {0}` 的一切
真伙伴，唯一分解即 `TilesWith`。 -/
theorem digitB_certificate59 {p : ℕ} [NeZero p] :
    SquareBatch53C.PackingCertificate53
      (SquareBatch53C.intervalFinset53 2 ×ˢ
        SquareBatch53C.intervalFinset53 3 ×ˢ {0} :
        Finset (Red 2 3 p))
      (digitB 2 2 p) := by
  have huniv : (Finset.range p).image (fun i : ℕ => (i : ZMod p)) =
      Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ,
      iff_true]
    exact ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
  unfold digitB
  rw [digitAxis2_two, digitAxis3_two, huniv]
  exact SquareBatch53C.certificate_interval23

/-- 数字补集铺砌数字岸一切真伙伴（全族同一补集）。 -/
theorem digitB_tiles_all59 {p : ℕ} [NeZero p]
    {Y : Finset (Red 2 3 p)}
    (hs : IsSpectralPair
      (SquareBatch53C.intervalFinset53 2 ×ˢ
        SquareBatch53C.intervalFinset53 3 ×ˢ {0} :
        Finset (Red 2 3 p)) Y) :
    TilesWith Y ↑(digitB 2 2 p) :=
  SquareBatch53C.tilesWith_of_certificate digitB_certificate59 hs

/-- **一般 `B(α,β)` packing 接收器**（Thm 10.14 落点形）：
固定六点岸 `S ⊆ ZMod (2^(α+2)) × ZMod (3^(β+2)) × ZMod p`
若 `Ŝ` 在数字补集一切非零差上非零（一致标记需推出的
那一步，本文件不冒充），则 `digitB` 是打包证书、
同一数字补集铺砌一切真伙伴。基数互补由
`card_digitB` 真证，不是假设。 -/
theorem digitB_packing_of_nonzero59 {α β p : ℕ} [NeZero p]
    {S : Finset (ZMod (2 ^ (α + 2)) × ZMod (3 ^ (β + 2)) × ZMod p)}
    (hS : S.card = 6)
    (hnz : ∀ c ∈ digitB (α + 2) (β + 2) p,
      ∀ c' ∈ digitB (α + 2) (β + 2) p, c ≠ c' →
        SquareBatch53C.fourierSum53 S (c - c') ≠ 0) :
    SquareBatch53C.PackingCertificate53 S
        (digitB (α + 2) (β + 2) p) ∧
      ∀ Y : Finset (ZMod (2 ^ (α + 2)) × ZMod (3 ^ (β + 2)) × ZMod p),
        IsSpectralPair S Y → TilesWith Y ↑(digitB (α + 2) (β + 2) p) := by
  have hcert : SquareBatch53C.PackingCertificate53 S
      (digitB (α + 2) (β + 2) p) := by
    constructor
    · rw [hS, card_digitB]
      have hG : Nat.card
          (ZMod (2 ^ (α + 2)) × ZMod (3 ^ (β + 2)) × ZMod p) =
          2 ^ (α + 2) * 3 ^ (β + 2) * p := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod,
          Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
        ring
      rw [hG]
      have h2 : 2 ^ (α + 2) = 2 * 2 ^ (α + 1) := by ring
      have h3 : 3 ^ (β + 2) = 3 * 3 ^ (β + 1) := by ring
      rw [h2, h3]
      ring
    · exact hnz
  exact ⟨hcert, fun Y hs =>
    SquareBatch53C.tilesWith_of_certificate hcert hs⟩

/-- **循环形 `B(2,2) = C36`**（Bell Remark 10.15，56A 登记）：
数字盒 `digitAxis2 2 ×ˢ digitAxis3 2` 经 CRT 映射
`(a,b) ↦ 9a + 28b`（`9 ≡ 1 (mod 4)`、`28 ≡ 1 (mod 9)`）
的像恰为 `C36 = {0,1,9,20,28,29}`，逐字验证。 -/
theorem digitB22_eq_C36 :
    (digitAxis2 2 ×ˢ digitAxis3 2).image
        (fun uv : ZMod (2 ^ 2) × ZMod (3 ^ 2) =>
          ((9 * uv.1.val + 28 * uv.2.val : ℕ) : ZMod 36)) =
      SquareBatch56A.C36 := by
  decide

/-! ## §3 周期子支：第三轴全纤维回提与真核销 -/

variable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]

/-- 第三轴全纤维周期岸：`S = {x | (x.1, x.2.1) ∈ S₀}`
（沿第三轴整纤维，即周期子群 `{0}×{0}×ZMod k` 不变）。 -/
def fibreShore (S₀ : Finset (ZMod m × ZMod n)) :
    Finset (ZMod m × ZMod n × ZMod k) :=
  Finset.univ.filter (fun x => (x.1, x.2.1) ∈ S₀)

/-- 商岸嵌入三轴形：`S₀` 嵌为 `× {0} ⊆ ZMod m × ZMod n × ZMod 1`，
使 55A/53C 的三轴接口可直接消费。 -/
def embedShore (S₀ : Finset (ZMod m × ZMod n)) :
    Finset (ZMod m × ZMod n × ZMod 1) :=
  S₀.image (fun s => (s.1, s.2, 0))

/-- 伙伴第三坐标切片（嵌三轴形）。 -/
def sliceY (Y : Finset (ZMod m × ZMod n × ZMod k)) (t : ZMod k) :
    Finset (ZMod m × ZMod n × ZMod 1) :=
  (Y.filter (fun y => y.2.2 = t)).image (fun y => (y.1, y.2.1, 0))

theorem card_embedShore (S₀ : Finset (ZMod m × ZMod n)) :
    (embedShore S₀).card = S₀.card := by
  unfold embedShore
  rw [Finset.card_image_of_injective]
  intro a b h
  have h' : (a.1, a.2, (0 : ZMod 1)) = (b.1, b.2, (0 : ZMod 1)) := h
  have h1 := congrArg Prod.fst h'
  have h2 := congrArg (fun x : ZMod m × ZMod n × ZMod 1 => x.2.1) h'
  exact Prod.ext h1 h2

theorem card_fibreShore (S₀ : Finset (ZMod m × ZMod n)) :
    (fibreShore S₀ : Finset (ZMod m × ZMod n × ZMod k)).card =
      S₀.card * k := by
  have he : (fibreShore S₀ : Finset (ZMod m × ZMod n × ZMod k)) =
      (S₀ ×ˢ (Finset.univ : Finset (ZMod k))).image
        (fun st => (st.1.1, st.1.2, st.2)) := by
    ext x
    simp only [fibreShore, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image, Finset.mem_product]
    constructor
    · intro hx
      exact ⟨((x.1, x.2.1), x.2.2), ⟨hx, trivial⟩, rfl⟩
    · rintro ⟨⟨s, u⟩, ⟨hs, -⟩, rfl⟩
      exact hs
  rw [he, Finset.card_image_of_injective, Finset.card_product,
    Finset.card_univ, ZMod.card]
  intro a b h
  obtain ⟨⟨a1, a2⟩, au⟩ := a
  obtain ⟨⟨b1, b2⟩, bu⟩ := b
  simp only [] at h
  have h1 : a1 = b1 := congrArg Prod.fst h
  have h2 : a2 = b2 :=
    congrArg (fun x : ZMod m × ZMod n × ZMod k => x.2.1) h
  have h3 : au = bu :=
    congrArg (fun x : ZMod m × ZMod n × ZMod k => x.2.2) h
  exact Prod.ext (Prod.ext h1 h2) h3

/-- Gram 因子分解：同第三坐标 `t` 的两伙伴元在全纤维岸上
的 Gram 是商岸 Gram 的 `k` 倍（第三轴字符和逐项模长 1、
相位抵消）。 -/
theorem gram_fibreShore {S₀ : Finset (ZMod m × ZMod n)}
    {y z : ZMod m × ZMod n × ZMod k} (hyz : y.2.2 = z.2.2) :
    Selector.gram productChar (fibreShore S₀) y z =
      (k : ℂ) * Selector.gram productChar (embedShore S₀)
        (y.1, y.2.1, 0) (z.1, z.2.1, 0) := by
  have he : (fibreShore S₀ : Finset (ZMod m × ZMod n × ZMod k)) =
      (S₀ ×ˢ (Finset.univ : Finset (ZMod k))).image
        (fun st => (st.1.1, st.1.2, st.2)) := by
    ext x
    simp only [fibreShore, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image, Finset.mem_product]
    constructor
    · intro hx
      exact ⟨((x.1, x.2.1), x.2.2), ⟨hx, trivial⟩, rfl⟩
    · rintro ⟨⟨s, u⟩, ⟨hs, -⟩, rfl⟩
      exact hs
  have hinj : Set.InjOn
      (fun st : (ZMod m × ZMod n) × ZMod k => (st.1.1, st.1.2, st.2))
      ↑(S₀ ×ˢ (Finset.univ : Finset (ZMod k))) := by
    intro a _ b _ h
    obtain ⟨⟨a1, a2⟩, au⟩ := a
    obtain ⟨⟨b1, b2⟩, bu⟩ := b
    have h1 : a1 = b1 := congrArg Prod.fst h
    have h2 : a2 = b2 :=
      congrArg (fun x : ZMod m × ZMod n × ZMod k => x.2.1) h
    have h3 : au = bu :=
      congrArg (fun x : ZMod m × ZMod n × ZMod k => x.2.2) h
    exact Prod.ext (Prod.ext h1 h2) h3
  have hterm : ∀ (s : ZMod m × ZMod n) (u : ZMod k),
      star (productChar (s.1, s.2, u) y) *
          productChar (s.1, s.2, u) z =
        star (productChar (s.1, s.2, (0 : ZMod 1)) (y.1, y.2.1, 0)) *
          productChar (s.1, s.2, (0 : ZMod 1)) (z.1, z.2.1, 0) := by
    intro s u
    have hphase : star (ZMod.stdAddChar (u * y.2.2)) *
        ZMod.stdAddChar (u * z.2.2) = 1 := by
      rw [← hyz]
      exact star_mul_self_of_norm_one (by
        simp [ZMod.stdAddChar_apply, Circle.norm_coe])
    calc star (productChar (s.1, s.2, u) y) *
            productChar (s.1, s.2, u) z
        = (star (ZMod.stdAddChar (s.1 * y.1)) *
              ZMod.stdAddChar (s.1 * z.1)) *
            (star (ZMod.stdAddChar (s.2 * y.2.1)) *
              ZMod.stdAddChar (s.2 * z.2.1)) *
            (star (ZMod.stdAddChar (u * y.2.2)) *
              ZMod.stdAddChar (u * z.2.2)) := by
          simp only [productChar, star_mul]
          ring
    _ = (star (ZMod.stdAddChar (s.1 * y.1)) *
              ZMod.stdAddChar (s.1 * z.1)) *
            (star (ZMod.stdAddChar (s.2 * y.2.1)) *
              ZMod.stdAddChar (s.2 * z.2.1)) := by
          rw [hphase, mul_one]
    _ = star (productChar (s.1, s.2, (0 : ZMod 1)) (y.1, y.2.1, 0)) *
          productChar (s.1, s.2, (0 : ZMod 1)) (z.1, z.2.1, 0) := by
          simp only [productChar, mul_zero, AddChar.map_zero_eq_one,
            mul_one, star_mul]
          ring
  unfold Selector.gram
  rw [he, Finset.sum_image hinj, Finset.sum_product]
  have hembed : (∑ x ∈ embedShore S₀,
        star (productChar x (y.1, y.2.1, 0)) *
          productChar x (z.1, z.2.1, 0)) =
      ∑ s ∈ S₀, star (productChar (s.1, s.2, (0 : ZMod 1))
          (y.1, y.2.1, 0)) *
        productChar (s.1, s.2, (0 : ZMod 1)) (z.1, z.2.1, 0) := by
    unfold embedShore
    rw [Finset.sum_image]
    intro a _ b _ h
    have h' : (a.1, a.2, (0 : ZMod 1)) = (b.1, b.2, (0 : ZMod 1)) := h
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg (fun x : ZMod m × ZMod n × ZMod 1 => x.2.1) h'
    exact Prod.ext h1 h2
  rw [hembed, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_congr rfl (fun u _ => hterm s u),
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- 切片基数：`|sliceY Y t| = |{y ∈ Y | y.2.2 = t}|`
（同第三坐标时投影单射）。 -/
theorem card_sliceY (Y : Finset (ZMod m × ZMod n × ZMod k))
    (t : ZMod k) :
    (sliceY Y t).card =
      (Y.filter (fun y => y.2.2 = t)).card := by
  unfold sliceY
  rw [Finset.card_image_of_injOn]
  intro a ha b hb h
  simp only [Finset.coe_filter, Finset.mem_coe, Set.mem_setOf_eq] at ha hb
  have h' : (a.1, a.2.1, (0 : ZMod 1)) = (b.1, b.2.1, (0 : ZMod 1)) := h
  have h1 := congrArg Prod.fst h'
  have h2 := congrArg (fun x : ZMod m × ZMod n × ZMod 1 => x.2.1) h'
  exact Prod.ext h1 (Prod.ext h2 (by rw [ha.2, hb.2]))

/-- 切片正交：真伙伴同一切片两异元在商岸上 Gram 为零
（`gram_fibreShore` 因子 `k ≠ 0` 消去）。 -/
theorem sliceY_orthogonal {S₀ : Finset (ZMod m × ZMod n)}
    {Y : Finset (ZMod m × ZMod n × ZMod k)}
    (hs : IsSpectralPair (fibreShore S₀) Y) (t : ZMod k)
    {y' z' : ZMod m × ZMod n × ZMod 1}
    (hy' : y' ∈ sliceY Y t) (hz' : z' ∈ sliceY Y t)
    (hne : y' ≠ z') :
    Selector.gram productChar (embedShore S₀) y' z' = 0 := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
  simp only [Finset.mem_filter] at hy hz
  have hyz : y ≠ z := by
    intro h
    apply hne
    rw [h]
  have hg := hs.orthogonal y hy.1 z hz.1 hyz
  rw [gram_fibreShore (by rw [hy.2, hz.2])] at hg
  rcases mul_eq_zero.mp hg with h | h
  · exfalso
    exact (Nat.cast_ne_zero.mpr (NeZero.ne k)) h
  · exact h

/-- 切片基数界：`|sliceY Y t| ≤ |S₀|`（正交列计数界
45B `card_le_of_orthogonal45`；商岸非空给范数非零）。 -/
theorem card_sliceY_le {S₀ : Finset (ZMod m × ZMod n)}
    (hS₀ : S₀.Nonempty)
    {Y : Finset (ZMod m × ZMod n × ZMod k)}
    (hs : IsSpectralPair (fibreShore S₀) Y) (t : ZMod k) :
    (sliceY Y t).card ≤ S₀.card := by
  have hle := SquareBatch45B.card_le_of_orthogonal45
    (fun (i : sliceY Y t) (j : embedShore S₀) =>
      productChar j.1 i.1)
    (by
      intro i i' hii'
      have hne : i.1 ≠ i'.1 := fun h => hii' (Subtype.ext h)
      have hg := sliceY_orthogonal hs t i.2 i'.2 hne
      unfold Selector.gram at hg
      rw [← hg]
      exact Finset.sum_coe_sort (embedShore S₀)
        (fun x => star (productChar x i.1) * productChar x i'.1))
    (by
      intro i
      have hsum : (∑ j : embedShore S₀,
            star (productChar j.1 i.1) * productChar j.1 i.1) =
          ((embedShore S₀).card : ℂ) := by
        rw [Finset.sum_coe_sort (embedShore S₀)
            (fun x => star (productChar x i.1) *
              productChar x i.1),
          Finset.sum_congr rfl (fun j _ =>
            star_mul_self_of_norm_one (productChar_norm j i.1)),
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum, card_embedShore]
      exact_mod_cast (Finset.card_pos.mpr hS₀).ne')
  rwa [Fintype.card_coe, Fintype.card_coe, card_embedShore] at hle

/-- **切片是商岸真谱对**：全纤维岸真伙伴的每一切片与
商岸成真谱对（基数由总计数强迫：`k` 片各 `≤ |S₀|`、
总和 `|Y| = |S₀|·k`）。 -/
theorem sliceY_spectral {S₀ : Finset (ZMod m × ZMod n)}
    (hS₀ : S₀.Nonempty)
    {Y : Finset (ZMod m × ZMod n × ZMod k)}
    (hs : IsSpectralPair (fibreShore S₀) Y) (t : ZMod k) :
    IsSpectralPair (embedShore S₀) (sliceY Y t) := by
  refine ⟨?_, fun y' hy' z' hz' hne =>
    sliceY_orthogonal hs t hy' hz' hne⟩
  rw [card_embedShore]
  -- 总计数强迫每片基数 = |S₀|
  have hsum : (∑ t' : ZMod k, (sliceY Y t').card) = S₀.card * k := by
    have h1 : (∑ t' : ZMod k, (sliceY Y t').card) = Y.card := by
      rw [Finset.sum_congr rfl (fun t' _ => card_sliceY Y t')]
      exact (Finset.card_eq_sum_card_fiberwise
        (s := Y) (t := Finset.univ) (f := fun y => y.2.2)
        (fun y _ => Finset.mem_univ _)).symm
    rw [h1, ← hs.card_eq, card_fibreShore]
  have hle : ∀ t' ∈ (Finset.univ : Finset (ZMod k)),
      (sliceY Y t').card ≤ S₀.card :=
    fun t' _ => card_sliceY_le hS₀ hs t'
  have hsum_le : (∑ t' : ZMod k, (sliceY Y t').card) ≤
      ∑ _t' : ZMod k, S₀.card :=
    Finset.sum_le_sum hle
  rw [Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul] at hsum_le
  -- 若某片严格小，总和严格小，矛盾
  by_contra hne
  have hlt : (sliceY Y t).card < S₀.card :=
    lt_of_le_of_ne (card_sliceY_le hS₀ hs t) (Ne.symm hne)
  have hsum_lt : (∑ t' : ZMod k, (sliceY Y t').card) <
      ∑ _t' : ZMod k, S₀.card :=
    Finset.sum_lt_sum hle ⟨t, Finset.mem_univ t, hlt⟩
  rw [Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul, hsum, mul_comm k S₀.card] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- **第三轴全纤维周期回提（共同补集形）**：商岸
`embedShore S₀` 的一切真伙伴共享同一补集 `C₀` ⇒
全纤维岸 `fibreShore S₀` 的一切真伙伴共享同一补集
`C = {c | (c.1, c.2.1, 0) ∈ C₀ ∧ c.2.2 = 0}`。
不是逐对铺砌：同一 `C` 服务全族。 -/
theorem fibreShore_common_pullback59 {S₀ : Finset (ZMod m × ZMod n)}
    (hS₀ : S₀.Nonempty)
    {C₀ : Set (ZMod m × ZMod n × ZMod 1)}
    (hC₀ : ∀ Z : Finset (ZMod m × ZMod n × ZMod 1),
      IsSpectralPair (embedShore S₀) Z → TilesWith Z C₀) :
    ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
      IsSpectralPair (fibreShore S₀) Y →
        TilesWith Y {c | (c.1, c.2.1, (0 : ZMod 1)) ∈ C₀ ∧
          c.2.2 = 0} := by
  intro Y hs z
  have hslice := hC₀ (sliceY Y z.2.2)
    (sliceY_spectral hS₀ hs z.2.2)
  obtain ⟨⟨⟨y', hy'⟩, ⟨c₀, hc₀⟩⟩, hsum, huniq⟩ :=
    hslice (z.1, z.2.1, 0)
  obtain ⟨y, hy, hy'eq⟩ := Finset.mem_image.mp hy'
  simp only [Finset.mem_filter] at hy
  -- y' = (y.1, y.2.1, 0)，hsum : y' + c₀ = (z.1, z.2.1, 0)
  have hsum' : y' + c₀ = (z.1, z.2.1, (0 : ZMod 1)) := hsum
  have h1 : y.1 + c₀.1 = z.1 := by
    have h := congrArg Prod.fst hsum'
    simp only [Prod.fst_add] at h
    rw [← hy'eq] at h
    exact h
  have h2 : y.2.1 + c₀.2.1 = z.2.1 := by
    have h := congrArg
      (fun x : ZMod m × ZMod n × ZMod 1 => x.2.1) hsum'
    simp only [Prod.snd_add] at h
    rw [← hy'eq] at h
    exact h
  refine ⟨(⟨y, hy.1⟩, ⟨(c₀.1, c₀.2.1, 0), ?_⟩), ?_, ?_⟩
  · refine ⟨?_, rfl⟩
    have hc0eq : ((c₀.1, c₀.2.1, (0 : ZMod k)).1,
        (c₀.1, c₀.2.1, (0 : ZMod k)).2.1, (0 : ZMod 1)) = c₀ :=
      Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
    rw [hc0eq]
    exact hc₀
  · refine Prod.ext h1 (Prod.ext h2 ?_)
    show y.2.2 + (0 : ZMod k) = z.2.2
    rw [add_zero]
    exact hy.2
  · rintro ⟨⟨y₂, hy₂⟩, ⟨c, hc⟩⟩ hsum₂
    obtain ⟨hcC₀, hc3⟩ := hc
    have hy₂3 : y₂.2.2 = z.2.2 := by
      have h := congrArg
        (fun x : ZMod m × ZMod n × ZMod k => x.2.2) hsum₂
      simp only [Prod.snd_add] at h
      rw [hc3, add_zero] at h
      exact h
    have hy₂' : (y₂.1, y₂.2.1, (0 : ZMod 1)) ∈ sliceY Y z.2.2 :=
      Finset.mem_image.mpr ⟨y₂, Finset.mem_filter.mpr ⟨hy₂, hy₂3⟩,
        rfl⟩
    have hsum' : (y₂.1, y₂.2.1, (0 : ZMod 1)) +
        (c.1, c.2.1, (0 : ZMod 1)) = (z.1, z.2.1, 0) := by
      have ha : y₂.1 + c.1 = z.1 := congrArg Prod.fst hsum₂
      have hb : y₂.2.1 + c.2.1 = z.2.1 :=
        congrArg (fun x : ZMod m × ZMod n × ZMod k => x.2.1) hsum₂
      exact Prod.ext ha (Prod.ext hb (Subsingleton.elim _ _))
    have huniq' := huniq
      (⟨(y₂.1, y₂.2.1, (0 : ZMod 1)), hy₂'⟩,
        ⟨(c.1, c.2.1, (0 : ZMod 1)), hcC₀⟩) hsum'
    have hy'eq2 : (y₂.1, y₂.2.1, (0 : ZMod 1)) = y' :=
      congrArg (fun a => a.1.val) huniq'
    have hc0eq2 : (c.1, c.2.1, (0 : ZMod 1)) = c₀ :=
      congrArg (fun a => a.2.val) huniq'
    have hy₂eq : y₂ = y := by
      apply Prod.ext
      · have h := congrArg Prod.fst hy'eq2
        rw [← hy'eq] at h
        exact h
      · apply Prod.ext
        · have h := congrArg
            (fun x : ZMod m × ZMod n × ZMod 1 => x.2.1) hy'eq2
          rw [← hy'eq] at h
          exact h
        · rw [hy₂3, hy.2]
    have hceq : c = (c₀.1, c₀.2.1, 0) := by
      apply Prod.ext
      · have h := congrArg Prod.fst hc0eq2
        exact h
      · apply Prod.ext
        · have h := congrArg
            (fun x : ZMod m × ZMod n × ZMod 1 => x.2.1) hc0eq2
          exact h
        · rw [hc3]
    exact Prod.ext (Subtype.ext hy₂eq) (Subtype.ext hceq)

/-- 全纤维回提（存在形）：商岸有全族共补集 ⇒ 全纤维岸
有全族共补集。 -/
theorem exists_common_fibreShore59 {S₀ : Finset (ZMod m × ZMod n)}
    (hS₀ : S₀.Nonempty)
    (hquot : ∃ C₀ : Set (ZMod m × ZMod n × ZMod 1),
      ∀ Z : Finset (ZMod m × ZMod n × ZMod 1),
        IsSpectralPair (embedShore S₀) Z → TilesWith Z C₀) :
    ∃ C : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair (fibreShore S₀) Y → TilesWith Y C := by
  obtain ⟨C₀, hC₀⟩ := hquot
  exact ⟨_, fibreShore_common_pullback59 hS₀ hC₀⟩

/-- **`3p` 周期子支核销**（Odd23）：`S₀ ⊆ ZMod 4 × ZMod 9`、
`|S₀| = 3` 时全纤维岸 `fibreShore S₀ ⊆ Red 2 3 p`
基数 `3p` 且有全族共补集（回提 + 55A 三点固定岸）。
primitive aperiodic `3p` 不在此列。 -/
theorem exists_common_odd23_periodic_3p59 {p : ℕ} [NeZero p]
    {S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))}
    (hS₀ : S₀.card = 3) :
    (fibreShore S₀ : Finset (Red 2 3 p)).card = 3 * p ∧
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p),
          IsSpectralPair (fibreShore S₀) Y → TilesWith Y C := by
  have hne : S₀.Nonempty := by
    rw [← Finset.card_pos, hS₀]
    norm_num
  refine ⟨by rw [card_fibreShore, hS₀], ?_⟩
  apply exists_common_fibreShore59 hne
  apply SquareBatch55A.exists_common_complement_card_three
  rw [card_embedShore, hS₀]

/-- **`6p` 周期子支核销**（Odd23）：`|S₀| = 6` 且商岸
`embedShore S₀` 有打包证书时，全纤维岸基数 `6p` 且有
全族共补集。商岸无证书的六点本体（Bell 10.13/10.14）
与 primitive aperiodic `6p` 不在此列。 -/
theorem exists_common_odd23_periodic_6p59 {p : ℕ} [NeZero p]
    {S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))}
    (hS₀ : S₀.card = 6)
    (hcert : SquareBatch53C.HasPackingCertificate53
      (embedShore S₀)) :
    (fibreShore S₀ : Finset (Red 2 3 p)).card = 6 * p ∧
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p),
          IsSpectralPair (fibreShore S₀) Y → TilesWith Y C := by
  have hne : S₀.Nonempty := by
    rw [← Finset.card_pos, hS₀]
    norm_num
  refine ⟨by rw [card_fibreShore, hS₀], ?_⟩
  exact exists_common_fibreShore59 hne
    (SquareBatch53C.exists_common_of_certificate hcert)

/-- 商岸数字岸证书：`embedShore (I₂ ×ˢ I₃)` 有打包证书
（53C 乘积证书，第三轴单点）。 -/
theorem embedShore_digit_certificate59 :
    SquareBatch53C.HasPackingCertificate53
      (embedShore (SquareBatch53C.intervalFinset53 2 ×ˢ
        SquareBatch53C.intervalFinset53 3)) := by
  have he : embedShore (SquareBatch53C.intervalFinset53 2 ×ˢ
        SquareBatch53C.intervalFinset53 3) =
      SquareBatch53C.intervalFinset53 2 ×ˢ
        SquareBatch53C.intervalFinset53 3 ×ˢ
        ({0} : Finset (ZMod 1)) := by
    ext x
    simp only [embedShore, Finset.mem_image, Finset.mem_product,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨ha, hb, rfl⟩
    · rintro ⟨ha, hb, hx3⟩
      exact ⟨(x.1, x.2.1), ⟨ha, hb⟩,
        Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))⟩
  rw [he]
  refine ⟨SquareBatch53C.intervalFinset53 2 ×ˢ
    SquareBatch53C.intervalFinset53 3 ×ˢ Finset.univ, ?_⟩
  apply SquareBatch53C.certificate_product
  · rw [SquareBatch53C.card_intervalFinset53 (by norm_num)]
    norm_num
  · rw [SquareBatch53C.card_intervalFinset53 (by norm_num)]
    norm_num
  · simp
  · exact fun c hc c' hc' =>
      SquareBatch53C.intervalFinset53_char_sum_ne_zero
        (by norm_num) c hc c' hc'
  · exact fun c hc c' hc' =>
      SquareBatch53C.intervalFinset53_char_sum_ne_zero
        (by norm_num) c hc c' hc'
  · intro c _ c' _
    exact SquareBatch53C.singleton_zero_char_sum_ne_zero c c'

/-- **`6p` 周期数字实例**：数字商岸 `I₂ ×ˢ I₃` 的全纤维
岸（基数 `6p`）有全族共补集——`6p` 周期子支的无条件
真实例，非空真。 -/
theorem exists_common_odd23_periodic_6p_digit59 {p : ℕ} [NeZero p] :
    (fibreShore (SquareBatch53C.intervalFinset53 2 ×ˢ
        SquareBatch53C.intervalFinset53 3) :
      Finset (Red 2 3 p)).card = 6 * p ∧
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p),
          IsSpectralPair (fibreShore
            (SquareBatch53C.intervalFinset53 2 ×ˢ
              SquareBatch53C.intervalFinset53 3)) Y →
            TilesWith Y C := by
  apply exists_common_odd23_periodic_6p59 _ embedShore_digit_certificate59
  rw [Finset.card_product,
    SquareBatch53C.card_intervalFinset53 (by norm_num),
    SquareBatch53C.card_intervalFinset53 (by norm_num)]

/-- 商岸区间岸证书（BinaryClose 形）：
`embedShore (I_q ×ˢ I_r)` 有打包证书。 -/
theorem embedShore_interval_certificate59 {q r : ℕ}
    [NeZero q] [NeZero r] (hq : 0 < q) (hr : 0 < r) :
    SquareBatch53C.HasPackingCertificate53
      (embedShore (SquareBatch53C.intervalFinset53 q ×ˢ
        SquareBatch53C.intervalFinset53 r)) := by
  have he : embedShore (SquareBatch53C.intervalFinset53 q ×ˢ
        SquareBatch53C.intervalFinset53 r) =
      SquareBatch53C.intervalFinset53 q ×ˢ
        SquareBatch53C.intervalFinset53 r ×ˢ
        ({0} : Finset (ZMod 1)) := by
    ext x
    simp only [embedShore, Finset.mem_image, Finset.mem_product,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨ha, hb, rfl⟩
    · rintro ⟨ha, hb, hx3⟩
      exact ⟨(x.1, x.2.1), ⟨ha, hb⟩,
        Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))⟩
  rw [he]
  refine ⟨SquareBatch53C.intervalFinset53 q ×ˢ
    SquareBatch53C.intervalFinset53 r ×ˢ Finset.univ, ?_⟩
  apply SquareBatch53C.certificate_product
  · rw [SquareBatch53C.card_intervalFinset53 hq, pow_two]
  · rw [SquareBatch53C.card_intervalFinset53 hr, pow_two]
  · simp
  · exact fun c hc c' hc' =>
      SquareBatch53C.intervalFinset53_char_sum_ne_zero hq c hc c' hc'
  · exact fun c hc c' hc' =>
      SquareBatch53C.intervalFinset53_char_sum_ne_zero hr c hc c' hc'
  · intro c _ c' _
    exact SquareBatch53C.singleton_zero_char_sum_ne_zero c c'

/-- **`2qr` 周期子支核销**（BinaryClose）：数字商岸
`I_q ×ˢ I_r` 的全纤维岸 `⊆ Red q r 2` 基数 `2qr` 且有
全族共补集（回提 + 商岸证书）。一般 `qr/2qr` 本体
不在此列。 -/
theorem exists_common_binary_periodic_2qr59 {q r : ℕ}
    [NeZero q] [NeZero r] (hq : 0 < q) (hr : 0 < r) :
    (fibreShore (SquareBatch53C.intervalFinset53 q ×ˢ
        SquareBatch53C.intervalFinset53 r) :
      Finset (Red q r 2)).card = 2 * q * r ∧
      ∃ C : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2),
          IsSpectralPair (fibreShore
            (SquareBatch53C.intervalFinset53 q ×ˢ
              SquareBatch53C.intervalFinset53 r)) Y →
            TilesWith Y C := by
  have hcard : (SquareBatch53C.intervalFinset53 q ×ˢ
      SquareBatch53C.intervalFinset53 r).card = q * r := by
    rw [Finset.card_product,
      SquareBatch53C.card_intervalFinset53 hq,
      SquareBatch53C.card_intervalFinset53 hr]
  have hne : (SquareBatch53C.intervalFinset53 q ×ˢ
      SquareBatch53C.intervalFinset53 r).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.mul_pos hq hr
  refine ⟨by rw [card_fibreShore, hcard]; ring, ?_⟩
  exact exists_common_fibreShore59 hne
    (SquareBatch53C.exists_common_of_certificate
      (embedShore_interval_certificate59 hq hr))

/-- **`qr` 非第三轴全纤维形**：`q r` 奇素数时 `qr` 为奇，
全纤维岸基数 `|S₀|·2` 为偶，故基数 `qr` 的岸不可能是
`fibreShore S₀`——`qr` 周期子支须走其他周期轴，
本文件照实登记不冒充。 -/
theorem card_qr_ne_fibreShore59 {q r : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hq2 : q ≠ 2) (hr : r.Prime) (hr2 : r ≠ 2)
    (S₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) :
    (fibreShore S₀ : Finset (Red q r 2)).card ≠ q * r := by
  rw [card_fibreShore]
  intro h
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hrodd : Odd r := hr.odd_of_ne_two hr2
  have hodd : Odd (q * r) := hqodd.mul hrodd
  rw [← h] at hodd
  obtain ⟨a, ha⟩ := hodd
  omega

/-! ## §4 余基数接口组装（已核销范围 + 精确剩余输入） -/

/-- **Odd23 余基数组装接收器**：固定非空岸 `S ⊆ Red 2 3 p`
的共补集已核销范围——非残余基数（55A）、基数 3（55A）、
基数 6 有打包证书（58A2/53C）、`3p` 第三轴全纤维周期
（§3）、`6p` 全纤维周期且商岸有证书（§3）。剩余输入
精确地是三条显式假设：基数 6 证书存在性（Bell
10.13/10.14 本体）、`3p/6p` 岸的周期形（primitive
aperiodic 本体）。不新设 supply Prop、不恢复已证假的
无条件 `CertificateSupplyOdd23`。 -/
theorem exists_common_odd23_of_residual_inputs59 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (h6 : S.card = 6 →
      SquareBatch53C.HasPackingCertificate53 S)
    (h3p : S.card = 3 * p →
      ∃ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S₀.card = 3 ∧ S = fibreShore S₀)
    (h6p : S.card = 6 * p →
      ∃ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S₀.card = 6 ∧ S = fibreShore S₀ ∧
          SquareBatch53C.HasPackingCertificate53
            (embedShore S₀)) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  by_cases hcard6 : S.card = 6
  · exact SquareBatch53C.exists_common_of_certificate (h6 hcard6)
  by_cases hcard3p : S.card = 3 * p
  · obtain ⟨S₀, hS₀, rfl⟩ := h3p hcard3p
    exact (exists_common_odd23_periodic_3p59 hS₀).2
  by_cases hcard6p : S.card = 6 * p
  · obtain ⟨S₀, hS₀, rfl, hcert⟩ := h6p hcard6p
    exact (exists_common_odd23_periodic_6p59 hS₀ hcert).2
  · exact SquareBatch55A.exists_common_odd23_of_card_not_residual55
      hp hp2 hp3 hS ⟨hcard6, hcard3p, hcard6p⟩

/-- **BinaryClose 余基数组装接收器**：非残余基数（54C）
已核销；剩余输入精确地是 `qr/2qr` 两基数的共补集
（`2qr` 数字周期实例已在 §3 无条件核销，一般本体
未证）。不恢复已证假的 `CertificateSupplyBinaryClose`。 -/
theorem exists_common_binaryClose_of_residual_inputs59 {q r : ℕ}
    [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {S : Finset (Red q r 2)} (hS : S.Nonempty)
    (hres : S.card = q * r ∨ S.card = 2 * q * r →
      ∃ C : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          TilesWith Y C) :
    ∃ C : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith Y C := by
  by_cases hcard : S.card = q * r ∨ S.card = 2 * q * r
  · exact hres hcard
  · push_neg at hcard
    exact SquareBatch54C.exists_common_binaryClose_of_card_not_residual'
      hq hr hq2 hr2 hqr hS hcard

/-! ## §5 真含 2 正例（真调用，非空真） -/

/-- 例一伙伴：`Y = {0,2} ×ˢ {0,3,6} ×ˢ {0} ⊆ Red 2 3 5`
与数字岸 `I₂ ×ˢ I₃ ×ˢ {0}` 成真谱对（Gram 经
53C 因子分解逐差验证：差第一坐标 `2` 时二轴因子零、
差第二坐标 `3/6` 时三轴因子零）。 -/
theorem example59_digit_spectral :
    IsSpectralPair
      (SquareBatch53C.intervalFinset53 2 ×ˢ
        SquareBatch53C.intervalFinset53 3 ×ˢ {0} :
        Finset (Red 2 3 5))
      (({0, 2} : Finset (ZMod (2 ^ 2))) ×ˢ
        ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ {0}) := by
  constructor
  · rw [Finset.card_product, Finset.card_product,
      Finset.card_product, Finset.card_product,
      SquareBatch53C.card_intervalFinset53 (by norm_num),
      SquareBatch53C.card_intervalFinset53 (by norm_num)]
    decide
  · intro z hz z' hz' hne
    rw [SquareBatch13C.gram_eq_sum_char]
    -- 化为 fourierSum53 因子分解
    have hsum : (∑ s ∈ SquareBatch53C.intervalFinset53 2 ×ˢ
          SquareBatch53C.intervalFinset53 3 ×ˢ
          ({0} : Finset (ZMod 5)), productChar s (z' - z)) =
        SquareBatch53C.fourierSum53
          (SquareBatch53C.intervalFinset53 2 ×ˢ
            SquareBatch53C.intervalFinset53 3 ×ˢ {0}) (z' - z) := rfl
    rw [hsum, SquareBatch53C.fourierSum53_product]
    simp only [Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at hz hz'
    obtain ⟨hz1, hz2, hz3⟩ := hz
    obtain ⟨hz1', hz2', hz3'⟩ := hz'
    have hd1 : (z' - z).1 = 0 ∨ (z' - z).1 = 2 := by
      have hcases : ∀ a b : ZMod (2 ^ 2),
          (a = 0 ∨ a = 2) → (b = 0 ∨ b = 2) →
          b - a = 0 ∨ b - a = 2 := by decide
      exact hcases z.1 z'.1 hz1 hz1'
    have hd2 : (z' - z).2.1 = 0 ∨ (z' - z).2.1 = 3 ∨
        (z' - z).2.1 = 6 := by
      have hcases : ∀ a b : ZMod (3 ^ 2),
          (a = 0 ∨ a = 3 ∨ a = 6) → (b = 0 ∨ b = 3 ∨ b = 6) →
          b - a = 0 ∨ b - a = 3 ∨ b - a = 6 := by decide
      exact hcases z.2.1 z'.2.1 hz2 hz2'
    have hI2 : SquareBatch53C.intervalFinset53 2 =
        ({0, 1} : Finset (ZMod (2 ^ 2))) := by
      rw [← digitAxis2_two]
      decide
    have hI3 : SquareBatch53C.intervalFinset53 3 =
        ({0, 1, 2} : Finset (ZMod (3 ^ 2))) := by
      rw [← digitAxis3_two]
      decide
    rcases hd1 with hd1 | hd1
    · -- 第一坐标差 0 ⇒ z.1 = z'.1，由 z ≠ z' 得第二坐标差非零
      have hd2ne : (z' - z).2.1 ≠ 0 := by
        intro hd20
        apply hne
        apply Prod.ext
        · have h : z'.1 - z.1 = 0 := hd1
          exact (eq_of_sub_eq_zero h).symm
        · apply Prod.ext
          · have h : z'.2.1 - z.2.1 = 0 := hd20
            exact (eq_of_sub_eq_zero h).symm
          · rw [hz3, hz3']
      rcases hd2 with h | h | h
      · exact absurd h hd2ne
      · -- 三轴因子：1 + ζ + ζ² = 0，ζ = stdAddChar 3
        have hfactor : (∑ s ∈ SquareBatch53C.intervalFinset53 3,
            ZMod.stdAddChar (s * (z' - z).2.1)) = 0 := by
          rw [hI3, h]
          have hsum3 : (∑ s ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))),
                ZMod.stdAddChar (s * 3)) =
              1 + ZMod.stdAddChar (3 : ZMod (3 ^ 2)) +
                (ZMod.stdAddChar (3 : ZMod (3 ^ 2))) ^ 2 := by
            rw [Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_singleton]
            simp only [zero_mul, AddChar.map_zero_eq_one, one_mul]
            have h6 : ZMod.stdAddChar ((2 : ZMod (3 ^ 2)) * 3) =
                (ZMod.stdAddChar (3 : ZMod (3 ^ 2))) ^ 2 := by
              rw [show (2 : ZMod (3 ^ 2)) * 3 = 3 + 3 by decide,
                AddChar.map_add_eq_mul]
              exact (pow_two _).symm
            rw [h6]
            ring
          rw [hsum3]
          set ζ : ℂ := ZMod.stdAddChar (3 : ZMod (3 ^ 2)) with hζ
          have hζ3 : ζ ^ 3 = 1 := by
            rw [hζ, ← AddChar.map_nsmul_eq_pow]
            have he : (3 : ℕ) • (3 : ZMod (3 ^ 2)) = 0 := by decide
            rw [he]
            simp
          have hζ1 : ζ ≠ 1 := by
            intro h1
            have h : ZMod.stdAddChar (3 : ZMod (3 ^ 2)) =
                ZMod.stdAddChar (0 : ZMod (3 ^ 2)) := by
              rw [← hζ, h1]
              simp
            exact absurd (ZMod.injective_stdAddChar h) (by decide)
          have hfact : (ζ - 1) * (1 + ζ + ζ ^ 2) = ζ ^ 3 - 1 := by
            ring
          rw [hζ3, sub_self] at hfact
          rcases mul_eq_zero.mp hfact with h' | h'
          · exact absurd (sub_eq_zero.mp h') hζ1
          · exact h'
        rw [hfactor, mul_zero, zero_mul]
      · -- 差 6：ζ = stdAddChar 6 = (stdAddChar 3)²，同理
        have hfactor : (∑ s ∈ SquareBatch53C.intervalFinset53 3,
            ZMod.stdAddChar (s * (z' - z).2.1)) = 0 := by
          rw [hI3, h]
          have hsum6 : (∑ s ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))),
                ZMod.stdAddChar (s * 6)) =
              1 + ZMod.stdAddChar (6 : ZMod (3 ^ 2)) +
                (ZMod.stdAddChar (6 : ZMod (3 ^ 2))) ^ 2 := by
            rw [Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_singleton]
            simp only [zero_mul, AddChar.map_zero_eq_one, one_mul]
            have h12 : ZMod.stdAddChar ((2 : ZMod (3 ^ 2)) * 6) =
                (ZMod.stdAddChar (6 : ZMod (3 ^ 2))) ^ 2 := by
              rw [show (2 : ZMod (3 ^ 2)) * 6 = 6 + 6 by decide,
                AddChar.map_add_eq_mul]
              exact (pow_two _).symm
            rw [h12]
            ring
          rw [hsum6]
          set ζ : ℂ := ZMod.stdAddChar (6 : ZMod (3 ^ 2)) with hζ
          have hζ3 : ζ ^ 3 = 1 := by
            rw [hζ, ← AddChar.map_nsmul_eq_pow]
            have he : (3 : ℕ) • (6 : ZMod (3 ^ 2)) = 0 := by decide
            rw [he]
            simp
          have hζ1 : ζ ≠ 1 := by
            intro h1
            have h : ZMod.stdAddChar (6 : ZMod (3 ^ 2)) =
                ZMod.stdAddChar (0 : ZMod (3 ^ 2)) := by
              rw [← hζ, h1]
              simp
            exact absurd (ZMod.injective_stdAddChar h) (by decide)
          have hfact : (ζ - 1) * (1 + ζ + ζ ^ 2) = ζ ^ 3 - 1 := by
            ring
          rw [hζ3, sub_self] at hfact
          rcases mul_eq_zero.mp hfact with h' | h'
          · exact absurd (sub_eq_zero.mp h') hζ1
          · exact h'
        rw [hfactor, mul_zero, zero_mul]
    · -- 二轴因子：1 + stdAddChar 2 = 0
      have hfactor : (∑ s ∈ SquareBatch53C.intervalFinset53 2,
          ZMod.stdAddChar (s * (z' - z).1)) = 0 := by
        rw [hI2, hd1, Finset.sum_pair (by decide :
          (0 : ZMod (2 ^ 2)) ≠ 1)]
        simp only [zero_mul, AddChar.map_zero_eq_one, one_mul]
        have hneg : ZMod.stdAddChar (2 : ZMod (2 ^ 2)) = -1 := by
          set ζ : ℂ := ZMod.stdAddChar (2 : ZMod (2 ^ 2)) with hζ
          have hζ2 : ζ ^ 2 = 1 := by
            rw [hζ, ← AddChar.map_nsmul_eq_pow]
            have he : (2 : ℕ) • (2 : ZMod (2 ^ 2)) = 0 := by decide
            rw [he]
            simp
          have hζ1 : ζ ≠ 1 := by
            intro h1
            have h : ZMod.stdAddChar (2 : ZMod (2 ^ 2)) =
                ZMod.stdAddChar (0 : ZMod (2 ^ 2)) := by
              rw [← hζ, h1]
              simp
            exact absurd (ZMod.injective_stdAddChar h) (by decide)
          have hfact : (ζ - 1) * (ζ + 1) = ζ ^ 2 - 1 := by ring
          rw [hζ2, sub_self] at hfact
          rcases mul_eq_zero.mp hfact with h' | h'
          · exact absurd (sub_eq_zero.mp h') hζ1
          · linear_combination h'
        rw [hneg]
        norm_num
      rw [hfactor, zero_mul, zero_mul]

/-- 例一汇总：数字补集 `digitB 2 2 5` 铺砌真伙伴
`{0,2} ×ˢ {0,3,6} ×ˢ {0}`（真调用
`digitB_tiles_all59` + 上例谱对，非空真）。 -/
theorem example59_digit_tiles :
    TilesWith (({0, 2} : Finset (ZMod (2 ^ 2))) ×ˢ
        ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ {0} :
        Finset (Red 2 3 5)) ↑(digitB 2 2 5) :=
  digitB_tiles_all59 example59_digit_spectral

/-- 例二：`3p` 周期真实例（`p = 5`，商岸三点
`{(0,0),(1,0),(0,1)}`）：全纤维岸基数 `15 = 3·5`
且有全族共补集，真调用 §3 核销。 -/
theorem example59_periodic_3p :
    (fibreShore ({(0, 0), (1, 0), (0, 1)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))) :
      Finset (Red 2 3 5)).card = 3 * 5 ∧
      ∃ C : Set (Red 2 3 5),
        ∀ Y : Finset (Red 2 3 5),
          IsSpectralPair (fibreShore
            ({(0, 0), (1, 0), (0, 1)} :
              Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)))) Y →
            TilesWith Y C :=
  exists_common_odd23_periodic_3p59 (by decide)

/-! ## 验收登记

* 已真证：纯标记伙伴无关性与坐标刻画、三角/对径周期
  真伙伴标记读数二分、两类同现一致标记（§1）；
  `B(α,β)` 数字构造/唯一分解/基数、`B(2,2)` 打包证书
  与全族铺砌、一般 packing 接收器、循环形 `B(2,2)=C36`
  （§2）；第三轴全纤维回提、`3p` 周期、`6p` 周期
  （商岸证书，含数字实例）、`2qr` 数字周期核销、
  `qr` 非全纤维形（§3）；余基数组装接收器（§4）；
  真含 2 正例（§5）。
* 未证（残余，文件头登记）：Bell 10.11 周期二分
  （59A1）、10.13 本体、10.14 标记⇒`Ŝ` 在 `B-B` 非零；
  primitive aperiodic `3p/6p`、BinaryClose `qr/2qr`
  一般本体。无新 supply/axiom，未恢复已证假
  `CertificateSupply`。顶层双向仍条件，不标过 Lean。
-/

#check @partner_char_sum_eq_zero59
#check @order_three_eq59
#check @order_two_eq59
#check @mark3_iff
#check @mark3_invariant59
#check @mark2_iff
#check @triangle_partner_marking59
#check @antipodal_partner_marking59
#check @both_periods_marking59
#check @card_digitAxis2
#check @mem_digitAxis2
#check @card_digitAxis3
#check @mem_digitAxis3
#check @card_digitB
#check @digitB_certificate59
#check @digitB_tiles_all59
#check @digitB_packing_of_nonzero59
#check @digitB22_eq_C36
#check @gram_fibreShore
#check @sliceY_spectral
#check @fibreShore_common_pullback59
#check @exists_common_odd23_periodic_3p59
#check @exists_common_odd23_periodic_6p59
#check @exists_common_odd23_periodic_6p_digit59
#check @exists_common_binary_periodic_2qr59
#check @card_qr_ne_fibreShore59
#check @exists_common_odd23_of_residual_inputs59
#check @exists_common_binaryClose_of_residual_inputs59
#check @example59_digit_spectral
#check @example59_digit_tiles
#check @example59_periodic_3p
#print axioms partner_char_sum_eq_zero59
#print axioms order_three_eq59
#print axioms order_two_eq59
#print axioms mark3_iff
#print axioms mark3_invariant59
#print axioms mark2_iff
#print axioms triangle_partner_marking59
#print axioms antipodal_partner_marking59
#print axioms both_periods_marking59
#print axioms card_digitAxis2
#print axioms mem_digitAxis2
#print axioms card_digitAxis3
#print axioms mem_digitAxis3
#print axioms card_digitB
#print axioms digitB_certificate59
#print axioms digitB_tiles_all59
#print axioms digitB_packing_of_nonzero59
#print axioms digitB22_eq_C36
#print axioms gram_fibreShore
#print axioms sliceY_spectral
#print axioms fibreShore_common_pullback59
#print axioms exists_common_odd23_periodic_3p59
#print axioms exists_common_odd23_periodic_6p59
#print axioms exists_common_odd23_periodic_6p_digit59
#print axioms exists_common_binary_periodic_2qr59
#print axioms card_qr_ne_fibreShore59
#print axioms exists_common_odd23_of_residual_inputs59
#print axioms exists_common_binaryClose_of_residual_inputs59
#print axioms example59_digit_spectral
#print axioms example59_digit_tiles
#print axioms example59_periodic_3p

end PaqBRC.SquareBatch59A2
