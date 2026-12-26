module

public import PaqBRC.SquareBatch65A2
public import PaqBRC.SquareBatch65E

@[expose] public section

/-!
# batch66 项 A2：实际数字坐标、lower-prefix chart 与
# relative primitive tensor contrast 接 65E selected mass semigroup

派单 batch66 A2。65A2 已供 Galois vanishing / relative
contrast / additive / 树级 homogeneity / balance /
conditional local rank 的抽象核；65E 已供
`TreeCond65 → additive_nat65`（选位树 Haar contrast ⇒
additive 分解 + 质量半群），但其文件头所述
「primitive mixed Fourier 零 ⇒ TreeCond」并未在 65E
内证明（65E 无 Fourier 输入）。本文件补的正是这条
实际桥，并给出字面坐标本体，不重做 65E 抽象质量部分，
不引入三平方专用假设（`q r` 任意不同素数、`b c`
任意指数；素性只在 primitive contrast 步用，编码步
只需 `0 < q`）。

## 真证内容
1. **实际数字坐标** `digit66/prefix66/enc66`：
   `x : Fin (q^b)` 的 `q` 进 digit、严格逐层
   lower-prefix chart 索引 `prefix66 k x : Fin (q^k)`
   （层间相容 `prefix_mod66`、逐层分解
   `prefix_succ_val66`、prefix 相等 ⇔ 逐 digit 相等
   `prefix_eq_iff66`）、digit 向量编码双射
   `digitEquiv66 : (Fin b → Fin q) ≃ Fin (q^b)`、
   prefix 纤维分解 `prefixFiberEquiv66 :
   Fin (q^b) ≃ Fin (q^k) × Fin (q^(b-k))` 与纤维
   点数 `q^(b-k)`、CRT 数字图表
   `crtDigitEquiv66 : ZMod (q^b*r^c) ≃
   (Fin b → Fin q) × (Fin c → Fin r)`（`q r` 互素）。
2. **relative primitive tensor contrast 等号**
   `contrast_of_prim_vanish66`：层 `(i,j)` 的表 `F`
   在一切 primitive mixed 频率 `(u,v)`
   （`q ∤ u, r ∤ v`）Fourier 和为零 ⇒ 同 lower
   prefix 的任意两行两列 double contrast 为零。
   证法：cyclic shift 差分表 `D` 的 DFT 是
   `(1-ζ^{-u q^i})(1-η^{-v r^j}) F̂(u,v)`，
   `q ∣ u` 或 `r ∣ v` 时因子为零、否则 `F̂=0`，
   故 `D=0`（65A2 `eq_zero_of_dft2_eq_zero65`），
   再沿 digit 步 telescoping（`contrast_telescope66`）。
3. **真实 Fourier 输入接 65E**：
   `treeCond_of_prim_vanish66`：原始权重
   `w : Fin (q^b) → Fin (r^c) → ℕ`（实际 chart
   上的 mask/质量）在每个选位 `(k,l) ∈ I×J` 的
   primitive mixed 频率处 Fourier 和为零（以
   `ζ_b^(u q^(b-k-1) x)` 字面指数写）⇒ 选位
   直方图 `hist66 I J w` 满足 65E 的 `TreeCond65`。
   中间步：`agg_hist66`（Agg = 原始 fiber 和）、
   `agg_eq_sum_fiber66`（按 `x mod q^(k+1)` 分组）、
   digit swap 对合重排把 Agg contrast 写成
   primitive contrast 之和。
4. **未做（残余，勿误读）**：把 `TreeCond65` 经
   65E `additive_nat65` 消费为质量半群/势分解
   （`hist66 = a + b`、总质量、orientation、
   边际读出、mask 版、全选位 `hist_univ66`）
   本文件**没有**证明——上一协调文件头曾误列
   为已证，收尾时更正。65E 本体已在，缺的是
   本文件侧的组装定理。

## 新定义对照（与既有定义的关系）
* `digit66 q i x = (x.val / q^i) % q`、`prefix66 k x
  = x.val % q^k`：65A2 文件头残余所指「字面 digit
  模型 H=C_{q^b}×C_{r^c} 编码本体」的 LOW/TOP
  digit 映射；`digit66 q (b-1)` 是 TOP digit，
  `prefix66 (b-1)` 是 LOW prefix。未替换任何旧定义。
* `hist66 I J w`：65E 文件头所述「同步投影到所选
  坐标 digit 得直方图 M」的字面实现；65E 的
  `Agg65/TreeCond65/additive_nat65` 原样消费，
  签名未弱化。
* `fiber66 k l w a b`：固定 `x ≡ a (mod q^(k+1))`、
  `y ≡ b (mod r^(l+1))` 的 fiber 质量，即
  predecessor chart 上的表；65A2
  `top_additive_of_relative_vanish65` 的 `w α β i j`
  是其再按 TOP digit 细分的形状，本文件不重复该步。

## 精确残余（桥缺口，未伪造）
* **选位/选择器来源**：`I J` 与 primitive mixed
  消失假设 `hw` 在本文件是显式输入（原签名逐字
  写出，不是新造 supply Prop）。由原始谱对推出
  「哪些 digit 被选、为何这些频率消失」（纯标记/
  CM 切片来源）是 A1/B1 的桥，本文件不声称已给。
  全选位 chart 本体（`crtDigitEquiv66`/`card_crtDigit66`）已无条件给出。
* Theorem F/P_q/P_r 的 digit 归纳组装、压缩
  `ν_Q/ν_R` 与 gauge 消去仍如 65A2 文件头所述
  未闭；本文件供其所需的字面坐标与 contrast 等号。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch66A2

open Finset

open PaqBRC.SquareBatch65A2 PaqBRC.SquareBatch65E

/-! ## 1. 实际数字坐标：digit / lower-prefix chart / enc -/

/-- `x : Fin (q^b)` 的第 `i` 位 `q` 进 digit（`i=0` 最低位）。
对任意 `i` 有定义；`i ≥ b` 时为 `0`（`digit_eq_zero_of_le66`）。 -/
def digit66 (q : ℕ) (i : ℕ) {b : ℕ} (hq : 0 < q)
    (x : Fin (q ^ b)) : Fin q :=
  ⟨(x.val / q ^ i) % q, Nat.mod_lt _ hq⟩

theorem digit66_val {q i b : ℕ} (hq : 0 < q) (x : Fin (q ^ b)) :
    (digit66 q i hq x).val = (x.val / q ^ i) % q := rfl

/-- lower-prefix chart 索引：`x` 的低 `k` 位组成的
`Fin (q^k)` 点。严格逐层：`prefix_mod66`（层间相容）、
`prefix_succ_val66`（上一层 = 本层 + digit·q^k）。 -/
def prefix66 (q : ℕ) (k : ℕ) {b : ℕ} (hq : 0 < q)
    (x : Fin (q ^ b)) : Fin (q ^ k) :=
  ⟨x.val % q ^ k, Nat.mod_lt _ (pow_pos hq k)⟩

theorem prefix66_val {q k b : ℕ} (hq : 0 < q) (x : Fin (q ^ b)) :
    (prefix66 q k hq x).val = x.val % q ^ k := rfl

/-- 层间相容：高层 prefix 约化到低层 prefix。 -/
theorem prefix_mod66 {q b : ℕ} (hq : 0 < q) {k l : ℕ} (hkl : k ≤ l)
    (x : Fin (q ^ b)) :
    (prefix66 q l hq x).val % q ^ k = (prefix66 q k hq x).val := by
  rw [prefix66_val, prefix66_val,
    Nat.mod_mod_of_dvd x.val (pow_dvd_pow q hkl)]

/-- 逐层分解：`prefix (i+1) = prefix i + digit i · q^i`。 -/
theorem prefix_succ_val66 {q b : ℕ} (hq : 0 < q) (i : ℕ)
    (x : Fin (q ^ b)) :
    (prefix66 q (i + 1) hq x).val
      = (prefix66 q i hq x).val + (digit66 q i hq x).val * q ^ i := by
  rw [prefix66_val, prefix66_val, digit66_val]
  set A := x.val / q ^ i with hA
  set L := x.val % q ^ i with hL
  have hdecomp : x.val = L + (A % q) * q ^ i + q ^ (i + 1) * (A / q) := by
    have h1 : x.val = q ^ i * A + L := (Nat.div_add_mod x.val (q ^ i)).symm
    have h2 : A = q * (A / q) + A % q := (Nat.div_add_mod A q).symm
    calc x.val = q ^ i * A + L := h1
      _ = L + (A % q) * q ^ i + q ^ (i + 1) * (A / q) := by
          nth_rewrite 1 [h2]; rw [pow_succ]; ring
  have hlt : L + (A % q) * q ^ i < q ^ (i + 1) := by
    rw [pow_succ]
    have hLlt : L < q ^ i := Nat.mod_lt _ (pow_pos hq i)
    have hAlt : A % q < q := Nat.mod_lt _ hq
    nlinarith [pow_pos hq i]
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- digit 由 `mod q^(i+1)` 决定（relative contrast 分组的依据）。 -/
theorem digit_eq_of_mod66 {q b b' : ℕ} (hq : 0 < q) (i : ℕ)
    {x : Fin (q ^ b)} {y : Fin (q ^ b')}
    (h : x.val % q ^ (i + 1) = y.val % q ^ (i + 1)) :
    digit66 q i hq x = digit66 q i hq y := by
  apply Fin.ext
  have key : ∀ {b : ℕ} (z : Fin (q ^ b)),
      (digit66 q i hq z).val = (z.val % q ^ (i + 1)) / q ^ i := by
    intro b z
    have h1 := prefix_succ_val66 hq i z
    rw [prefix66_val] at h1
    have hlt : (prefix66 q i hq z).val < q ^ i :=
      (prefix66 q i hq z).isLt
    rw [h1, mul_comm (digit66 q i hq z).val (q ^ i),
      Nat.add_mul_div_left _ _ (pow_pos hq i),
      Nat.div_eq_of_lt hlt, zero_add]
  rw [key x, key y, h]

/-- prefix 相等 ⇔ 低位 digit 逐位相等（严格逐层索引）。 -/
theorem prefix_eq_iff66 {q b : ℕ} (hq : 0 < q) (k : ℕ)
    (x y : Fin (q ^ b)) :
    prefix66 q k hq x = prefix66 q k hq y
      ↔ ∀ i < k, digit66 q i hq x = digit66 q i hq y := by
  constructor
  · intro h i hi
    apply digit_eq_of_mod66 hq i
    have hval : (prefix66 q k hq x).val = (prefix66 q k hq y).val :=
      congrArg Fin.val h
    rw [prefix66_val, prefix66_val] at hval
    have e1 := prefix_mod66 hq (show i + 1 ≤ k by omega) x
    have e2 := prefix_mod66 hq (show i + 1 ≤ k by omega) y
    rw [prefix66_val, prefix66_val] at e1 e2
    rw [← e1, ← e2, hval]
  · intro h
    induction k with
    | zero =>
      apply Fin.ext
      simp [prefix66_val, Nat.mod_one]
    | succ k ih =>
      apply Fin.ext
      rw [prefix_succ_val66 hq k x, prefix_succ_val66 hq k y,
        h k (Nat.lt_succ_self k)]
      congr 1
      have := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      rw [this]

/-- 高于最高位的 digit 为零。 -/
theorem digit_eq_zero_of_le66 {q b : ℕ} (hq : 0 < q) {i : ℕ}
    (hi : b ≤ i) (x : Fin (q ^ b)) : digit66 q i hq x = ⟨0, hq⟩ := by
  apply Fin.ext
  rw [digit66_val]
  have hdiv : x.val / q ^ i = 0 := by
    apply Nat.div_eq_of_lt
    exact lt_of_lt_of_le x.isLt (pow_le_pow_right₀ hq hi)
  rw [hdiv]
  simp

/-- digit 向量求值界：`∑ α_i q^i < q^b`。 -/
theorem sum_digit_lt66 {q : ℕ} (hq : 0 < q) :
    ∀ (b : ℕ) (α : Fin b → Fin q),
      ∑ i, (α i).val * q ^ i.val < q ^ b := by
  intro b
  induction b with
  | zero => intro α; simp
  | succ b ih =>
    intro α
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => α i.castSucc)
    have h2 : (α (Fin.last b)).val ≤ q - 1 :=
      Nat.le_pred_of_lt (α (Fin.last b)).isLt
    have h3 : (0:ℕ) < q ^ b := pow_pos hq b
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [pow_succ]
    have h4 : (α (Fin.last b)).val * q ^ b ≤ (q - 1) * q ^ b :=
      Nat.mul_le_mul_right _ h2
    have h5 : q ^ b + (q - 1) * q ^ b = q * q ^ b := by
      have h6 : q ^ b + (q - 1) * q ^ b = ((q - 1) + 1) * q ^ b := by
        ring
      rwa [Nat.sub_add_cancel hq] at h6
    have h7 : q ^ b * q = q * q ^ b := mul_comm _ _
    omega

/-- digit 向量编码：`enc66 α = ∑ α_i q^i : Fin (q^b)`。 -/
def enc66 {q b : ℕ} (hq : 0 < q) (α : Fin b → Fin q) :
    Fin (q ^ b) :=
  ⟨∑ i, (α i).val * q ^ i.val, sum_digit_lt66 hq b α⟩

theorem enc66_val {q b : ℕ} (hq : 0 < q) (α : Fin b → Fin q) :
    (enc66 hq α).val = ∑ i, (α i).val * q ^ i.val := rfl

/-- 编码的 digit 抽取是恒等：`digit i (enc α) = α i`。 -/
theorem digit_enc66 {q b : ℕ} (hq : 0 < q) (α : Fin b → Fin q)
    (i : Fin b) : digit66 q i.val hq (enc66 hq α) = α i := by
  apply Fin.ext
  rw [digit66_val, enc66_val]
  -- 把求和拆成低位 L、i 位、高位 q^(i+1) 的倍数
  set L := ∑ k ∈ Finset.univ.filter (fun k : Fin b => k.val < i.val),
    (α k).val * q ^ k.val with hL
  set H := ∑ k ∈ Finset.univ.filter (fun k : Fin b => i.val < k.val),
    (α k).val * q ^ (k.val - i.val - 1) with hH
  have hsplit : ∑ k, (α k).val * q ^ k.val
      = L + ((α i).val + q * H) * q ^ i.val := by
    have hpart : Finset.univ
        = Finset.univ.filter (fun k : Fin b => k.val < i.val)
          ∪ {i} ∪ Finset.univ.filter (fun k : Fin b => i.val < k.val) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton, true_and, true_iff]
      rcases lt_trichotomy k.val i.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    have hdisj1 : Disjoint
        (Finset.univ.filter (fun k : Fin b => k.val < i.val)) {i} := by
      rw [Finset.disjoint_singleton_right]
      simp
    have hdisj2 : Disjoint
        (Finset.univ.filter (fun k : Fin b => k.val < i.val) ∪ {i})
        (Finset.univ.filter (fun k : Fin b => i.val < k.val)) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      rw [Finset.mem_union] at h1
      rw [Finset.mem_filter] at h2
      rcases h1 with h1 | h1
      · rw [Finset.mem_filter] at h1; omega
      · rw [Finset.mem_singleton] at h1
        subst h1; omega
    rw [hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    simp only [Finset.sum_singleton]
    have hH' : ∑ k ∈ Finset.univ.filter (fun k : Fin b => i.val < k.val),
        (α k).val * q ^ k.val = q * H * q ^ i.val := by
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin b => i.val < k.val),
            (α k).val * q ^ k.val
          = ∑ k ∈ Finset.univ.filter (fun k : Fin b => i.val < k.val),
            q * ((α k).val * q ^ (k.val - i.val - 1)) * q ^ i.val := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_filter] at hk
            have hpow : q ^ k.val
                = q * q ^ (k.val - i.val - 1) * q ^ i.val := by
              calc q ^ k.val = q ^ (1 + (k.val - i.val - 1) + i.val) := by
                    congr 1; omega
                _ = q * q ^ (k.val - i.val - 1) * q ^ i.val := by
                    rw [pow_add, pow_add, pow_one]
            rw [hpow]
            ring
        _ = q * H * q ^ i.val := by
            rw [hH, Finset.mul_sum, Finset.sum_mul]
    rw [hH']
    ring
  have hLlt : L < q ^ i.val := by
    have hbij : L = ∑ k : Fin i.val,
        (α ⟨k.val, lt_trans k.isLt i.isLt⟩).val * q ^ k.val := by
      apply Finset.sum_bij (fun k hk =>
        (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin i.val))
      · intro k hk
        simp
      · intro k₁ _ k₂ _ h
        exact Fin.ext (congrArg (fun z : Fin i.val => z.val) h)
      · intro k _
        refine ⟨⟨k.val, lt_trans k.isLt i.isLt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact k.isLt
        · rfl
      · intro k _
        rfl
    rw [hbij]
    exact sum_digit_lt66 hq i.val _
  rw [hsplit, mul_comm ((α i).val + q * H) (q ^ i.val),
    Nat.add_mul_div_left _ _ (pow_pos hq i.val),
    Nat.div_eq_of_lt hLlt, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (α i).isLt]

/-- digit 向量 of `x` 再编码回 `x`。 -/
theorem enc_digit66 {q : ℕ} (hq : 0 < q) :
    ∀ (b : ℕ) (x : Fin (q ^ b)),
      enc66 hq (fun i : Fin b => digit66 q i.val hq x) = x := by
  intro b
  induction b with
  | zero =>
    intro x
    apply Fin.ext
    have : x.val < 1 := by simpa using x.isLt
    simp [enc66_val, Nat.lt_one_iff.mp this]
  | succ b ih =>
    intro x
    apply Fin.ext
    rw [enc66_val, Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin b,
        (digit66 q i.castSucc.val hq x).val * q ^ i.castSucc.val
        = (prefix66 q b hq x).val := by
      have h := ih (prefix66 q b hq x)
      have hval : (∑ i : Fin b,
          (digit66 q i.val hq (prefix66 q b hq x)).val * q ^ i.val)
          = (prefix66 q b hq x).val := by
        have := congrArg Fin.val h
        rwa [enc66_val] at this
      rw [← hval]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_castSucc]
      congr 1
      congr 1
      apply digit_eq_of_mod66 hq i.val
      rw [prefix66_val, Nat.mod_mod_of_dvd _
        (pow_dvd_pow q (show i.val + 1 ≤ b by
          have := i.isLt; omega))]
    rw [hsum]
    simp only [Fin.val_last]
    have h := prefix_succ_val66 hq b x
    rw [prefix66_val, Nat.mod_eq_of_lt x.isLt] at h
    rw [← h]

/-- **digit 图表双射**：`(Fin b → Fin q) ≃ Fin (q^b)`。 -/
def digitEquiv66 {q b : ℕ} (hq : 0 < q) :
    (Fin b → Fin q) ≃ Fin (q ^ b) where
  toFun := enc66 hq
  invFun := fun x i => digit66 q i.val hq x
  left_inv := fun α => funext (fun i => digit_enc66 hq α i)
  right_inv := fun x => enc_digit66 hq b x

/-- prefix 纤维分解：`Fin (q^b) ≃ Fin (q^k) × Fin (q^(b-k))`
（lower prefix × 高位），`k ≤ b`。 -/
def prefixFiberEquiv66 {q b k : ℕ} (hq : 0 < q) (hk : k ≤ b) :
    Fin (q ^ b) ≃ Fin (q ^ k) × Fin (q ^ (b - k)) where
  toFun := fun x => (prefix66 q k hq x,
    ⟨x.val / q ^ k, by
      apply Nat.div_lt_of_lt_mul
      have h : q ^ k * q ^ (b - k) = q ^ b := by
        rw [← pow_add, Nat.add_sub_cancel' hk]
      rw [h]
      exact x.isLt⟩)
  invFun := fun p => ⟨p.1.val + p.2.val * q ^ k, by
    have h : q ^ k * q ^ (b - k) = q ^ b := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    nlinarith [pow_pos hq k, h]⟩
  left_inv := fun x => by
    apply Fin.ext
    simp only [prefix66_val]
    rw [mul_comm (x.val / q ^ k) (q ^ k), Nat.mod_add_div]
  right_inv := fun p => by
    apply Prod.ext
    · apply Fin.ext
      simp only [prefix66_val]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
    · apply Fin.ext
      simp only
      rw [mul_comm p.2.val (q ^ k),
        Nat.add_mul_div_left _ _ (pow_pos hq k),
        Nat.div_eq_of_lt p.1.isLt, zero_add]

/-- prefix 纤维点数：固定 lower prefix 的 chart 点有 `q^(b-k)` 个。 -/
theorem card_prefix_fiber66 {q b k : ℕ} (hq : 0 < q) (hk : k ≤ b)
    (a : Fin (q ^ k)) :
    Fintype.card {x : Fin (q ^ b) // prefix66 q k hq x = a}
      = q ^ (b - k) := by
  have e : {x : Fin (q ^ b) // prefix66 q k hq x = a}
      ≃ Fin (q ^ (b - k)) :=
    { toFun := fun x => ((prefixFiberEquiv66 hq hk) x.1).2
      invFun := fun h => ⟨(prefixFiberEquiv66 hq hk).symm (a, h), by
        have h1 : (prefixFiberEquiv66 hq hk)
            ((prefixFiberEquiv66 hq hk).symm (a, h)) = (a, h) :=
          Equiv.apply_symm_apply _ _
        exact congrArg Prod.fst h1⟩
      left_inv := fun x => by
        apply Subtype.ext
        have h1 : (prefixFiberEquiv66 hq hk).symm
            (a, ((prefixFiberEquiv66 hq hk) x.1).2) = x.1 := by
          have hprod : (a, ((prefixFiberEquiv66 hq hk) x.1).2)
              = (prefixFiberEquiv66 hq hk) x.1 :=
            Prod.ext x.2.symm rfl
          rw [hprod]
          exact Equiv.symm_apply_apply _ _
        exact h1
      right_inv := fun h => by
        have h1 : (prefixFiberEquiv66 hq hk)
            ((prefixFiberEquiv66 hq hk).symm (a, h)) = (a, h) :=
          Equiv.apply_symm_apply _ _
        exact congrArg Prod.snd h1 }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- **CRT 数字图表**：`q r` 互素时
`ZMod (q^b * r^c) ≃ (Fin b → Fin q) × (Fin c → Fin r)`，
经 CRT 分解与两轴 digit 编码。 -/
def crtDigitEquiv66 {q r b c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hcop : Nat.Coprime q r) :
    ZMod (q ^ b * r ^ c)
      ≃ (Fin b → Fin q) × (Fin c → Fin r) := by
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne'⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne'⟩
  exact (ZMod.chineseRemainder (hcop.pow b c)).toEquiv.trans
    ((Equiv.prodCongr (ZMod.finEquiv (q ^ b)).symm.toEquiv
      (ZMod.finEquiv (r ^ c)).symm.toEquiv).trans
      (Equiv.prodCongr (digitEquiv66 hq).symm (digitEquiv66 hr).symm))

/-- CRT chart 点数。 -/
theorem card_crtDigit66 {q r b c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hcop : Nat.Coprime q r) [NeZero (q ^ b * r ^ c)] :
    Fintype.card (ZMod (q ^ b * r ^ c)) = q ^ b * r ^ c := by
  rw [Fintype.card_congr (crtDigitEquiv66 hq hr hcop),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]


/-! ## 2. relative primitive tensor contrast 等号 -/

/-- 指数模阶约化：`ζ^M=1 ⇒ ζ^(u*(x%M)) = ζ^(u*x)`。 -/
theorem pow_mod66 {ζ : ℂ} {M : ℕ} (h : ζ ^ M = 1) (u x : ℕ) :
    ζ ^ (u * (x % M)) = ζ ^ (u * x) := by
  have hexp : u * x = u * (x % M) + (u * (x / M)) * M := by
    calc u * x = u * (x % M + M * (x / M)) := by
          rw [Nat.mod_add_div]
      _ = u * (x % M) + (u * (x / M)) * M := by ring
  have h1 : ζ ^ ((u * (x / M)) * M) = 1 := by
    rw [pow_mul', h, one_pow]
  rw [hexp, pow_add, h1, mul_one]

/-- 字符平移：`χ_u(x+d) = χ_u(x)·ζ^(u·d)`，`χ_u(x)=ζ^(u·x.val)`。 -/
theorem char_add66 {M : ℕ} [NeZero M] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) (u : Fin M) (x : ZMod M) (d : ℕ) :
    ζ ^ (u.val * (x + (d : ZMod M)).val)
      = ζ ^ (u.val * x.val) * ζ ^ (u.val * d) := by
  have hmod : (x + (d : ZMod M)).val = (x.val + d) % M := by
    rw [← @ZMod.val_natCast M _]
    congr 1
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id]
  rw [hmod, pow_mod66 hζ.pow_eq_one, mul_add, pow_add]

/-- 差分 telescoping：一步 double contrast 处处零
⇒ 任意步数 double contrast 零。 -/
theorem contrast_telescope66 {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (F : G → H → ℂ) (d : G) (e : H)
    (h : ∀ a b, F a b - F (a + d) b - F a (b + e)
      + F (a + d) (b + e) = 0) :
    ∀ (k l : ℕ) (a : G) (b : H),
      F a b - F (a + k • d) b - F a (b + l • e)
        + F (a + k • d) (b + l • e) = 0 := by
  have step : ∀ (l : ℕ) (x : G) (b : H),
      F x b - F (x + d) b - F x (b + l • e)
        + F (x + d) (b + l • e) = 0 := by
    intro l
    induction l with
    | zero =>
      intro x b
      simp
    | succ l ih =>
      intro x b
      have h1 := ih x b
      have h2 := h x (b + l • e)
      have hshift : b + (l + 1) • e = (b + l • e) + e := by
        rw [add_nsmul, one_nsmul, add_assoc]
      rw [hshift]
      linear_combination h1 + h2
  intro k
  induction k with
  | zero =>
    intro l a b
    simp
  | succ k ih =>
    intro l a b
    have h1 := ih l a b
    have h2 := step l (a + k • d) b
    have hshift : a + (k + 1) • d = (a + k • d) + d := by
      rw [add_nsmul, one_nsmul, add_assoc]
    rw [hshift]
    linear_combination h1 + h2

/-- 同 lower prefix 两点在 ZMod 中相差 digit 步的倍数。 -/
theorem step_digit66 {p : ℕ} (hp : p.Prime) {m : ℕ}
    {s s' : Fin (p ^ (m + 1))} (hs : s.val % p ^ m = s'.val % p ^ m) :
    ∃ k : ℕ, (s'.val : ZMod (p ^ (m + 1)))
      = (s.val : ZMod (p ^ (m + 1)))
        + k • ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) := by
  generalize hds : s.val / p ^ m = ds
  generalize hds' : s'.val / p ^ m = ds'
  have hdslt : ds < p := by
    rw [← hds]
    apply Nat.div_lt_of_lt_mul
    calc s.val < p ^ (m + 1) := s.isLt
      _ = p ^ m * p := pow_succ p m
  have hds'lt : ds' < p := by
    rw [← hds']
    apply Nat.div_lt_of_lt_mul
    calc s'.val < p ^ (m + 1) := s'.isLt
      _ = p ^ m * p := pow_succ p m
  have hdecomp : s.val = s.val % p ^ m + ds * p ^ m := by
    rw [← hds, mul_comm, Nat.mod_add_div]
  have hdecomp' : s'.val = s.val % p ^ m + ds' * p ^ m := by
    rw [← hds', mul_comm, hs, Nat.mod_add_div]
  refine ⟨(ds' + p - ds) % p, ?_⟩
  rw [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff]
  by_cases hle : ds ≤ ds'
  · have hk : (ds' + p - ds) % p = ds' - ds := by
      have : ds' + p - ds = (ds' - ds) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le ds' ds) hds'lt)]
    rw [hk, hdecomp, hdecomp']
    have : s.val % p ^ m + ds * p ^ m + (ds' - ds) * p ^ m
        = s.val % p ^ m + ds' * p ^ m := by
      rw [add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hle]
    rw [this]
  · have hk : (ds' + p - ds) % p = ds' + p - ds :=
      Nat.mod_eq_of_lt (by
        have h2 : ds' < ds := Nat.lt_of_not_ge hle
        omega)
    rw [hk]
    have heq : s.val + (ds' + p - ds) * p ^ m
        = s'.val + p ^ (m + 1) := by
      have h1 : ds + (ds' + p - ds) = ds' + p :=
        Nat.add_sub_cancel' (le_trans hdslt.le (Nat.le_add_left p ds'))
      calc s.val + (ds' + p - ds) * p ^ m
          = s.val % p ^ m + (ds' + p) * p ^ m := by
            nth_rewrite 1 [hdecomp]
            rw [add_assoc, ← Nat.add_mul, h1]
        _ = s'.val + p ^ m * p := by
            rw [hdecomp']; ring
        _ = s'.val + p ^ (m + 1) := by
            congr 1
    rw [heq]
    exact (Nat.add_mod_right s'.val (p ^ (m + 1))).symm

/-- `Fin n ≃ ZMod n`，`s ↦ ↑s.val`（显式版，避免 finEquiv 展开）。 -/
def finZModEquiv66 {n : ℕ} [NeZero n] : Fin n ≃ ZMod n where
  toFun := fun s => (s.val : ZMod n)
  invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
  left_inv := fun s => Fin.ext (ZMod.val_natCast_of_lt s.isLt)
  right_inv := fun x => by
    show ((x.val : ℕ) : ZMod n) = x
    rw [ZMod.natCast_val, ZMod.cast_id]

theorem finZModEquiv66_val {n : ℕ} [NeZero n] (s : Fin n) :
    (finZModEquiv66 s).val = s.val :=
  ZMod.val_natCast_of_lt s.isLt

set_option maxHeartbeats 800000 in
/-- **relative primitive tensor contrast 等号**：层 `(i,j)`
的表 `F : Fin (q^(i+1)) → Fin (r^(j+1)) → ℂ` 在一切
primitive mixed 频率 `(u,v)`（`q ∤ u`、`r ∤ v`）Fourier
和为零 ⇒ 同 lower prefix（`mod q^i`、`mod r^j`）的任意
两行两列 double contrast 为零。这是原始 mask 与
relative primitive tensor contrast 的等号来源：
`F` 取 fiber66 时即实际图表的 contrast。 -/
theorem contrast_of_prim_vanish66 {q r i j : ℕ}
    (hq : q.Prime) (hr : r.Prime) {ζ η : ℂ}
    (hζ : IsPrimitiveRoot ζ (q ^ (i + 1)))
    (hη : IsPrimitiveRoot η (r ^ (j + 1)))
    (F : Fin (q ^ (i + 1)) → Fin (r ^ (j + 1)) → ℂ)
    (h : ∀ u : Fin (q ^ (i + 1)), ∀ v : Fin (r ^ (j + 1)),
      ¬ q ∣ u.val → ¬ r ∣ v.val →
      ∑ a, ∑ b, F a b * ζ ^ (u.val * a.val)
        * η ^ (v.val * b.val) = 0)
    {a a' : Fin (q ^ (i + 1))} (ha : a.val % q ^ i = a'.val % q ^ i)
    {b b' : Fin (r ^ (j + 1))} (hb : b.val % r ^ j = b'.val % r ^ j) :
    F a b - F a' b - F a b' + F a' b' = 0 := by
  haveI : NeZero (q ^ (i + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  haveI : NeZero (r ^ (j + 1)) := ⟨pow_ne_zero _ hr.ne_zero⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ hq.ne_zero)
  have hη0 : η ≠ 0 := hη.ne_zero (pow_ne_zero _ hr.ne_zero)
  -- G：F 搬到 ZMod 图表；D：一步 digit 差分表
  set G : ZMod (q ^ (i + 1)) → ZMod (r ^ (j + 1)) → ℂ :=
    fun x y => F ⟨x.val, ZMod.val_lt x⟩ ⟨y.val, ZMod.val_lt y⟩ with hG
  set D : ZMod (q ^ (i + 1)) → ZMod (r ^ (j + 1)) → ℂ :=
    fun x y => G x y - G (x + ((q ^ i : ℕ) : ZMod (q ^ (i + 1)))) y
      - G x (y + ((r ^ j : ℕ) : ZMod (r ^ (j + 1))))
      + G (x + ((q ^ i : ℕ) : ZMod (q ^ (i + 1))))
          (y + ((r ^ j : ℕ) : ZMod (r ^ (j + 1)))) with hD
  have hfinval : ∀ s : Fin (q ^ (i + 1)),
      (finZModEquiv66 s).val = s.val := fun s => finZModEquiv66_val s
  have hfinval' : ∀ t : Fin (r ^ (j + 1)),
      (finZModEquiv66 t).val = t.val := fun t => finZModEquiv66_val t
  -- D 的 DFT 分解
  have hDFT : ∀ u : Fin (q ^ (i + 1)), ∀ v : Fin (r ^ (j + 1)),
      ∑ s, ∑ t, D (finZModEquiv66 s) (finZModEquiv66 t)
        * ζ ^ (u.val * s.val) * η ^ (v.val * t.val) = 0 := by
    intro u v
    -- 先换到 ZMod 求和
    have hconv : ∀ φ : ZMod (q ^ (i + 1)) → ZMod (r ^ (j + 1)) → ℂ,
        ∑ s, ∑ t, φ (finZModEquiv66 s) (finZModEquiv66 t)
          * ζ ^ (u.val * s.val) * η ^ (v.val * t.val)
        = ∑ x, ∑ y, φ x y * ζ ^ (u.val * x.val)
          * η ^ (v.val * y.val) := by
      intro φ
      calc ∑ s, ∑ t, φ (finZModEquiv66 s) (finZModEquiv66 t)
            * ζ ^ (u.val * s.val) * η ^ (v.val * t.val)
          = ∑ s, (fun x => ∑ y, φ x y * ζ ^ (u.val * x.val)
              * η ^ (v.val * y.val)) (finZModEquiv66 s) := by
            apply Finset.sum_congr rfl
            intro s _
            simp only []
            rw [← Equiv.sum_comp finZModEquiv66
              (fun y => φ (finZModEquiv66 s) y
                * ζ ^ (u.val * (finZModEquiv66 s).val)
                * η ^ (v.val * y.val))]
            apply Finset.sum_congr rfl
            intro t _
            rw [hfinval s, hfinval' t]
        _ = ∑ x, ∑ y, φ x y * ζ ^ (u.val * x.val)
              * η ^ (v.val * y.val) :=
            Equiv.sum_comp finZModEquiv66 (fun x => ∑ y, φ x y * ζ ^ (u.val * x.val) * η ^ (v.val * y.val))
    rw [hconv D]
    -- 平移和
    have hshift : ∀ d e : ℕ,
        ∑ x, ∑ y, G (x + (d : ZMod (q ^ (i + 1))))
            (y + (e : ZMod (r ^ (j + 1))))
          * ζ ^ (u.val * x.val) * η ^ (v.val * y.val)
        = (ζ ^ (u.val * d))⁻¹ * (η ^ (v.val * e))⁻¹
          * ∑ x, ∑ y, G x y * ζ ^ (u.val * x.val)
            * η ^ (v.val * y.val) := by
      intro d e
      have hterm : ∀ x y,
          G (x + (d : ZMod (q ^ (i + 1))))
              (y + (e : ZMod (r ^ (j + 1))))
            * ζ ^ (u.val * x.val) * η ^ (v.val * y.val)
          = (ζ ^ (u.val * d))⁻¹ * (η ^ (v.val * e))⁻¹
            * (G (x + (d : ZMod (q ^ (i + 1))))
                (y + (e : ZMod (r ^ (j + 1))))
              * ζ ^ (u.val * (x + (d : ZMod (q ^ (i + 1)))).val)
              * η ^ (v.val * (y + (e : ZMod (r ^ (j + 1)))).val)) := by
        intro x y
        rw [char_add66 hζ u x d, char_add66 hη v y e]
        field_simp
      rw [Finset.sum_congr rfl (fun x _ =>
        Finset.sum_congr rfl (fun y _ => hterm x y))]
      simp only [← Finset.mul_sum]
      congr 1
      calc ∑ x, ∑ y, G (x + (d : ZMod (q ^ (i + 1))))
              (y + (e : ZMod (r ^ (j + 1))))
            * ζ ^ (u.val * (x + (d : ZMod (q ^ (i + 1)))).val)
            * η ^ (v.val * (y + (e : ZMod (r ^ (j + 1)))).val)
          = ∑ x, (fun x => ∑ y, G x (y + (e : ZMod (r ^ (j + 1))))
              * ζ ^ (u.val * x.val)
              * η ^ (v.val * (y + (e : ZMod (r ^ (j + 1)))).val))
              (x + (d : ZMod (q ^ (i + 1)))) := rfl
        _ = ∑ x, ∑ y, G x (y + (e : ZMod (r ^ (j + 1))))
              * ζ ^ (u.val * x.val)
              * η ^ (v.val * (y + (e : ZMod (r ^ (j + 1)))).val) :=
            Equiv.sum_comp (Equiv.addRight (d : ZMod (q ^ (i + 1))))
              (fun x => ∑ y, G x (y + (e : ZMod (r ^ (j + 1))))
                * ζ ^ (u.val * x.val)
                * η ^ (v.val * (y + (e : ZMod (r ^ (j + 1)))).val))
        _ = ∑ x, ∑ y, G x y * ζ ^ (u.val * x.val)
              * η ^ (v.val * y.val) := by
            apply Finset.sum_congr rfl
            intro x _
            calc ∑ y, G x (y + (e : ZMod (r ^ (j + 1))))
                  * ζ ^ (u.val * x.val)
                  * η ^ (v.val * (y + (e : ZMod (r ^ (j + 1)))).val)
                = ∑ y, (fun y => G x y * ζ ^ (u.val * x.val)
                    * η ^ (v.val * y.val))
                    (y + (e : ZMod (r ^ (j + 1)))) := rfl
              _ = ∑ y, G x y * ζ ^ (u.val * x.val)
                    * η ^ (v.val * y.val) :=
                  Equiv.sum_comp
                    (Equiv.addRight (e : ZMod (r ^ (j + 1))))
                    (fun y => G x y * ζ ^ (u.val * x.val)
                      * η ^ (v.val * y.val))
    -- S：G 的 Fourier 和 = F 的 Fourier 和
    set S := ∑ x, ∑ y, G x y * ζ ^ (u.val * x.val)
      * η ^ (v.val * y.val) with hS
    have hSeq : S = ∑ a, ∑ b, F a b * ζ ^ (u.val * a.val)
        * η ^ (v.val * b.val) := by
      rw [hS, ← hconv G]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      congr 1
      rw [hG]
      simp only [hfinval s, hfinval' t]
    -- DFT(D) = (1-ζ^{-u q^i})(1-η^{-v r^j}) S
    have hfactor : ∑ x, ∑ y, D x y * ζ ^ (u.val * x.val)
          * η ^ (v.val * y.val)
        = (1 - (ζ ^ (u.val * q ^ i))⁻¹)
          * (1 - (η ^ (v.val * r ^ j))⁻¹) * S := by
      have hexpand : ∀ x y, D x y * ζ ^ (u.val * x.val)
            * η ^ (v.val * y.val)
          = G x y * ζ ^ (u.val * x.val) * η ^ (v.val * y.val)
            - G (x + ((q ^ i : ℕ) : ZMod (q ^ (i + 1)))) y
              * ζ ^ (u.val * x.val) * η ^ (v.val * y.val)
            - G x (y + ((r ^ j : ℕ) : ZMod (r ^ (j + 1))))
              * ζ ^ (u.val * x.val) * η ^ (v.val * y.val)
            + G (x + ((q ^ i : ℕ) : ZMod (q ^ (i + 1))))
                (y + ((r ^ j : ℕ) : ZMod (r ^ (j + 1))))
              * ζ ^ (u.val * x.val) * η ^ (v.val * y.val) := by
        intro x y
        rw [hD]
        ring
      rw [Finset.sum_congr rfl (fun x _ =>
        Finset.sum_congr rfl (fun y _ => hexpand x y))]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 := hshift (q ^ i) 0
      have h2 := hshift 0 (r ^ j)
      have h3 := hshift (q ^ i) (r ^ j)
      simp only [Nat.cast_zero, add_zero, mul_zero, pow_zero, inv_one,
        one_mul] at h1 h2
      rw [← hS]
      rw [h1, h2, h3]
      ring
    rw [hfactor]
    by_cases hqu : q ∣ u.val
    · obtain ⟨u', hu'⟩ := hqu
      have hpow : ζ ^ (u.val * q ^ i) = 1 := by
        rw [hu', show q * u' * q ^ i = u' * q ^ (i + 1) by
          rw [pow_succ]; ring, pow_mul', hζ.pow_eq_one, one_pow]
      rw [hpow, inv_one, sub_self, zero_mul, zero_mul]
    · by_cases hrv : r ∣ v.val
      · obtain ⟨v', hv'⟩ := hrv
        have hpow : η ^ (v.val * r ^ j) = 1 := by
          rw [hv', show r * v' * r ^ j = v' * r ^ (j + 1) by
            rw [pow_succ]; ring, pow_mul', hη.pow_eq_one, one_pow]
        rw [hpow, inv_one, sub_self, mul_zero, zero_mul]
      · rw [hSeq, h u v hqu hrv, mul_zero]
  -- D 处处零（65A2 two-primary DFT 反演）
  have hDzero : ∀ x y, D x y = 0 := by
    intro x y
    have hc := eq_zero_of_dft2_eq_zero65 hζ hη
      (fun s t => D (finZModEquiv66 s) (finZModEquiv66 t))
      hDFT ⟨x.val, ZMod.val_lt x⟩ ⟨y.val, ZMod.val_lt y⟩
    have e1 : finZModEquiv66 ⟨x.val, ZMod.val_lt x⟩ = x := by
      apply ZMod.val_injective
      rw [hfinval]
    have e2 : finZModEquiv66 ⟨y.val, ZMod.val_lt y⟩ = y := by
      apply ZMod.val_injective
      rw [hfinval']
    rwa [e1, e2] at hc
  -- a' = a + k•q^i（ZMod 中），同 lower prefix 的 digit 步
  obtain ⟨k, hk⟩ := step_digit66 hq ha
  obtain ⟨l, hl⟩ := step_digit66 hr hb
  have htele := contrast_telescope66 G
    ((q ^ i : ℕ) : ZMod (q ^ (i + 1)))
    ((r ^ j : ℕ) : ZMod (r ^ (j + 1)))
    (fun x y => hDzero x y) k l
    (a.val : ZMod (q ^ (i + 1))) (b.val : ZMod (r ^ (j + 1)))
  rw [← hk, ← hl] at htele
  have hGval : ∀ (s : Fin (q ^ (i + 1))) (t : Fin (r ^ (j + 1))),
      G (s.val : ZMod (q ^ (i + 1))) (t.val : ZMod (r ^ (j + 1)))
        = F s t := by
    intro s t
    rw [hG]
    simp only [ZMod.val_natCast_of_lt s.isLt,
      ZMod.val_natCast_of_lt t.isLt]
  rw [hGval a b, hGval a' b, hGval a b', hGval a' b'] at htele
  exact htele


/-! ## 3. 选位直方图、fiber 表与 Agg 公式 -/

/-- 选位直方图：原始权重 `w` 同步投影到选位 digit
`I × J` 的图表（65E 文件头 `M` 的字面实现）。 -/
def hist66 {q r b c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (I : Finset (Fin b)) (J : Finset (Fin c))
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ) :
    ({i // i ∈ I} → Fin q) → ({j // j ∈ J} → Fin r) → ℕ :=
  fun α β => ∑ x, ∑ y,
    if (∀ i, digit66 q i.1.val hq x = α i)
        ∧ (∀ j, digit66 r j.1.val hr y = β j)
      then w x y else 0

/-- predecessor fiber 表：固定 `x ≡ a (mod q^(k+1))`、
`y ≡ b (mod r^(l+1))` 的质量。 -/
def fiber66 {q r b c : ℕ} (k l : ℕ)
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ) :
    Fin (q ^ (k + 1)) → Fin (r ^ (l + 1)) → ℕ :=
  fun a b => ∑ x, ∑ y,
    if x.val % q ^ (k + 1) = a.val ∧ y.val % r ^ (l + 1) = b.val
      then w x y else 0

/-- 四重和交换（αβxy → xyαβ）。 -/
theorem sum_swap66 {α β γ δ M : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (T : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ x, ∑ y, T a b x y
      = ∑ x, ∑ y, ∑ a, ∑ b, T a b x y := by
  calc ∑ a, ∑ b, ∑ x, ∑ y, T a b x y
      = ∑ a, ∑ x, ∑ b, ∑ y, T a b x y :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ x, ∑ a, ∑ b, ∑ y, T a b x y := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ a, ∑ b, T a b x y := by
        apply Finset.sum_congr rfl
        intro x _
        calc ∑ a, ∑ b, ∑ y, T a b x y
            = ∑ a, ∑ y, ∑ b, T a b x y :=
              Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          _ = ∑ y, ∑ a, ∑ b, T a b x y := Finset.sum_comm

/-- 双指标单点求和。 -/
theorem sum_ite_pair66 {α β M : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [AddCommMonoid M]
    (a0 : α) (b0 : β) (c : Prop) [Decidable c] (v : M) :
    ∑ a, ∑ b, (if a = a0 ∧ b = b0 ∧ c then v else 0)
      = if c then v else 0 := by
  by_cases hc : c
  · rw [if_pos hc]
    simp only [hc, and_true]
    rw [Finset.sum_eq_single a0]
    · rw [Finset.sum_eq_single b0]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb h.2)]
      · simp
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (fun h => ha h.1)]
    · simp
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg (fun h => hc h.2.2)]

/-- Agg 公式：65E 的 `Agg65 (hist66)` 等于原始 chart 上
固定选位 lower prefix 与第 `k,l` 位 digit 的 fiber 和。 -/
theorem agg_hist66 {q r b c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (I : Finset (Fin b)) (J : Finset (Fin c))
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    (k : {i // i ∈ I}) (αref : {i // i ∈ I} → Fin q) (s : Fin q)
    (l : {j // j ∈ J}) (βref : {j // j ∈ J} → Fin r) (t : Fin r) :
    Agg65 (fun α β => ((hist66 hq hr I J w α β : ℕ) : ℚ))
        k αref s l βref t
      = ∑ x, ∑ y,
        if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq x = αref i)
            ∧ digit66 q k.1.val hq x = s)
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr y = βref j)
            ∧ digit66 r l.1.val hr y = t)
          then (w x y : ℚ) else 0 := by
  rw [Agg65]
  have hterm : ∀ α β,
      (if (∀ i < k, α i = αref i) ∧ α k = s
          ∧ (∀ j < l, β j = βref j) ∧ β l = t
        then ((hist66 hq hr I J w α β : ℕ) : ℚ) else 0)
      = ∑ x, ∑ y,
        if ((∀ i < k, α i = αref i) ∧ α k = s
            ∧ (∀ j < l, β j = βref j) ∧ β l = t)
          ∧ ((∀ i, digit66 q i.1.val hq x = α i)
            ∧ (∀ j, digit66 r j.1.val hr y = β j))
          then (w x y : ℚ) else 0 := by
    intro α β
    by_cases hcond : (∀ i < k, α i = αref i) ∧ α k = s
        ∧ (∀ j < l, β j = βref j) ∧ β l = t
    · rw [if_pos hcond]
      rw [hist66]
      push_cast
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hxy : (∀ i, digit66 q i.1.val hq x = α i)
          ∧ (∀ j, digit66 r j.1.val hr y = β j)
      · rw [if_pos hxy, if_pos ⟨hcond, hxy⟩]
      · rw [if_neg hxy, if_neg (fun h => hxy h.2)]
    · rw [if_neg hcond]
      symm
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg (fun h => hcond h.1)]
  rw [Finset.sum_congr rfl (fun α _ =>
    Finset.sum_congr rfl (fun β _ => hterm α β)),
    sum_swap66]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  set αx : {i // i ∈ I} → Fin q :=
    fun i => digit66 q i.1.val hq x with hαx
  set βy : {j // j ∈ J} → Fin r :=
    fun j => digit66 r j.1.val hr y with hβy
  have hequiv : ∀ α β,
      (((∀ i < k, α i = αref i) ∧ α k = s
          ∧ (∀ j < l, β j = βref j) ∧ β l = t)
        ∧ ((∀ i, digit66 q i.1.val hq x = α i)
          ∧ (∀ j, digit66 r j.1.val hr y = β j)))
      ↔ α = αx ∧ β = βy
        ∧ ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq x = αref i)
            ∧ digit66 q k.1.val hq x = s)
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr y = βref j)
            ∧ digit66 r l.1.val hr y = t) := by
    intro α β
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
      have hα : α = αx := funext (fun i => (h5 i).symm)
      have hβ : β = βy := funext (fun j => (h6 j).symm)
      refine ⟨hα, hβ, ⟨fun i hi => ?_, ?_⟩, fun j hj => ?_, ?_⟩
      · exact (h5 i).trans (h1 i hi)
      · exact (h5 k).trans h2
      · exact (h6 j).trans (h3 j hj)
      · exact (h6 l).trans h4
    · rintro ⟨rfl, rfl, ⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨fun i hi => h1 i hi, h2, fun j hj => h3 j hj, h4⟩,
        fun i => rfl, fun j => rfl⟩
  rw [Finset.sum_congr rfl (fun α _ =>
    Finset.sum_congr rfl (fun β _ =>
      if_congr (hequiv α β) rfl rfl))]
  exact sum_ite_pair66 αx βy _ _

/-- Agg 按 predecessor fiber 分组：`Agg65 (hist66)` 等于
fiber 表在选位 lower-prefix 条件下的和。 -/
theorem agg_eq_sum_fiber66 {q r b c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (I : Finset (Fin b)) (J : Finset (Fin c))
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    (k : {i // i ∈ I}) (αref : {i // i ∈ I} → Fin q) (s : Fin q)
    (l : {j // j ∈ J}) (βref : {j // j ∈ J} → Fin r) (t : Fin r) :
    Agg65 (fun α β => ((hist66 hq hr I J w α β : ℕ) : ℚ))
        k αref s l βref t
      = ∑ a : Fin (q ^ (k.1.val + 1)),
        ∑ b' : Fin (r ^ (l.1.val + 1)),
        if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq a = αref i)
            ∧ digit66 q k.1.val hq a = s)
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr b' = βref j)
            ∧ digit66 r l.1.val hr b' = t)
          then (fiber66 k.1.val l.1.val w a b' : ℚ) else 0 := by
  rw [agg_hist66 hq hr I J w k αref s l βref t]
  have hterm : ∀ (a : Fin (q ^ (k.1.val + 1)))
      (b' : Fin (r ^ (l.1.val + 1))),
      (if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
            digit66 q i.1.val hq a = αref i)
          ∧ digit66 q k.1.val hq a = s)
        ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
            digit66 r j.1.val hr b' = βref j)
          ∧ digit66 r l.1.val hr b' = t)
        then (fiber66 k.1.val l.1.val w a b' : ℚ) else 0)
      = ∑ x, ∑ y,
        if (((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq a = αref i)
            ∧ digit66 q k.1.val hq a = s)
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr b' = βref j)
            ∧ digit66 r l.1.val hr b' = t))
          ∧ (x.val % q ^ (k.1.val + 1) = a.val
            ∧ y.val % r ^ (l.1.val + 1) = b'.val)
          then (w x y : ℚ) else 0 := by
    intro a b'
    by_cases hcond : ((∀ i : {i // i ∈ I}, i.1 < k.1 →
          digit66 q i.1.val hq a = αref i)
        ∧ digit66 q k.1.val hq a = s)
      ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
          digit66 r j.1.val hr b' = βref j)
        ∧ digit66 r l.1.val hr b' = t)
    · rw [if_pos hcond, fiber66]
      push_cast
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hxy : x.val % q ^ (k.1.val + 1) = a.val
          ∧ y.val % r ^ (l.1.val + 1) = b'.val
      · rw [if_pos hxy, if_pos ⟨hcond, hxy⟩]
      · rw [if_neg hxy, if_neg (fun h => hxy h.2)]
    · rw [if_neg hcond]
      symm
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg (fun h => hcond h.1)]
  rw [Finset.sum_congr rfl (fun a _ =>
    Finset.sum_congr rfl (fun b' _ => hterm a b')),
    sum_swap66]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  set a0 : Fin (q ^ (k.1.val + 1)) :=
    ⟨x.val % q ^ (k.1.val + 1),
      Nat.mod_lt _ (pow_pos hq _)⟩ with ha0
  set b0 : Fin (r ^ (l.1.val + 1)) :=
    ⟨y.val % r ^ (l.1.val + 1),
      Nat.mod_lt _ (pow_pos hr _)⟩ with hb0
  have hdigit : ∀ (a : Fin (q ^ (k.1.val + 1))),
      a.val = x.val % q ^ (k.1.val + 1) →
      ∀ i : ℕ, i ≤ k.1.val →
        digit66 q i hq a = digit66 q i hq x := by
    intro a ha i hi
    apply digit_eq_of_mod66 hq i
    rw [ha, Nat.mod_mod_of_dvd _
      (pow_dvd_pow q (by omega : i + 1 ≤ k.1.val + 1))]
  have hdigit' : ∀ (b' : Fin (r ^ (l.1.val + 1))),
      b'.val = y.val % r ^ (l.1.val + 1) →
      ∀ j : ℕ, j ≤ l.1.val →
        digit66 r j hr b' = digit66 r j hr y := by
    intro b' hb j hj
    apply digit_eq_of_mod66 hr j
    rw [hb, Nat.mod_mod_of_dvd _
      (pow_dvd_pow r (by omega : j + 1 ≤ l.1.val + 1))]
  have hequiv : ∀ (a : Fin (q ^ (k.1.val + 1)))
      (b' : Fin (r ^ (l.1.val + 1))),
      ((((∀ i : {i // i ∈ I}, i.1 < k.1 →
            digit66 q i.1.val hq a = αref i)
          ∧ digit66 q k.1.val hq a = s)
        ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
            digit66 r j.1.val hr b' = βref j)
          ∧ digit66 r l.1.val hr b' = t))
        ∧ (x.val % q ^ (k.1.val + 1) = a.val
          ∧ y.val % r ^ (l.1.val + 1) = b'.val))
      ↔ a = a0 ∧ b' = b0
        ∧ ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq x = αref i)
            ∧ digit66 q k.1.val hq x = s)
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr y = βref j)
            ∧ digit66 r l.1.val hr y = t) := by
    intro a b'
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
      have ha : a = a0 := Fin.ext h5.symm
      have hb : b' = b0 := Fin.ext h6.symm
      refine ⟨ha, hb, ⟨fun i hi => ?_, ?_⟩, fun j hj => ?_, ?_⟩
      · rw [← hdigit a h5.symm i.1.val (by
          have := hi; omega)]
        exact h1 i hi
      · rw [← hdigit a h5.symm k.1.val le_rfl]
        exact h2
      · rw [← hdigit' b' h6.symm j.1.val (by
          have := hj; omega)]
        exact h3 j hj
      · rw [← hdigit' b' h6.symm l.1.val le_rfl]
        exact h4
    · rintro ⟨rfl, rfl, ⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨⟨fun i hi => ?_, ?_⟩, fun j hj => ?_, ?_⟩,
        rfl, rfl⟩
      · rw [hdigit a0 rfl i.1.val (by have := hi; omega)]
        exact h1 i hi
      · rw [hdigit a0 rfl k.1.val le_rfl]
        exact h2
      · rw [hdigit' b0 rfl j.1.val (by have := hj; omega)]
        exact h3 j hj
      · rw [hdigit' b0 rfl l.1.val le_rfl]
        exact h4
  rw [Finset.sum_congr rfl (fun a _ =>
    Finset.sum_congr rfl (fun b' _ =>
      if_congr (hequiv a b') rfl rfl))]
  exact (sum_ite_pair66 a0 b0 _ _).symm

/-! ## 4. digit swap 对合（contrast 配对重排） -/

/-- 第 `k` 位 digit 在 `s ↔ s'` 间交换、lower prefix 不变的函数。 -/
def swapFun66 {q k : ℕ} (hq : 0 < q) (s s' : Fin q)
    (a : Fin (q ^ (k + 1))) : Fin (q ^ (k + 1)) :=
  ⟨a.val % q ^ k
    + (Equiv.swap s s'
        ⟨a.val / q ^ k, by
          apply Nat.div_lt_of_lt_mul
          calc a.val < q ^ (k + 1) := a.isLt
            _ = q ^ k * q := pow_succ q k⟩).val * q ^ k, by
    have hlow : a.val % q ^ k < q ^ k :=
      Nat.mod_lt _ (pow_pos hq k)
    have hdig : (Equiv.swap s s'
        ⟨a.val / q ^ k, by
          apply Nat.div_lt_of_lt_mul
          calc a.val < q ^ (k + 1) := a.isLt
            _ = q ^ k * q := pow_succ q k⟩).val < q :=
      (Equiv.swap s s' _).isLt
    calc a.val % q ^ k
          + (Equiv.swap s s'
              ⟨a.val / q ^ k, by
                apply Nat.div_lt_of_lt_mul
                calc a.val < q ^ (k + 1) := a.isLt
                  _ = q ^ k * q := pow_succ q k⟩).val * q ^ k
        < (Equiv.swap s s'
            ⟨a.val / q ^ k, by
              apply Nat.div_lt_of_lt_mul
              calc a.val < q ^ (k + 1) := a.isLt
                _ = q ^ k * q := pow_succ q k⟩).val * q ^ k
          + q ^ k := by omega
      _ = ((Equiv.swap s s'
            ⟨a.val / q ^ k, by
              apply Nat.div_lt_of_lt_mul
              calc a.val < q ^ (k + 1) := a.isLt
                _ = q ^ k * q := pow_succ q k⟩).val + 1) * q ^ k := by
          rw [add_mul, one_mul]
      _ ≤ q * q ^ k := Nat.mul_le_mul_right _ hdig
      _ = q ^ (k + 1) := (pow_succ' q k).symm⟩

theorem swapFun66_val {q k : ℕ} (hq : 0 < q) (s s' : Fin q)
    (a : Fin (q ^ (k + 1))) :
    (swapFun66 hq s s' a).val
      = a.val % q ^ k
        + (Equiv.swap s s'
            ⟨a.val / q ^ k, by
              apply Nat.div_lt_of_lt_mul
              calc a.val < q ^ (k + 1) := a.isLt
                _ = q ^ k * q := pow_succ q k⟩).val * q ^ k := rfl

theorem swapFun66_low {q k : ℕ} (hq : 0 < q) (s s' : Fin q)
    (a : Fin (q ^ (k + 1))) :
    (swapFun66 hq s s' a).val % q ^ k = a.val % q ^ k := by
  rw [swapFun66_val, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (pow_pos hq k))]

theorem swapFun66_div {q k : ℕ} (hq : 0 < q) (s s' : Fin q)
    (a : Fin (q ^ (k + 1))) :
    (swapFun66 hq s s' a).val / q ^ k
      = (Equiv.swap s s'
          ⟨a.val / q ^ k, by
            apply Nat.div_lt_of_lt_mul
            calc a.val < q ^ (k + 1) := a.isLt
              _ = q ^ k * q := pow_succ q k⟩).val := by
  rw [swapFun66_val,
    mul_comm ((Equiv.swap s s' ⟨a.val / q ^ k, _⟩).val) (q ^ k),
    Nat.add_mul_div_left _ _ (pow_pos hq k),
    Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos hq k)), zero_add]

theorem swapFun66_involutive {q k : ℕ} (hq : 0 < q) (s s' : Fin q) :
    Function.Involutive (swapFun66 (k := k) hq s s') := by
  intro a
  apply Fin.ext
  rw [swapFun66_val, swapFun66_low]
  have hmk : (⟨(swapFun66 hq s s' a).val / q ^ k, by
        apply Nat.div_lt_of_lt_mul
        calc (swapFun66 hq s s' a).val < q ^ (k + 1) :=
              (swapFun66 hq s s' a).isLt
          _ = q ^ k * q := pow_succ q k⟩ : Fin q)
      = Equiv.swap s s' ⟨a.val / q ^ k, by
          apply Nat.div_lt_of_lt_mul
          calc a.val < q ^ (k + 1) := a.isLt
            _ = q ^ k * q := pow_succ q k⟩ :=
    Fin.ext (swapFun66_div hq s s' a)
  rw [hmk, Equiv.swap_apply_self]
  rw [mul_comm (a.val / q ^ k) (q ^ k)]
  exact Nat.mod_add_div a.val (q ^ k)

/-- digit swap 对合等价。 -/
def swapDigit66 {q k : ℕ} (hq : 0 < q) (s s' : Fin q) :
    Fin (q ^ (k + 1)) ≃ Fin (q ^ (k + 1)) :=
  (swapFun66_involutive hq s s').toPerm

theorem swapDigit66_apply {q k : ℕ} (hq : 0 < q) (s s' : Fin q)
    (a : Fin (q ^ (k + 1))) :
    swapDigit66 hq s s' a = swapFun66 hq s s' a := rfl

theorem swapDigit66_low {q k : ℕ} (hq : 0 < q) (s s' : Fin q)
    (a : Fin (q ^ (k + 1))) :
    (swapDigit66 hq s s' a).val % q ^ k = a.val % q ^ k :=
  swapFun66_low hq s s' a

theorem swapDigit66_digit {q k : ℕ} (hq : 0 < q) (s s' : Fin q)
    (a : Fin (q ^ (k + 1))) :
    digit66 q k hq (swapDigit66 hq s s' a)
      = Equiv.swap s s' (digit66 q k hq a) := by
  apply Fin.ext
  show ((swapFun66 hq s s' a).val / q ^ k) % q
      = (Equiv.swap s s' (digit66 q k hq a)).val
  rw [swapFun66_div, Nat.mod_eq_of_lt (Equiv.swap s s' _).isLt]
  congr 1
  congr 1
  apply Fin.ext
  show a.val / q ^ k = (a.val / q ^ k) % q
  rw [Nat.mod_eq_of_lt]
  apply Nat.div_lt_of_lt_mul
  calc a.val < q ^ (k + 1) := a.isLt
    _ = q ^ k * q := pow_succ q k

/-- swap 保持选位 lower-prefix 条件、交换第 `k` 位值。 -/
theorem selCond_swapDigit66 {q b k : ℕ} (hq : 0 < q)
    (I : Finset (Fin b)) (kk : {i // i ∈ I}) (hk : kk.1.val = k)
    (αref : {i // i ∈ I} → Fin q) (s s' : Fin q)
    (a : Fin (q ^ (k + 1))) :
    ((∀ i : {i // i ∈ I}, i.1 < kk.1 →
        digit66 q i.1.val hq (swapDigit66 hq s s' a) = αref i)
      ∧ digit66 q kk.1.val hq (swapDigit66 hq s s' a) = s)
    ↔ ((∀ i : {i // i ∈ I}, i.1 < kk.1 →
        digit66 q i.1.val hq a = αref i)
      ∧ digit66 q kk.1.val hq a = s') := by
  have hlow : ∀ i : ℕ, i < k →
      digit66 q i hq (swapDigit66 hq s s' a)
        = digit66 q i hq a := by
    intro i hi
    apply digit_eq_of_mod66 hq i
    have h1 : (swapDigit66 hq s s' a).val % q ^ (i + 1)
        = ((swapDigit66 hq s s' a).val % q ^ k) % q ^ (i + 1) :=
      (Nat.mod_mod_of_dvd _ (pow_dvd_pow q (by omega))).symm
    have h2 : a.val % q ^ (i + 1)
        = (a.val % q ^ k) % q ^ (i + 1) :=
      (Nat.mod_mod_of_dvd _ (pow_dvd_pow q (by omega))).symm
    rw [h1, h2, swapDigit66_low hq s s' a]
  have hdig : digit66 q kk.1.val hq (swapDigit66 hq s s' a)
      = Equiv.swap s s' (digit66 q kk.1.val hq a) := by
    rw [hk]
    exact swapDigit66_digit hq s s' a
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [← hlow i.1.val (by rw [← hk]; exact hi)]
      exact h1 i hi
    · rw [hdig] at h2
      by_cases hd : digit66 q kk.1.val hq a = s
      · rw [hd, Equiv.swap_apply_left] at h2
        rw [hd, ← h2]
      · by_cases hd' : digit66 q kk.1.val hq a = s'
        · exact hd'
        · rw [Equiv.swap_apply_of_ne_of_ne hd hd'] at h2
          exact (hd h2).elim
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hlow i.1.val (by rw [← hk]; exact hi)]
      exact h1 i hi
    · rw [hdig, h2, Equiv.swap_apply_right]


/-! ## 5. 真实 Fourier 输入接 65E：TreeCond 桥 -/

/-- 按 q 轴 digit swap 重排 fiber 和（r 侧条件固定）。 -/
theorem sum_reindexQ66 {q r b c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (I : Finset (Fin b)) (J : Finset (Fin c))
    (k : {i // i ∈ I}) (l : {j // j ∈ J})
    (αref : {i // i ∈ I} → Fin q) (βref : {j // j ∈ J} → Fin r)
    (s s' : Fin q) (t : Fin r)
    (G : Fin (q ^ (k.1.val + 1)) → Fin (r ^ (l.1.val + 1)) → ℚ) :
    ((∑ a : Fin (q ^ (k.1.val + 1)), ∑ b' : Fin (r ^ (l.1.val + 1)),
        if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq a = αref i)
            ∧ digit66 q k.1.val hq a = s)
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr b' = βref j)
            ∧ digit66 r l.1.val hr b' = t)
          then G a b' else (0 : ℚ)) : ℚ)
      = ((∑ a : Fin (q ^ (k.1.val + 1)), ∑ b' : Fin (r ^ (l.1.val + 1)),
        if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq a = αref i)
            ∧ digit66 q k.1.val hq a = s')
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr b' = βref j)
            ∧ digit66 r l.1.val hr b' = t)
          then G (swapDigit66 hq s s' a) b' else (0 : ℚ)) : ℚ) := by
  calc ((∑ a : Fin (q ^ (k.1.val + 1)), ∑ b' : Fin (r ^ (l.1.val + 1)),
        if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq a = αref i)
            ∧ digit66 q k.1.val hq a = s)
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr b' = βref j)
            ∧ digit66 r l.1.val hr b' = t)
          then G a b' else (0 : ℚ)) : ℚ)
      = ((∑ a : Fin (q ^ (k.1.val + 1)), (fun a => ((∑ b' : Fin (r ^ (l.1.val + 1)),
          if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
                digit66 q i.1.val hq a = αref i)
              ∧ digit66 q k.1.val hq a = s)
            ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
                digit66 r j.1.val hr b' = βref j)
              ∧ digit66 r l.1.val hr b' = t)
            then G a b' else (0 : ℚ)) : ℚ)) a) : ℚ) := rfl
    _ = ((∑ a : Fin (q ^ (k.1.val + 1)), (fun a => ((∑ b' : Fin (r ^ (l.1.val + 1)),
          if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
                digit66 q i.1.val hq a = αref i)
              ∧ digit66 q k.1.val hq a = s)
            ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
                digit66 r j.1.val hr b' = βref j)
              ∧ digit66 r l.1.val hr b' = t)
            then G a b' else (0 : ℚ)) : ℚ)) (swapDigit66 hq s s' a)) : ℚ) :=
        (Equiv.sum_comp (swapDigit66 hq s s') _).symm
    _ = ((∑ a : Fin (q ^ (k.1.val + 1)), ∑ b' : Fin (r ^ (l.1.val + 1)),
          if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
                digit66 q i.1.val hq a = αref i)
              ∧ digit66 q k.1.val hq a = s')
            ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
                digit66 r j.1.val hr b' = βref j)
              ∧ digit66 r l.1.val hr b' = t)
            then G (swapDigit66 hq s s' a) b' else (0 : ℚ)) : ℚ) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b' _
        apply if_congr _ rfl rfl
        exact and_congr
          (selCond_swapDigit66 hq I k rfl αref s s' a) Iff.rfl

/-- 按 r 轴 digit swap 重排 fiber 和（q 侧条件固定）。 -/
theorem sum_reindexR66 {q r b c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (I : Finset (Fin b)) (J : Finset (Fin c))
    (k : {i // i ∈ I}) (l : {j // j ∈ J})
    (αref : {i // i ∈ I} → Fin q) (βref : {j // j ∈ J} → Fin r)
    (s : Fin q) (t t' : Fin r)
    (G : Fin (q ^ (k.1.val + 1)) → Fin (r ^ (l.1.val + 1)) → ℚ) :
    ((∑ a : Fin (q ^ (k.1.val + 1)), ∑ b' : Fin (r ^ (l.1.val + 1)),
        if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq a = αref i)
            ∧ digit66 q k.1.val hq a = s)
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr b' = βref j)
            ∧ digit66 r l.1.val hr b' = t)
          then G a b' else (0 : ℚ)) : ℚ)
      = ((∑ a : Fin (q ^ (k.1.val + 1)), ∑ b' : Fin (r ^ (l.1.val + 1)),
        if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq a = αref i)
            ∧ digit66 q k.1.val hq a = s)
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr b' = βref j)
            ∧ digit66 r l.1.val hr b' = t')
          then G a (swapDigit66 hr t t' b') else (0 : ℚ)) : ℚ) := by
  apply Finset.sum_congr rfl
  intro a _
  calc ((∑ b' : Fin (r ^ (l.1.val + 1)),
        if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq a = αref i)
            ∧ digit66 q k.1.val hq a = s)
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr b' = βref j)
            ∧ digit66 r l.1.val hr b' = t)
          then G a b' else (0 : ℚ)) : ℚ)
      = ((∑ b' : Fin (r ^ (l.1.val + 1)), (fun b' => ((
          if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
                digit66 q i.1.val hq a = αref i)
              ∧ digit66 q k.1.val hq a = s)
            ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
                digit66 r j.1.val hr b' = βref j)
              ∧ digit66 r l.1.val hr b' = t)
            then G a b' else (0 : ℚ)) : ℚ)) b') : ℚ) := rfl
    _ = ((∑ b' : Fin (r ^ (l.1.val + 1)), (fun b' => ((
          if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
                digit66 q i.1.val hq a = αref i)
              ∧ digit66 q k.1.val hq a = s)
            ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
                digit66 r j.1.val hr b' = βref j)
              ∧ digit66 r l.1.val hr b' = t)
            then G a b' else (0 : ℚ)) : ℚ)) (swapDigit66 hr t t' b')) : ℚ) :=
        (Equiv.sum_comp (swapDigit66 hr t t') _).symm
    _ = ((∑ b' : Fin (r ^ (l.1.val + 1)),
          if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
                digit66 q i.1.val hq a = αref i)
              ∧ digit66 q k.1.val hq a = s)
            ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
                digit66 r j.1.val hr b' = βref j)
              ∧ digit66 r l.1.val hr b' = t')
            then G a (swapDigit66 hr t t' b') else (0 : ℚ)) : ℚ) := by
        apply Finset.sum_congr rfl
        intro b' _
        apply if_congr _ rfl rfl
        exact and_congr Iff.rfl
          (selCond_swapDigit66 hr J l rfl βref t t' b')

set_option maxHeartbeats 800000 in
/-- **真实 Fourier 输入 ⇒ 65E TreeCond**：原始权重 `w`
在每个选位 `(k,l) ∈ I×J` 的 primitive mixed 频率处
Fourier 和为零（字面指数 `ζ_b^(u q^(b-k-1) x)`）⇒
选位直方图 `hist66 I J w` 满足 `TreeCond65`。
选位 `I J` 与消失假设为显式输入（来源桥见文件头残余）。 -/
theorem treeCond_of_prim_vanish66 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (I : Finset (Fin b)) (J : Finset (Fin c))
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c))
    (hw : ∀ k ∈ I, ∀ l ∈ J,
      ∀ u : Fin (q ^ (k.val + 1)), ∀ v : Fin (r ^ (l.val + 1)),
      ¬ q ∣ u.val → ¬ r ∣ v.val →
      ∑ x, ∑ y, (w x y : ℂ)
        * ζb ^ (u.val * q ^ (b - k.val - 1) * x.val)
        * ηc ^ (v.val * r ^ (c - l.val - 1) * y.val) = 0) :
    TreeCond65 (fun α β =>
      ((hist66 hq.pos hr.pos I J w α β : ℕ) : ℚ)) := by
  intro k l αref βref s s' t t'
  set ζ : ℂ := ζb ^ (q ^ (b - k.1.val - 1)) with hζdef
  set η : ℂ := ηc ^ (r ^ (c - l.1.val - 1)) with hηdef
  have hζ : IsPrimitiveRoot ζ (q ^ (k.1.val + 1)) :=
    IsPrimitiveRoot.pow (pow_pos hq.pos b) hζb (by
      rw [← pow_add]
      congr 1
      have := k.1.isLt
      omega)
  have hη : IsPrimitiveRoot η (r ^ (l.1.val + 1)) :=
    IsPrimitiveRoot.pow (pow_pos hr.pos c) hηc (by
      rw [← pow_add]
      congr 1
      have := l.1.isLt
      omega)
  -- fiber 表的 primitive Fourier 和 = 原始 Fourier 和
  have hF : ∀ u : Fin (q ^ (k.1.val + 1)),
      ∀ v : Fin (r ^ (l.1.val + 1)),
      ¬ q ∣ u.val → ¬ r ∣ v.val →
      ∑ a, ∑ b', ((fiber66 k.1.val l.1.val w a b' : ℕ) : ℂ)
        * ζ ^ (u.val * a.val) * η ^ (v.val * b'.val) = 0 := by
    intro u v hu hv
    have hsum : ∑ a, ∑ b',
          ((fiber66 k.1.val l.1.val w a b' : ℕ) : ℂ)
          * ζ ^ (u.val * a.val) * η ^ (v.val * b'.val)
        = ∑ x, ∑ y, (w x y : ℂ) * ζ ^ (u.val * x.val)
          * η ^ (v.val * y.val) := by
      have hterm : ∀ (a : Fin (q ^ (k.1.val + 1)))
          (b' : Fin (r ^ (l.1.val + 1))),
          ((fiber66 k.1.val l.1.val w a b' : ℕ) : ℂ)
            * ζ ^ (u.val * a.val) * η ^ (v.val * b'.val)
          = ∑ x, ∑ y,
            if x.val % q ^ (k.1.val + 1) = a.val
                ∧ y.val % r ^ (l.1.val + 1) = b'.val
              then (w x y : ℂ) * ζ ^ (u.val * a.val)
                * η ^ (v.val * b'.val) else 0 := by
        intro a b'
        rw [fiber66]
        push_cast
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        by_cases hxy : x.val % q ^ (k.1.val + 1) = a.val
            ∧ y.val % r ^ (l.1.val + 1) = b'.val
        · rw [if_pos hxy, if_pos hxy]
        · rw [if_neg hxy, if_neg hxy]
          simp
      rw [Finset.sum_congr rfl (fun a _ =>
        Finset.sum_congr rfl (fun b' _ => hterm a b')),
        sum_swap66]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      set a0 : Fin (q ^ (k.1.val + 1)) :=
        ⟨x.val % q ^ (k.1.val + 1),
          Nat.mod_lt _ (pow_pos hq.pos _)⟩ with ha0
      set b0 : Fin (r ^ (l.1.val + 1)) :=
        ⟨y.val % r ^ (l.1.val + 1),
          Nat.mod_lt _ (pow_pos hr.pos _)⟩ with hb0
      rw [Finset.sum_eq_single a0]
      · rw [Finset.sum_eq_single b0]
        · rw [if_pos ⟨rfl, rfl⟩,
            pow_mod66 hζ.pow_eq_one u.val x.val,
            pow_mod66 hη.pow_eq_one v.val y.val]
        · intro b' _ hb'
          rw [if_neg (fun h => hb' (Fin.ext h.2.symm))]
        · simp
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b' _
        rw [if_neg (fun h => ha (Fin.ext h.1.symm))]
      · simp
    rw [hsum]
    have hconv : ∀ x y, (w x y : ℂ) * ζ ^ (u.val * x.val)
          * η ^ (v.val * y.val)
        = (w x y : ℂ)
          * ζb ^ (u.val * q ^ (b - k.1.val - 1) * x.val)
          * ηc ^ (v.val * r ^ (c - l.1.val - 1) * y.val) := by
      intro x y
      congr 1
      · congr 1
        rw [hζdef, ← pow_mul]
        congr 1
        ring
      · rw [hηdef, ← pow_mul]
        congr 1
        ring
    rw [Finset.sum_congr rfl (fun x _ =>
      Finset.sum_congr rfl (fun y _ => hconv x y))]
    exact hw k.1 k.2 l.1 l.2 u v hu hv
  -- 四个 Agg 重排到同一条件 (s', t')
  have h1 : Agg65 (fun α β =>
        ((hist66 hq.pos hr.pos I J w α β : ℕ) : ℚ))
        k αref s l βref t
      = ∑ a, ∑ b',
        if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq.pos a = αref i)
            ∧ digit66 q k.1.val hq.pos a = s')
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr.pos b' = βref j)
            ∧ digit66 r l.1.val hr.pos b' = t')
          then ((fiber66 k.1.val l.1.val w
            (swapDigit66 hq.pos s s' a)
            (swapDigit66 hr.pos t t' b') : ℕ) : ℚ) else 0 := by
    rw [agg_eq_sum_fiber66 hq.pos hr.pos I J w k αref s l βref t,
      sum_reindexQ66 hq.pos hr.pos I J k l αref βref s s' t
        (fun a b' => ((fiber66 k.1.val l.1.val w a b' : ℕ) : ℚ))]
    exact sum_reindexR66 hq.pos hr.pos I J k l αref βref s' t t'
      (fun a b' => ((fiber66 k.1.val l.1.val w
        (swapDigit66 hq.pos s s' a) b' : ℕ) : ℚ))
  have h2 : Agg65 (fun α β =>
        ((hist66 hq.pos hr.pos I J w α β : ℕ) : ℚ))
        k αref s l βref t'
      = ∑ a, ∑ b',
        if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq.pos a = αref i)
            ∧ digit66 q k.1.val hq.pos a = s')
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr.pos b' = βref j)
            ∧ digit66 r l.1.val hr.pos b' = t')
          then ((fiber66 k.1.val l.1.val w
            (swapDigit66 hq.pos s s' a) b' : ℕ) : ℚ) else 0 := by
    rw [agg_eq_sum_fiber66 hq.pos hr.pos I J w k αref s l βref t']
    exact sum_reindexQ66 hq.pos hr.pos I J k l αref βref s s' t'
      (fun a b' => ((fiber66 k.1.val l.1.val w a b' : ℕ) : ℚ))
  have h3 : Agg65 (fun α β =>
        ((hist66 hq.pos hr.pos I J w α β : ℕ) : ℚ))
        k αref s' l βref t
      = ∑ a, ∑ b',
        if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq.pos a = αref i)
            ∧ digit66 q k.1.val hq.pos a = s')
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr.pos b' = βref j)
            ∧ digit66 r l.1.val hr.pos b' = t')
          then ((fiber66 k.1.val l.1.val w a
            (swapDigit66 hr.pos t t' b') : ℕ) : ℚ) else 0 := by
    rw [agg_eq_sum_fiber66 hq.pos hr.pos I J w k αref s' l βref t]
    exact sum_reindexR66 hq.pos hr.pos I J k l αref βref s' t t'
      (fun a b' => ((fiber66 k.1.val l.1.val w a b' : ℕ) : ℚ))
  have h4 : Agg65 (fun α β =>
        ((hist66 hq.pos hr.pos I J w α β : ℕ) : ℚ))
        k αref s' l βref t'
      = ∑ a, ∑ b',
        if ((∀ i : {i // i ∈ I}, i.1 < k.1 →
              digit66 q i.1.val hq.pos a = αref i)
            ∧ digit66 q k.1.val hq.pos a = s')
          ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
              digit66 r j.1.val hr.pos b' = βref j)
            ∧ digit66 r l.1.val hr.pos b' = t')
          then ((fiber66 k.1.val l.1.val w a b' : ℕ) : ℚ)
            else 0 :=
    agg_eq_sum_fiber66 hq.pos hr.pos I J w k αref s' l βref t'
  rw [h1, h2, h3, h4,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro a _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro b' _
  by_cases hc : ((∀ i : {i // i ∈ I}, i.1 < k.1 →
        digit66 q i.1.val hq.pos a = αref i)
      ∧ digit66 q k.1.val hq.pos a = s')
    ∧ ((∀ j : {j // j ∈ J}, j.1 < l.1 →
        digit66 r j.1.val hr.pos b' = βref j)
      ∧ digit66 r l.1.val hr.pos b' = t')
  · rw [if_pos hc, if_pos hc, if_pos hc, if_pos hc]
    have hcon := contrast_of_prim_vanish66 hq hr hζ hη
      (fun a b' => ((fiber66 k.1.val l.1.val w a b' : ℕ) : ℂ)) hF
      (a := swapDigit66 hq.pos s s' a) (a' := a)
      (b := swapDigit66 hr.pos t t' b') (b' := b')
      (swapDigit66_low hq.pos s s' a)
      (swapDigit66_low hr.pos t t' b')
    apply_fun ((↑) : ℚ → ℂ) using Rat.cast_injective
    push_cast
    linear_combination hcon
  · rw [if_neg hc, if_neg hc, if_neg hc, if_neg hc]
    simp

#check @digitEquiv66
#check @crtDigitEquiv66
#check @contrast_of_prim_vanish66
#check @treeCond_of_prim_vanish66
#print axioms digitEquiv66
#print axioms prefixFiberEquiv66
#print axioms crtDigitEquiv66
#print axioms card_crtDigit66
#print axioms contrast_of_prim_vanish66
#print axioms agg_hist66
#print axioms agg_eq_sum_fiber66
#print axioms sum_reindexQ66
#print axioms sum_reindexR66
#print axioms treeCond_of_prim_vanish66

end PaqBRC.SquareBatch66A2
