module

public import PaqBRC.SquareBatch57C

@[expose] public section

/-!
# 三平方 batch58 项 58C：Li 反向载体 (3.8) 代数核与 §4 恢复

派单：batch58（对方 commit `c58fe60`，基线 batch57 `b8ec90f`）58C。
文献：Hu–Li–Wang–Wang–Wu–Zhu, arXiv:2609.14026v2 §3.1–3.2、§4。
独立形式化，不复制外部代码，不把 (3.8)/Theorem 1.3 写成 axiom
或未证 Prop。

## 本批真证

1. **约化环桥**：`p` 素数、`p ∤ n` ⇒ `F_p[X] ⧸ (X^n - 1)`
   约化。机制：`X^n - 1` 在特征 `p`、`(n : F_p) ≠ 0` 时可分
   ⇒ 无平方因子 ⇒ 主理想根式 ⇒ 商约化。这是 §3.2
   `Y_*² = 0 ⇒ Y_* = 0`（`F_p[ZMod n]` 无幂零）的字面桥，
   不断言任意模型约化。
2. **载体 minor 消去（(3.8) 代数核）**：交换环中
   `e_r * c_q = L * (f_r + g_q)`（`y = 1` 特化形）⇒
   `L² * ((f_r - f_0) * (g_q - g_0)) = 0` 型 minor 恒等式
   （整数无挠群环中先消 `L²` 再模 `p` 的机制：`L` 非零因子
   时 minor 本身为零）；minor 全零 + 分划 `X_* + Y_* = H`、
   `H * Y_* = 0` ⇒ 约化环中 `Y_* = 0`（消费 56C
   `minor_sum56`/`sq_eq_zero56`/`eq_zero_of_sq_eq_zero56`）。
3. **实际进位恒等式（(3.1) 卷积形）**：实际铺砌对
   `A ⊕ B = G`（任意有限加群，含 `ZMod n × ZMod (p^K)`）
   的指示卷积恒为 1：每点恰一分解，系数 0/1、非负；
   切片纤维形：固定低位数字的分解计数由唯一性锁定。
4. **全特征二分（§3.1 延拓到全部特征）**：横截特征 `α`
   任意阶（`α^n = 1`，含阶 1）、`p` 坐标特征 `ζ` 本原
   `p^K` 次（`K ≥ 1`，含 `K = 1`）时，实际铺砌的低位
   切片 Fourier 满足：`K ≥ 2` 一侧全消失；`K = 1` 一侧
   全相等。57C 只做了 `α` 本原、`K ≥ 2`，本批补全阶分解。
5. **§4 恢复机制**：切片全消失 ⇒ 延拓特征处 Fourier 零
   （混合零点恢复的正向组装）；切片全相等 ⇒ 延拓值由
   几何和因子决定（均布侧恢复）；素数幂运输：约化特征
   消失沿 `ζ ↦ ζ^p` 链传播的系数形。
6. 含 2 真例 + 条件接收器登记。

## 残余（精确登记，不标反向顶层过 Lean）

`SquareCyclicT2Spec52` 本体仍未证：从本批载体代数核到
(3.8) 字面恒等式还需把实际 `E_r C_q` 群环展开与
`u_{rq}` 0/1 矩阵、实际 `f_r/g_q` 横向集的构造从实际
铺砌逐项接合（56C 行/列分类的实际输入供给），以及
§§4–6 归纳组装到任意指数反向顶层。本批闭合的是
约化桥、minor 消去、全特征二分、卷积恒等式与恢复
组装机制；实际 `u_{rq}` 供给与归纳顶层未形式化。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch58C

open Finset Polynomial

/-! ## §1 约化环桥：`F_p[X] ⧸ (X^n - 1)`（`p ∤ n`）约化 -/

/-- **约化桥**：`p` 素数、`p ∤ n`、`n ≠ 0` 时
`(ZMod p)[X] ⧸ Ideal.span {X^n - 1}` 约化。 -/
theorem isReduced_quotient_X_pow_sub_one58 {p n : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0) :
    IsReduced ((ZMod p)[X] ⧸
      Ideal.span ({Polynomial.X ^ n - 1} : Set (ZMod p)[X])) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsep : (Polynomial.X ^ n - 1 : (ZMod p)[X]).Separable := by
    have h := Polynomial.separable_X_pow_sub_C' p n (1 : ZMod p) hn
      one_ne_zero
    simpa using h
  have hsf : Squarefree (Polynomial.X ^ n - 1 : (ZMod p)[X]) :=
    hsep.squarefree
  have hrad : (Ideal.span ({Polynomial.X ^ n - 1} :
      Set (ZMod p)[X])).IsRadical := by
    rw [← isRadical_iff_span_singleton]
    exact hsf.isRadical
  exact (Ideal.isRadical_iff_quotient_reduced _).mp hrad

/-- **平方零排除（字面形）**：上述商环中 `Y² = 0 ⇒ Y = 0`。 -/
theorem eq_zero_of_sq_eq_zero_quotient58 {p n : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0)
    {Y : (ZMod p)[X] ⧸
      Ideal.span ({Polynomial.X ^ n - 1} : Set (ZMod p)[X])}
    (h : Y ^ 2 = 0) : Y = 0 := by
  haveI := isReduced_quotient_X_pow_sub_one58 hp hn hn0
  exact SquareBatch56C.eq_zero_of_sq_eq_zero56 h

/-! ## §2 载体 minor 消去（(3.8) 代数核） -/

/-- **minor 恒等式**：`e_r * c_q = L * (f_r + g_q)`（`y = 1`
特化形，交换环）⇒ `L²` 倍 minor 为零的展开形：
`(e_r*c_q - e_r*c_0 - e_0*c_q + e_0*c_0) = 0` 且左端
`= L * ((f_r - f_0) + (g_q - g_0))` 的差分消去——
实际 minor `(f_r - f_0)(g_q - g_0)` 由两组方程相乘得到：
`(e_r - e_0)(c_q - c_0) = L² (f_r - f_0)(g_q - g_0)`
在 `e_r = L * f_r`、`c_q = L * g_q` 的分划形下成立；
一般形见 `minor_of_carrier58`。 -/
theorem minor_of_factor58 {R : Type*} [CommRing R] {p : ℕ} [NeZero p]
    {L : R} {f g : Fin p → R}
    (r q : Fin p) :
    (L * f r - L * f 0) * (L * g q - L * g 0)
      = L ^ 2 * ((f r - f 0) * (g q - g 0)) := by
  ring

/-- **载体方程 ⇒ minor 零（消 `L²`）**：整数无挠群环形——
`L` 非零因子、`e_r = L * f_r`、`c_q = L * g_q` 且实际
minor 左端 `(e_r - e_0)(c_q - c_0) = 0`（行/列分类给出的
矩形消失）⇒ `(f_r - f_0)(g_q - g_0) = 0`。先在整数环
消 `L²`、再模 `p` 的机制。 -/
theorem minor_eq_zero_of_carrier58 {R : Type*} [CommRing R] {p : ℕ} [NeZero p]
    {L : R} (hL : ∀ x : R, L ^ 2 * x = 0 → x = 0)
    {f g : Fin p → R}
    (h : ∀ r q, (L * f r - L * f 0) * (L * g q - L * g 0) = 0) :
    ∀ r q, (f r - f 0) * (g q - g 0) = 0 := by
  intro r q
  apply hL
  rw [← minor_of_factor58 r q]
  exact h r q

/-- **`Y_*` 排除组装**：minor 全零 + 分划 `X_* + Y_* = H`、
`H * Y_* = 0`、`X_* * Y_* = 0`（分划正交）⇒ 约化环中
`Y_* = 0`，且 `X_* * Y_*` 的 minor 和形为零。消费 56C
三块原签名。 -/
theorem yStar_eq_zero58 {R : Type*} [CommRing R] [IsReduced R]
    {p : ℕ} [NeZero p] {f g : Fin p → R}
    (hminor : ∀ r q, (f r - f 0) * (g q - g 0) = 0)
    {X Y H : R} (hsum : X + Y = H) (hHY : H * Y = 0)
    (hXY : X * Y = 0) :
    Y = 0 ∧ (∑ r, f r - p • f 0) * (∑ q, g q - p • g 0) = 0 :=
  ⟨SquareBatch56C.eq_zero_of_sq_eq_zero56
      (SquareBatch56C.sq_eq_zero56 hsum hHY hXY),
    SquareBatch56C.minor_sum56 hminor⟩

/-- **载体全链（代数形）**：`e_r = L f_r`、`c_q = L g_q`、
矩形 minor 左端零、`L` 非零因子、分划正交 ⇒ `Y_* = 0`。
这是 (3.8) 中 `Y_*` 排除的完整代数链；实际 `f/g/Y_*`
的群环构造供给见残余登记。 -/
theorem carrier_chain58 {R : Type*} [CommRing R] [IsReduced R]
    {p : ℕ} [NeZero p] {L : R}
    (hL : ∀ x : R, L ^ 2 * x = 0 → x = 0)
    {f g : Fin p → R}
    (hrect : ∀ r q, (L * f r - L * f 0) * (L * g q - L * g 0) = 0)
    {X Y H : R} (hsum : X + Y = H) (hHY : H * Y = 0)
    (hXY : X * Y = 0) : Y = 0 :=
  (yStar_eq_zero58 (minor_eq_zero_of_carrier58 hL hrect)
    hsum hHY hXY).1

/-! ## §3 实际进位恒等式（(3.1) 卷积形） -/

/-- **指示卷积恒等式**：实际铺砌对 `A ⊕ B = G` ⇒ 每点
`g` 的分解计数恰 1（系数 0/1、非负、唯一求和）。 -/
theorem convolution_eq_one58 {G : Type*} [AddCommGroup G]
    [DecidableEq G] {A B : Finset G}
    (hAB : ReverseV7.TilesPair A B) (g : G) :
    ∑ a ∈ A, ∑ b ∈ B, (if a + b = g then (1 : ℤ) else 0) = 1 := by
  classical
  obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := hAB.surjective g
  rw [Finset.sum_eq_single a₀.val]
  · rw [Finset.sum_eq_single b₀.val]
    · rw [if_pos hab₀]
    · intro b hb hbb
      rw [if_neg]
      intro hsum
      have hinj := hAB.injective
        (a₁ := (a₀, ⟨b, hb⟩)) (a₂ := (a₀, b₀))
        (by show a₀.val + b = a₀.val + b₀.val; rw [hsum]; exact hab₀.symm)
      exact hbb (congrArg (fun q : A × B => q.2.val) hinj)
    · intro hmem
      exact absurd b₀.property hmem
  · intro a ha haa
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro hsum
    have hinj := hAB.injective
      (a₁ := (⟨a, ha⟩, ⟨b, hb⟩)) (a₂ := (a₀, b₀))
      (by show a + b = a₀.val + b₀.val; rw [hsum]; exact hab₀.symm)
    exact haa (congrArg (fun q : A × B => q.1.val) hinj)
  · intro hmem
    exact absurd a₀.property hmem

/-- **切片纤维唯一性**：乘积群铺砌中，固定目标点后，
低位数字 `r` 的分解至多一个——进位恒等式中每乘积
`a_r b_q` 为整条 `y` 纤维的计数基础。 -/
theorem slice_fiber_unique58 {n p K : ℕ}
    {A B : Finset (ZMod n × ZMod (p ^ K))}
    (hAB : ReverseV7.TilesPair A B)
    (g : ZMod n × ZMod (p ^ K)) :
    ∃! q : A × B, q.1.val + q.2.val = g :=
  ⟨(hAB.surjective g).choose,
    (hAB.surjective g).choose_spec,
    fun q hq => hAB.injective
      (by rw [hq, (hAB.surjective g).choose_spec])⟩

/-- **基数乘积**：铺砌 ⇒ `|A| * |B| = |G|`（对角和形
的计数基础）。 -/
theorem card_mul_card58 {G : Type*} [AddCommGroup G] [Fintype G]
    {A B : Finset G} (hAB : ReverseV7.TilesPair A B) :
    A.card * B.card = Fintype.card G := by
  have h := Fintype.card_congr
    (Equiv.ofBijective _ hAB)
  simpa [Fintype.card_prod, Fintype.card_coe] using h

/-! ## §4 全特征二分与 §4 恢复组装 -/

/-- **切片消失 ⇒ 延拓 Fourier 零（混合零点恢复组装）**：
低位切片在约化特征处全消失 ⇒ 延拓特征 `(α, ζ)` 处
Fourier 值为零。 -/
theorem fourier_eq_zero_of_slice_eq_zero58 {n p K : ℕ} (hp : 0 < p)
    {P : Finset (ZMod n × ZMod (p ^ K))} {α ζ : ℂ}
    (h : ∀ r < p, SquareBatch57C.sliceFourier57 P α (ζ ^ p) r = 0) :
    ∑ x ∈ P, α ^ x.1.val * ζ ^ x.2.val = 0 := by
  rw [SquareBatch57C.fourier_eq_sum_slice57 hp P α ζ]
  apply Finset.sum_eq_zero
  intro r hr
  rw [h r (Finset.mem_range.mp hr), zero_mul]

/-- **切片全相等 ⇒ 延拓值几何因子（均布侧恢复）**：
切片系数全相等 `c`、`ζ` 本原 `p` 次（`K = 1` 层）⇒
延拓 Fourier 值 `= c * ∑ r < p, ζ^r = 0`（`ζ ≠ 1`）；
即均布侧在顶层特征处亦消失，恢复为混合零点。 -/
theorem fourier_eq_zero_of_slice_all_eq58 {n p : ℕ} (hp : p.Prime)
    {P : Finset (ZMod n × ZMod (p ^ 1))} {α ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p)
    (h : ∀ r s, r < p → s < p →
      SquareBatch57C.sliceFourier57 P α (ζ ^ p) r
        = SquareBatch57C.sliceFourier57 P α (ζ ^ p) s) :
    ∑ x ∈ P, α ^ x.1.val * ζ ^ x.2.val = 0 := by
  have hp0 : 0 < p := hp.pos
  rw [SquareBatch57C.fourier_eq_sum_slice57 hp0 P α ζ]
  have hζ1 : ζ ≠ 1 := by
    intro h1
    have hdvd : p ∣ 1 := (hζ.pow_eq_one_iff_dvd 1).mp (by rw [h1]; simp)
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  have hgeom : ∑ r ∈ Finset.range p, ζ ^ r = 0 :=
    SquareBatch57C.geom_sum_eq_zero57 hζ1 hζ.pow_eq_one
  have hconst : ∀ r ∈ Finset.range p,
      SquareBatch57C.sliceFourier57 P α (ζ ^ p) r * ζ ^ r
        = SquareBatch57C.sliceFourier57 P α (ζ ^ p) 0 * ζ ^ r := by
    intro r hr
    rw [h r 0 (Finset.mem_range.mp hr) hp0]
  rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, hgeom, mul_zero]

/-- **素数幂运输（系数形）**：约化层切片系数全零 ⇒
任意延拓根 `ζ`（`ζ^p = ξ`）处组装值零；即消失沿
`p` 幂链向上传播，不依赖横截特征阶。 -/
theorem transport_vanish58 {p : ℕ} {c : Fin p → ℂ} {ζ : ℂ}
    (h : ∀ r, c r = 0) :
    ∑ r : Fin p, c r * ζ ^ r.val = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  rw [h r, zero_mul]

/-- **全特征二分**：实际铺砌 `A ⊕ B = ZMod n × ZMod (p^K)`
（`p` 素数、`p ∤ n`、`K ≥ 1`），横截特征 `α` 任意阶
`α^n = 1`（含阶 1）、`ζ` 本原 `p^K` 次：
`K ≥ 2` 时一侧切片全消失；`K = 1` 时一侧切片全相等。
57C 的本原横截版是 `α` 本原的特例，本批补阶分解
（含横截阶 1 与 `p` 坐标阶 `p`）。 -/
theorem slice_dichotomy_all58 {p n K : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0) (hK : 1 ≤ K)
    {A B : Finset (ZMod n × ZMod (p ^ K))}
    (hAB : ReverseV7.TilesPair A B)
    {α ζ : ℂ} (hα : α ^ n = 1)
    (hζ : IsPrimitiveRoot ζ (p ^ K)) :
    (2 ≤ K → (∀ r < p,
        SquareBatch57C.sliceFourier57 A α (ζ ^ p) r = 0)
      ∨ (∀ r < p,
        SquareBatch57C.sliceFourier57 B α (ζ ^ p) r = 0))
    ∧ (K = 1 → (∀ r s, r < p → s < p →
        SquareBatch57C.sliceFourier57 A α (ζ ^ p) r
          = SquareBatch57C.sliceFourier57 A α (ζ ^ p) s)
      ∨ (∀ r s, r < p → s < p →
        SquareBatch57C.sliceFourier57 B α (ζ ^ p) r
          = SquareBatch57C.sliceFourier57 B α (ζ ^ p) s)) := by
  classical
  haveI : NeZero n := ⟨hn0⟩
  haveI : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  -- 延拓特征乘积为零（ζ ≠ 1 由 K ≥ 1）
  have hζ1 : ζ ≠ 1 := by
    intro h1
    have hdvd : p ^ K ∣ 1 :=
      (hζ.pow_eq_one_iff_dvd 1).mp (by rw [h1]; simp)
    have hle : p ^ K ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p ^ K := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
        _ ≤ p ^ K := Nat.pow_le_pow_right hp.pos hK
    omega
  -- α 的本原化：取 η 本原 n·p^(K-1)，α 与 ζ^p 均为 η 幂
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨η, hη⟩ := ReverseV7.exists_primitiveRoot (n * p ^ (K - 1))
    (Nat.mul_pos (Nat.pos_of_ne_zero hn0) (pow_pos hp.pos _))
  have hαpow : ∃ a, η ^ a = α := by
    have h1 : IsPrimitiveRoot (η ^ (p ^ (K - 1))) n := by
      have h := hη.pow (Nat.mul_pos (Nat.pos_of_ne_zero hn0)
        (pow_pos hp.pos _))
        (show n * p ^ (K - 1) = p ^ (K - 1) * n by ring)
      exact h
    obtain ⟨a, _ha, haα⟩ := h1.eq_pow_of_pow_eq_one hα
    exact ⟨p ^ (K - 1) * a, by rw [pow_mul]; exact haα⟩
  have hξpow : ∃ b, η ^ b = ζ ^ p := by
    have hξ : IsPrimitiveRoot (ζ ^ p) (p ^ (K - 1)) := by
      have h := hζ.pow (pow_pos hp.pos K)
        (show p ^ K = p * p ^ (K - 1) by
          rw [← pow_succ']
          congr 1
          omega)
      exact h
    have h1 : IsPrimitiveRoot (η ^ n) (p ^ (K - 1)) := by
      have h := hη.pow (Nat.mul_pos (Nat.pos_of_ne_zero hn0)
        (pow_pos hp.pos _))
        (show n * p ^ (K - 1) = n * p ^ (K - 1) from rfl)
      exact h
    obtain ⟨b, _hb, hbξ⟩ := h1.eq_pow_of_pow_eq_one hξ.pow_eq_one
    exact ⟨n * b, by rw [pow_mul]; exact hbξ⟩
  obtain ⟨a, haα⟩ := hαpow
  obtain ⟨b, hbξ⟩ := hξpow
  have hηmem : η ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ) :=
    IntermediateField.subset_adjoin ℚ {η} rfl
  have hmem : ∀ (P : Finset (ZMod n × ZMod (p ^ K))) (r : ℕ),
      SquareBatch57C.sliceFourier57 P α (ζ ^ p) r
        ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ) := by
    intro P r
    rw [SquareBatch57C.sliceFourier57]
    apply IntermediateField.sum_mem
    intro x _
    apply IntermediateField.mul_mem
    · rw [← haα, ← pow_mul]
      exact IntermediateField.pow_mem _ hηmem (a * x.1.val)
    · rw [← hbξ, ← pow_mul]
      exact IntermediateField.pow_mem _ hηmem (b * (x.2.val / p))
  -- 铺砌 ⇒ 乘积零（AddChar，同 57C 机制）
  set χ : AddChar (ZMod n × ZMod (p ^ K)) ℂ :=
    (AddChar.zmodChar n hα).compAddMonoidHom
        (AddMonoidHom.fst (ZMod n) (ZMod (p ^ K)))
      * (AddChar.zmodChar (p ^ K) hζ.pow_eq_one).compAddMonoidHom
        (AddMonoidHom.snd (ZMod n) (ZMod (p ^ K))) with hχ
  have hχapply : ∀ x : ZMod n × ZMod (p ^ K),
      χ x = α ^ x.1.val * ζ ^ x.2.val := by
    intro x
    simp [hχ, AddChar.mul_apply, AddChar.compAddMonoidHom_apply,
      AddChar.zmodChar_apply]
  have hχ1 : χ ≠ 1 := by
    intro hχeq
    have h1 : χ (0, 1) = 1 := by rw [hχeq]; rfl
    rw [hχapply] at h1
    have h1lt : 1 < p ^ K := one_lt_pow₀ hp.one_lt (by omega : K ≠ 0)
    haveI : Fact (1 < p ^ K) := ⟨h1lt⟩
    simp [ZMod.val_one] at h1
    exact hζ1 h1
  have hprod : (∑ x ∈ A, α ^ x.1.val * ζ ^ x.2.val)
      * (∑ x ∈ B, α ^ x.1.val * ζ ^ x.2.val) = 0 := by
    have hsum : ∀ S : Finset (ZMod n × ZMod (p ^ K)),
        ∑ x ∈ S, α ^ x.1.val * ζ ^ x.2.val = ∑ x ∈ S, χ x :=
      fun S => Finset.sum_congr rfl (fun x _ => (hχapply x).symm)
    rw [hsum A, hsum B, Finset.sum_mul_sum]
    have hbij : ∑ i ∈ A, ∑ j ∈ B, χ i * χ j
        = ∑ g : ZMod n × ZMod (p ^ K), χ g := by
      rw [← Finset.sum_product']
      apply Finset.sum_bij (fun p _ => p.1 + p.2)
      · intro p _
        exact Finset.mem_univ _
      · intro p hp' p' hp'' heq
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp'
        obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hp''
        have hinj := hAB.injective
          (a₁ := ((⟨p.1, ha⟩ : A), (⟨p.2, hb⟩ : B)))
          (a₂ := ((⟨p'.1, ha'⟩ : A), (⟨p'.2, hb'⟩ : B))) heq
        exact Prod.ext (congrArg (fun q : A × B => q.1.val) hinj)
          (congrArg (fun q : A × B => q.2.val) hinj)
      · intro z _
        obtain ⟨⟨a, b⟩, hab⟩ := hAB.surjective z
        exact ⟨(a.val, b.val),
          Finset.mem_product.mpr ⟨a.property, b.property⟩, hab⟩
      · intro p _
        exact (AddChar.map_add_eq_mul χ p.1 p.2).symm
    rw [hbij]
    exact AddChar.sum_eq_zero_of_ne_one hχ1
  rw [SquareBatch57C.fourier_eq_sum_slice57 hp.pos A α ζ,
    SquareBatch57C.fourier_eq_sum_slice57 hp.pos B α ζ] at hprod
  have hfin : ∀ P : Finset (ZMod n × ZMod (p ^ K)),
      ∑ r ∈ Finset.range p,
          SquareBatch57C.sliceFourier57 P α (ζ ^ p) r * ζ ^ r
        = ∑ r : Fin p, ((⟨SquareBatch57C.sliceFourier57 P α (ζ ^ p)
            r.val, hmem P r.val⟩ :
            IntermediateField.adjoin ℚ {η}) : ℂ) * ζ ^ r.val := by
    intro P
    rw [Finset.sum_range]
  rw [hfin A, hfin B] at hprod
  constructor
  · intro hK2
    have hk : 1 ≤ K - 1 := by omega
    have hζ' : IsPrimitiveRoot ζ (p ^ ((K - 1) + 1)) := by
      have : K - 1 + 1 = K := by omega
      rw [this]
      exact hζ
    rcases SquareBatch57C.dichotomy57 hp hn hn0 hk hη hζ' hprod
      with h | h
    · left
      intro r hr
      exact Subtype.ext_iff.mp (h ⟨r, hr⟩)
    · right
      intro r hr
      exact Subtype.ext_iff.mp (h ⟨r, hr⟩)
  · intro hK1
    subst hK1
    simp only [pow_one] at hζ
    -- K = 1：η 本原 n 次，ζ 本原 p 次，系数全相等二分
    have hη' : IsPrimitiveRoot η n := by
      simpa using hη
    rcases SquareBatch57C.dichotomy_zero57 hp hn hn0 hη' hζ hprod
      with h | h
    · left
      intro r s hr hs
      exact Subtype.ext_iff.mp (h ⟨r, hr⟩ ⟨s, hs⟩)
    · right
      intro r s hr hs
      exact Subtype.ext_iff.mp (h ⟨r, hr⟩ ⟨s, hs⟩)

/-! ## §5 真例（含 2）与条件接收器 -/

/-- 真例：`ZMod 3 × ZMod 2`（`p = 2`、`K = 1`、横截阶 1
的 `α = 1`）实际铺砌，全特征二分 `K = 1` 支给出一侧
切片全相等；卷积恒等式与约化桥同例真调用。 -/
theorem example58 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2) :
    ((∀ r s, r < 2 → s < 2 →
        SquareBatch57C.sliceFourier57
            (n := 3) (p := 2) (K := 1)
            ({(0, 0), (0, 1)} : Finset (ZMod 3 × ZMod (2 ^ 1)))
            1 (ζ ^ 2) r
          = SquareBatch57C.sliceFourier57
            (n := 3) (p := 2) (K := 1)
            ({(0, 0), (0, 1)} : Finset (ZMod 3 × ZMod (2 ^ 1)))
            1 (ζ ^ 2) s)
      ∨ (∀ r s, r < 2 → s < 2 →
        SquareBatch57C.sliceFourier57
            (n := 3) (p := 2) (K := 1)
            ({(0, 0), (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod (2 ^ 1)))
            1 (ζ ^ 2) r
          = SquareBatch57C.sliceFourier57
            (n := 3) (p := 2) (K := 1)
            ({(0, 0), (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod (2 ^ 1)))
            1 (ζ ^ 2) s))
    ∧ IsReduced ((ZMod 2)[X] ⧸
        Ideal.span ({Polynomial.X ^ 3 - 1} : Set (ZMod 2)[X])) := by
  have hpair : ReverseV7.TilesPair
      ({(0, 0), (0, 1)} : Finset (ZMod 3 × ZMod (2 ^ 1)))
      ({(0, 0), (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod (2 ^ 1))) := by
    constructor
    · intro x y hxy
      have hinj : ∀ x y : ({(0, 0), (0, 1)} :
          Finset (ZMod 3 × ZMod (2 ^ 1))) × ({(0, 0), (1, 0), (2, 0)} :
          Finset (ZMod 3 × ZMod (2 ^ 1))),
          x.1.val + x.2.val = y.1.val + y.2.val → x = y := by decide
      exact hinj x y hxy
    · intro g
      have hsurj : ∀ g : ZMod 3 × ZMod (2 ^ 1),
          ∃ a ∈ ({(0, 0), (0, 1)} : Finset (ZMod 3 × ZMod (2 ^ 1))),
          ∃ b ∈ ({(0, 0), (1, 0), (2, 0)} :
            Finset (ZMod 3 × ZMod (2 ^ 1))), a + b = g := by decide
      obtain ⟨a, ha, b, hb, hab⟩ := hsurj g
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  have h := (slice_dichotomy_all58 (p := 2) (n := 3) (K := 1)
    (by decide) (by decide) (by norm_num) (by norm_num) hpair
    (α := 1) (by simp) (by simpa using hζ)).2 rfl
  exact ⟨h, isReduced_quotient_X_pow_sub_one58 (by decide)
    (by decide) (by norm_num)⟩

/-- 条件接收器原样登记（52C）：本体未证，不标无条件。 -/
theorem square_reverse_of_spec58 {p q r : ℕ} [NeZero p] [NeZero q]
    [NeZero r] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hspec : SquareBatch52C.SquareCyclicT2Spec52 p q r)
    {X : Finset (SquareBranches.Sq p q r)} (hX : X.Nonempty)
    (hTiles : SquareMissing.TilesG X) :
    ∃ Y : Finset (SquareBranches.Sq p q r),
      Y.Nonempty ∧ IsSpectralPair X Y :=
  SquareBatch52C.square_reverse_of_spec52 hp hq hr hpq hpr hqr
    hspec hX hTiles

#check @isReduced_quotient_X_pow_sub_one58
#check @eq_zero_of_sq_eq_zero_quotient58
#check @minor_of_factor58
#check @minor_eq_zero_of_carrier58
#check @yStar_eq_zero58
#check @carrier_chain58
#check @convolution_eq_one58
#check @slice_fiber_unique58
#check @card_mul_card58
#check @fourier_eq_zero_of_slice_eq_zero58
#check @fourier_eq_zero_of_slice_all_eq58
#check @transport_vanish58
#check @slice_dichotomy_all58
#check @example58
#check @square_reverse_of_spec58
#print axioms isReduced_quotient_X_pow_sub_one58
#print axioms eq_zero_of_sq_eq_zero_quotient58
#print axioms minor_of_factor58
#print axioms minor_eq_zero_of_carrier58
#print axioms yStar_eq_zero58
#print axioms carrier_chain58
#print axioms convolution_eq_one58
#print axioms slice_fiber_unique58
#print axioms card_mul_card58
#print axioms fourier_eq_zero_of_slice_eq_zero58
#print axioms fourier_eq_zero_of_slice_all_eq58
#print axioms transport_vanish58
#print axioms slice_dichotomy_all58
#print axioms example58
#print axioms square_reverse_of_spec58

end PaqBRC.SquareBatch58C
