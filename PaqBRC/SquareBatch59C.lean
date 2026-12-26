module

public import PaqBRC.SquareBatch58C

@[expose] public section

/-!
# 三平方 batch59 项 59C：Li 反向 actual carrier + induction

派单：batch59（对方 commit `1056b1b`，基线 batch58 `dcc6457`）59C。
文献：Hu–Li–Wang–Wang–Wu–Zhu, arXiv:2609.14026v2 §3.1–3.2、
§§4–6（v1 编号 (3.4)–(3.17) 与 v2 对应式在下文标注）。
独立形式化论文陈述，不复制外部代码，不把 Theorem 1.1/1.3
或 (T2) 写成 axiom / 未证 Prop supply。

## 设定（actual objects，非抽象 carrier 假设）

`P ⊕ Q = ZMod n × ZMod (p^K)`（`p` 素数、`p ∤ n`、`K ≥ 1`），
且 `Q` 模 `p` 均布的切片形 (3.5)：低位切片
`C_q = digitSlice56 Q q`（`q < p`）基数全相等（纸面由
`Q(1, ζ_p) = 0` (3.1) 推出；本文件以 (3.5) 为实际输入，
不新增供给）。`E_r = digitSlice56 P r`，
`U_{r,q} = elem E_r * elem C_q ∈ ℤ[ZMod n × ZMod (p^{K-1})]`，
`u_{r,q}(h,j)` 为其系数。

## 本批真证

1. **实际 `u_{r,q}` 0/1 输入供给**：系数公式、进位唯一性
   （两对切片分解提升为大群同一分解 ⇒ 相同）、`u ∈ {0,1}`、
   `u = 1 ↔` 存在切片分解。
2. **全特征二分 ⇒ Lemma 3.1 关系**：任意横截特征 `ξ^n = 1`、
   约化特征 `ω^{p^{K-1}} = 1`（任意阶，含平凡）下
   `(ω-1) a_r b_q = 0`、`(a_r-a_r')(b_q-b_q') = 0`，
   其中 `a_r/b_q` 为实际切片 Fourier（消费 57C
   `dichotomy57/dichotomy_zero57`、58C 机制；`ω ≠ 1` 时按
   `ω` 的实际阶 `p^v` 延拓，`ω = 1, ξ ≠ 1` 时模 `Φ_p`，
   `(1,1)` 时用 (3.5)）。
3. **Fourier 反演 ⇒ (3.6)(3.7)**：`u_{r,q}` 与第二坐标无关
   （`(y-1)U_{r,q} = 0` 系数形）、矩形恒等式；进位恒等式
   (3.4) 系数形给出对角和 (3.5') `∑_r u_{r,c-r}(h,0) = 1`。
4. **行/列分类与真实 `X_r/Y_q/f_r/g_q`**（消费 56C
   `row_or_column56`）：`u_{r,q}(h,0) = [X_r](h) + [Y_q](h)`，
   `ZMod n` 被 `X_r` 与 `Y_q` 分划；投影掩码
   `e_r c_q = L (f_r + g_q)`（(3.14)，`L = p^{K-1}`）。
5. **`Y_*` 真排除（模 `p`）**：非零因子消去 `L²` 得 minor
   `(f_r-f_0)(g_q-g_0) = 0`（整数群环，(3.15)）；模 `p`
   minor 求和（56C `minor_sum56`）得 `[X_*][Y_*] = 0`；
   `|Y_q|` 全相等（基数论证，`b = |C_q| > 0`）⇒
   `p ∣ |Y_*|` ⇒ `[Y_*]² = 0`（56C `sq_eq_zero56`）；
   Frobenius `[Y_*]^p = [p•Y_*]`（`p ∤ n` 时 `p•` 单射、
   系数 0/1）⇒ `Y_* = ∅`。这是 58C 约化桥的实际消费形，
   不断言抽象模型约化。
6. **字面载体恒等式 (3.17)/(3.8)**：
   `U_{r,q} = H_L * f_r^lift = elem (X_r ×ˢ univ)`，
   `ZMod n = ⊔_r X_r`，其中 `H_L = elem ({0} ×ˢ univ)`。
7. **Theorem 3.3 common complement**：`F_η = ∑_r y^{ηr} E_r`
   系数 0/1（非负 + 与非空 `C_q` 卷积恒 1），实际集
   `D_η` 满足 `D_η ⊕ C_q = ZMod n × ZMod (p^{K-1})` 对
   全部 `q < p`；投影系数形 (3.11)。
8. **§§4–5 恢复**：纯/混合零点恢复（组装零 ⇒ 切片零，
   消费 57C 系数消失；切片零 ⇒ 组装零，消费 58C）；
   carrier Fourier 公式与 `η` 选择（Prop 4.3 核心：
   组装非零 ⇒ 存在 `η < p` 使 `D_η` 混合值非零，
   消费 56C 插值唯一性）；下降一步（descent）实际接口。
9. 含 2 真例 + `SquareCyclicT2Spec52` 条件接收器登记。

## 残余（精确登记，不标反向顶层过 Lean）

`SquareCyclicT2Spec52` 本体仍未证。从本批 actual carrier
到任意指数 (T2) 还差：(i) Lemma 4.1 传递（`u ≠ p` 素数幂
因子经 common complement 保留，模 `1-ζ` 论证）；
(ii) CRT 坐标 `κ_K` 与字面循环群 `ZMod M` 之间的运输
（mask 多项式分圆整除性与双变量求值的对应 (2.3)(2.4)）；
(iii) 每步下降时按 Lemma 2.2 分配选择均布因子与
Prop 5.1 的最小反例归纳组装到 `PolyT2Spec52`。
本批闭合的是 §3.1–3.2 实际载体构造、(3.8) 字面恒等式、
common complement、§4.2/4.3 恢复核心与下降接口；
上述 (i)–(iii) 未形式化，不以新 supply 冒充。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch59C

open Finset Polynomial Classical

/-! ## §1 实际切片、载体乘积与 `u_{r,q}` -/

/-- 通用系数环上的实际集 mask（`SquareBatch40C.elem` 的
任意交换环版，同一构造）。 -/
noncomputable def elem59 {R G : Type*} [CommRing R] [AddCommGroup G]
    (S : Finset G) : AddMonoidAlgebra R G :=
  ∑ a ∈ S, AddMonoidAlgebra.single a 1

/-- 常数 mask `H_G`（每系数 1）。 -/
noncomputable def oneG59 {R G : Type*} [CommRing R] [AddCommGroup G]
    [Fintype G] : AddMonoidAlgebra R G :=
  ∑ g : G, AddMonoidAlgebra.single g 1

theorem coeff_elem59 {R G : Type*} [CommRing R] [AddCommGroup G]
    [DecidableEq G] (S : Finset G) (z : G) :
    (elem59 S : AddMonoidAlgebra R G).coeff z
      = if z ∈ S then 1 else 0 := by
  classical
  rw [elem59, AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_ite_eq' S z (fun _ => (1 : R))]

theorem coeff_oneG59 {R G : Type*} [CommRing R] [AddCommGroup G]
    [Fintype G] [DecidableEq G] (z : G) :
    (oneG59 : AddMonoidAlgebra R G).coeff z = 1 := by
  classical
  rw [oneG59, AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_ite_eq' Finset.univ z (fun _ => (1 : R))]
  simp

theorem coeff_add59 {R G : Type*} [CommRing R] [AddCommGroup G]
    (f g : AddMonoidAlgebra R G) (h : G) :
    (f + g).coeff h = f.coeff h + g.coeff h := rfl

theorem coeff_sub59 {R G : Type*} [CommRing R] [AddCommGroup G]
    (f g : AddMonoidAlgebra R G) (h : G) :
    (f - g).coeff h = f.coeff h - g.coeff h := rfl

theorem coeff_neg59 {R G : Type*} [CommRing R] [AddCommGroup G]
    (f : AddMonoidAlgebra R G) (h : G) :
    (-f).coeff h = -f.coeff h := rfl

theorem coeff_smul59 {R G : Type*} [CommRing R] [AddCommGroup G]
    (a : R) (f : AddMonoidAlgebra R G) (h : G) :
    (a • f).coeff h = a * f.coeff h := rfl

/-- `ZMod m` 的有限全集候选（`m = 0` 时为空，避免 `Fintype`
实例缺失；`NeZero m` 时即 `univ`）。 -/
noncomputable def univZMod59 (m : ℕ) : Finset (ZMod m) :=
  (Finset.range m).image (fun i => ((i : ℕ) : ZMod m))

theorem univZMod59_eq_univ {m : ℕ} [NeZero m] :
    univZMod59 m = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro z
  rw [univZMod59, Finset.mem_image]
  exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z),
    ZMod.natCast_zmod_val z⟩

/-- 实际低位切片 `E_r`（Li (3.2)）。 -/
def sliceE59 {n p K : ℕ} (P : Finset (ZMod n × ZMod (p ^ K)))
    (r : ℕ) : Finset (ZMod n × ZMod (p ^ (K - 1))) :=
  SquareBatch56C.digitSlice56 P r

/-- 实际低位切片 `C_q`（Li (3.3)）。 -/
def sliceC59 {n p K : ℕ} (Q : Finset (ZMod n × ZMod (p ^ K)))
    (q : ℕ) : Finset (ZMod n × ZMod (p ^ (K - 1))) :=
  SquareBatch56C.digitSlice56 Q q

/-- 实际切片乘积 `U_{r,q} = E_r C_q`（Li §3.1）。 -/
noncomputable def U59 {n p K : ℕ}
    (P Q : Finset (ZMod n × ZMod (p ^ K))) (r q : ℕ) :
    AddMonoidAlgebra ℤ (ZMod n × ZMod (p ^ (K - 1))) :=
  elem59 (sliceE59 P r) * elem59 (sliceC59 Q q)

/-- 实际二元矩阵系数 `u_{r,q}(z)`（Li §3.2 的 `u_{r,q}(h)`，
此处保留第二坐标 `j`，§3 证与 `j` 无关）。 -/
noncomputable def u59 {n p K : ℕ} (P Q : Finset (ZMod n × ZMod (p ^ K)))
    (r q : ℕ) (z : ZMod n × ZMod (p ^ (K - 1))) : ℤ :=
  (U59 P Q r q).coeff z

/-- `elem` 乘积系数公式（任意交换环）：分解计数。 -/
theorem coeff_elem59_mul {R G : Type*} [CommRing R] [AddCommGroup G]
    [DecidableEq G] (S T : Finset G) (z : G) :
    (elem59 S * elem59 T : AddMonoidAlgebra R G).coeff z
      = ∑ a ∈ S, ∑ b ∈ T, (if a + b = z then (1 : R) else 0) := by
  classical
  have hprod : (elem59 S * elem59 T : AddMonoidAlgebra R G)
      = ∑ p ∈ S ×ˢ T, AddMonoidAlgebra.single (p.1 + p.2) (1 : R) := by
    rw [elem59, elem59, Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p _
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
  rw [hprod, AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_product]

/-- `u_{r,q}` 系数公式：切片分解计数。 -/
theorem u59_eq_sum {n p K : ℕ}
    (P Q : Finset (ZMod n × ZMod (p ^ K))) (r q : ℕ)
    (z : ZMod n × ZMod (p ^ (K - 1))) :
    u59 P Q r q z
      = ∑ a ∈ sliceE59 P r, ∑ b ∈ sliceC59 Q q,
          (if a + b = z then (1 : ℤ) else 0) :=
  coeff_elem59_mul _ _ _

/-- `u = 1` ⇒ 存在切片分解（指示子和为 1，无需铺砌）。 -/
theorem exists_decomp59 {n p K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))} {r q : ℕ}
    {z : ZMod n × ZMod (p ^ (K - 1))} (hu : u59 P Q r q z = 1) :
    ∃ a ∈ sliceE59 P r, ∃ b ∈ sliceC59 Q q, a + b = z := by
  classical
  by_contra hcon
  push Not at hcon
  rw [u59_eq_sum, Finset.sum_eq_zero (fun a ha =>
    Finset.sum_eq_zero (fun b hb => by
      rw [if_neg (hcon a ha b hb)]))] at hu
  exact zero_ne_one hu

/-- 切片点提升：`a ∈ E_r` ⇒ 存在 `x ∈ P`，低位数字 `r`，
`a = (x.1, x.2.val / p)`。 -/
theorem exists_lift_sliceE59 {n p K : ℕ}
    {P : Finset (ZMod n × ZMod (p ^ K))} {r : ℕ}
    {a : ZMod n × ZMod (p ^ (K - 1))} (ha : a ∈ sliceE59 P r) :
    ∃ x ∈ P, x.2.val % p = r
      ∧ a = (x.1, ((x.2.val / p : ℕ) : ZMod (p ^ (K - 1)))) := by
  classical
  rw [sliceE59, SquareBatch56C.digitSlice56] at ha
  obtain ⟨x, hx, hax⟩ := Finset.mem_image.mp ha
  obtain ⟨hxP, hxr⟩ := Finset.mem_filter.mp hx
  exact ⟨x, hxP, hxr, hax.symm⟩

theorem exists_lift_sliceC59 {n p K : ℕ}
    {Q : Finset (ZMod n × ZMod (p ^ K))} {q : ℕ}
    {b : ZMod n × ZMod (p ^ (K - 1))} (hb : b ∈ sliceC59 Q q) :
    ∃ y ∈ Q, y.2.val % p = q
      ∧ b = (y.1, ((y.2.val / p : ℕ) : ZMod (p ^ (K - 1)))) := by
  classical
  rw [sliceC59, SquareBatch56C.digitSlice56] at hb
  obtain ⟨y, hy, hby⟩ := Finset.mem_image.mp hb
  obtain ⟨hyQ, hyq⟩ := Finset.mem_filter.mp hy
  exact ⟨y, hyQ, hyq, hby.symm⟩

/-- 切片点在切片中（逆向）：`x ∈ P` 低位数字 `r` ⇒
`(x.1, x.2.val / p) ∈ E_r`。 -/
theorem mem_sliceE59_of_mem {n p K : ℕ}
    {P : Finset (ZMod n × ZMod (p ^ K))} {x : ZMod n × ZMod (p ^ K)}
    (hx : x ∈ P) :
    (x.1, ((x.2.val / p : ℕ) : ZMod (p ^ (K - 1))))
      ∈ sliceE59 P (x.2.val % p) := by
  classical
  rw [sliceE59, SquareBatch56C.digitSlice56]
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩

theorem mem_sliceC59_of_mem {n p K : ℕ}
    {Q : Finset (ZMod n × ZMod (p ^ K))} {y : ZMod n × ZMod (p ^ K)}
    (hy : y ∈ Q) :
    (y.1, ((y.2.val / p : ℕ) : ZMod (p ^ (K - 1))))
      ∈ sliceC59 Q (y.2.val % p) := by
  classical
  rw [sliceC59, SquareBatch56C.digitSlice56]
  exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩, rfl⟩

/-- 高位代表元范围：`x.2.val / p < p^{K-1}`（`p ≥ 2, K ≥ 1`）。 -/
theorem div_lt59 {p K : ℕ} (hp : 2 ≤ p) (hK : 1 ≤ K)
    (x : ZMod (p ^ K)) : x.val / p < p ^ (K - 1) := by
  haveI : NeZero (p ^ K) := ⟨pow_ne_zero K (by omega)⟩
  apply Nat.div_lt_of_lt_mul
  have hxv : x.val < p ^ K := ZMod.val_lt x
  have hpow : p ^ K = p * p ^ (K - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

/-- **进位唯一性**：实际铺砌下，同一 `(r,q)` 的两对切片分解
若和相同则逐对相同（提升为大群同一分解，唯一进位）。 -/
theorem pair_unique59 {p n K : ℕ} (hp : 2 ≤ p) (hK : 1 ≤ K)
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (hPQ : ReverseV7.TilesPair P Q) {r q : ℕ}
    {a a' : ZMod n × ZMod (p ^ (K - 1))}
    {b b' : ZMod n × ZMod (p ^ (K - 1))}
    (ha : a ∈ sliceE59 P r) (hb : b ∈ sliceC59 Q q)
    (ha' : a' ∈ sliceE59 P r) (hb' : b' ∈ sliceC59 Q q)
    (hsum : a + b = a' + b') : a = a' ∧ b = b' := by
  classical
  obtain ⟨x, hxP, hxr, rfl⟩ := exists_lift_sliceE59 ha
  obtain ⟨y, hyQ, hyq, rfl⟩ := exists_lift_sliceC59 hb
  obtain ⟨x', hx'P, hx'r, rfl⟩ := exists_lift_sliceE59 ha'
  obtain ⟨y', hy'Q, hy'q, rfl⟩ := exists_lift_sliceC59 hb'
  haveI : NeZero (p ^ K) := ⟨pow_ne_zero K (by omega)⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ (by omega)⟩
  -- 第二坐标高位和在 ZMod (p^{K-1}) 中相等
  have h2 : ((x.2.val / p : ℕ) : ZMod (p ^ (K - 1)))
        + ((y.2.val / p : ℕ) : ZMod (p ^ (K - 1)))
      = ((x'.2.val / p : ℕ) : ZMod (p ^ (K - 1)))
        + ((y'.2.val / p : ℕ) : ZMod (p ^ (K - 1))) :=
    congrArg Prod.snd hsum
  have h1 : x.1 + y.1 = x'.1 + y'.1 := congrArg Prod.fst hsum
  -- 高位和模 p^{K-1} 相等 ⇒ 大群第二坐标和相等
  have hmod : (x.2.val / p + y.2.val / p)
      ≡ (x'.2.val / p + y'.2.val / p) [MOD p ^ (K - 1)] := by
    have hcast : ((x.2.val / p + y.2.val / p : ℕ) : ZMod (p ^ (K - 1)))
        = ((x'.2.val / p + y'.2.val / p : ℕ) : ZMod (p ^ (K - 1))) := by
      push_cast
      exact h2
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hbig2 : x.2 + y.2 = x'.2 + y'.2 := by
    have hx2 : x.2 = ((r + p * (x.2.val / p) : ℕ) : ZMod (p ^ K)) := by
      have hval : x.2.val = r + p * (x.2.val / p) := by
        have hdm := Nat.div_add_mod x.2.val p
        omega
      conv_lhs => rw [← ZMod.natCast_zmod_val x.2, hval]
    have hy2 : y.2 = ((q + p * (y.2.val / p) : ℕ) : ZMod (p ^ K)) := by
      have hval : y.2.val = q + p * (y.2.val / p) := by
        have hdm := Nat.div_add_mod y.2.val p
        omega
      conv_lhs => rw [← ZMod.natCast_zmod_val y.2, hval]
    have hx'2 : x'.2 = ((r + p * (x'.2.val / p) : ℕ) : ZMod (p ^ K)) := by
      have hval : x'.2.val = r + p * (x'.2.val / p) := by
        have hdm := Nat.div_add_mod x'.2.val p
        omega
      conv_lhs => rw [← ZMod.natCast_zmod_val x'.2, hval]
    have hy'2 : y'.2 = ((q + p * (y'.2.val / p) : ℕ) : ZMod (p ^ K)) := by
      have hval : y'.2.val = q + p * (y'.2.val / p) := by
        have hdm := Nat.div_add_mod y'.2.val p
        omega
      conv_lhs => rw [← ZMod.natCast_zmod_val y'.2, hval]
    rw [hx2, hy2, hx'2, hy'2, ← Nat.cast_add, ← Nat.cast_add]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    have hmul := hmod.mul_left' p
    have hpow : p * p ^ (K - 1) = p ^ K := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hpow] at hmul
    have e1 : r + p * (x.2.val / p) + (q + p * (y.2.val / p))
        = (r + q) + p * (x.2.val / p + y.2.val / p) := by ring
    have e2 : r + p * (x'.2.val / p) + (q + p * (y'.2.val / p))
        = (r + q) + p * (x'.2.val / p + y'.2.val / p) := by ring
    rw [e1, e2]
    exact Nat.ModEq.add_left _ hmul
  have hbig : x + y = x' + y' := Prod.ext h1 hbig2
  have hinj := hPQ.injective
    (a₁ := ((⟨x, hxP⟩ : P), (⟨y, hyQ⟩ : Q)))
    (a₂ := ((⟨x', hx'P⟩ : P), (⟨y', hy'Q⟩ : Q))) hbig
  have hxx : x = x' := congrArg (fun t : P × Q => t.1.val) hinj
  have hyy : y = y' := congrArg (fun t : P × Q => t.2.val) hinj
  subst hxx
  subst hyy
  exact ⟨rfl, rfl⟩

/-- **`u_{r,q}` 0/1（实际输入供给）**。 -/
theorem u59_zero_or_one {p n K : ℕ} (hp : 2 ≤ p) (hK : 1 ≤ K)
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (hPQ : ReverseV7.TilesPair P Q) (r q : ℕ)
    (z : ZMod n × ZMod (p ^ (K - 1))) :
    u59 P Q r q z = 0 ∨ u59 P Q r q z = 1 := by
  classical
  rw [u59_eq_sum, ← Finset.sum_product']
  set S := (sliceE59 P r ×ˢ sliceC59 Q q).filter
    (fun t => t.1 + t.2 = z) with hS
  have hsum : (∑ t ∈ sliceE59 P r ×ˢ sliceC59 Q q,
        (if t.1 + t.2 = z then (1 : ℤ) else 0)) = S.card := by
    rw [hS, Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.sum_filter]
  rw [hsum]
  have hcard : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t ht t' ht'
    obtain ⟨htmem, htz⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht'mem, ht'z⟩ := Finset.mem_filter.mp ht'
    obtain ⟨hta, htb⟩ := Finset.mem_product.mp htmem
    obtain ⟨ht'a, ht'b⟩ := Finset.mem_product.mp ht'mem
    obtain ⟨h1, h2⟩ := pair_unique59 hp hK hPQ hta htb ht'a ht'b
      (by rw [htz, ht'z])
    exact Prod.ext h1 h2
  interval_cases h : S.card <;> simp [h]

/-- `u_{r,q}(z) = 1 ↔` 存在实际切片分解。 -/
theorem u59_eq_one_iff {p n K : ℕ} (hp : 2 ≤ p) (hK : 1 ≤ K)
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (hPQ : ReverseV7.TilesPair P Q) (r q : ℕ)
    (z : ZMod n × ZMod (p ^ (K - 1))) :
    u59 P Q r q z = 1
      ↔ ∃ a ∈ sliceE59 P r, ∃ b ∈ sliceC59 Q q, a + b = z := by
  classical
  constructor
  · intro h1
    by_contra hcon
    push Not at hcon
    rw [u59_eq_sum] at h1
    rw [Finset.sum_eq_zero (fun a ha =>
      Finset.sum_eq_zero (fun b hb => by
        rw [if_neg (hcon a ha b hb)]))] at h1
    exact one_ne_zero h1.symm
  · rintro ⟨a, ha, b, hb, hab⟩
    rcases u59_zero_or_one hp hK hPQ r q z with h0 | h1
    · exfalso
      rw [u59_eq_sum] at h0
      have hle : (1 : ℤ) ≤ ∑ a' ∈ sliceE59 P r,
          ∑ b' ∈ sliceC59 Q q,
            (if a' + b' = z then (1 : ℤ) else 0) := by
        calc (1 : ℤ) = ∑ b' ∈ sliceC59 Q q,
              (if a + b' = z then (1 : ℤ) else 0) := by
              rw [Finset.sum_eq_single b]
              · rw [if_pos hab]
              · intro b' hb' hb'b
                rw [if_neg]
                intro hsum
                obtain ⟨-, h2⟩ := pair_unique59 hp hK hPQ ha hb ha hb'
                  (by rw [hab, hsum])
                exact hb'b h2.symm
              · intro hmem
                exact absurd hb hmem
          _ ≤ ∑ a' ∈ sliceE59 P r, ∑ b' ∈ sliceC59 Q q,
              (if a' + b' = z then (1 : ℤ) else 0) := by
              apply Finset.single_le_sum (f := fun a' =>
                ∑ b' ∈ sliceC59 Q q,
                  (if a' + b' = z then (1 : ℤ) else 0))
              · intro a' _
                apply Finset.sum_nonneg
                intro b' _
                split <;> norm_num
              · exact ha
      omega
    · exact h1


/-! ## §2 全特征二分（Li Lemma 3.1 特征形） -/

/-- 延拓特征乘积为零：实际铺砌、特征非平凡 ⇒ 两侧
Fourier 值乘积为零（58C 机制的一般形）。 -/
theorem char_prod_eq_zero59 {p n K : ℕ} (hp : p.Prime) (hn0 : n ≠ 0)
    (hK : 1 ≤ K)
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (hPQ : ReverseV7.TilesPair P Q)
    {α ζ : ℂ} (hα : α ^ n = 1) (hζ : ζ ^ (p ^ K) = 1)
    (hne : α ≠ 1 ∨ ζ ≠ 1) :
    (∑ x ∈ P, α ^ x.1.val * ζ ^ x.2.val)
      * (∑ x ∈ Q, α ^ x.1.val * ζ ^ x.2.val) = 0 := by
  classical
  haveI : NeZero n := ⟨hn0⟩
  haveI : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  set χ : AddChar (ZMod n × ZMod (p ^ K)) ℂ :=
    (AddChar.zmodChar n hα).compAddMonoidHom
        (AddMonoidHom.fst (ZMod n) (ZMod (p ^ K)))
      * (AddChar.zmodChar (p ^ K) hζ).compAddMonoidHom
        (AddMonoidHom.snd (ZMod n) (ZMod (p ^ K))) with hχ
  have hχapply : ∀ x : ZMod n × ZMod (p ^ K),
      χ x = α ^ x.1.val * ζ ^ x.2.val := by
    intro x
    simp [hχ, AddChar.mul_apply, AddChar.compAddMonoidHom_apply,
      AddChar.zmodChar_apply]
  have hχ1 : χ ≠ 1 := by
    intro hχeq
    rcases hne with hα1 | hζ1
    · have hn2 : 2 ≤ n := by
        by_contra hlt
        interval_cases n
        · exact hn0 rfl
        · simp at hα
          exact hα1 hα
      have h1 : χ (1, 0) = 1 := by rw [hχeq]; rfl
      rw [hχapply] at h1
      haveI : Fact (1 < n) := ⟨hn2⟩
      simp [ZMod.val_one] at h1
      exact hα1 h1
    · have h1 : χ (0, 1) = 1 := by rw [hχeq]; rfl
      rw [hχapply] at h1
      have h1lt : 1 < p ^ K := one_lt_pow₀ hp.one_lt (by omega : K ≠ 0)
      haveI : Fact (1 < p ^ K) := ⟨h1lt⟩
      simp [ZMod.val_one] at h1
      exact hζ1 h1
  have hsum : ∀ S : Finset (ZMod n × ZMod (p ^ K)),
      ∑ x ∈ S, α ^ x.1.val * ζ ^ x.2.val = ∑ x ∈ S, χ x :=
    fun S => Finset.sum_congr rfl (fun x _ => (hχapply x).symm)
  rw [hsum P, hsum Q, Finset.sum_mul_sum]
  have hbij : ∑ i ∈ P, ∑ j ∈ Q, χ i * χ j
      = ∑ g : ZMod n × ZMod (p ^ K), χ g := by
    rw [← Finset.sum_product']
    apply Finset.sum_bij (fun t _ => t.1 + t.2)
    · intro t _
      exact Finset.mem_univ _
    · intro t ht t' ht' heq
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp ht
      obtain ⟨ha', hb'⟩ := Finset.mem_product.mp ht'
      have hinj := hPQ.injective
        (a₁ := ((⟨t.1, ha⟩ : P), (⟨t.2, hb⟩ : Q)))
        (a₂ := ((⟨t'.1, ha'⟩ : P), (⟨t'.2, hb'⟩ : Q))) heq
      exact Prod.ext (congrArg (fun u : P × Q => u.1.val) hinj)
        (congrArg (fun u : P × Q => u.2.val) hinj)
    · intro z _
      obtain ⟨⟨a, b⟩, hab⟩ := hPQ.surjective z
      exact ⟨(a.val, b.val),
        Finset.mem_product.mpr ⟨a.property, b.property⟩, hab⟩
    · intro t _
      exact (AddChar.map_add_eq_mul χ t.1 t.2).symm
  rw [hbij]
  exact AddChar.sum_eq_zero_of_ne_one hχ1

/-- 切片 Fourier 系数落在 `ℚ(η)`（`ξ, ω` 均为 `η` 的幂）。 -/
theorem sliceFourier_mem_adjoin59 {n p K : ℕ}
    (P : Finset (ZMod n × ZMod (p ^ K))) {η ξ ω : ℂ}
    {a b : ℕ} (hξ : η ^ a = ξ) (hω : η ^ b = ω) (r : ℕ) :
    SquareBatch57C.sliceFourier57 P ξ ω r
      ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ) := by
  have hηmem : η ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ) :=
    IntermediateField.subset_adjoin ℚ {η} rfl
  rw [SquareBatch57C.sliceFourier57]
  apply IntermediateField.sum_mem
  intro x _
  apply IntermediateField.mul_mem
  · rw [← hξ, ← pow_mul]
    exact IntermediateField.pow_mem _ hηmem (a * x.1.val)
  · rw [← hω, ← pow_mul]
    exact IntermediateField.pow_mem _ hηmem (b * (x.2.val / p))

/-- `ξ^n = 1`、`η` 本原 `n * p^v` 次（`p ∤ n`）⇒ `ξ` 为
`η` 的幂；`ω^{p^v} = 1` ⇒ `ω` 为 `η` 的幂。 -/
theorem pow_of_primitive59 {p n v : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0)
    {η ξ ω : ℂ} (hη : IsPrimitiveRoot η (n * p ^ v))
    (hξ : ξ ^ n = 1) (hω : ω ^ (p ^ v) = 1) :
    (∃ a, η ^ a = ξ) ∧ (∃ b, η ^ b = ω) := by
  have hpos : 0 < n * p ^ v :=
    Nat.mul_pos (Nat.pos_of_ne_zero hn0) (pow_pos hp.pos v)
  haveI : NeZero n := ⟨hn0⟩
  haveI : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
  constructor
  · have h1 : IsPrimitiveRoot (η ^ (p ^ v)) n := by
      have h := hη.pow hpos
        (show n * p ^ v = p ^ v * n by ring)
      exact h
    obtain ⟨a, _ha, haξ⟩ := h1.eq_pow_of_pow_eq_one hξ
    exact ⟨p ^ v * a, by rw [pow_mul]; exact haξ⟩
  · have h1 : IsPrimitiveRoot (η ^ n) (p ^ v) := by
      have h := hη.pow hpos rfl
      exact h
    obtain ⟨b, _hb, hbω⟩ := h1.eq_pow_of_pow_eq_one hω
    exact ⟨n * b, by rw [pow_mul]; exact hbω⟩

/-- 本原根 `≠ 1`（阶 `≥ 2`）。 -/
theorem primitive_ne_one59 {ζ : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (hζ : IsPrimitiveRoot ζ m) : ζ ≠ 1 := by
  intro h1
  have hdvd : m ∣ 1 := (hζ.pow_eq_one_iff_dvd 1).mp (by rw [h1]; simp)
  have hle : m ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- **全特征二分**：实际铺砌 + (3.5) 均布切片，任意
`ξ^n = 1`、`ω^{p^{K-1}} = 1`：
`ω ≠ 1` 时一侧切片 Fourier 全零；`ω = 1, ξ ≠ 1` 时一侧
全相等；`(1,1)` 时 `Q` 侧全相等（(3.5)）。统一结论为
Lemma 3.1 的两条关系。 -/
theorem char_relations59 {p n K : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0) (hK : 1 ≤ K)
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (hPQ : ReverseV7.TilesPair P Q)
    (hCeq : ∀ q q', q < p → q' < p →
      (sliceC59 Q q).card = (sliceC59 Q q').card)
    {ξ ω : ℂ} (hξ : ξ ^ n = 1) (hω : ω ^ (p ^ (K - 1)) = 1)
    {r r' q q' : ℕ} (hr : r < p) (hr' : r' < p)
    (hq : q < p) (hq' : q' < p) :
    (ω - 1) * (SquareBatch57C.sliceFourier57 P ξ ω r
        * SquareBatch57C.sliceFourier57 Q ξ ω q) = 0
    ∧ (SquareBatch57C.sliceFourier57 P ξ ω r
        - SquareBatch57C.sliceFourier57 P ξ ω r')
      * (SquareBatch57C.sliceFourier57 Q ξ ω q
        - SquareBatch57C.sliceFourier57 Q ξ ω q') = 0 := by
  classical
  by_cases hω1 : ω = 1
  · subst hω1
    refine ⟨by simp, ?_⟩
    by_cases hξ1 : ξ = 1
    · -- (1,1)：Q 侧切片 Fourier = 切片基数，(3.5) 全相等
      subst hξ1
      have hcard : ∀ t < p,
          SquareBatch57C.sliceFourier57 Q 1 1 t
            = ((sliceC59 Q t).card : ℂ) := by
        intro t ht
        rw [SquareBatch57C.sliceFourier57]
        simp only [one_pow, mul_one]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        rw [sliceC59]
        exact (SquareBatch56C.card_digitSlice56 hp.two_le hK Q t ht).symm
      rw [hcard q hq, hcard q' hq', hCeq q q' hq hq', sub_self,
        mul_zero]
    · -- ω = 1, ξ ≠ 1：模 Φ_p 二分
      obtain ⟨θ, hθ⟩ := ReverseV7.exists_primitiveRoot p hp.pos
      obtain ⟨η, hη⟩ := ReverseV7.exists_primitiveRoot n
        (Nat.pos_of_ne_zero hn0)
      obtain ⟨⟨a, haξ⟩, -⟩ := pow_of_primitive59 hp hn hn0
        (v := 0) (ω := 1) (by simpa using hη) hξ (by simp)
      have hmem : ∀ (S : Finset (ZMod n × ZMod (p ^ K))) (t : ℕ),
          SquareBatch57C.sliceFourier57 S ξ 1 t
            ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ) :=
        fun S t => sliceFourier_mem_adjoin59 S haξ (b := 0) (by simp) t
      have hprod : (∑ t : Fin p,
            ((⟨SquareBatch57C.sliceFourier57 P ξ 1 t.val,
              hmem P t.val⟩ :
              IntermediateField.adjoin ℚ {η}) : ℂ) * θ ^ t.val)
          * (∑ t : Fin p,
            ((⟨SquareBatch57C.sliceFourier57 Q ξ 1 t.val,
              hmem Q t.val⟩ :
              IntermediateField.adjoin ℚ {η}) : ℂ) * θ ^ t.val)
          = 0 := by
        have hθK : θ ^ (p ^ K) = 1 := by
          have hdvd : p ∣ p ^ K := dvd_pow_self p (by omega : K ≠ 0)
          obtain ⟨m, hm⟩ := hdvd
          rw [hm, pow_mul, hθ.pow_eq_one, one_pow]
        have hchar := char_prod_eq_zero59 hp hn0 hK hPQ hξ hθK
          (Or.inl hξ1)
        rw [SquareBatch57C.fourier_eq_sum_slice57 hp.pos P ξ θ,
          SquareBatch57C.fourier_eq_sum_slice57 hp.pos Q ξ θ,
          hθ.pow_eq_one] at hchar
        rw [← Fin.sum_univ_eq_sum_range,
          ← Fin.sum_univ_eq_sum_range] at hchar
        exact hchar
      rcases SquareBatch57C.dichotomy_zero57 hp hn hn0 hη hθ hprod
        with h | h
      · have heq : SquareBatch57C.sliceFourier57 P ξ 1 r
            = SquareBatch57C.sliceFourier57 P ξ 1 r' :=
          Subtype.ext_iff.mp (h ⟨r, hr⟩ ⟨r', hr'⟩)
        rw [heq, sub_self, zero_mul]
      · have heq : SquareBatch57C.sliceFourier57 Q ξ 1 q
            = SquareBatch57C.sliceFourier57 Q ξ 1 q' :=
          Subtype.ext_iff.mp (h ⟨q, hq⟩ ⟨q', hq'⟩)
        rw [heq, sub_self, mul_zero]
  · -- ω ≠ 1：按实际阶 p^v 延拓
    have hord_dvd : orderOf ω ∣ p ^ (K - 1) :=
      orderOf_dvd_of_pow_eq_one hω
    obtain ⟨v, hvle, hord⟩ := (Nat.dvd_prime_pow hp).mp hord_dvd
    have hv1 : 1 ≤ v := by
      by_contra hlt
      interval_cases v
      simp at hord
      exact hω1 hord
    have hωprim : IsPrimitiveRoot ω (p ^ v) := by
      rw [IsPrimitiveRoot.iff_orderOf, hord]
    obtain ⟨ζ₀, hζ₀⟩ := ReverseV7.exists_primitiveRoot (p ^ (v + 1))
      (pow_pos hp.pos _)
    have hζ₀p : IsPrimitiveRoot (ζ₀ ^ p) (p ^ v) := by
      have h := hζ₀.pow (pow_pos hp.pos (v + 1))
        (show p ^ (v + 1) = p * p ^ v by rw [pow_succ'])
      exact h
    haveI : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
    obtain ⟨s, _hs, hsω⟩ := hζ₀p.eq_pow_of_pow_eq_one hωprim.pow_eq_one
    have hscop : Nat.Coprime s (p ^ (v + 1)) := by
      have hcopv : Nat.Coprime s (p ^ v) := by
        have hiff := hζ₀p.pow_iff_coprime (pow_pos hp.pos v) s
        rw [← hsω] at hωprim
        exact hiff.mp hωprim
      rw [Nat.coprime_pow_right_iff (by omega : 0 < v + 1)]
      rwa [Nat.coprime_pow_right_iff hv1] at hcopv
    set ζ : ℂ := ζ₀ ^ s with hζdef
    have hζprim : IsPrimitiveRoot ζ (p ^ (v + 1)) :=
      hζ₀.pow_of_coprime s hscop
    have hζp : ζ ^ p = ω := by
      rw [hζdef, ← pow_mul, mul_comm, pow_mul, ← hsω]
    obtain ⟨η, hη⟩ := ReverseV7.exists_primitiveRoot (n * p ^ v)
      (Nat.mul_pos (Nat.pos_of_ne_zero hn0) (pow_pos hp.pos v))
    obtain ⟨⟨a, haξ⟩, ⟨b, hbω⟩⟩ := pow_of_primitive59 hp hn hn0 hη hξ
      hωprim.pow_eq_one
    have hmem : ∀ (S : Finset (ZMod n × ZMod (p ^ K))) (t : ℕ),
        SquareBatch57C.sliceFourier57 S ξ ω t
          ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ) :=
      fun S t => sliceFourier_mem_adjoin59 S haξ hbω t
    have hprod : (∑ t : Fin p,
          ((⟨SquareBatch57C.sliceFourier57 P ξ ω t.val,
            hmem P t.val⟩ :
            IntermediateField.adjoin ℚ {η}) : ℂ) * ζ ^ t.val)
        * (∑ t : Fin p,
          ((⟨SquareBatch57C.sliceFourier57 Q ξ ω t.val,
            hmem Q t.val⟩ :
            IntermediateField.adjoin ℚ {η}) : ℂ) * ζ ^ t.val)
        = 0 := by
      have hζK : ζ ^ (p ^ K) = 1 := by
        apply (hζprim.pow_eq_one_iff_dvd _).mpr
        apply pow_dvd_pow
        omega
      have hζ1 : ζ ≠ 1 := primitive_ne_one59
        (by
          calc 2 ≤ p ^ 1 := by simpa using hp.two_le
            _ ≤ p ^ (v + 1) :=
              Nat.pow_le_pow_right hp.pos (by omega))
        hζprim
      have hchar := char_prod_eq_zero59 hp hn0 hK hPQ hξ hζK
        (Or.inr hζ1)
      rw [SquareBatch57C.fourier_eq_sum_slice57 hp.pos P ξ ζ,
        SquareBatch57C.fourier_eq_sum_slice57 hp.pos Q ξ ζ,
        hζp] at hchar
      rw [← Fin.sum_univ_eq_sum_range,
        ← Fin.sum_univ_eq_sum_range] at hchar
      exact hchar
    rcases SquareBatch57C.dichotomy57 hp hn hn0 hv1 hη hζprim hprod
      with h | h
    · have hzero : SquareBatch57C.sliceFourier57 P ξ ω r = 0 :=
        Subtype.ext_iff.mp (h ⟨r, hr⟩)
      have hzero' : SquareBatch57C.sliceFourier57 P ξ ω r' = 0 :=
        Subtype.ext_iff.mp (h ⟨r', hr'⟩)
      rw [hzero, hzero', zero_mul, mul_zero, sub_self, zero_mul]
      exact ⟨rfl, rfl⟩
    · have hzero : SquareBatch57C.sliceFourier57 Q ξ ω q = 0 :=
        Subtype.ext_iff.mp (h ⟨q, hq⟩)
      have hzero' : SquareBatch57C.sliceFourier57 Q ξ ω q' = 0 :=
        Subtype.ext_iff.mp (h ⟨q', hq'⟩)
      rw [hzero, hzero', mul_zero, mul_zero, sub_self, mul_zero]
      exact ⟨rfl, rfl⟩

/-! ## §3 Fourier 反演、(3.6)(3.7) 与对角和 -/

/-- 乘积群特征（频率 `(s,t)`）。 -/
noncomputable def char59 {n L : ℕ} (s : ZMod n) (t : ZMod L)
    (z : ZMod n × ZMod L) : ℂ :=
  if hn : n ≠ 0 ∧ L ≠ 0 then
    letI : NeZero n := ⟨hn.1⟩
    letI : NeZero L := ⟨hn.2⟩
    ZMod.stdAddChar (s * z.1) * ZMod.stdAddChar (t * z.2)
  else 1

theorem char59_eq_std59 {n L : ℕ} [NeZero n] [NeZero L]
    (s : ZMod n) (t : ZMod L) (z : ZMod n × ZMod L) :
    char59 s t z
      = ZMod.stdAddChar (s * z.1) * ZMod.stdAddChar (t * z.2) := by
  simp [char59, NeZero.ne n, NeZero.ne L]

theorem char59_add {n L : ℕ} (s : ZMod n) (t : ZMod L)
    (z w : ZMod n × ZMod L) :
    char59 s t (z + w) = char59 s t z * char59 s t w := by
  by_cases hn : n ≠ 0 ∧ L ≠ 0
  · haveI : NeZero n := ⟨hn.1⟩
    haveI : NeZero L := ⟨hn.2⟩
    simp only [char59_eq_std59, Prod.fst_add, Prod.snd_add, mul_add,
      AddChar.map_add_eq_mul]
    ring
  · simp [char59, hn]

theorem char59_zero {n L : ℕ} (s : ZMod n) (t : ZMod L) :
    char59 s t 0 = 1 := by
  by_cases hn : n ≠ 0 ∧ L ≠ 0
  · haveI : NeZero n := ⟨hn.1⟩
    haveI : NeZero L := ⟨hn.2⟩
    simp [char59_eq_std59]
  · simp [char59, hn]

/-- `stdAddChar (s * z) = (stdAddChar 1 ^ s.val) ^ z.val`。 -/
theorem stdAddChar_mul_eq_pow59 {n : ℕ} [NeZero n] (s z : ZMod n) :
    ZMod.stdAddChar (s * z)
      = (ZMod.stdAddChar (1 : ZMod n) ^ s.val) ^ z.val := by
  have h1 : s * z = s.val • z := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  have h2 : z = z.val • (1 : ZMod n) := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
  rw [h1, AddChar.map_nsmul_eq_pow, h2, AddChar.map_nsmul_eq_pow,
    ← pow_mul, show (z.val • (1 : ZMod n)) = z by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one],
    ← pow_mul, mul_comm z.val s.val]

theorem char59_eq_pow59 {n L : ℕ} [NeZero n] [NeZero L]
    (s : ZMod n) (t : ZMod L) (z : ZMod n × ZMod L) :
    char59 s t z
      = (ZMod.stdAddChar (1 : ZMod n) ^ s.val) ^ z.1.val
        * (ZMod.stdAddChar (1 : ZMod L) ^ t.val) ^ z.2.val := by
  rw [char59_eq_std59, stdAddChar_mul_eq_pow59, stdAddChar_mul_eq_pow59]

theorem stdAddChar_one_pow_eq_one59 {n : ℕ} [NeZero n] (s : ZMod n) :
    (ZMod.stdAddChar (1 : ZMod n) ^ s.val) ^ n = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  have h : ZMod.stdAddChar (1 : ZMod n) ^ n = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  rw [h, one_pow]

theorem norm_char59 {n L : ℕ} (s : ZMod n) (t : ZMod L)
    (z : ZMod n × ZMod L) : ‖char59 s t z‖ = 1 := by
  by_cases hn : n ≠ 0 ∧ L ≠ 0
  · haveI : NeZero n := ⟨hn.1⟩
    haveI : NeZero L := ⟨hn.2⟩
    simp [char59_eq_std59, ZMod.stdAddChar_apply, Circle.norm_coe]
  · simp [char59, hn]

theorem star_char59_mul59 {n L : ℕ} (s : ZMod n) (t : ZMod L)
    (z w : ZMod n × ZMod L) :
    star (char59 s t z) * char59 s t w = char59 s t (w - z) := by
  have hdecomp : char59 s t w
      = char59 s t z * char59 s t (w - z) := by
    rw [← char59_add]
    congr 2
    abel
  rw [hdecomp, ← mul_assoc]
  have h1 : star (char59 s t z) * char59 s t z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_char59]
    simp
  rw [h1, one_mul]

/-- 特征正交性（乘积群）。 -/
theorem char59_orth {n L : ℕ} [NeZero n] [NeZero L]
    (z w : ZMod n × ZMod L) :
    ∑ s : ZMod n, ∑ t : ZMod L,
        star (char59 s t z) * char59 s t w
      = if z = w then (n * L : ℂ) else 0 := by
  classical
  have hsum : ∀ (m : ℕ) [NeZero m] (δ : ZMod m),
      ∑ a : ZMod m, ZMod.stdAddChar (a * δ)
        = if δ = 0 then (m : ℂ) else 0 := by
    intro m _ δ
    rw [AddChar.sum_mulShift δ (ZMod.isPrimitive_stdAddChar m)]
    by_cases hδ : δ = 0 <;> simp [hδ, ZMod.card m]
  have hfact : (∑ s : ZMod n, ∑ t : ZMod L, char59 s t (w - z))
      = (∑ s : ZMod n, ZMod.stdAddChar (s * (w - z).1))
        * (∑ t : ZMod L, ZMod.stdAddChar (t * (w - z).2)) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    exact char59_eq_std59 s t (w - z)
  rw [Finset.sum_congr rfl (fun s _ =>
    Finset.sum_congr rfl (fun t _ => star_char59_mul59 s t z w)),
    hfact, hsum n (w - z).1, hsum L (w - z).2]
  by_cases he : z = w
  · subst he
    simp
  · have hδ : w - z ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    by_cases h1 : (w - z).1 = 0
    · have h2 : (w - z).2 ≠ 0 := by
        intro h2
        apply hδ
        exact Prod.ext h1 h2
      rw [if_neg h2, mul_zero, if_neg he]
    · rw [if_neg h1, zero_mul, if_neg he]

/-- Fourier 反演（乘积群）。 -/
theorem fourier_inversion59 {n L : ℕ} [NeZero n] [NeZero L]
    (f : ZMod n × ZMod L → ℂ) (z : ZMod n × ZMod L) :
    (n * L : ℂ) * f z
      = ∑ s : ZMod n, ∑ t : ZMod L,
          star (char59 s t z) * ∑ w, char59 s t w * f w := by
  classical
  have hswap : (∑ s : ZMod n, ∑ t : ZMod L,
        star (char59 s t z) * ∑ w, char59 s t w * f w)
      = ∑ w, f w * ∑ s : ZMod n, ∑ t : ZMod L,
          star (char59 s t z) * char59 s t w := by
    calc (∑ s : ZMod n, ∑ t : ZMod L,
            star (char59 s t z) * ∑ w, char59 s t w * f w)
        = ∑ s : ZMod n, ∑ t : ZMod L, ∑ w,
            star (char59 s t z) * (char59 s t w * f w) := by
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.mul_sum]
      _ = ∑ s : ZMod n, ∑ w, ∑ t : ZMod L,
            star (char59 s t z) * (char59 s t w * f w) := by
          apply Finset.sum_congr rfl
          intro s _
          exact Finset.sum_comm
      _ = ∑ w, ∑ s : ZMod n, ∑ t : ZMod L,
            star (char59 s t z) * (char59 s t w * f w) :=
          Finset.sum_comm
      _ = ∑ w, f w * ∑ s : ZMod n, ∑ t : ZMod L,
            star (char59 s t z) * char59 s t w := by
          apply Finset.sum_congr rfl
          intro w _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring
  rw [hswap, Finset.sum_eq_single z]
  · rw [char59_orth z z]
    simp [mul_comm]
  · intro w _ hne
    rw [char59_orth z w, if_neg (Ne.symm hne), mul_zero]
  · simp

/-- Fourier 值全等 ⇒ 函数逐点相等。 -/
theorem eq_of_fourier_eq59 {n L : ℕ} [NeZero n] [NeZero L]
    {f g : ZMod n × ZMod L → ℂ}
    (h : ∀ s t, (∑ w, char59 s t w * f w)
      = ∑ w, char59 s t w * g w) (z : ZMod n × ZMod L) :
    f z = g z := by
  have hne : (n * L : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne L)
  apply mul_left_cancel₀ hne
  rw [fourier_inversion59 f z, fourier_inversion59 g z]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [h s t]

/-- 切片映射在每片上单射（56C 基数证明的单射形）。 -/
theorem slice_injOn59 {p n K : ℕ} (hp : 2 ≤ p) (hK : 1 ≤ K)
    (P : Finset (ZMod n × ZMod (p ^ K))) (r : ℕ) :
    Set.InjOn (fun x : ZMod n × ZMod (p ^ K) =>
      (x.1, ((x.2.val / p : ℕ) : ZMod (p ^ (K - 1)))))
      ↑(P.filter (fun x => x.2.val % p = r)) := by
  classical
  haveI : NeZero (p ^ K) := ⟨pow_ne_zero K (by omega)⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ (by omega)⟩
  intro x hx y hy hxy
  obtain ⟨hxP, hxr⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
  obtain ⟨hyP, hyr⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := hxy
  have hdiv : x.2.val / p = y.2.val / p := by
    have h2' := congrArg ZMod.val h2
    rwa [ZMod.val_natCast_of_lt (div_lt59 hp hK x.2),
      ZMod.val_natCast_of_lt (div_lt59 hp hK y.2)] at h2'
  have hval : x.2.val = y.2.val := by
    have hxdecomp : x.2.val = p * (x.2.val / p) + r := by
      rw [← hxr]
      exact (Nat.div_add_mod x.2.val p).symm.trans (by ring)
    have hydecomp : y.2.val = p * (y.2.val / p) + r := by
      rw [← hyr]
      exact (Nat.div_add_mod y.2.val p).symm.trans (by ring)
    rw [hxdecomp, hydecomp, hdiv]
  exact Prod.ext h1 (ZMod.val_injective _ hval)

/-- 切片特征和 = 切片 Fourier。 -/
theorem sum_char_slice59 {p n K : ℕ} [NeZero n] [NeZero (p ^ (K - 1))]
    (hp : p.Prime) (hn0 : n ≠ 0)
    (hK : 1 ≤ K) (P : Finset (ZMod n × ZMod (p ^ K))) (r : ℕ)
    (s : ZMod n) (t : ZMod (p ^ (K - 1))) :
    ∑ a ∈ sliceE59 P r, char59 s t a
      = SquareBatch57C.sliceFourier57 P
          (ZMod.stdAddChar (1 : ZMod n) ^ s.val)
          (ZMod.stdAddChar (1 : ZMod (p ^ (K - 1))) ^ t.val) r := by
  classical
  haveI : NeZero n := ⟨hn0⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [sliceE59, SquareBatch56C.digitSlice56,
    Finset.sum_image (slice_injOn59 hp.two_le hK P r),
    SquareBatch57C.sliceFourier57]
  apply Finset.sum_congr rfl
  intro x _
  rw [char59_eq_pow59]
  congr 1
  rw [ZMod.val_natCast_of_lt (div_lt59 hp.two_le hK x.2)]

theorem sum_char_sliceC59 {p n K : ℕ} [NeZero n] [NeZero (p ^ (K - 1))]
    (hp : p.Prime) (hn0 : n ≠ 0)
    (hK : 1 ≤ K) (Q : Finset (ZMod n × ZMod (p ^ K))) (q : ℕ)
    (s : ZMod n) (t : ZMod (p ^ (K - 1))) :
    ∑ b ∈ sliceC59 Q q, char59 s t b
      = SquareBatch57C.sliceFourier57 Q
          (ZMod.stdAddChar (1 : ZMod n) ^ s.val)
          (ZMod.stdAddChar (1 : ZMod (p ^ (K - 1))) ^ t.val) q :=
  sum_char_slice59 hp hn0 hK Q q s t

/-- `u_{r,q}` 的 Fourier 值 = 切片 Fourier 乘积。 -/
theorem fourier_u59 {p n K : ℕ} [NeZero n] [NeZero (p ^ (K - 1))]
    (hp : p.Prime) (hn0 : n ≠ 0)
    (hK : 1 ≤ K) (P Q : Finset (ZMod n × ZMod (p ^ K)))
    (r q : ℕ) (s : ZMod n) (t : ZMod (p ^ (K - 1))) :
    (∑ z, char59 s t z * (u59 P Q r q z : ℂ))
      = SquareBatch57C.sliceFourier57 P
          (ZMod.stdAddChar (1 : ZMod n) ^ s.val)
          (ZMod.stdAddChar (1 : ZMod (p ^ (K - 1))) ^ t.val) r
        * SquareBatch57C.sliceFourier57 Q
          (ZMod.stdAddChar (1 : ZMod n) ^ s.val)
          (ZMod.stdAddChar (1 : ZMod (p ^ (K - 1))) ^ t.val) q := by
  classical
  have hcast : ∀ z, (u59 P Q r q z : ℂ)
      = ∑ a ∈ sliceE59 P r, ∑ b ∈ sliceC59 Q q,
          (if a + b = z then (1 : ℂ) else 0) := by
    intro z
    rw [u59_eq_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp
  calc (∑ z, char59 s t z * (u59 P Q r q z : ℂ))
      = ∑ z, ∑ a ∈ sliceE59 P r, ∑ b ∈ sliceC59 Q q,
          char59 s t z * (if a + b = z then (1 : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [hcast z, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
    _ = ∑ a ∈ sliceE59 P r, ∑ b ∈ sliceC59 Q q,
          char59 s t a * char59 s t b := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_eq_single (a + b)]
        · rw [if_pos rfl, mul_one, char59_add]
        · intro z _ hz
          rw [if_neg (Ne.symm hz), mul_zero]
        · simp
    _ = SquareBatch57C.sliceFourier57 P
          (ZMod.stdAddChar (1 : ZMod n) ^ s.val)
          (ZMod.stdAddChar (1 : ZMod (p ^ (K - 1))) ^ t.val) r
        * SquareBatch57C.sliceFourier57 Q
          (ZMod.stdAddChar (1 : ZMod n) ^ s.val)
          (ZMod.stdAddChar (1 : ZMod (p ^ (K - 1))) ^ t.val) q := by
        rw [← Finset.sum_mul_sum, sum_char_slice59 hp hn0 hK P r s t,
          sum_char_sliceC59 hp hn0 hK Q q s t]

/-- 设定缩写：实际铺砌 + (3.5) 下的公共假设包（仅记号，
逐项展开，不新增供给）。 -/
structure CarrierHyp59 (p n K : ℕ)
    (P Q : Finset (ZMod n × ZMod (p ^ K))) : Prop where
  hp : p.Prime
  hn : ¬ p ∣ n
  hn0 : n ≠ 0
  hK : 1 ≤ K
  hPQ : ReverseV7.TilesPair P Q
  hCeq : ∀ q q', q < p → q' < p →
    (sliceC59 Q q).card = (sliceC59 Q q').card

/-- **(3.6) 系数形**：`u_{r,q}` 与第二坐标平移无关。 -/
theorem u59_shift {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) {r q : ℕ} (hr : r < p) (hq : q < p)
    (z : ZMod n × ZMod (p ^ (K - 1))) :
    u59 P Q r q (z + (0, 1)) = u59 P Q r q z := by
  classical
  haveI : NeZero n := ⟨H.hn0⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ H.hp.ne_zero⟩
  have hℂ : (u59 P Q r q (z + (0, 1)) : ℂ) = (u59 P Q r q z : ℂ) := by
    apply eq_of_fourier_eq59 (f := fun w => (u59 P Q r q (w + (0, 1)) : ℂ))
      (g := fun w => (u59 P Q r q w : ℂ)) _ z
    intro s t
    set ξ : ℂ := ZMod.stdAddChar (1 : ZMod n) ^ s.val with hξdef
    set ω : ℂ := ZMod.stdAddChar (1 : ZMod (p ^ (K - 1))) ^ t.val
      with hωdef
    have hξ : ξ ^ n = 1 := stdAddChar_one_pow_eq_one59 s
    have hω : ω ^ (p ^ (K - 1)) = 1 := stdAddChar_one_pow_eq_one59 t
    have hω0 : ω ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_ne_zero _ H.hp.ne_zero)] at hω
      exact zero_ne_one hω
    have hrel := (char_relations59 H.hp H.hn H.hn0 H.hK H.hPQ H.hCeq
      hξ hω hr hr hq hq).1
    have hF : (∑ w, char59 s t w * (u59 P Q r q w : ℂ))
        = SquareBatch57C.sliceFourier57 P ξ ω r
          * SquareBatch57C.sliceFourier57 Q ξ ω q :=
      fourier_u59 H.hp H.hn0 H.hK P Q r q s t
    -- 平移侧 Fourier
    have hshift : (∑ w, char59 s t w * (u59 P Q r q (w + (0, 1)) : ℂ))
        = char59 s t (-(0, 1))
          * ∑ w, char59 s t w * (u59 P Q r q w : ℂ) := by
      rw [Finset.mul_sum]
      symm
      calc (∑ w, char59 s t (-(0, 1))
            * (char59 s t w * (u59 P Q r q w : ℂ)))
          = ∑ w, char59 s t (w - (0, 1)) * (u59 P Q r q w : ℂ) := by
            apply Finset.sum_congr rfl
            intro w _
            have hpt : -(0, 1) + w = w - (0, 1) := by abel
            rw [← mul_assoc, ← char59_add, hpt]
        _ = ∑ w, char59 s t w * (u59 P Q r q (w + (0, 1)) : ℂ) := by
            have hcomp : (∑ w, char59 s t w
                  * (u59 P Q r q (w + (0, 1)) : ℂ))
                = ∑ w, (fun u => char59 s t (u - (0, 1))
                    * (u59 P Q r q u : ℂ)) (w + (0, 1)) := by
              apply Finset.sum_congr rfl
              intro w _
              simp [add_sub_cancel_right]
            rw [hcomp]
            exact (Equiv.sum_comp (Equiv.addRight (0, 1))
              (fun u => char59 s t (u - (0, 1))
                * (u59 P Q r q u : ℂ))).symm
    have hchar01 : char59 s t (0, 1) = ω := by
      rw [char59_eq_pow59]
      by_cases hL : p ^ (K - 1) = 1
      · have hval1 : (1 : ZMod (p ^ (K - 1))).val = 0 := by
          rw [hL]
          rfl
        have ht0 : t.val = 0 := by
          have hlt := ZMod.val_lt t
          omega
        simp [hval1, hωdef, ht0]
      · have hL1 : 1 < p ^ (K - 1) := by
          have hpos : 0 < p ^ (K - 1) := pow_pos H.hp.pos _
          omega
        haveI : Fact (1 < p ^ (K - 1)) := ⟨hL1⟩
        simp [ZMod.val_one, hωdef]
    have hmul : char59 s t (0, 1) * char59 s t (-(0, 1)) = 1 := by
      rw [← char59_add, add_neg_cancel]
      exact char59_zero s t
    rw [hshift, hF]
    have hωF : ω * (SquareBatch57C.sliceFourier57 P ξ ω r
          * SquareBatch57C.sliceFourier57 Q ξ ω q)
        = SquareBatch57C.sliceFourier57 P ξ ω r
          * SquareBatch57C.sliceFourier57 Q ξ ω q := by
      have := hrel
      rw [sub_mul, one_mul, sub_eq_zero] at this
      exact this
    apply mul_left_cancel₀ hω0
    rw [← mul_assoc]
    nth_rewrite 1 [← hchar01]
    rw [hmul, one_mul, hωF]
  exact_mod_cast hℂ

/-- `u_{r,q}(h,j)` 与 `j` 无关（(3.6)）。 -/
theorem u59_indep {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) {r q : ℕ} (hr : r < p) (hq : q < p)
    (h : ZMod n) (j : ZMod (p ^ (K - 1))) :
    u59 P Q r q (h, j) = u59 P Q r q (h, 0) := by
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ H.hp.ne_zero⟩
  have key : ∀ m : ℕ, u59 P Q r q (h, ((m : ℕ) : ZMod (p ^ (K - 1))))
      = u59 P Q r q (h, 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hcast : (((m + 1 : ℕ) : ZMod (p ^ (K - 1))))
          = ((m : ℕ) : ZMod (p ^ (K - 1))) + 1 := by
        push_cast
        ring
      rw [hcast]
      have hpt : (h, ((m : ℕ) : ZMod (p ^ (K - 1))) + 1)
          = (h, ((m : ℕ) : ZMod (p ^ (K - 1)))) + (0, 1) := by
        ext <;> simp
      rw [hpt, u59_shift H hr hq, ih]
  conv_lhs => rw [← ZMod.natCast_zmod_val j]
  exact key j.val

/-- **(3.7) 矩形恒等式**（系数形）。 -/
theorem u59_rectangle {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) {r r' q q' : ℕ}
    (hr : r < p) (hr' : r' < p) (hq : q < p) (hq' : q' < p)
    (z : ZMod n × ZMod (p ^ (K - 1))) :
    u59 P Q r q z + u59 P Q r' q' z
      = u59 P Q r q' z + u59 P Q r' q z := by
  classical
  haveI : NeZero n := ⟨H.hn0⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ H.hp.ne_zero⟩
  have hℂ : ((u59 P Q r q z + u59 P Q r' q' z : ℤ) : ℂ)
      = ((u59 P Q r q' z + u59 P Q r' q z : ℤ) : ℂ) := by
    push_cast
    apply eq_of_fourier_eq59
      (f := fun w => (u59 P Q r q w : ℂ) + (u59 P Q r' q' w : ℂ))
      (g := fun w => (u59 P Q r q' w : ℂ) + (u59 P Q r' q w : ℂ)) _ z
    intro s t
    set ξ : ℂ := ZMod.stdAddChar (1 : ZMod n) ^ s.val with hξdef
    set ω : ℂ := ZMod.stdAddChar (1 : ZMod (p ^ (K - 1))) ^ t.val
      with hωdef
    have hξ : ξ ^ n = 1 := stdAddChar_one_pow_eq_one59 s
    have hω : ω ^ (p ^ (K - 1)) = 1 := stdAddChar_one_pow_eq_one59 t
    have hrel := (char_relations59 H.hp H.hn H.hn0 H.hK H.hPQ H.hCeq
      hξ hω hr hr' hq hq').2
    simp only [mul_add, Finset.sum_add_distrib]
    rw [fourier_u59 H.hp H.hn0 H.hK P Q r q s t,
      fourier_u59 H.hp H.hn0 H.hK P Q r' q' s t,
      fourier_u59 H.hp H.hn0 H.hK P Q r q' s t,
      fourier_u59 H.hp H.hn0 H.hK P Q r' q s t]
    have := hrel
    rw [sub_mul, mul_sub, mul_sub, sub_eq_zero] at this
    linear_combination this
  exact_mod_cast hℂ

/-- `(1 : ZMod p) ≠ 0`（`p ≥ 2`）。 -/
theorem one_ne_zero_zmod59 {p : ℕ} (hp : 2 ≤ p) : (1 : ZMod p) ≠ 0 := by
  intro h
  haveI : Fact (1 < p) := ⟨hp⟩
  have := congrArg ZMod.val h
  simp [ZMod.val_one] at this

/-- **对角和 (3.5')**：进位恒等式 (3.4) 系数形 +
`u` 与第二坐标无关。 -/
theorem u59_diag {p n K : ℕ} [NeZero p]
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (c : ZMod p) (h : ZMod n) :
    ∑ r : ZMod p, u59 P Q r.val (c - r).val (h, 0) = 1 := by
  classical
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  haveI : NeZero (p ^ K) := ⟨pow_ne_zero K H.hp.ne_zero⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ H.hp.ne_zero⟩
  set ε : ZMod p → ℕ := fun r =>
    if r.val + (c - r).val = c.val then 0 else 1 with hεdef
  have hd : ∀ r : ZMod p,
      r.val + (c - r).val = c.val + p * ε r ∧ ε r ≤ 1 := by
    intro r
    have hmod : (r.val + (c - r).val) % p = c.val := by
      have hcast : ((r.val + (c - r).val : ℕ) : ZMod p)
          = ((c.val : ℕ) : ZMod p) := by
        push_cast [ZMod.natCast_zmod_val]
        abel
      have hmodeq := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt c)] at hmodeq
      exact hmodeq
    have hb1 : r.val < p := ZMod.val_lt r
    have hb2 : (c - r).val < p := ZMod.val_lt (c - r)
    have hb3 : c.val < p := ZMod.val_lt c
    by_cases hcase : r.val + (c - r).val = c.val
    · simp [hεdef, hcase]
    · have hε : ε r = 1 := by simp [hεdef, hcase]
      refine ⟨?_, by omega⟩
      rw [hε, mul_one]
      have hdiv := Nat.div_add_mod (r.val + (c - r).val) p
      rw [hmod] at hdiv
      have hklt : (r.val + (c - r).val) / p < 2 :=
        Nat.div_lt_of_lt_mul (by omega)
      have hkne : (r.val + (c - r).val) / p ≠ 0 := by
        intro hk0
        rw [hk0, mul_zero, zero_add] at hdiv
        exact hcase hdiv.symm
      have hk : (r.val + (c - r).val) / p = 1 := by
        generalize (r.val + (c - r).val) / p = k at hklt hkne ⊢
        omega
      rw [hk, mul_one] at hdiv
      omega
  have hpow : p * p ^ (K - 1) = p ^ K := by
    rw [← pow_succ']
    congr 1
    have := H.hK
    omega
  -- 关键等价：u(h, -ε) = 1 ↔ 提升为 (h, c) 的分解且低位为 r
  have key : ∀ r : ZMod p,
      u59 P Q r.val (c - r).val
          (h, -((ε r : ℕ) : ZMod (p ^ (K - 1)))) = 1
        ↔ ∃ x ∈ P, ∃ y ∈ Q,
            x + y = (h, ((c.val : ℕ) : ZMod (p ^ K)))
            ∧ ((x.2.val % p : ℕ) : ZMod p) = r := by
    intro r
    constructor
    · intro hu
      obtain ⟨a, ha, b, hb, hab⟩ :=
        (u59_eq_one_iff H.hp.two_le H.hK H.hPQ _ _ _).mp hu
      obtain ⟨x, hxP, hxr, rfl⟩ := exists_lift_sliceE59 ha
      obtain ⟨y, hyQ, hyq, rfl⟩ := exists_lift_sliceC59 hb
      have h1 : x.1 + y.1 = h := congrArg Prod.fst hab
      have h2 : ((x.2.val / p : ℕ) : ZMod (p ^ (K - 1)))
            + ((y.2.val / p : ℕ) : ZMod (p ^ (K - 1)))
          = -((ε r : ℕ) : ZMod (p ^ (K - 1))) :=
        congrArg Prod.snd hab
      have hdvd : p ^ (K - 1) ∣ (x.2.val / p + y.2.val / p + ε r) := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        rw [h2]
        simp
      have hbig2 : x.2 + y.2 = ((c.val : ℕ) : ZMod (p ^ K)) := by
        have hx2 : x.2 = ((r.val + p * (x.2.val / p) : ℕ)
            : ZMod (p ^ K)) := by
          have hval : x.2.val = r.val + p * (x.2.val / p) := by
            have hdm := Nat.div_add_mod x.2.val p
            omega
          conv_lhs => rw [← ZMod.natCast_zmod_val x.2, hval]
        have hy2 : y.2 = (((c - r).val + p * (y.2.val / p) : ℕ)
            : ZMod (p ^ K)) := by
          have hval : y.2.val = (c - r).val + p * (y.2.val / p) := by
            have hdm := Nat.div_add_mod y.2.val p
            omega
          conv_lhs => rw [← ZMod.natCast_zmod_val y.2, hval]
        rw [hx2, hy2, ← Nat.cast_add]
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        obtain ⟨t, ht⟩ := hdvd
        have htot : r.val + p * (x.2.val / p)
              + ((c - r).val + p * (y.2.val / p))
            = c.val + p ^ K * t := by
          have hdecomp := (hd r).1
          have hthis : p * (x.2.val / p + y.2.val / p + ε r)
              = p ^ K * t := by
            rw [ht, ← mul_assoc, hpow]
          rw [mul_add, mul_add] at hthis
          omega
        rw [htot, Nat.ModEq, Nat.add_mul_mod_self_left]
      refine ⟨x, hxP, y, hyQ, Prod.ext h1 hbig2, ?_⟩
      rw [hxr, ZMod.natCast_zmod_val]
    · rintro ⟨x, hxP, y, hyQ, hxy, hrx⟩
      have h1 : x.1 + y.1 = h := congrArg Prod.fst hxy
      have h2 : x.2 + y.2 = ((c.val : ℕ) : ZMod (p ^ K)) :=
        congrArg Prod.snd hxy
      have hdigit : ((y.2.val % p : ℕ) : ZMod p) = c - r := by
        have hmodeq : (x.2.val + y.2.val) ≡ c.val [MOD p ^ K] := by
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
          push_cast [ZMod.natCast_zmod_val]
          exact h2
        have hmodp : (x.2.val % p + y.2.val % p) % p = c.val := by
          have h1' : (x.2.val + y.2.val) % p = c.val := by
            have hdvd : p ∣ p ^ K := dvd_pow_self p (by
              have := H.hK; omega)
            have := hmodeq.of_dvd hdvd
            rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt c)] at this
            exact this
          rwa [Nat.add_mod] at h1'
        have hcast : ((x.2.val % p : ℕ) : ZMod p)
            + ((y.2.val % p : ℕ) : ZMod p) = c := by
          have : ((x.2.val % p + y.2.val % p : ℕ) : ZMod p) = c := by
            rw [← ZMod.natCast_zmod_val c]
            apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
            rw [Nat.ModEq, hmodp, Nat.mod_eq_of_lt (ZMod.val_lt c)]
          push_cast at this
          exact this
        rw [hrx] at hcast
        rw [eq_sub_iff_add_eq, add_comm]
        exact hcast
      have hrval : r.val = x.2.val % p := by
        rw [← hrx, ZMod.val_natCast_of_lt
          (Nat.mod_lt _ H.hp.pos)]
      have hqval : (c - r).val = y.2.val % p := by
        rw [← hdigit, ZMod.val_natCast_of_lt
          (Nat.mod_lt _ H.hp.pos)]
      apply (u59_eq_one_iff H.hp.two_le H.hK H.hPQ _ _ _).mpr
      refine ⟨(x.1, ((x.2.val / p : ℕ) : ZMod (p ^ (K - 1)))),
        by rw [hrval]; exact mem_sliceE59_of_mem hxP,
        (y.1, ((y.2.val / p : ℕ) : ZMod (p ^ (K - 1)))),
        by rw [hqval]; exact mem_sliceC59_of_mem hyQ, ?_⟩
      apply Prod.ext h1
      show ((x.2.val / p : ℕ) : ZMod (p ^ (K - 1)))
          + ((y.2.val / p : ℕ) : ZMod (p ^ (K - 1)))
        = -((ε r : ℕ) : ZMod (p ^ (K - 1)))
      have hdvd : p ^ (K - 1) ∣ (x.2.val / p + y.2.val / p + ε r) := by
        have hmodeq : (x.2.val + y.2.val) ≡ c.val [MOD p ^ K] := by
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
          push_cast [ZMod.natCast_zmod_val]
          exact h2
        have htot : x.2.val + y.2.val
            = c.val + p * (x.2.val / p + y.2.val / p + ε r) := by
          have hdx : x.2.val = r.val + p * (x.2.val / p) := by
            have hdm := Nat.div_add_mod x.2.val p
            omega
          have hdy : y.2.val = (c - r).val + p * (y.2.val / p) := by
            have hdm := Nat.div_add_mod y.2.val p
            omega
          have hdecomp := (hd r).1
          rw [mul_add, mul_add]
          omega
        rw [htot] at hmodeq
        have hdvdK : p ^ K ∣ p * (x.2.val / p + y.2.val / p + ε r) := by
          have := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp
            hmodeq.symm
          simpa using this
        apply Nat.dvd_of_mul_dvd_mul_left H.hp.pos
        rw [hpow]
        exact hdvdK
      have hcast : ((x.2.val / p + y.2.val / p + ε r : ℕ)
          : ZMod (p ^ (K - 1))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      push_cast at hcast
      exact eq_neg_of_add_eq_zero_left hcast
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := H.hPQ.surjective
    (h, ((c.val : ℕ) : ZMod (p ^ K)))
  set r₀ : ZMod p := ((x₀.val.2.val % p : ℕ) : ZMod p) with hr₀def
  rw [Finset.sum_eq_single r₀]
  · have hu : u59 P Q r₀.val (c - r₀).val
        (h, -((ε r₀ : ℕ) : ZMod (p ^ (K - 1)))) = 1 :=
      (key r₀).mpr ⟨x₀.val, x₀.property, y₀.val, y₀.property, hxy₀, rfl⟩
    rw [← hu]
    exact (u59_indep H (ZMod.val_lt r₀) (ZMod.val_lt (c - r₀)) h _).symm
  · intro r _ hrne
    rcases u59_zero_or_one H.hp.two_le H.hK H.hPQ r.val (c - r).val
      (h, 0) with h0 | h1
    · exact h0
    · exfalso
      apply hrne
      have hu : u59 P Q r.val (c - r).val
          (h, -((ε r : ℕ) : ZMod (p ^ (K - 1)))) = 1 := by
        rw [← h1]
        exact u59_indep H (ZMod.val_lt r) (ZMod.val_lt (c - r)) h _
      obtain ⟨x, hxP, y, hyQ, hxy, hrx⟩ := (key r).mp hu
      have hinj := H.hPQ.injective
        (a₁ := ((⟨x, hxP⟩ : P), (⟨y, hyQ⟩ : Q)))
        (a₂ := (x₀, y₀)) (by show x + y = x₀.val + y₀.val; rw [hxy]; exact hxy₀.symm)
      have hxx : x = x₀.val :=
        congrArg (fun t : P × Q => t.1.val) hinj
      rw [← hrx, hxx]
  · simp

/-! ## §4 行/列分类、真实 `X_r/Y_q/f_r/g_q` 与 (3.14) -/

/-- 行型横截集 `X_r`（Li §3.2）。候选集取实际切片分解的
第一坐标和（条件在 `q = 0` 处已迫使 `h` 在其中），避免
`Fintype (ZMod n)`/`Fintype (ZMod p)` 实例缺失。 -/
noncomputable def X59 {p n K : ℕ} (P Q : Finset (ZMod n × ZMod (p ^ K)))
    (r : ZMod p) : Finset (ZMod n) :=
  ((sliceE59 P r.val ×ˢ sliceC59 Q (0 : ZMod p).val).image
      (fun t => t.1.1 + t.2.1)).filter
    (fun h => ∀ q : ZMod p, u59 P Q r.val q.val (h, 0) = 1)

/-- 列型横截集 `Y_q`（Li §3.2）。 -/
noncomputable def Y59 {p n K : ℕ} (P Q : Finset (ZMod n × ZMod (p ^ K)))
    (q : ZMod p) : Finset (ZMod n) :=
  ((sliceE59 P (0 : ZMod p).val ×ˢ sliceC59 Q q.val).image
      (fun t => t.1.1 + t.2.1)).filter
    (fun h => ∀ r : ZMod p, u59 P Q r.val q.val (h, 0) = 1)

theorem mem_X59 {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    {r : ZMod p} {h : ZMod n} :
    h ∈ X59 P Q r ↔ ∀ q : ZMod p, u59 P Q r.val q.val (h, 0) = 1 := by
  classical
  constructor
  · intro hh
    exact (Finset.mem_filter.mp hh).2
  · intro hcond
    apply Finset.mem_filter.mpr
    refine ⟨?_, hcond⟩
    obtain ⟨a, ha, b, hb, hab⟩ := exists_decomp59 (hcond 0)
    apply Finset.mem_image.mpr
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩,
      congrArg Prod.fst hab⟩

theorem mem_Y59 {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    {q : ZMod p} {h : ZMod n} :
    h ∈ Y59 P Q q ↔ ∀ r : ZMod p, u59 P Q r.val q.val (h, 0) = 1 := by
  classical
  constructor
  · intro hh
    exact (Finset.mem_filter.mp hh).2
  · intro hcond
    apply Finset.mem_filter.mpr
    refine ⟨?_, hcond⟩
    obtain ⟨a, ha, b, hb, hab⟩ := exists_decomp59 (hcond 0)
    apply Finset.mem_image.mpr
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩,
      congrArg Prod.fst hab⟩

/-- 每横截点 `h` 处行/列分类（消费 56C）。 -/
theorem classification59 {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (h : ZMod n) :
    (∃ r₀ : ZMod p, h ∈ X59 P Q r₀
      ∧ ∀ r : ZMod p, r ≠ r₀ → ∀ q : ZMod p,
          u59 P Q r.val q.val (h, 0) = 0)
    ∨ (∃ q₀ : ZMod p, h ∈ Y59 P Q q₀
      ∧ ∀ q : ZMod p, q ≠ q₀ → ∀ r : ZMod p,
          u59 P Q r.val q.val (h, 0) = 0) := by
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  rcases SquareBatch56C.row_or_column56
      (u := fun r q : ZMod p => u59 P Q r.val q.val (h, 0))
      (fun r q => u59_zero_or_one H.hp.two_le H.hK H.hPQ _ _ _)
      (fun r r' q q' => u59_rectangle H (ZMod.val_lt r)
        (ZMod.val_lt r') (ZMod.val_lt q) (ZMod.val_lt q') (h, 0))
      (fun c => u59_diag H c h) with hrow | hcol
  · obtain ⟨r₀, hfull, hzero⟩ := hrow
    exact Or.inl ⟨r₀, mem_X59.mpr hfull, hzero⟩
  · obtain ⟨q₀, hfull, hzero⟩ := hcol
    exact Or.inr ⟨q₀, mem_Y59.mpr hfull, hzero⟩

/-- `u_{r,q}(h,0) = [X_r](h) + [Y_q](h)`（Li (3.13) 系数形）。 -/
theorem u59_eq_ind59 {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (r q : ZMod p) (h : ZMod n) :
    u59 P Q r.val q.val (h, 0)
      = (if h ∈ X59 P Q r then (1 : ℤ) else 0)
        + (if h ∈ Y59 P Q q then (1 : ℤ) else 0) := by
  classical
  rcases classification59 H h with ⟨r₀, hr₀, hzero⟩ | ⟨q₀, hq₀, hzero⟩
  · by_cases hr : r = r₀
    · subst hr
      have hu : u59 P Q r.val q.val (h, 0) = 1 := mem_X59.mp hr₀ q
      have hY : h ∉ Y59 P Q q := by
        intro hY
        have h1 := mem_Y59.mp hY (r + 1)
        have hne : r + 1 ≠ r := by
          intro heq
          have : (1 : ZMod p) = 0 := by
            have := congrArg (· - r) heq
            simpa using this
          exact one_ne_zero_zmod59 H.hp.two_le this
        rw [hzero (r + 1) hne q] at h1
        exact zero_ne_one h1
      rw [hu, if_pos hr₀, if_neg hY, add_zero]
    · have hu : u59 P Q r.val q.val (h, 0) = 0 := hzero r hr q
      have hX : h ∉ X59 P Q r := by
        intro hX
        rw [mem_X59.mp hX q] at hu
        exact one_ne_zero hu
      have hY : h ∉ Y59 P Q q := by
        intro hY
        rw [mem_Y59.mp hY r] at hu
        exact one_ne_zero hu
      rw [hu, if_neg hX, if_neg hY, add_zero]
  · by_cases hq : q = q₀
    · subst hq
      have hu : u59 P Q r.val q.val (h, 0) = 1 := mem_Y59.mp hq₀ r
      have hX : h ∉ X59 P Q r := by
        intro hX
        have h1 := mem_X59.mp hX (q + 1)
        have hne : q + 1 ≠ q := by
          intro heq
          have : (1 : ZMod p) = 0 := by
            have hsub := congrArg (· - q) heq
            have h1sub : q + 1 - q = 1 := by abel
            rw [h1sub] at hsub
            simpa using hsub
          exact one_ne_zero_zmod59 H.hp.two_le this
        rw [hzero (q + 1) hne r] at h1
        exact zero_ne_one h1
      rw [hu, if_neg hX, if_pos hq₀, zero_add]
    · have hu : u59 P Q r.val q.val (h, 0) = 0 := hzero q hq r
      have hX : h ∉ X59 P Q r := by
        intro hX
        rw [mem_X59.mp hX q] at hu
        exact one_ne_zero hu
      have hY : h ∉ Y59 P Q q := by
        intro hY
        rw [mem_Y59.mp hY r] at hu
        exact one_ne_zero hu
      rw [hu, if_neg hX, if_neg hY, add_zero]

/-- 横截分划：每 `h` 恰属一个 `X_r` 或恰属一个 `Y_q`
（Li (3.12)）。 -/
theorem partition59 {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (h : ZMod n) :
    (∃! r : ZMod p, h ∈ X59 P Q r)
    ∨ (∃! q : ZMod p, h ∈ Y59 P Q q) := by
  rcases classification59 H h with ⟨r₀, hr₀, hzero⟩ | ⟨q₀, hq₀, hzero⟩
  · refine Or.inl ⟨r₀, hr₀, fun r hr => ?_⟩
    by_contra hne
    have h1 := mem_X59.mp hr 0
    rw [hzero r hne 0] at h1
    exact zero_ne_one h1
  · refine Or.inr ⟨q₀, hq₀, fun q hq => ?_⟩
    by_contra hne
    have h1 := mem_Y59.mp hq 0
    rw [hzero q hne 0] at h1
    exact zero_ne_one h1

/-- `f_r = [X_r]`（Li §3.2）。 -/
noncomputable def f59 {p n K : ℕ} (P Q : Finset (ZMod n × ZMod (p ^ K)))
    (r : ZMod p) : AddMonoidAlgebra ℤ (ZMod n) :=
  elem59 (X59 P Q r)

/-- `g_q = [Y_q]`（Li §3.2）。 -/
noncomputable def g59 {p n K : ℕ} (P Q : Finset (ZMod n × ZMod (p ^ K)))
    (q : ZMod p) : AddMonoidAlgebra ℤ (ZMod n) :=
  elem59 (Y59 P Q q)

/-- 投影掩码 `e_r = E_r(x,1)`（Li §3.2）。 -/
noncomputable def e59 {n p K : ℕ} (P : Finset (ZMod n × ZMod (p ^ K)))
    (r : ℕ) : AddMonoidAlgebra ℤ (ZMod n) :=
  ∑ a ∈ sliceE59 P r, AddMonoidAlgebra.single a.1 1

/-- 投影掩码 `c_q = C_q(x,1)`（Li §3.2）。 -/
noncomputable def c59 {n p K : ℕ} (Q : Finset (ZMod n × ZMod (p ^ K)))
    (q : ℕ) : AddMonoidAlgebra ℤ (ZMod n) :=
  ∑ b ∈ sliceC59 Q q, AddMonoidAlgebra.single b.1 1

theorem coeff_e59_mul_c59 {n p K : ℕ}
    (P Q : Finset (ZMod n × ZMod (p ^ K))) (r q : ℕ) (h : ZMod n) :
    (e59 P r * c59 Q q).coeff h
      = ∑ a ∈ sliceE59 P r, ∑ b ∈ sliceC59 Q q,
          (if a.1 + b.1 = h then (1 : ℤ) else 0) := by
  classical
  have hprod : e59 P r * c59 Q q
      = ∑ t ∈ sliceE59 P r ×ˢ sliceC59 Q q,
          AddMonoidAlgebra.single (t.1.1 + t.2.1) (1 : ℤ) := by
    rw [e59, c59, Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro t _
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
  rw [hprod, AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_product]

/-- **(3.14)**：`e_r c_q = L (f_r + g_q)`，`L = p^{K-1}`。 -/
theorem e59_mul_c59 {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (r q : ZMod p) :
    e59 P r.val * c59 Q q.val
      = ((p ^ (K - 1) : ℕ) : ℤ) • (f59 P Q r + g59 P Q q) := by
  classical
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ H.hp.ne_zero⟩
  ext h
  rw [coeff_e59_mul_c59]
  have hsumj : (∑ j : ZMod (p ^ (K - 1)), u59 P Q r.val q.val (h, j))
      = ∑ a ∈ sliceE59 P r.val, ∑ b ∈ sliceC59 Q q.val,
          (if a.1 + b.1 = h then (1 : ℤ) else 0) := by
    rw [Finset.sum_congr rfl (fun j _ => u59_eq_sum P Q r.val q.val (h, j))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hcase : a.1 + b.1 = h
    · rw [if_pos hcase, Finset.sum_eq_single (a.2 + b.2)]
      · rw [if_pos (by ext <;> simp [hcase])]
      · intro j _ hj
        rw [if_neg]
        intro heq
        apply hj
        have := congrArg Prod.snd heq
        simpa using this.symm
      · simp
    · rw [if_neg hcase]
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      intro heq
      exact hcase (congrArg Prod.fst heq)
  rw [← hsumj]
  have hindep : ∀ j : ZMod (p ^ (K - 1)),
      u59 P Q r.val q.val (h, j) = u59 P Q r.val q.val (h, 0) :=
    fun j => u59_indep H (ZMod.val_lt r) (ZMod.val_lt q) h j
  rw [Finset.sum_congr rfl (fun j _ => hindep j), Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, u59_eq_ind59 H r q h]
  simp only [coeff_smul59, coeff_add59, f59, g59, coeff_elem59]

/-! ## §5 minor 消去、`Y_*` 排除与字面载体恒等式 -/

/-- `X_* = ⊔_r X_r`（Li §3.2）。候选集取 `P ×ˢ Q` 第一
坐标和，避免 `Fintype (ZMod n)` 实例缺失。 -/
noncomputable def Xstar59 {p n K : ℕ}
    (P Q : Finset (ZMod n × ZMod (p ^ K))) :
    Finset (ZMod n) :=
  ((P ×ˢ Q).image (fun t => t.1.1 + t.2.1)).filter
    (fun h => ∃ r : ZMod p, h ∈ X59 P Q r)

/-- `Y_* = ⊔_q Y_q`（Li §3.2）。 -/
noncomputable def Ystar59 {p n K : ℕ}
    (P Q : Finset (ZMod n × ZMod (p ^ K))) :
    Finset (ZMod n) :=
  ((P ×ˢ Q).image (fun t => t.1.1 + t.2.1)).filter
    (fun h => ∃ q : ZMod p, h ∈ Y59 P Q q)

theorem mem_Xstar59 {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    {h : ZMod n} :
    h ∈ Xstar59 P Q ↔ ∃ r : ZMod p, h ∈ X59 P Q r := by
  classical
  constructor
  · intro hh
    exact (Finset.mem_filter.mp hh).2
  · rintro ⟨r, hr⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, ⟨r, hr⟩⟩
    obtain ⟨a, ha, b, hb, hab⟩ :=
      exists_decomp59 (mem_X59.mp hr 0)
    obtain ⟨x, hxP, -, rfl⟩ := exists_lift_sliceE59 ha
    obtain ⟨y, hyQ, -, rfl⟩ := exists_lift_sliceC59 hb
    apply Finset.mem_image.mpr
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hxP, hyQ⟩,
      congrArg Prod.fst hab⟩

theorem mem_Ystar59 {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    {h : ZMod n} :
    h ∈ Ystar59 P Q ↔ ∃ q : ZMod p, h ∈ Y59 P Q q := by
  classical
  constructor
  · intro hh
    exact (Finset.mem_filter.mp hh).2
  · rintro ⟨q, hq⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, ⟨q, hq⟩⟩
    obtain ⟨a, ha, b, hb, hab⟩ :=
      exists_decomp59 (mem_Y59.mp hq 0)
    obtain ⟨x, hxP, -, rfl⟩ := exists_lift_sliceE59 ha
    obtain ⟨y, hyQ, -, rfl⟩ := exists_lift_sliceC59 hb
    apply Finset.mem_image.mpr
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hxP, hyQ⟩,
      congrArg Prod.fst hab⟩

/-- `X_r` 与 `Y_q` 不交。 -/
theorem not_mem_Y59_of_mem_X59 {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) {r q : ZMod p} {h : ZMod n}
    (hX : h ∈ X59 P Q r) : h ∉ Y59 P Q q := by
  classical
  intro hY
  have hu1 : u59 P Q r.val q.val (h, 0) = 1 := mem_X59.mp hX q
  rw [u59_eq_ind59 H r q h, if_pos hX, if_pos hY] at hu1
  norm_num at hu1

theorem not_mem_X59_of_mem_Y59 {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) {r q : ZMod p} {h : ZMod n}
    (hY : h ∈ Y59 P Q q) : h ∉ X59 P Q r :=
  fun hX => not_mem_Y59_of_mem_X59 H hX hY

/-- **minor 消去 (3.15)**：整数群环中消 `L²`（无挠）。 -/
theorem minor59 {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (r q : ZMod p) :
    (f59 P Q r - f59 P Q 0) * (g59 P Q q - g59 P Q 0) = 0 := by
  classical
  have hprod : (e59 P r.val * c59 Q q.val)
        * (e59 P (0 : ZMod p).val * c59 Q (0 : ZMod p).val)
      = (e59 P r.val * c59 Q (0 : ZMod p).val)
        * (e59 P (0 : ZMod p).val * c59 Q q.val) := by ring
  rw [e59_mul_c59 H r q, e59_mul_c59 H 0 0, e59_mul_c59 H r 0,
    e59_mul_c59 H 0 q, smul_mul_smul_comm, smul_mul_smul_comm] at hprod
  ext h
  show ((f59 P Q r - f59 P Q 0) * (g59 P Q q - g59 P Q 0)).coeff h = 0
  have hc := congrArg (fun x : AddMonoidAlgebra ℤ (ZMod n) => x.coeff h)
    hprod
  simp only [coeff_smul59] at hc
  have hL : (((p ^ (K - 1) : ℕ) : ℤ)) * ((p ^ (K - 1) : ℕ) : ℤ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast pow_ne_zero _ H.hp.ne_zero)
      (by exact_mod_cast pow_ne_zero _ H.hp.ne_zero)
  have heq : ((f59 P Q r + g59 P Q q)
        * (f59 P Q 0 + g59 P Q 0)).coeff h
      = ((f59 P Q r + g59 P Q 0)
        * (f59 P Q 0 + g59 P Q q)).coeff h :=
    mul_left_cancel₀ hL hc
  have hexpand : ((f59 P Q r + g59 P Q q)
        * (f59 P Q 0 + g59 P Q 0)).coeff h
      - ((f59 P Q r + g59 P Q 0)
        * (f59 P Q 0 + g59 P Q q)).coeff h
      = -((f59 P Q r - f59 P Q 0)
        * (g59 P Q q - g59 P Q 0)).coeff h := by
    have hident : (f59 P Q r + g59 P Q q)
          * (f59 P Q 0 + g59 P Q 0)
        - (f59 P Q r + g59 P Q 0)
          * (f59 P Q 0 + g59 P Q q)
        = -((f59 P Q r - f59 P Q 0)
          * (g59 P Q q - g59 P Q 0)) := by ring
    have := congrArg (fun x : AddMonoidAlgebra ℤ (ZMod n) => x.coeff h)
      hident
    simpa [coeff_sub59, coeff_neg59] using this
  omega

/-- 基数恒等式：`|E_r| · |C_q| = L (|X_r| + |Y_q|)`。 -/
theorem card_eq59 {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (r q : ZMod p) :
    (sliceE59 P r.val).card * (sliceC59 Q q.val).card
      = p ^ (K - 1) * ((X59 P Q r).card + (Y59 P Q q).card) := by
  classical
  haveI : NeZero n := ⟨H.hn0⟩
  have heq := congrArg (fun x : AddMonoidAlgebra ℤ (ZMod n) =>
    ∑ h : ZMod n, x.coeff h) (e59_mul_c59 H r q)
  have hleft : (∑ h : ZMod n, (e59 P r.val * c59 Q q.val).coeff h)
      = ((sliceE59 P r.val).card * (sliceC59 Q q.val).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun h _ => coeff_e59_mul_c59 P Q _ _ h),
      Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun a => ∑ b ∈ sliceC59 Q q.val,
        (1 : ℤ)) (fun a _ => by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_ite_eq Finset.univ (a.1 + b.1) (fun _ => (1 : ℤ))]
      simp)]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hright : (∑ h : ZMod n,
        (((p ^ (K - 1) : ℕ) : ℤ) • (f59 P Q r + g59 P Q q)).coeff h)
      = ((p ^ (K - 1) * ((X59 P Q r).card + (Y59 P Q q).card) : ℕ) : ℤ) := by
    have hInd : ∀ S : Finset (ZMod n),
        (∑ h : ZMod n, (if h ∈ S then (1 : ℤ) else 0)) = S.card := by
      intro S
      rw [Finset.sum_boole]
      simp
    simp only [coeff_smul59, coeff_add59,
      f59, g59, coeff_elem59, ← Finset.mul_sum, Finset.sum_add_distrib,
      hInd]
    push_cast
    ring
  rw [hleft, hright] at heq
  exact_mod_cast heq

/-- `b = |C_q| > 0`（全部 `q < p`）。 -/
theorem card_sliceC_pos59 {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) {q : ℕ} (hq : q < p) :
    0 < (sliceC59 Q q).card := by
  classical
  haveI : NeZero n := ⟨H.hn0⟩
  haveI : NeZero (p ^ K) := ⟨pow_ne_zero K H.hp.ne_zero⟩
  obtain ⟨y, hyQ⟩ := ReverseV7.nonempty_of_tilesPair
    (ReverseV7.tilesPair_symm H.hPQ)
  have hmem : (y.1, ((y.2.val / p : ℕ) : ZMod (p ^ (K - 1))))
      ∈ sliceC59 Q (y.2.val % p) := mem_sliceC59_of_mem hyQ
  have hpos : 0 < (sliceC59 Q (y.2.val % p)).card :=
    Finset.card_pos.mpr ⟨_, hmem⟩
  rw [H.hCeq q (y.2.val % p) hq (Nat.mod_lt _ H.hp.pos)]
  exact hpos

/-- `|Y_q|` 全相等（Li §3.2 基数论证）。 -/
theorem card_Y59_eq {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (q q' : ZMod p) :
    (Y59 P Q q).card = (Y59 P Q q').card := by
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  have h1 := card_eq59 H 0 q
  have h2 := card_eq59 H 0 q'
  have hC : (sliceC59 Q q.val).card = (sliceC59 Q q'.val).card :=
    H.hCeq q.val q'.val (ZMod.val_lt q) (ZMod.val_lt q')
  rw [hC] at h1
  have hL : 0 < p ^ (K - 1) := pow_pos H.hp.pos _
  have : p ^ (K - 1) * (Y59 P Q q).card
      = p ^ (K - 1) * (Y59 P Q q').card := by
    simp only [mul_add] at h1 h2
    omega
  exact Nat.mul_left_cancel hL this

/-- `|Y_*| = p · |Y_0|`，特别 `p ∣ |Y_*|`。 -/
theorem card_Ystar59 {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) :
    (Ystar59 P Q).card = p * (Y59 P Q 0).card := by
  classical
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  haveI : NeZero n := ⟨H.hn0⟩
  have hsum : (∑ q : ZMod p, (Y59 P Q q).card) = (Ystar59 P Q).card := by
    have hInd : ∀ S : Finset (ZMod n),
        ((S.card : ℤ)) = ∑ h : ZMod n, (if h ∈ S then (1 : ℤ) else 0) := by
      intro S
      rw [Finset.sum_boole]
      simp
    have heq : ((∑ q : ZMod p, (Y59 P Q q).card : ℕ) : ℤ)
        = ((Ystar59 P Q).card : ℤ) := by
      push_cast
      rw [Finset.sum_congr rfl (fun q _ => hInd (Y59 P Q q)),
        Finset.sum_comm, hInd (Ystar59 P Q)]
      apply Finset.sum_congr rfl
      intro h _
      rcases partition59 H h with ⟨r₀, hr₀, -⟩ | ⟨q₀, hq₀, huniq⟩
      · rw [if_neg (fun hY => by
          obtain ⟨q, hq⟩ := mem_Ystar59.mp hY
          exact not_mem_Y59_of_mem_X59 H hr₀ hq)]
        apply Finset.sum_eq_zero
        intro q _
        rw [if_neg (not_mem_Y59_of_mem_X59 H hr₀)]
      · rw [if_pos (mem_Ystar59.mpr ⟨q₀, hq₀⟩),
          Finset.sum_eq_single q₀]
        · rw [if_pos hq₀]
        · intro q _ hqne
          rw [if_neg (fun hq => hqne (huniq q hq))]
        · simp
    exact_mod_cast heq
  rw [← hsum, Finset.sum_congr rfl (fun q _ => card_Y59_eq H q 0),
    Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

/-- 模 `p` 系数运输：`elem` 乘积系数为整数计数的像。 -/
theorem coeff_elem59_mul_cast59 {p : ℕ} {G : Type*} [AddCommGroup G]
    [DecidableEq G] (S T : Finset G) (h : G) :
    (elem59 S * elem59 T :
        AddMonoidAlgebra (ZMod p) G).coeff h
      = (((elem59 S * elem59 T :
          AddMonoidAlgebra ℤ G).coeff h : ℤ) : ZMod p) := by
  classical
  rw [coeff_elem59_mul, coeff_elem59_mul]
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split <;> simp

/-- 模 `p` minor 为零。 -/
theorem minor_bar59 {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (r q : ZMod p) :
    ((elem59 (X59 P Q r) - elem59 (X59 P Q 0) :
        AddMonoidAlgebra (ZMod p) (ZMod n))
      * (elem59 (Y59 P Q q) - elem59 (Y59 P Q 0))) = 0 := by
  classical
  ext h
  show ((elem59 (X59 P Q r) - elem59 (X59 P Q 0) :
        AddMonoidAlgebra (ZMod p) (ZMod n))
      * (elem59 (Y59 P Q q) - elem59 (Y59 P Q 0))).coeff h = 0
  have hexp : ∀ (R : Type) [CommRing R]
      (a b c d : AddMonoidAlgebra R (ZMod n)),
      ((a - b) * (c - d)).coeff h
        = (a * c).coeff h - (a * d).coeff h
          - ((b * c).coeff h - (b * d).coeff h) := by
    intro R _ a b c d
    have hident : (a - b) * (c - d)
        = a * c - a * d - (b * c - b * d) := by ring
    have := congrArg (fun x : AddMonoidAlgebra R (ZMod n) => x.coeff h)
      hident
    simpa [coeff_sub59] using this
  rw [hexp (ZMod p), coeff_elem59_mul_cast59, coeff_elem59_mul_cast59,
    coeff_elem59_mul_cast59, coeff_elem59_mul_cast59,
    ← Int.cast_sub, ← Int.cast_sub, ← Int.cast_sub, ← hexp ℤ]
  have hminor : ((elem59 (X59 P Q r) - elem59 (X59 P Q 0))
        * (elem59 (Y59 P Q q) - elem59 (Y59 P Q 0)) :
        AddMonoidAlgebra ℤ (ZMod n)) = 0 := minor59 H r q
  rw [hminor]
  simp

/-- `∑_{r : Fin p} [X_{r}] = [X_*]`（模 `p` 群环）。 -/
theorem sum_fbar59 {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) :
    (∑ r : Fin p, (elem59 (X59 P Q ((r.val : ℕ) : ZMod p)) :
        AddMonoidAlgebra (ZMod p) (ZMod n)))
      = elem59 (Xstar59 P Q) := by
  classical
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  ext h
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply, coeff_elem59]
  rcases partition59 H h with ⟨r₀, hr₀, huniq⟩ | ⟨q₀, hq₀, -⟩
  · rw [if_pos (mem_Xstar59.mpr ⟨r₀, hr₀⟩),
      Finset.sum_eq_single ⟨r₀.val, ZMod.val_lt r₀⟩]
    · rw [if_pos (by rwa [ZMod.natCast_zmod_val])]
    · intro r _ hrne
      rw [if_neg]
      intro hX
      apply hrne
      apply Fin.ext
      have hcast : ((r.val : ℕ) : ZMod p) = r₀ := huniq _ hX
      have := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt r.isLt] at this
    · simp
  · rw [if_neg (fun hX => by
      obtain ⟨r, hr⟩ := mem_Xstar59.mp hX
      exact not_mem_X59_of_mem_Y59 H hq₀ hr)]
    apply Finset.sum_eq_zero
    intro r _
    rw [if_neg (not_mem_X59_of_mem_Y59 H hq₀)]

theorem sum_gbar59 {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) :
    (∑ q : Fin p, (elem59 (Y59 P Q ((q.val : ℕ) : ZMod p)) :
        AddMonoidAlgebra (ZMod p) (ZMod n)))
      = elem59 (Ystar59 P Q) := by
  classical
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  ext h
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply, coeff_elem59]
  rcases partition59 H h with ⟨r₀, hr₀, -⟩ | ⟨q₀, hq₀, huniq⟩
  · rw [if_neg (fun hY => by
      obtain ⟨q, hq⟩ := mem_Ystar59.mp hY
      exact not_mem_Y59_of_mem_X59 H hr₀ hq)]
    apply Finset.sum_eq_zero
    intro q _
    rw [if_neg (not_mem_Y59_of_mem_X59 H hr₀)]
  · rw [if_pos (mem_Ystar59.mpr ⟨q₀, hq₀⟩),
      Finset.sum_eq_single ⟨q₀.val, ZMod.val_lt q₀⟩]
    · rw [if_pos (by rwa [ZMod.natCast_zmod_val])]
    · intro q _ hqne
      rw [if_neg]
      intro hY
      apply hqne
      apply Fin.ext
      have hcast : ((q.val : ℕ) : ZMod p) = q₀ := huniq _ hY
      have := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt q.isLt] at this
    · simp

/-- 模 `p` 群环特征 `p`（58C 约化桥的群环消费形准备）。 -/
theorem charP_addMonoidAlgebra59 (p : ℕ) (G : Type*) [AddCommGroup G] :
    CharP (AddMonoidAlgebra (ZMod p) G) p := by
  constructor
  intro x
  rw [AddMonoidAlgebra.natCast_def]
  constructor
  · intro hx
    have hcoeff := congrArg
      (fun y : AddMonoidAlgebra (ZMod p) G => y.coeff 0) hx
    have hcoeff' : (x : ZMod p) = 0 := by simpa using hcoeff
    exact (CharP.cast_eq_zero_iff (ZMod p) p x).mp hcoeff'
  · intro hx
    have hx0 : (x : ZMod p) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p) p x).mpr hx
    rw [hx0, AddMonoidAlgebra.single_zero]

/-- **`Y_* = ∅`**（Li §3.2 `Y_*` 排除，模 `p` 真消费）。 -/
theorem Ystar59_eq_empty {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) : Ystar59 P Q = ∅ := by
  classical
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  haveI : NeZero n := ⟨H.hn0⟩
  haveI : Fact p.Prime := ⟨H.hp⟩
  haveI : CharP (AddMonoidAlgebra (ZMod p) (ZMod n)) p :=
    charP_addMonoidAlgebra59 p _
  -- minor 求和 ⇒ [X_*][Y_*] = 0（模 p）
  have hminorFin : ∀ r q : Fin p,
      ((elem59 (X59 P Q ((r.val : ℕ) : ZMod p))
          - elem59 (X59 P Q (((0 : Fin p).val : ℕ) : ZMod p)) :
          AddMonoidAlgebra (ZMod p) (ZMod n))
        * (elem59 (Y59 P Q ((q.val : ℕ) : ZMod p))
          - elem59 (Y59 P Q (((0 : Fin p).val : ℕ) : ZMod p)))) = 0 := by
    intro r q
    simpa using minor_bar59 H ((r.val : ℕ) : ZMod p)
      ((q.val : ℕ) : ZMod p)
  have hXY : (elem59 (Xstar59 P Q) :
        AddMonoidAlgebra (ZMod p) (ZMod n))
      * elem59 (Ystar59 P Q) = 0 := by
    have h := SquareBatch56C.minor_sum56 hminorFin
    rw [sum_fbar59 H, sum_gbar59 H] at h
    have hpsmul : ∀ x : AddMonoidAlgebra (ZMod p) (ZMod n),
        p • x = 0 := by
      intro x
      rw [nsmul_eq_mul, CharP.cast_eq_zero
        (AddMonoidAlgebra (ZMod p) (ZMod n)) p, zero_mul]
    rw [hpsmul, hpsmul, sub_zero, sub_zero] at h
    exact h
  -- [X_*] + [Y_*] = H_n，H_n [Y_*] = 0（p ∣ |Y_*|）
  have hsum : (elem59 (Xstar59 P Q) :
        AddMonoidAlgebra (ZMod p) (ZMod n))
      + elem59 (Ystar59 P Q) = oneG59 := by
    ext h
    simp only [coeff_add59, coeff_elem59, coeff_oneG59]
    rcases partition59 H h with ⟨r₀, hr₀, -⟩ | ⟨q₀, hq₀, -⟩
    · rw [if_pos (mem_Xstar59.mpr ⟨r₀, hr₀⟩),
        if_neg (fun hY => by
          obtain ⟨q, hq⟩ := mem_Ystar59.mp hY
          exact not_mem_Y59_of_mem_X59 H hr₀ hq), add_zero]
    · rw [if_neg (fun hX => by
          obtain ⟨r, hr⟩ := mem_Xstar59.mp hX
          exact not_mem_X59_of_mem_Y59 H hq₀ hr),
        if_pos (mem_Ystar59.mpr ⟨q₀, hq₀⟩), zero_add]
  have hHY : (oneG59 : AddMonoidAlgebra (ZMod p) (ZMod n))
      * elem59 (Ystar59 P Q) = 0 := by
    ext h
    rw [AddMonoidAlgebra.coeff_zero]
    have hone : (oneG59 : AddMonoidAlgebra (ZMod p) (ZMod n))
        = elem59 Finset.univ := rfl
    rw [hone, coeff_elem59_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun b => (1 : ZMod p))
      (fun b _ => by
        rw [Finset.sum_eq_single (h - b)]
        · rw [if_pos (by abel)]
        · intro a _ ha
          rw [if_neg (fun heq => ha (by
            have h2 := congrArg (· - b) heq
            have h3 : a + b - b = a := by abel
            rw [h3] at h2
            exact h2))]
        · simp)]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_Ystar59 H]
    simp
  have hsq : (elem59 (Ystar59 P Q) :
      AddMonoidAlgebra (ZMod p) (ZMod n)) ^ 2 = 0 :=
    SquareBatch56C.sq_eq_zero56 hsum hHY hXY
  -- Frobenius：[Y_*]^p = [p • Y_*] = 0 ⇒ Y_* 空
  have hfrob : (elem59 (Ystar59 P Q) :
        AddMonoidAlgebra (ZMod p) (ZMod n)) ^ p
      = elem59 (Ystar59 P Q |>.image (p • ·)) := by
    rw [elem59, sum_pow_char]
    rw [elem59, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro a _
      exact ReverseV7.e_pow p a
    · intro a _ b _ hab
      have hcop : Nat.Coprime p n :=
        (H.hp.coprime_iff_not_dvd).mpr H.hn
      have hunit : IsUnit ((p : ℕ) : ZMod n) :=
        (ZMod.isUnit_iff_coprime p n).mpr hcop
      have hinj : Function.Injective (fun x : ZMod n =>
          ((p : ℕ) : ZMod n) * x) :=
        hunit.mul_right_injective
      apply hinj
      simpa [nsmul_eq_mul] using hab
  have hpow0 : (elem59 (Ystar59 P Q) :
      AddMonoidAlgebra (ZMod p) (ZMod n)) ^ p = 0 := by
    have hdecomp : (elem59 (Ystar59 P Q) :
          AddMonoidAlgebra (ZMod p) (ZMod n)) ^ p
        = (elem59 (Ystar59 P Q) :
            AddMonoidAlgebra (ZMod p) (ZMod n)) ^ 2
          * (elem59 (Ystar59 P Q) :
              AddMonoidAlgebra (ZMod p) (ZMod n)) ^ (p - 2) := by
      rw [← pow_add]
      congr 1
      have := H.hp.two_le
      omega
    rw [hdecomp, hsq, zero_mul]
  by_contra hne
  obtain ⟨h, hh⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hcoeff := congrArg
    (fun x : AddMonoidAlgebra (ZMod p) (ZMod n) => x.coeff (p • h))
    (hfrob.symm.trans hpow0)
  rw [coeff_elem59, if_pos (Finset.mem_image.mpr ⟨h, hh, rfl⟩),
    AddMonoidAlgebra.coeff_zero] at hcoeff
  exact one_ne_zero hcoeff

/-- 每 `Y_q` 空。 -/
theorem Y59_eq_empty {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (q : ZMod p) : Y59 P Q q = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro h hh
  have : h ∈ Ystar59 P Q := mem_Ystar59.mpr ⟨q, hh⟩
  rw [Ystar59_eq_empty H] at this
  exact Finset.notMem_empty h this

/-- `X_* = univ`：横截全部分划（Li (3.17) 后段）。 -/
theorem Xstar59_eq_univ {p n K : ℕ} [NeZero n]
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) : Xstar59 P Q = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro h
  rcases partition59 H h with ⟨r₀, hr₀, -⟩ | ⟨q₀, hq₀, -⟩
  · exact mem_Xstar59.mpr ⟨r₀, hr₀⟩
  · exfalso
    have : h ∈ Ystar59 P Q := mem_Ystar59.mpr ⟨q₀, hq₀⟩
    rw [Ystar59_eq_empty H] at this
    exact Finset.notMem_empty h this

/-- `H_L(y) = ∑_j y^j` 的群环形。 -/
noncomputable def HL59 {n p K : ℕ} :
    AddMonoidAlgebra ℤ (ZMod n × ZMod (p ^ (K - 1))) :=
  elem59 ({0} ×ˢ univZMod59 (p ^ (K - 1)))

/-- `f_r` 的提升（`x` 变量，`y^0`）。 -/
noncomputable def fLift59 {p n K : ℕ}
    (P Q : Finset (ZMod n × ZMod (p ^ K))) (r : ZMod p) :
    AddMonoidAlgebra ℤ (ZMod n × ZMod (p ^ (K - 1))) :=
  elem59 (X59 P Q r ×ˢ {0})

/-- **字面载体恒等式 (3.17)/(3.8)**：
`U_{r,q} = H_L · f_r`，与 `q` 无关。 -/
theorem carrier_identity59 {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (r q : ZMod p) :
    U59 P Q r.val q.val = HL59 * fLift59 P Q r := by
  classical
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ H.hp.ne_zero⟩
  ext z
  obtain ⟨h, j⟩ := z
  have hleft : (U59 P Q r.val q.val).coeff (h, j)
      = if h ∈ X59 P Q r then (1 : ℤ) else 0 := by
    show u59 P Q r.val q.val (h, j) = _
    rw [u59_indep H (ZMod.val_lt r) (ZMod.val_lt q) h j,
      u59_eq_ind59 H r q h]
    have hY : h ∉ Y59 P Q q := by
      rw [Y59_eq_empty H q]
      exact Finset.notMem_empty h
    rw [if_neg hY, add_zero]
  rw [hleft, HL59, univZMod59_eq_univ, fLift59, coeff_elem59_mul,
    Finset.sum_product]
  simp only [Finset.sum_singleton, zero_add]
  rw [Finset.sum_congr rfl (g := fun y : ZMod (p ^ (K - 1)) =>
      ∑ b₁ ∈ X59 P Q r, (if (b₁, y) = (h, j) then (1 : ℤ) else 0))
    (fun y _ => by
      rw [Finset.sum_product]
      simp only [Finset.sum_singleton, Prod.mk_add_mk, zero_add,
        add_zero])]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (g := fun b₁ => if b₁ = h then (1 : ℤ) else 0)
    (fun b₁ _ => by
      by_cases hcase : b₁ = h
      · subst hcase
        rw [if_pos rfl, Finset.sum_eq_single j]
        · rw [if_pos rfl]
        · intro y _ hyj
          rw [if_neg (fun heq => hyj (show y = j from
            (Prod.ext_iff.mp heq).2))]
        · simp
      · rw [if_neg hcase]
        apply Finset.sum_eq_zero
        intro y _
        rw [if_neg (fun heq => hcase (Prod.ext_iff.mp heq).1)])]
  rw [Finset.sum_ite_eq' (X59 P Q r) h (fun _ => (1 : ℤ))]

/-! ## §6 Theorem 3.3：actual carrier `D_η` 与 common complement -/

/-- carrier 掩码 `F_η = ∑_r y^{ηr} E_r`（Li (3.9)）。 -/
noncomputable def F59 {p n K : ℕ} (P : Finset (ZMod n × ZMod (p ^ K)))
    (η : ℕ) : AddMonoidAlgebra ℤ (ZMod n × ZMod (p ^ (K - 1))) :=
  ∑ r ∈ univZMod59 p, AddMonoidAlgebra.single
      (0, ((η * r.val : ℕ) : ZMod (p ^ (K - 1)))) 1
    * elem59 (sliceE59 P r.val)

/-- `single c 1 * elem S` 系数。 -/
theorem coeff_single_mul_elem59 {G : Type*} [AddCommGroup G]
    [DecidableEq G] (c : G) (S : Finset G) (z : G) :
    (AddMonoidAlgebra.single c (1 : ℤ) * elem59 S).coeff z
      = if z - c ∈ S then 1 else 0 := by
  classical
  have hsingle : AddMonoidAlgebra.single c (1 : ℤ) = elem59 {c} := by
    simp [elem59]
  rw [hsingle, coeff_elem59_mul]
  simp only [Finset.sum_singleton]
  by_cases hz : z - c ∈ S
  · rw [if_pos hz, Finset.sum_eq_single (z - c)]
    · rw [if_pos (by abel)]
    · intro b _ hbne
      rw [if_neg (fun heq => hbne (by
        rw [← heq]
        abel))]
    · intro hmem
      exact absurd hz hmem
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg (fun heq => hz (by
      have h2 : z - c = b := by
        rw [← heq]
        abel
      rw [h2]
      exact hb))]

/-- `f * elem S` 系数（卷积形）。 -/
theorem coeff_mul_elem59 {G : Type*} [AddCommGroup G] [DecidableEq G]
    (f : AddMonoidAlgebra ℤ G) (S : Finset G) (w : G) :
    (f * elem59 S).coeff w = ∑ b ∈ S, f.coeff (w - b) := by
  classical
  rw [elem59, Finset.mul_sum, AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (w - b)
    (fun m' _ => by
      constructor
      · intro heq
        have := congrArg (· - b) heq
        simpa using this
      · intro heq
        rw [heq]
        abel), mul_one]

/-- 平移吸收 `H_L`：`y^t H_L = H_L`。 -/
theorem single_mul_HL59 {n p K : ℕ} (t : ZMod (p ^ (K - 1))) :
    AddMonoidAlgebra.single ((0 : ZMod n), t) (1 : ℤ)
      * (HL59 : AddMonoidAlgebra ℤ (ZMod n × ZMod (p ^ (K - 1))))
      = HL59 := by
  classical
  by_cases hm : p ^ (K - 1) = 0
  · have hempty : univZMod59 (p ^ (K - 1)) = ∅ := by
      rw [univZMod59, hm]
      simp
    simp [HL59, hempty, elem59]
  · haveI : NeZero (p ^ (K - 1)) := ⟨hm⟩
    ext z
    obtain ⟨h, j⟩ := z
    rw [HL59, univZMod59_eq_univ, coeff_single_mul_elem59, coeff_elem59]
    by_cases hh : h = 0
    · subst hh
      rw [if_pos (by simp), if_pos (by simp)]
    · rw [if_neg (by simp [hh, Ne.symm hh]),
        if_neg (by simp [hh, Ne.symm hh])]

/-- `∑_r f_r^lift = elem (univ ×ˢ {0})`。 -/
theorem sum_fLift59 {p n K : ℕ} [NeZero p] [NeZero n]
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) :
    (∑ r : ZMod p, fLift59 P Q r)
      = elem59 (Finset.univ ×ˢ ({0} :
          Finset (ZMod (p ^ (K - 1))))) := by
  classical
  ext z
  obtain ⟨h, j⟩ := z
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply, fLift59, coeff_elem59]
  by_cases hj : j = 0
  · subst hj
    rw [if_pos (by simp)]
    rcases partition59 H h with ⟨r₀, hr₀, huniq⟩ | ⟨q₀, hq₀, -⟩
    · rw [Finset.sum_eq_single r₀]
      · rw [if_pos (by simp [hr₀])]
      · intro r _ hrne
        rw [if_neg (by
          simp only [Finset.mem_product, Finset.mem_singleton,
            Prod.mk.injEq, and_true]
          exact fun hX => hrne (huniq r hX))]
      · simp
    · exfalso
      have : h ∈ Ystar59 P Q := mem_Ystar59.mpr ⟨q₀, hq₀⟩
      rw [Ystar59_eq_empty H] at this
      exact Finset.notMem_empty h this
  · rw [if_neg (by simp [hj, Ne.symm hj])]
    apply Finset.sum_eq_zero
    intro r _
    rw [if_neg (by simp [hj, Ne.symm hj])]

/-- `H_L · elem (univ ×ˢ {0}) = H_G`。 -/
theorem HL59_mul_elem_univ {n p K : ℕ} [NeZero n] [NeZero (p ^ (K - 1))] :
    (HL59 : AddMonoidAlgebra ℤ (ZMod n × ZMod (p ^ (K - 1))))
      * elem59 (Finset.univ ×ˢ ({0} :
          Finset (ZMod (p ^ (K - 1)))))
      = oneG59 := by
  classical
  ext z
  obtain ⟨h, j⟩ := z
  rw [coeff_oneG59, HL59, univZMod59_eq_univ, coeff_elem59_mul,
    Finset.sum_product]
  simp only [Finset.sum_singleton, zero_add]
  rw [Finset.sum_congr rfl (g := fun y : ZMod (p ^ (K - 1)) =>
      ∑ b₁ : ZMod n, (if (b₁, y) = (h, j) then (1 : ℤ) else 0))
    (fun y _ => by
      rw [Finset.sum_product]
      simp only [Finset.sum_singleton, Prod.mk_add_mk, zero_add,
        add_zero])]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (g := fun b₁ : ZMod n =>
      if b₁ = h then (1 : ℤ) else 0)
    (fun b₁ _ => by
      by_cases hcase : b₁ = h
      · subst hcase
        rw [if_pos rfl, Finset.sum_eq_single j]
        · rw [if_pos rfl]
        · intro y _ hyj
          rw [if_neg (fun heq => hyj (show y = j from
            (Prod.ext_iff.mp heq).2))]
        · simp
      · rw [if_neg hcase]
        apply Finset.sum_eq_zero
        intro y _
        rw [if_neg (fun heq => hcase (Prod.ext_iff.mp heq).1)])]
  rw [Finset.sum_ite_eq' Finset.univ h (fun _ => (1 : ℤ))]
  simp

/-- **`F_η C_q = W`**（Li Theorem 3.3 证明核心等式）。 -/
theorem F59_mul_sliceC59 {p n K : ℕ} [NeZero n] [NeZero (p ^ (K - 1))]
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (η : ℕ) (q : ZMod p) :
    F59 P η * elem59 (sliceC59 Q q.val) = oneG59 := by
  classical
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  haveI : NeZero n := ⟨H.hn0⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ H.hp.ne_zero⟩
  have hstep : F59 P η * elem59 (sliceC59 Q q.val)
      = ∑ r : ZMod p, HL59 * fLift59 P Q r := by
    rw [F59, univZMod59_eq_univ, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    calc (AddMonoidAlgebra.single
            (0, ((η * r.val : ℕ) : ZMod (p ^ (K - 1)))) 1
          * elem59 (sliceE59 P r.val)) * elem59 (sliceC59 Q q.val)
        = AddMonoidAlgebra.single
            (0, ((η * r.val : ℕ) : ZMod (p ^ (K - 1)))) 1
          * U59 P Q r.val q.val := by
          rw [U59, mul_assoc]
      _ = AddMonoidAlgebra.single
            (0, ((η * r.val : ℕ) : ZMod (p ^ (K - 1)))) 1
          * (HL59 * fLift59 P Q r) := by
          rw [carrier_identity59 H r q]
      _ = HL59 * fLift59 P Q r := by
          rw [← mul_assoc, single_mul_HL59]
  rw [hstep, ← Finset.mul_sum, sum_fLift59 H, HL59_mul_elem_univ]

/-- `F_η` 系数公式与非负。 -/
theorem coeff_F59 {p n K : ℕ} [NeZero p]
    (P : Finset (ZMod n × ZMod (p ^ K)))
    (η : ℕ) (z : ZMod n × ZMod (p ^ (K - 1))) :
    (F59 P η).coeff z
      = ∑ r : ZMod p, (if z - (0, ((η * r.val : ℕ) :
            ZMod (p ^ (K - 1)))) ∈ sliceE59 P r.val
          then (1 : ℤ) else 0) := by
  classical
  rw [F59, univZMod59_eq_univ, AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro r _
  exact coeff_single_mul_elem59 _ _ _

theorem coeff_F59_nonneg {p n K : ℕ}
    (P : Finset (ZMod n × ZMod (p ^ K))) (η : ℕ)
    (z : ZMod n × ZMod (p ^ (K - 1))) :
    0 ≤ (F59 P η).coeff z := by
  by_cases hp0 : p = 0
  · have hempty : univZMod59 p = ∅ := by
      rw [univZMod59, hp0]
      simp
    simp [F59, hempty]
  · haveI : NeZero p := ⟨hp0⟩
    rw [coeff_F59]
    apply Finset.sum_nonneg
    intro r _
    split <;> norm_num

/-- `F_η` 系数 `≤ 1`（与非空 `C_0` 卷积恒 1）。 -/
theorem coeff_F59_le_one {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (η : ℕ)
    (z : ZMod n × ZMod (p ^ (K - 1))) :
    (F59 P η).coeff z ≤ 1 := by
  classical
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  haveI : NeZero n := ⟨H.hn0⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ H.hp.ne_zero⟩
  have hpos : 0 < (sliceC59 Q (0 : ZMod p).val).card :=
    card_sliceC_pos59 H (ZMod.val_lt 0)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hpos
  have hcoeff : (F59 P η * elem59 (sliceC59 Q (0 : ZMod p).val)).coeff
      (z + b₀) = 1 := by
    rw [F59_mul_sliceC59 H η 0, coeff_oneG59]
  rw [coeff_mul_elem59] at hcoeff
  have hle : (F59 P η).coeff z
      ≤ ∑ b ∈ sliceC59 Q (0 : ZMod p).val,
          (F59 P η).coeff (z + b₀ - b) := by
    have hterm : (F59 P η).coeff (z + b₀ - b₀) = (F59 P η).coeff z := by
      congr 2
      abel
    rw [← hterm]
    apply Finset.single_le_sum
      (f := fun b => (F59 P η).coeff (z + b₀ - b))
    · intro b _
      exact coeff_F59_nonneg P η _
    · exact hb₀
  omega

/-- `F_η` 系数 0/1。 -/
theorem coeff_F59_zero_or_one {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (η : ℕ)
    (z : ZMod n × ZMod (p ^ (K - 1))) :
    (F59 P η).coeff z = 0 ∨ (F59 P η).coeff z = 1 := by
  have h1 := coeff_F59_nonneg P η z
  have h2 := coeff_F59_le_one H η z
  omega

/-- actual carrier 集 `D_η`（Li Theorem 3.3）。 -/
noncomputable def D59 {p n K : ℕ} (P : Finset (ZMod n × ZMod (p ^ K)))
    (η : ℕ) :
    Finset (ZMod n × ZMod (p ^ (K - 1))) :=
  if hn : n ≠ 0 ∧ p ≠ 0 ∧ p ^ (K - 1) ≠ 0 then
    letI : NeZero n := ⟨hn.1⟩
    letI : NeZero (p ^ (K - 1)) := ⟨hn.2.2⟩
    Finset.univ.filter (fun z => (F59 P η).coeff z = 1)
  else ∅

theorem elem59_D59 {p n K : ℕ} {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (η : ℕ) :
    elem59 (D59 P η) = F59 P η := by
  classical
  haveI : NeZero n := ⟨H.hn0⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ H.hp.ne_zero⟩
  have hD : D59 P η
      = Finset.univ.filter (fun z => (F59 P η).coeff z = 1) := by
    simp [D59, H.hn0, H.hp.ne_zero, pow_ne_zero _ H.hp.ne_zero]
  ext z
  rw [coeff_elem59]
  by_cases hz : (F59 P η).coeff z = 1
  · rw [if_pos (by simp [hD, hz]), hz]
  · have h0 : (F59 P η).coeff z = 0 :=
      (coeff_F59_zero_or_one H η z).resolve_right hz
    rw [if_neg (by simp [hD, hz]), h0]

/-- 群环等式 ⇒ 铺砌对。 -/
theorem tilesPair_of_elem59_mul59 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A B : Finset G}
    (h : (elem59 A * elem59 B : AddMonoidAlgebra ℤ G) = oneG59) :
    ReverseV7.TilesPair A B := by
  classical
  have hcard : ∀ z : G,
      ((A ×ˢ B).filter (fun t => t.1 + t.2 = z)).card = 1 := by
    intro z
    have hcoeff : (elem59 A * elem59 B : AddMonoidAlgebra ℤ G).coeff z
        = 1 := by
      rw [h, coeff_oneG59]
    rw [coeff_elem59_mul, ← Finset.sum_product'] at hcoeff
    have hsum : (∑ t ∈ A ×ˢ B, (if t.1 + t.2 = z then (1 : ℤ) else 0))
        = (((A ×ˢ B).filter (fun t => t.1 + t.2 = z)).card : ℤ) := by
      rw [Finset.card_eq_sum_ones]
      push_cast
      rw [Finset.sum_filter]
    rw [hsum] at hcoeff
    exact_mod_cast hcoeff
  constructor
  · intro t t' heq
    obtain ⟨a, b⟩ := t
    obtain ⟨a', b'⟩ := t'
    have hmem : (a.val, b.val) ∈ (A ×ˢ B).filter
        (fun t => t.1 + t.2 = a.val + b.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨a.property, b.property⟩, rfl⟩
    have hmem' : (a'.val, b'.val) ∈ (A ×ˢ B).filter
        (fun t => t.1 + t.2 = a.val + b.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨a'.property, b'.property⟩, heq.symm⟩
    obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp (hcard (a.val + b.val))
    rw [ht₀] at hmem hmem'
    have h1 : (a.val, b.val) = t₀ := Finset.mem_singleton.mp hmem
    have h2 : (a'.val, b'.val) = t₀ := Finset.mem_singleton.mp hmem'
    have hpair : (a.val, b.val) = (a'.val, b'.val) := h1.trans h2.symm
    exact Prod.ext (Subtype.ext (Prod.ext_iff.mp hpair).1)
      (Subtype.ext (Prod.ext_iff.mp hpair).2)
  · intro z
    obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp (hcard z)
    have hmem : t₀ ∈ (A ×ˢ B).filter (fun t => t.1 + t.2 = z) := by
      rw [ht₀]
      exact Finset.mem_singleton_self t₀
    obtain ⟨htmem, htz⟩ := Finset.mem_filter.mp hmem
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp htmem
    exact ⟨(⟨t₀.1, ha⟩, ⟨t₀.2, hb⟩), htz⟩

/-- **Theorem 3.3（actual carrier）**：`D_η ⊕ C_q = G`
对全部 `q`，平移切片两两不交（系数 0/1 形）。 -/
theorem carrier_tiles59 {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (η : ℕ) (q : ZMod p) :
    ReverseV7.TilesPair (D59 P η) (sliceC59 Q q.val)
    ∧ elem59 (D59 P η) = F59 P η := by
  haveI : NeZero n := ⟨H.hn0⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ H.hp.ne_zero⟩
  refine ⟨tilesPair_of_elem59_mul59 ?_, elem59_D59 H η⟩
  rw [elem59_D59 H η]
  exact F59_mul_sliceC59 H η q

/-- 投影系数形 (3.11)：`D_η(x,1)` 的 `h` 系数 =
`∑_r e_r` 的 `h` 系数（切片投影和）。 -/
theorem proj_F59 {p n K : ℕ} [NeZero p] [NeZero (p ^ (K - 1))]
    (hp : 2 ≤ p) (hK : 1 ≤ K)
    (P : Finset (ZMod n × ZMod (p ^ K))) (η : ℕ) (h : ZMod n) :
    (∑ j : ZMod (p ^ (K - 1)), (F59 P η).coeff (h, j))
      = ∑ r : ZMod p, (e59 P r.val).coeff h := by
  classical
  have hecoeff : ∀ r : ZMod p, (e59 P r.val).coeff h
      = ∑ a ∈ sliceE59 P r.val, (if a.1 = h then (1 : ℤ) else 0) := by
    intro r
    rw [e59, AddMonoidAlgebra.coeff_sum]
    simp only [Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
  rw [Finset.sum_congr rfl (fun r _ => hecoeff r)]
  rw [Finset.sum_congr rfl (fun j _ => coeff_F59 P η (h, j)),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  set t : ZMod (p ^ (K - 1)) := ((η * r.val : ℕ) : ZMod (p ^ (K - 1)))
    with htdef
  have hInd : ∀ j : ZMod (p ^ (K - 1)),
      (if (h, j) - (0, t) ∈ sliceE59 P r.val then (1 : ℤ) else 0)
        = ∑ a ∈ sliceE59 P r.val,
            (if a = (h, j - t) then (1 : ℤ) else 0) := by
    intro j
    have hpt : (h, j) - (0, t) = (h, j - t) := by ext <;> simp
    rw [hpt, Finset.sum_ite_eq' (sliceE59 P r.val) (h, j - t)
      (fun _ => (1 : ℤ))]
  rw [Finset.sum_congr rfl (fun j _ => hInd j), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hcase : a.1 = h
  · rw [if_pos hcase, Finset.sum_eq_single (a.2 + t)]
    · rw [if_pos (Prod.ext hcase (by abel))]
    · intro j _ hj
      rw [if_neg (fun heq => hj (by
        have h2 := congrArg Prod.snd heq
        show j = a.2 + t
        rw [h2]
        exact (sub_add_cancel j t).symm))]
    · simp
  · rw [if_neg hcase]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (fun heq => hcase (congrArg Prod.fst heq))]

/-! ## §7 §§4–6 恢复、下降与归纳接口 -/

/-- `ω^L = 1 ⇒ ω^(cast m).val = ω^m`。 -/
theorem pow_cast_val59 {ω : ℂ} {L : ℕ} [NeZero L] (hω : ω ^ L = 1)
    (m : ℕ) : ω ^ (((m : ℕ) : ZMod L).val) = ω ^ m := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod m L]
  rw [pow_add, pow_mul, hω, one_pow, one_mul]

/-- `ω^L = 1 ⇒ ω^(a+b).val = ω^(a.val+b.val)`。 -/
theorem pow_val_add59 {ω : ℂ} {L : ℕ} [NeZero L] (hω : ω ^ L = 1)
    (a b : ZMod L) : ω ^ (a + b).val = ω ^ (a.val + b.val) := by
  rw [ZMod.val_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) L]
  rw [pow_add, pow_mul, hω, one_pow, one_mul]

/-- 切片点幂和 = 切片 Fourier（一般特征）。 -/
theorem sum_slice_pow59 {p n K : ℕ} (hp : 2 ≤ p) (hK : 1 ≤ K)
    (P : Finset (ZMod n × ZMod (p ^ K))) (r : ℕ) (ξ ω : ℂ) :
    ∑ a ∈ sliceE59 P r, ξ ^ a.1.val * ω ^ a.2.val
      = SquareBatch57C.sliceFourier57 P ξ ω r := by
  classical
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ (by omega)⟩
  rw [sliceE59, SquareBatch56C.digitSlice56,
    Finset.sum_image (slice_injOn59 hp hK P r),
    SquareBatch57C.sliceFourier57]
  apply Finset.sum_congr rfl
  intro x _
  rw [ZMod.val_natCast_of_lt (div_lt59 hp hK x.2)]

/-- **纯/混合零恢复（组装 ⇒ 切片）**：延拓组装为零、
`ζ` 本原 `p^{v+1}` 次（`v ≥ 1`）⇒ 每切片 Fourier 零
（Li Prop 4.2(ii)/4.3 的系数核心，消费 57C）。 -/
theorem slice_eq_zero_of_assembly59 {p n K v : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0) (hv : 1 ≤ v)
    (P : Finset (ZMod n × ZMod (p ^ K)))
    {ξ ζ : ℂ} (hξ : ξ ^ n = 1) (hζ : IsPrimitiveRoot ζ (p ^ (v + 1)))
    (hzero : ∑ r ∈ Finset.range p,
      SquareBatch57C.sliceFourier57 P ξ (ζ ^ p) r * ζ ^ r = 0)
    {r : ℕ} (hr : r < p) :
    SquareBatch57C.sliceFourier57 P ξ (ζ ^ p) r = 0 := by
  classical
  obtain ⟨η, hη⟩ := ReverseV7.exists_primitiveRoot (n * p ^ v)
    (Nat.mul_pos (Nat.pos_of_ne_zero hn0) (pow_pos hp.pos v))
  have hωpow : (ζ ^ p) ^ (p ^ v) = 1 := by
    rw [← pow_mul, mul_comm p (p ^ v), ← pow_succ]
    exact hζ.pow_eq_one
  obtain ⟨⟨a, haξ⟩, ⟨b, hbω⟩⟩ := pow_of_primitive59 hp hn hn0 hη hξ
    hωpow
  have hmem : ∀ t : ℕ, SquareBatch57C.sliceFourier57 P ξ (ζ ^ p) t
      ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ) :=
    fun t => sliceFourier_mem_adjoin59 P haξ hbω t
  have hzero' : ∑ t : Fin p,
      ((⟨SquareBatch57C.sliceFourier57 P ξ (ζ ^ p) t.val,
        hmem t.val⟩ : IntermediateField.adjoin ℚ {η}) : ℂ)
        * ζ ^ t.val = 0 := by
    rw [← Fin.sum_univ_eq_sum_range] at hzero
    exact hzero
  have h := SquareBatch57C.coeff_eq_zero57 hp hn hn0 hv hη hζ hzero'
    ⟨r, hr⟩
  exact Subtype.ext_iff.mp h

/-- **混合零恢复（切片 ⇒ 组装）**：消费 58C。 -/
theorem assembly_eq_zero_of_slice59 {n p K : ℕ} (hp : 0 < p)
    {P : Finset (ZMod n × ZMod (p ^ K))} {ξ ζ : ℂ}
    (h : ∀ r < p, SquareBatch57C.sliceFourier57 P ξ (ζ ^ p) r = 0) :
    ∑ x ∈ P, ξ ^ x.1.val * ζ ^ x.2.val = 0 :=
  SquareBatch58C.fourier_eq_zero_of_slice_eq_zero58 hp h

/-- carrier Fourier 公式：`F_η` 求值 = 切片 Fourier 的
`ω^{ηr}` 加权和。 -/
theorem eval_F59 {p n K : ℕ} [NeZero n] [NeZero p] [NeZero (p ^ (K - 1))]
    (hp : p.Prime) (hK : 1 ≤ K)
    (P : Finset (ZMod n × ZMod (p ^ K))) (η : ℕ) {ξ ω : ℂ}
    (hω : ω ^ (p ^ (K - 1)) = 1) :
    (∑ z, (F59 P η).coeff z * ξ ^ z.1.val * ω ^ z.2.val)
      = ∑ r : ZMod p, ω ^ (η * r.val)
          * SquareBatch57C.sliceFourier57 P ξ ω r.val := by
  classical
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  calc (∑ z, (F59 P η).coeff z * ξ ^ z.1.val * ω ^ z.2.val)
      = ∑ z, ∑ r : ZMod p,
          (if z - (0, ((η * r.val : ℕ) : ZMod (p ^ (K - 1))))
              ∈ sliceE59 P r.val then (1 : ℂ) else 0)
            * ξ ^ z.1.val * ω ^ z.2.val := by
        apply Finset.sum_congr rfl
        intro z _
        rw [coeff_F59]
        push_cast
        simp only [Int.cast_ite, Int.cast_one, Int.cast_zero,
          Finset.sum_mul]
    _ = ∑ r : ZMod p, ∑ z,
          (if z - (0, ((η * r.val : ℕ) : ZMod (p ^ (K - 1))))
              ∈ sliceE59 P r.val then (1 : ℂ) else 0)
            * ξ ^ z.1.val * ω ^ z.2.val := by
          rw [Finset.sum_comm]
    _ = ∑ r : ZMod p, ω ^ (η * r.val)
          * SquareBatch57C.sliceFourier57 P ξ ω r.val := by
        apply Finset.sum_congr rfl
        intro r _
        set t : ZMod (p ^ (K - 1)) := ((η * r.val : ℕ) : ZMod (p ^ (K - 1)))
          with htdef
        have hInd : ∀ z : ZMod n × ZMod (p ^ (K - 1)),
            (if z - (0, t) ∈ sliceE59 P r.val then (1 : ℂ) else 0)
                * ξ ^ z.1.val * ω ^ z.2.val
              = ∑ a ∈ sliceE59 P r.val,
                  (if a = z - (0, t) then
                    ξ ^ z.1.val * ω ^ z.2.val else 0) := by
          intro z
          rw [Finset.sum_ite_eq' (sliceE59 P r.val) (z - (0, t))
            (fun _ => ξ ^ z.1.val * ω ^ z.2.val)]
          split <;> simp
        rw [Finset.sum_congr rfl (fun z _ => hInd z), Finset.sum_comm]
        rw [Finset.sum_congr rfl (g := fun a => ω ^ (η * r.val)
            * (ξ ^ a.1.val * ω ^ a.2.val)) (fun a _ => by
          rw [Finset.sum_eq_single (a + (0, t))]
          · rw [if_pos (by abel)]
            have h1 : (a + (0, t)).1.val = a.1.val := by simp
            have h2 : ω ^ (a + (0, t)).2.val = ω ^ (η * r.val) * ω ^ a.2.val := by
              have hpt : (a + (0, t)).2 = a.2 + t := by simp
              rw [hpt, pow_val_add59 hω, pow_add, mul_comm]
              congr 1
              rw [htdef]
              exact pow_cast_val59 hω (η * r.val)
            rw [h1, h2]
            ring
          · intro z _ hz
            rw [if_neg (fun heq => hz (by
              rw [heq]
              abel))]
          · simp)]
        rw [← Finset.mul_sum, sum_slice_pow59 hp.two_le hK P r.val ξ ω]

/-- `D_η` Fourier 公式。 -/
theorem eval_D59 {p n K : ℕ} [NeZero n] [NeZero p] [NeZero (p ^ (K - 1))]
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (η : ℕ) {ξ ω : ℂ}
    (hω : ω ^ (p ^ (K - 1)) = 1) :
    (∑ z ∈ D59 P η, ξ ^ z.1.val * ω ^ z.2.val)
      = ∑ r : ZMod p, ω ^ (η * r.val)
          * SquareBatch57C.sliceFourier57 P ξ ω r.val := by
  classical
  have heval := eval_F59 (ξ := ξ) H.hp H.hK P η hω
  have hcoeff : ∀ z, (F59 P η).coeff z
      = if z ∈ D59 P η then (1 : ℤ) else 0 := by
    intro z
    have h := congrArg (fun x : AddMonoidAlgebra ℤ
      (ZMod n × ZMod (p ^ (K - 1))) => x.coeff z) (elem59_D59 H η)
    rw [coeff_elem59] at h
    exact h.symm
  calc (∑ z ∈ D59 P η, ξ ^ z.1.val * ω ^ z.2.val)
      = ∑ z, (if z ∈ D59 P η then ξ ^ z.1.val * ω ^ z.2.val
          else 0) := by
        rw [← Finset.sum_filter]
        congr 1
        ext z
        simp
    _ = ∑ z, (F59 P η).coeff z * ξ ^ z.1.val * ω ^ z.2.val := by
        apply Finset.sum_congr rfl
        intro z _
        rw [hcoeff z]
        by_cases hz : z ∈ D59 P η <;> simp [hz]
    _ = ∑ r : ZMod p, ω ^ (η * r.val)
          * SquareBatch57C.sliceFourier57 P ξ ω r.val := heval

/-- **`η` 选择（Prop 4.3 核心）**：组装非零 ⇒ 存在
`η < p` 使加权和非零（消费 56C 插值唯一性）。 -/
theorem exists_eta_ne_zero59 {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v)
    {e : ℕ → ℂ} {ζ ω : ℂ} (hω : IsPrimitiveRoot ω (p ^ v))
    (hne : ∑ r ∈ Finset.range p, e r * ζ ^ r ≠ 0) :
    ∃ η < p, ∑ r ∈ Finset.range p, e r * (ω ^ η) ^ r ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hcard : ((Finset.range p).image (ω ^ ·)).card = p := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    apply Set.InjOn.mono _ hω.injOn_pow
    intro i hi
    simp only [Finset.coe_range, Set.mem_Iio] at hi ⊢
    calc i < p := hi
      _ ≤ p ^ v := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ v := Nat.pow_le_pow_right hp.pos hv
  have heval : ∀ x ∈ (Finset.range p).image (ω ^ ·),
      (∑ r ∈ Finset.range p, Polynomial.C (e r) * Polynomial.X ^ r).eval x
        = (∑ r ∈ Finset.range p,
            Polynomial.C ((0 : ℕ → ℂ) r) * Polynomial.X ^ r).eval x := by
    intro x hx
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hx
    have hηp : η < p := Finset.mem_range.mp hη
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
    rw [hcon η hηp]
    simp
  have he0 : ∀ r < p, e r = 0 := by
    intro r hr
    have h := SquareBatch56C.coeff_eq_of_eval_eq56 hcard heval hr
    simpa using h
  apply hne
  apply Finset.sum_eq_zero
  intro r hr
  rw [he0 r (Finset.mem_range.mp hr), zero_mul]

/-- **下降一步（descent，§5 接口）**：实际铺砌 + (3.5)
⇒ 小一层群中的 actual carrier 与全部 `C_q` 铺砌，
投影系数保留。归纳组装（分配选择 + Lemma 4.1 传递 +
CRT 运输）见文件头残余登记。 -/
theorem descent59 {p n K : ℕ} [NeZero p] [NeZero (p ^ (K - 1))]
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : CarrierHyp59 p n K P Q) (η : ℕ) :
    ∃ D : Finset (ZMod n × ZMod (p ^ (K - 1))),
      (∀ q : ZMod p, ReverseV7.TilesPair D (sliceC59 Q q.val))
      ∧ ∀ h : ZMod n,
          (∑ j : ZMod (p ^ (K - 1)), (F59 P η).coeff (h, j))
            = ∑ r : ZMod p, (e59 P r.val).coeff h := by
  refine ⟨D59 P η, fun q => (carrier_tiles59 H η q).1, fun h => ?_⟩
  exact proj_F59 H.hp.two_le H.hK P η h

/-! ## §8 含 2 真例与条件接收器 -/

/-- 真例：`p = 2, n = 3, K = 1`，`P` 横截行、`Q` 纵列，
(3.5) 均布，carrier `D_0` 与 `C_0` 铺砌
`ZMod 3 × ZMod 1`。 -/
theorem example59 :
    ∃ D : Finset (ZMod 3 × ZMod (2 ^ (1 - 1))),
      ReverseV7.TilesPair D
        (sliceC59 ({(0, 0), (0, 1)} :
          Finset (ZMod 3 × ZMod (2 ^ 1))) 0) := by
  have hpair : ReverseV7.TilesPair
      ({(0, 0), (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod (2 ^ 1)))
      ({(0, 0), (0, 1)} : Finset (ZMod 3 × ZMod (2 ^ 1))) := by
    constructor
    · intro x y hxy
      have hinj : ∀ x y : ({(0, 0), (1, 0), (2, 0)} :
            Finset (ZMod 3 × ZMod (2 ^ 1)))
          × ({(0, 0), (0, 1)} : Finset (ZMod 3 × ZMod (2 ^ 1))),
          x.1.val + x.2.val = y.1.val + y.2.val → x = y := by decide
      exact hinj x y hxy
    · intro g
      have hsurj : ∀ g : ZMod 3 × ZMod (2 ^ 1),
          ∃ a ∈ ({(0, 0), (1, 0), (2, 0)} :
            Finset (ZMod 3 × ZMod (2 ^ 1))),
          ∃ b ∈ ({(0, 0), (0, 1)} :
            Finset (ZMod 3 × ZMod (2 ^ 1))), a + b = g := by decide
      obtain ⟨a, ha, b, hb, hab⟩ := hsurj g
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  have hCeq : ∀ q q', q < 2 → q' < 2 →
      (sliceC59 ({(0, 0), (0, 1)} :
        Finset (ZMod 3 × ZMod (2 ^ 1))) q).card
        = (sliceC59 ({(0, 0), (0, 1)} :
          Finset (ZMod 3 × ZMod (2 ^ 1))) q').card := by
    intro q q' hq hq'
    interval_cases q <;> interval_cases q' <;> decide
  have H : CarrierHyp59 2 3 1
      ({(0, 0), (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod (2 ^ 1)))
      ({(0, 0), (0, 1)} : Finset (ZMod 3 × ZMod (2 ^ 1))) :=
    ⟨by decide, by decide, by norm_num, by norm_num, hpair, hCeq⟩
  exact ⟨D59 _ 0, (carrier_tiles59 H 0 0).1⟩

/-- 条件接收器原样登记（52C）：本体未证，不标无条件。 -/
theorem square_reverse_of_spec59 {p q r : ℕ} [NeZero p] [NeZero q]
    [NeZero r] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hspec : SquareBatch52C.SquareCyclicT2Spec52 p q r)
    {X : Finset (SquareBranches.Sq p q r)} (hX : X.Nonempty)
    (hTiles : SquareMissing.TilesG X) :
    ∃ Y : Finset (SquareBranches.Sq p q r),
      Y.Nonempty ∧ IsSpectralPair X Y :=
  SquareBatch52C.square_reverse_of_spec52 hp hq hr hpq hpr hqr
    hspec hX hTiles

#check @u59_zero_or_one
#check @u59_eq_one_iff
#check @char_relations59
#check @u59_shift
#check @u59_indep
#check @u59_rectangle
#check @u59_diag
#check @classification59
#check @u59_eq_ind59
#check @partition59
#check @e59_mul_c59
#check @minor59
#check @card_eq59
#check @card_Y59_eq
#check @card_Ystar59
#check @minor_bar59
#check @Ystar59_eq_empty
#check @Y59_eq_empty
#check @Xstar59_eq_univ
#check @carrier_identity59
#check @F59_mul_sliceC59
#check @coeff_F59_zero_or_one
#check @carrier_tiles59
#check @proj_F59
#check @slice_eq_zero_of_assembly59
#check @assembly_eq_zero_of_slice59
#check @eval_F59
#check @eval_D59
#check @exists_eta_ne_zero59
#check @descent59
#check @example59
#check @square_reverse_of_spec59
#print axioms u59_zero_or_one
#print axioms char_relations59
#print axioms u59_diag
#print axioms e59_mul_c59
#print axioms minor59
#print axioms Ystar59_eq_empty
#print axioms carrier_identity59
#print axioms carrier_tiles59
#print axioms eval_D59
#print axioms exists_eta_ne_zero59
#print axioms descent59
#print axioms example59
#print axioms square_reverse_of_spec59

end PaqBRC.SquareBatch59C
