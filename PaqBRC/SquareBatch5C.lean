module

public import PaqBRC.SquareBatch4C

@[expose] public section

/-!
# 三平方支线第五批 C 路：218 残余中位本体 + 219/220/221 本体推进

纸稿：`~/workspace/fuglede_square/纸稿/note-218.md`（§2 原始 D 顶等式、
§3 中位引理与源投影二分）、`note-219.md`、`note-220.md`、`note-221.md`。
分支图 `BRANCH_MAP_SQUARE.md` 第四批节：C 路剩余
`Residual218MedianSupply` / `Residual218BinaryAxisSupply` /
`Planar219Supply` / `GridDerivation220Supply` / `GridTiles220Supply` /
`Peeled221CaseSupply`（均在 `SquareBatch4C` 登记，未证）。
门槛线 `~/workspace/fuglede_lean/` 只读未动；已有文件不改。

## 本文件真证（无 sorry / 占位 / 改命题 / 结论塞假设）

1. **218 §2 Fourier 等式本体**：`y` 在 q 臂、`z` 在中心残余时，
   切片 Gram 零（相对基限制 `gram_filter_lowQ`）+ 逐坐标相位分解
   ⇒ 每低位 q 切片 `b` 上 W 表（`W b j a c` = 立方 `(a,b,c)` 中
   `topQ = j` 的点数）的二维 Fourier 系数
   `∑_{a,c} W b j a c ζ_p^{aU} ζ_r^{cW}` 与 `j` 无关
   （`fourier_eq_armQ`，`U/W` 为 y,z 顶位差的自然代表）。
   两步系数分离（`coeff_eq_of_prime_sum`）由此导出：混合比较
   （顶 p、顶 r 皆异）⇒ W 表混合对比与 j 无关；纯 p 比较
   ⇒ 行和差与行无关；纯 r 比较 ⇒ 列和差与列无关。
2. **218 §3 表常数引理**：不交非负表 + 相同混合对比（中位引理
   `SquareBatch4C.additive_of_disjoint_tables`）+ 行/列和差恒定
   ⇒ 恰一张表为正常数、其余为零（`exists_constant_table`）。
3. **218 残余二分本体（q 轴）**：残余循环模型投影
   `{(i,t) : γ t ≠ α i - 1}` 的孔洞分析——臂点投影在内
   ⇒ Y 有纯满 q 比较，与残余纯顶 q 合成 `q^2 ∣ N`（标记层 1+2）；
   孔洞且有混合比较点 ⇒ 表常数 ⇒ 每立方同基数 `k = p`
   ⇒ 整顶 p 周期；全孔洞无混合比较 ⇒ 臂顶位标签唯一
   （例外情形，`p ≠ r` 排除双标签）⇒ 两不同低位 q 臂点
   给纯满 q 比较 ⇒ `q^2 ∣ N`。r 轴经 `swap23` 搬运。
   合成 `Residual218MedianSupply` 本体闭合。
4. **二元轴缩减**：共同纯顶子情形闭合，剩余
   `Residual218BinaryCoreSupply`（逐轴否定共同纯顶）。
5. **220 网格导出比较点版闭合**：对比⇒常数表（`D ≥ 2` 版，
   不需中位引理）+ 比较点 ⇒ 正则网格；剩余
   `Grid220ComparatorSupply`（最大轴孔洞分流/二元例外）。
   网格铺砌拆单射层/非单射层两核心。
6. **219 拆两核心**（立方 `≥2` 特征值 / 单点耦合）+ 平面立方
   基数界；**221 三对型缩到 `{2,3,5}` 置换**，其余分案核心登记。

还缺（最小卡点）：`Residual218BinaryCoreSupply`、
`Grid220ComparatorSupply`、`GridTiles220InjectiveCore` /
`GridTiles220NonInjectiveCore`、`Planar219CubeCore` /
`Planar219SingletonCore`、`Peeled221CaseSupply` 五案本体。
`Residual218MedianSupply` 已无条件闭合；顶层 exactlyOne 仍吃
其余供给，不标三平方正向过 Lean。

含 2 真调用例见文末。构建：`lake build PaqBRC.SquareBatch5C`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch5C

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 抽象 Fourier 系数分离

`∑_{a<p} ∑_{c<r} Δ a c (ζ_p^U)^a (ζ_r^W)^c = 0`（Δ 整数表）时，
逐轴用相对基系数相等（`coeff_eq_of_prime_sum`）分离。 -/

/-- 左分离：`p ∤ U` ⇒ 每行 Fourier 和 `∑_c Δ a c (ζ_r^W)^c`
与行 `a` 无关。 -/
theorem sep_left {Δ : ℕ → ℕ → ℤ} (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) {U W : ℕ} (hU : ¬ p ∣ U)
    (hz : ∑ a ∈ range p, ∑ c ∈ range r,
      (Δ a c : ℂ) * (ZMod.stdAddChar (1 : ZMod p) ^ U) ^ a *
        (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ c = 0)
    {a a' : ℕ} (ha : a < p) (ha' : a' < p) :
    (∑ c ∈ range r, (Δ a c : ℂ) *
        (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ c) =
      ∑ c ∈ range r, (Δ a' c : ℂ) *
        (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ c := by
  classical
  set D : ℕ → ℂ := fun a => ∑ c ∈ range r, (Δ a c : ℂ) *
    (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ c with hD
  have hDmem : ∀ i < p, D i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ) := by
    intro i _
    apply sum_mem
    intro c _
    exact mul_mem (IntermediateField.intCast_mem _ _)
      (pow_mem (zeta_pow_mem_adjoin dvd_rfl W) c)
  have hz' : ∑ a ∈ range p,
      (ZMod.stdAddChar (1 : ZMod p) ^ U) ^ a * D a = 0 := by
    rw [← hz]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro c _
    ring
  exact coeff_eq_of_prime_sum hp
    ((Nat.coprime_primes hp hr).mpr hpr) D hDmem U hU hz' ha ha'

/-- 右分离：`r ∤ W` ⇒ 每列 Fourier 和 `∑_a Δ a c (ζ_p^U)^a`
与列 `c` 无关。 -/
theorem sep_right {Δ : ℕ → ℕ → ℤ} (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) {U W : ℕ} (hW : ¬ r ∣ W)
    (hz : ∑ a ∈ range p, ∑ c ∈ range r,
      (Δ a c : ℂ) * (ZMod.stdAddChar (1 : ZMod p) ^ U) ^ a *
        (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ c = 0)
    {c c' : ℕ} (hc : c < r) (hc' : c' < r) :
    (∑ a ∈ range p, (Δ a c : ℂ) *
        (ZMod.stdAddChar (1 : ZMod p) ^ U) ^ a) =
      ∑ a ∈ range p, (Δ a c' : ℂ) *
        (ZMod.stdAddChar (1 : ZMod p) ^ U) ^ a := by
  classical
  set E : ℕ → ℂ := fun c => ∑ a ∈ range p, (Δ a c : ℂ) *
    (ZMod.stdAddChar (1 : ZMod p) ^ U) ^ a with hE
  have hEmem : ∀ i < r, E i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod p)} : Set ℂ) := by
    intro i _
    apply sum_mem
    intro a _
    exact mul_mem (IntermediateField.intCast_mem _ _)
      (pow_mem (zeta_pow_mem_adjoin dvd_rfl U) a)
  have hz' : ∑ c ∈ range r,
      (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ c * E c = 0 := by
    rw [← hz, Finset.sum_comm]
    apply sum_congr rfl
    intro c _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  exact coeff_eq_of_prime_sum hr
    ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)) E hEmem W hW hz' hc hc'

/-- 混合对比分离：`p ∤ U`、`r ∤ W` ⇒ Δ 的混合对比为零
（218 §3「相同混合对比」的 Fourier 来源）。 -/
theorem mixed_contrast_eq_zero {Δ : ℕ → ℕ → ℤ} (hp : p.Prime)
    (hr : r.Prime) (hpr : p ≠ r) {U W : ℕ} (hU : ¬ p ∣ U)
    (hW : ¬ r ∣ W)
    (hz : ∑ a ∈ range p, ∑ c ∈ range r,
      (Δ a c : ℂ) * (ZMod.stdAddChar (1 : ZMod p) ^ U) ^ a *
        (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ c = 0)
    {a a' c c' : ℕ} (ha : a < p) (ha' : a' < p) (hc : c < r)
    (hc' : c' < r) :
    Δ a c - Δ a' c - Δ a c' + Δ a' c' = 0 := by
  classical
  -- 行 Fourier 和相等 ⇒ 差表行和为零，再对列分离
  have hrow := sep_left hp hr hpr hU hz ha ha'
  have hdiff : ∑ c ∈ range r,
      ((Δ a c - Δ a' c : ℤ) : ℂ) *
        (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ c = 0 := by
    rw [← sub_eq_zero] at hrow
    rw [← hrow, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro c _
    push_cast
    ring
  have hcol : ∀ x y : ℕ, x < r → y < r →
      (Δ a x - Δ a' x : ℤ) = Δ a y - Δ a' y := by
    intro x y hx hy
    have h := coeff_eq_of_prime_sum hr (Nat.coprime_one_right r)
      (fun c => ((Δ a c - Δ a' c : ℤ) : ℂ))
      (fun i _ => IntermediateField.intCast_mem _ _) W hW
      (by
        rw [← hdiff]
        apply sum_congr rfl
        intro c _
        ring) hx hy
    exact_mod_cast h
  have h := hcol c c' hc hc'
  omega

/-- 纯 p 分离：`p ∤ U` 且 r 频率平凡（`W = r`）⇒ Δ 行和与行无关。 -/
theorem rowsum_eq_of_fourier {Δ : ℕ → ℕ → ℤ} (hp : p.Prime)
    (hr : r.Prime) (hpr : p ≠ r) {U : ℕ} (hU : ¬ p ∣ U)
    (hz : ∑ a ∈ range p, ∑ c ∈ range r,
      (Δ a c : ℂ) * (ZMod.stdAddChar (1 : ZMod p) ^ U) ^ a *
        (ZMod.stdAddChar (1 : ZMod r) ^ r) ^ c = 0)
    {a a' : ℕ} (ha : a < p) (ha' : a' < p) :
    (∑ c ∈ range r, Δ a c) = ∑ c ∈ range r, Δ a' c := by
  have h := sep_left hp hr hpr hU hz ha ha'
  have hζ : ∀ c : ℕ, (ZMod.stdAddChar (1 : ZMod r) ^ r) ^ c = 1 := by
    intro c
    rw [(CoarseChar.prim r).pow_eq_one, one_pow]
  simp only [hζ, mul_one] at h
  exact_mod_cast h

/-- 纯 r 分离：`r ∤ W` 且 p 频率平凡（`U = p`）⇒ Δ 列和与列无关。 -/
theorem colsum_eq_of_fourier {Δ : ℕ → ℕ → ℤ} (hp : p.Prime)
    (hr : r.Prime) (hpr : p ≠ r) {W : ℕ} (hW : ¬ r ∣ W)
    (hz : ∑ a ∈ range p, ∑ c ∈ range r,
      (Δ a c : ℂ) * (ZMod.stdAddChar (1 : ZMod p) ^ p) ^ a *
        (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ c = 0)
    {c c' : ℕ} (hc : c < r) (hc' : c' < r) :
    (∑ a ∈ range p, Δ a c) = ∑ a ∈ range p, Δ a c' := by
  have h := sep_right hp hr hpr hW hz hc hc'
  have hζ : ∀ a : ℕ, (ZMod.stdAddChar (1 : ZMod p) ^ p) ^ a = 1 := by
    intro a
    rw [(CoarseChar.prim p).pow_eq_one, one_pow]
  simp only [hζ, mul_one] at h
  exact_mod_cast h

/-! ## 2. 表常数引理（218 §3 孔洞支组合核心）

`D ≥ 3` 张非负整数表两两不交支撑、混合对比全同（中位引理给出
加性）、行和差/列和差恒定 ⇒ 恰一张为正常数、其余为零。 -/

theorem exists_constant_table {D E F : ℕ} [NeZero E] [NeZero F]
    (hD : 3 ≤ D) {W : Fin D → Fin E → Fin F → ℤ}
    (hnonneg : ∀ d e f, 0 ≤ W d e f)
    (hdisj : ∀ e f d d', d ≠ d' → W d e f = 0 ∨ W d' e f = 0)
    (hmixed : ∀ d d' e e' f f',
      W d e f - W d e' f - W d e f' + W d e' f' =
        W d' e f - W d' e' f - W d' e f' + W d' e' f')
    (hrow : ∀ d d' e e',
      (∑ f, W d e f) - (∑ f, W d' e f) =
        (∑ f, W d e' f) - (∑ f, W d' e' f))
    (hcol : ∀ d d' f f',
      (∑ e, W d e f) - (∑ e, W d' e f) =
        (∑ e, W d e f') - (∑ e, W d' e f'))
    (hpos : ∃ d e f, 0 < W d e f) :
    ∃ d₀ : Fin D, ∃ k : ℤ, 0 < k ∧
      (∀ e f, W d₀ e f = k) ∧
      (∀ d, d ≠ d₀ → ∀ e f, W d e f = 0) := by
  classical
  obtain ⟨d₁, e₁, f₁, hd₁⟩ := hpos
  -- 中位引理：每表加性
  have hadd := SquareBatch4C.additive_of_disjoint_tables hD hnonneg
    hdisj hmixed
  choose α β hαβ using hadd
  -- 行和差恒定 ⇒ α 差恒定
  have hαdiff : ∀ d d' e e', α d e - α d' e = α d e' - α d' e' := by
    intro d d' e e'
    have h := hrow d d' e e'
    have hsum : ∀ (d : Fin D) (e : Fin E),
        (∑ f, W d e f) = F * α d e + ∑ f, β d f := by
      intro d e
      rw [sum_congr rfl (fun f _ => hαβ d e f), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum d e, hsum d' e, hsum d e', hsum d' e'] at h
    have hF : (F : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne F
    have : (F : ℤ) * (α d e - α d' e) = F * (α d e' - α d' e') := by
      linear_combination h
    exact mul_left_cancel₀ hF this
  -- 列和差恒定 ⇒ β 差恒定
  have hβdiff : ∀ d d' f f', β d f - β d' f = β d f' - β d' f' := by
    intro d d' f f'
    have h := hcol d d' f f'
    have hsum : ∀ (d : Fin D) (f : Fin F),
        (∑ e, W d e f) = (∑ e, α d e) + E * β d f := by
      intro d f
      rw [sum_congr rfl (fun e _ => hαβ d e f), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum d f, hsum d' f, hsum d f', hsum d' f'] at h
    have hE : (E : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne E
    have : (E : ℤ) * (β d f - β d' f) = E * (β d f' - β d' f') := by
      linear_combination h
    exact mul_left_cancel₀ hE this
  -- 表差恒定
  have hdiff : ∀ d d' e f e' f',
      W d e f - W d' e f = W d e' f' - W d' e' f' := by
    intro d d' e f e' f'
    rw [hαβ d e f, hαβ d' e f, hαβ d e' f', hαβ d' e' f']
    have h1 := hαdiff d d' e e'
    have h2 := hβdiff d d' f f'
    omega
  -- 每格有零表（D ≥ 2 且至多一表非零）
  have hzero : ∀ e f, ∃ d, W d e f = 0 := by
    intro e f
    by_cases h : W ⟨0, by omega⟩ e f = 0
    · exact ⟨⟨0, by omega⟩, h⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rcases hdisj e f ⟨0, by omega⟩ ⟨1, by omega⟩
        (by simp) with h0 | h1
      · exact absurd h0 h
      · exact h1
  -- 常数表引理：每表恒定
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  have hconst : ∀ d e f e' f', W d e f = W d e' f' :=
    SquareBatch4C.constant_of_diff_constant hnonneg hdiff hzero
  refine ⟨d₁, W d₁ e₁ f₁, hd₁, fun e f => hconst d₁ e f e₁ f₁, ?_⟩
  intro d hd e f
  by_contra hne
  have hpos' : 0 < W d e f := lt_of_le_of_ne (hnonneg d e f) (Ne.symm hne)
  have hpos₁ : 0 < W d₁ e f := by
    rw [hconst d₁ e f e₁ f₁]; exact hd₁
  rcases hdisj e f d d₁ hd with h | h <;> omega

/-! ## 3. 218 §2 相位分解与 W 表 Fourier 等式 -/

/-- W 表：低位 q 切片 `b` 上，立方 `(a,b,c)` 中 `topQ = j` 的点数。
纯顶 p 下每立方 `topQ` 恒定，故各 `j` 表支撑不交（§5 用）。 -/
def tableW (X : Finset (Sq p q r)) (b j a c : ℕ) : ℤ :=
  ((cube X a b c).filter fun x => topQ x = j).card

/-- W 表二维 Fourier 系数（频率 `U` 沿低位 p、`W` 沿低位 r）。 -/
noncomputable def fourierW (X : Finset (Sq p q r)) (b j U W : ℕ) : ℂ :=
  ∑ a ∈ range p, ∑ c ∈ range r, (tableW X b j a c : ℂ) *
    (ZMod.stdAddChar (1 : ZMod p) ^ U) ^ a *
    (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ c

theorem star_stdAddChar_mul_mul {ℓ : ℕ} [NeZero ℓ]
    (a b c : ZMod (ℓ ^ 2)) :
    star (ZMod.stdAddChar (a * b)) * ZMod.stdAddChar (a * c) =
      ZMod.stdAddChar ((c - b) * a) := by
  have hstar : ∀ t : ZMod (ℓ ^ 2),
      star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
    intro t
    rw [Complex.star_def, ← AddChar.map_neg_eq_conj]
  rw [hstar, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- 低位为零的坐标是顶位的整倍数 cast。 -/
theorem eq_cast_mul_top {ℓ : ℕ} [NeZero ℓ] (y : ZMod (ℓ ^ 2))
    (h : y.val % ℓ = 0) :
    y = ((ℓ * (y.val / ℓ) : ℕ) : ZMod (ℓ ^ 2)) := by
  have hdvd : ℓ ∣ y.val := Nat.dvd_of_mod_eq_zero h
  rw [Nat.mul_div_cancel' hdvd]
  exact (ZMod.natCast_zmod_val y).symm

/-- 两低位零坐标之差是 `ℓ * (顶差的自然代表)` 的 cast。 -/
theorem sub_eq_cast_mul {ℓ : ℕ} [NeZero ℓ] (hℓ : 0 < ℓ)
    (y z : ZMod (ℓ ^ 2)) (hy : y.val % ℓ = 0) (hz : z.val % ℓ = 0) :
    z - y = ((ℓ * (z.val / ℓ + ℓ - y.val / ℓ) : ℕ) : ZMod (ℓ ^ 2)) := by
  have hu : y.val / ℓ < ℓ := by
    rw [Nat.div_lt_iff_lt_mul hℓ]
    simpa [pow_two] using ZMod.val_lt y
  generalize hu_eq : y.val / ℓ = u
  generalize hv_eq : z.val / ℓ = v
  have hu' : u < ℓ := hu_eq ▸ hu
  have h1 : ℓ * (v + ℓ - u) + ℓ * u = ℓ * v + ℓ * ℓ := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    congr 1
    exact Nat.sub_add_cancel (show u ≤ v + ℓ by omega)
  have hz' : z = ((ℓ * v : ℕ) : ZMod (ℓ ^ 2)) := by
    rw [← hv_eq]; exact eq_cast_mul_top z hz
  have hy' : y = ((ℓ * u : ℕ) : ZMod (ℓ ^ 2)) := by
    rw [← hu_eq]; exact eq_cast_mul_top y hy
  rw [sub_eq_iff_eq_add, hz', hy', ← Nat.cast_add, h1, Nat.cast_add,
    show ((ℓ * ℓ : ℕ) : ZMod (ℓ ^ 2)) = 0 from
      (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [pow_two]), add_zero]

/-- 低位零减低位 `s ≠ 0` 的差低位为 `ℓ - s`。 -/
theorem sub_val_mod_eq {ℓ : ℕ} [NeZero ℓ] (y z : ZMod (ℓ ^ 2))
    (hz : z.val % ℓ = 0) (hy0 : 0 < y.val % ℓ) (hyℓ : y.val % ℓ < ℓ) :
    (z - y).val % ℓ = ℓ - y.val % ℓ := by
  have hadd := ZMod.val_add (z - y) y
  rw [sub_add_cancel] at hadd
  have hmod : ((z - y).val + y.val) % ℓ = 0 := by
    have h1 : z.val % ℓ = ((z - y).val + y.val) % ℓ := by
      rw [hadd, Nat.mod_mod_of_dvd _ (dvd_pow_self ℓ (by norm_num : (2:ℕ) ≠ 0))]
    rw [hz] at h1
    exact h1.symm
  rw [Nat.add_mod] at hmod
  have hA : (z - y).val % ℓ < ℓ := Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) hyℓ)
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hk2 : k ≤ 1 := by
    by_contra hk1
    push Not at hk1
    have : ℓ * k ≥ ℓ * 2 := Nat.mul_le_mul_left ℓ hk1
    omega
  interval_cases k
  · simp at hk; omega
  · omega

/-- **218 §2 相位分解**：`y` 在 q 臂（低位 `(0,s,0)`，`s ≠ 0`）、
`z` 在中心（低位全零）、`x` 在低位 q 切片 `b` 时，
`conj χ(x·y) χ(x·z)` = 切片常数 × `ζ_p^{U·lowP x} ζ_r^{W·lowR x}
ζ_q^{(q-s)·topQ x}`，`U/W` 为顶位差自然代表。 -/
theorem phase_armQ {x y z : Sq p q r}
    (hyP : lowP y = 0) (hyR : lowR y = 0)
    (hzP : lowP z = 0) (hzQ : lowQ z = 0) (hzR : lowR z = 0)
    {b : ℕ} (hb : lowQ x = b) (hs : 0 < lowQ y) (hsq : lowQ y < q) :
    star (productChar x y) * productChar x z =
      ZMod.stdAddChar ((z.2.1 - y.2.1) * ((b : ℕ) : ZMod (q ^ 2))) *
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP z + p - topP y)) ^ lowP x *
        (ZMod.stdAddChar (1 : ZMod r) ^ (topR z + r - topR y)) ^ lowR x *
        (ZMod.stdAddChar (1 : ZMod q) ^ (q - lowQ y)) ^ topQ x := by
  have hcoordP : ∀ w : Sq p q r, lowP w = 0 →
      ∀ x : Sq p q r,
      star (ZMod.stdAddChar (x.1 * y.1)) * ZMod.stdAddChar (x.1 * z.1) =
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP z + p - topP y)) ^ lowP x := by
    intro w _ x
    rw [star_stdAddChar_mul_mul,
      sub_eq_cast_mul (NeZero.pos p) y.1 z.1 hyP hzP,
      stdAddChar_top_mul]
    show (ZMod.stdAddChar (1 : ZMod p)) ^
        ((topP z + p - topP y) * (x.1.val % p)) = _
    rw [pow_mul]
    rfl
  have hcoordR : star (ZMod.stdAddChar (x.2.2 * y.2.2)) *
        ZMod.stdAddChar (x.2.2 * z.2.2) =
      (ZMod.stdAddChar (1 : ZMod r) ^ (topR z + r - topR y)) ^ lowR x := by
    rw [star_stdAddChar_mul_mul,
      sub_eq_cast_mul (NeZero.pos r) y.2.2 z.2.2 hyR hzR,
      stdAddChar_top_mul]
    show (ZMod.stdAddChar (1 : ZMod r)) ^
        ((topR z + r - topR y) * (x.2.2.val % r)) = _
    rw [pow_mul]
    rfl
  have hcoordQ : star (ZMod.stdAddChar (x.2.1 * y.2.1)) *
        ZMod.stdAddChar (x.2.1 * z.2.1) =
      ZMod.stdAddChar ((z.2.1 - y.2.1) * ((b : ℕ) : ZMod (q ^ 2))) *
        (ZMod.stdAddChar (1 : ZMod q) ^ (q - lowQ y)) ^ topQ x := by
    rw [star_stdAddChar_mul_mul,
      stdAddChar_mul_cube (z.2.1 - y.2.1) x.2.1 hb,
      sub_val_mod_eq y.2.1 z.2.1 hzQ hs hsq]
    rfl
  unfold productChar
  rw [star_mul, star_mul]
  have hp' := hcoordP y hyP x
  calc star (ZMod.stdAddChar (x.2.2 * y.2.2)) *
        (star (ZMod.stdAddChar (x.2.1 * y.2.1)) *
          star (ZMod.stdAddChar (x.1 * y.1))) *
        (ZMod.stdAddChar (x.1 * z.1) * ZMod.stdAddChar (x.2.1 * z.2.1) *
          ZMod.stdAddChar (x.2.2 * z.2.2))
      = (star (ZMod.stdAddChar (x.1 * y.1)) *
          ZMod.stdAddChar (x.1 * z.1)) *
        (star (ZMod.stdAddChar (x.2.1 * y.2.1)) *
          ZMod.stdAddChar (x.2.1 * z.2.1)) *
        (star (ZMod.stdAddChar (x.2.2 * y.2.2)) *
          ZMod.stdAddChar (x.2.2 * z.2.2)) := by ring
    _ = _ := by rw [hp', hcoordQ, hcoordR]; ring

/-- 按 `(lowP, lowR)` 分组求和。 -/
theorem sum_group_low {S : Finset (Sq p q r)} (f : ℕ → ℕ → ℂ) :
    ∑ x ∈ S, f (lowP x) (lowR x) =
      ∑ a ∈ range p, ∑ c ∈ range r,
        ((S.filter fun x => lowP x = a ∧ lowR x = c).card : ℂ) * f a c := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun x => (lowP x, lowR x))
    (t := range p ×ˢ range r)
    (fun x _ => mem_product.mpr ⟨mem_range.mpr (lowP_lt (NeZero.pos p) x),
      mem_range.mpr (lowR_lt (NeZero.pos r) x)⟩), sum_product]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro c _
  have hfilter : S.filter (fun x => (lowP x, lowR x) = (a, c)) =
      S.filter (fun x => lowP x = a ∧ lowR x = c) := by
    ext x
    simp [Prod.ext_iff]
  rw [hfilter, sum_congr rfl (g := fun _ => f a c)
    (fun x hx => by
      obtain ⟨-, h1, h2⟩ := mem_filter.mp hx
      rw [h1, h2]), sum_const, nsmul_eq_mul]

/-- 切片内 `topQ = j` 的点按立方分组即 W 表。 -/
theorem sum_slice_tableW (X : Finset (Sq p q r)) (b j : ℕ)
    (f : ℕ → ℕ → ℂ) :
    ∑ x ∈ (X.filter fun x => lowQ x = b).filter (fun x => topQ x = j),
        f (lowP x) (lowR x) =
      ∑ a ∈ range p, ∑ c ∈ range r, (tableW X b j a c : ℂ) * f a c := by
  classical
  rw [sum_group_low]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro c _
  have hfilter : ((X.filter fun x => lowQ x = b).filter
        (fun x => topQ x = j)).filter (fun x => lowP x = a ∧ lowR x = c) =
      (cube X a b c).filter (fun x => topQ x = j) := by
    ext x
    simp only [cube, mem_filter]
    tauto
  rw [hfilter]
  rfl

/-- **218 §2 Fourier 等式本体**：q 臂点 `y` 与中心点 `z` 的切片
正交 ⇒ 每切片 `b` 上 W 表 Fourier 系数与表指标 `j` 无关。 -/
theorem fourier_eq_armQ (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (_hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {y z : Sq p q r} (hy : y ∈ Y) (hz : z ∈ Y)
    (hyP : lowP y = 0) (hyQ : lowQ y ≠ 0) (hyR : lowR y = 0)
    (hzP : lowP z = 0) (hzQ : lowQ z = 0) (hzR : lowR z = 0)
    {b : ℕ} (hb : b < q) {j j' : ℕ} (hj : j < q) (hj' : j' < q) :
    fourierW X b j (topP z + p - topP y) (topR z + r - topR y) =
      fourierW X b j' (topP z + p - topP y) (topR z + r - topR y) := by
  classical
  set U := topP z + p - topP y with hU
  set W := topR z + r - topR y with hW
  set s := lowQ y with hsdef
  have hs0 : 0 < s := Nat.pos_of_ne_zero hyQ
  have hsq : s < q := lowQ_lt hq.pos y
  have hyz : y ≠ z := by rintro rfl; exact hyQ hzQ
  have hgram : Selector.gram productChar (X.filter fun x => lowQ x = b)
      y z = 0 :=
    gram_filter_lowQ hp hq hr hpq hqr
      (hs.orthogonal y hy z hz hyz)
      (fun h => hyQ (h.trans hzQ)) hb
  -- 展开切片 Gram 并代入相位分解
  have hsum0 : ∑ x ∈ X.filter (fun x => lowQ x = b),
      ZMod.stdAddChar ((z.2.1 - y.2.1) * ((b : ℕ) : ZMod (q ^ 2))) *
        ((ZMod.stdAddChar (1 : ZMod p) ^ U) ^ lowP x *
          (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ lowR x *
          (ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ topQ x) = 0 := by
    rw [← hgram]
    unfold Selector.gram
    apply sum_congr rfl
    intro x hx
    have hxb : lowQ x = b := (mem_filter.mp hx).2
    rw [phase_armQ hyP hyR hzP hzQ hzR hxb hs0 hsq]
    ring
  -- 按 topQ 分组，消去切片常数
  have hgroup : ∀ ω : ℂ,
      ∑ x ∈ X.filter (fun x => lowQ x = b),
        ω * ((ZMod.stdAddChar (1 : ZMod p) ^ U) ^ lowP x *
          (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ lowR x *
          (ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ topQ x) =
      ω * ∑ j ∈ range q, (ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ j *
        fourierW X b j U W := by
    intro ω
    rw [Finset.mul_sum, ← sum_fiberwise_of_maps_to (g := topQ)
      (t := range q)
      (fun x _ => mem_range.mpr (topQ_lt hq.pos x))]
    apply sum_congr rfl
    intro j _
    have hinner : ∑ x ∈ (X.filter fun x => lowQ x = b).filter
          (fun x => topQ x = j),
          ω * ((ZMod.stdAddChar (1 : ZMod p) ^ U) ^ lowP x *
            (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ lowR x *
            (ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ topQ x) =
        ω * ((ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ j *
          fourierW X b j U W) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [sum_congr rfl (g := fun x =>
          (ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ j *
            ((ZMod.stdAddChar (1 : ZMod p) ^ U) ^ lowP x *
              (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ lowR x))
        (fun x hx => by
          rw [(mem_filter.mp hx).2]; ring), ← Finset.mul_sum]
      congr 1
      rw [sum_slice_tableW X b j
        (fun a c => (ZMod.stdAddChar (1 : ZMod p) ^ U) ^ a *
          (ZMod.stdAddChar (1 : ZMod r) ^ W) ^ c)]
      unfold fourierW
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro c _
      ring
    rw [hinner]
  have hK : ZMod.stdAddChar ((z.2.1 - y.2.1) * ((b : ℕ) : ZMod (q ^ 2))) ≠ 0 :=
    stdAddChar_ne_zero _
  have hzsum : ∑ j ∈ range q,
      (ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ j *
        fourierW X b j U W = 0 := by
    have h := hgroup (ZMod.stdAddChar ((z.2.1 - y.2.1) *
      ((b : ℕ) : ZMod (q ^ 2))))
    rw [hsum0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hK
  -- 系数分离：fourierW 值在 Q(ζ_{pr}) 中
  have : NeZero (p * r) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne r)⟩
  have hCmem : ∀ i < q, fourierW X b i U W ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (p * r))} : Set ℂ) := by
    intro i _
    unfold fourierW
    apply sum_mem
    intro a _
    apply sum_mem
    intro c _
    exact mul_mem (mul_mem (IntermediateField.intCast_mem _ _)
      (pow_mem (zeta_pow_mem_adjoin (dvd_mul_right p r) U) a))
      (pow_mem (zeta_pow_mem_adjoin (dvd_mul_left r p) W) c)
  have hcop : Nat.Coprime q (p * r) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
      ((Nat.coprime_primes hq hr).mpr hqr)
  have hndvd : ¬ q ∣ q - s := by
    intro hdvd
    have hlt : q - s < q := by omega
    have hpos : 0 < q - s := by omega
    exact absurd (Nat.eq_zero_of_dvd_of_lt hdvd hlt) (by omega)
  exact coeff_eq_of_prime_sum hq hcop (fun j => fourierW X b j U W)
    hCmem (q - s) hndvd hzsum hj hj'

/-! ## 4. Fourier 等式 ⇒ 对比恒定；标记整除 -/

/-- 顶位不同 ⇒ 顶差自然代表不被该素数整除。 -/
theorem not_dvd_top_diff {ℓ u v : ℕ} (hu : u < ℓ) (hv : v < ℓ)
    (hne : u ≠ v) : ¬ ℓ ∣ v + ℓ - u := by
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : k ≤ 1 := by
    by_contra hk1
    push Not at hk1
    have : ℓ * k ≥ ℓ * 2 := Nat.mul_le_mul_left ℓ hk1
    omega
  interval_cases k
  · simp at hk; omega
  · omega

/-- Fourier 等式的差表形式（分离引理输入）。 -/
theorem fourierW_sub_eq_zero (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {y z : Sq p q r} (hy : y ∈ Y) (hz : z ∈ Y)
    (hyP : lowP y = 0) (hyQ : lowQ y ≠ 0) (hyR : lowR y = 0)
    (hzP : lowP z = 0) (hzQ : lowQ z = 0) (hzR : lowR z = 0)
    {b : ℕ} (hb : b < q) {j j' : ℕ} (hj : j < q) (hj' : j' < q) :
    ∑ a ∈ range p, ∑ c ∈ range r,
      ((tableW X b j a c - tableW X b j' a c : ℤ) : ℂ) *
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP z + p - topP y)) ^ a *
        (ZMod.stdAddChar (1 : ZMod r) ^ (topR z + r - topR y)) ^ c = 0 := by
  have h := fourier_eq_armQ hp hq hr hpq hpr hqr hs hy hz hyP hyQ hyR
    hzP hzQ hzR hb hj hj'
  rw [← sub_eq_zero] at h
  unfold fourierW at h
  rw [← h, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  push_cast
  ring

/-- **混合比较 ⇒ 相同混合对比**（218 §3）：臂点与残余点顶 p、顶 r
皆异时，每切片 W 表混合对比与表指标无关。 -/
theorem tableW_mixed_contrast (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {y z : Sq p q r} (hy : y ∈ Y) (hz : z ∈ Y)
    (hyP : lowP y = 0) (hyQ : lowQ y ≠ 0) (hyR : lowR y = 0)
    (hzP : lowP z = 0) (hzQ : lowQ z = 0) (hzR : lowR z = 0)
    (htopP : topP y ≠ topP z) (htopR : topR y ≠ topR z)
    {b : ℕ} (hb : b < q) {j j' : ℕ} (hj : j < q) (hj' : j' < q)
    {a a' : ℕ} (ha : a < p) (ha' : a' < p)
    {c c' : ℕ} (hc : c < r) (hc' : c' < r) :
    tableW X b j a c - tableW X b j a' c - tableW X b j a c' +
        tableW X b j a' c' =
      tableW X b j' a c - tableW X b j' a' c - tableW X b j' a c' +
        tableW X b j' a' c' := by
  have hz0 := fourierW_sub_eq_zero hp hq hr hpq hpr hqr hs hy hz hyP hyQ
    hyR hzP hzQ hzR hb hj hj'
  have h := mixed_contrast_eq_zero hp hr hpr
    (not_dvd_top_diff (topP_lt hp.pos y) (topP_lt hp.pos z) htopP)
    (not_dvd_top_diff (topR_lt hr.pos y) (topR_lt hr.pos z) htopR)
    hz0 ha ha' hc hc'
  omega

/-- **纯 p 比较 ⇒ 行和差恒定**：顶 p 异、顶 r 同。 -/
theorem tableW_rowsum_diff (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {y z : Sq p q r} (hy : y ∈ Y) (hz : z ∈ Y)
    (hyP : lowP y = 0) (hyQ : lowQ y ≠ 0) (hyR : lowR y = 0)
    (hzP : lowP z = 0) (hzQ : lowQ z = 0) (hzR : lowR z = 0)
    (htopP : topP y ≠ topP z) (htopR : topR y = topR z)
    {b : ℕ} (hb : b < q) {j j' : ℕ} (hj : j < q) (hj' : j' < q)
    {a a' : ℕ} (ha : a < p) (ha' : a' < p) :
    (∑ c ∈ range r, tableW X b j a c) -
        (∑ c ∈ range r, tableW X b j' a c) =
      (∑ c ∈ range r, tableW X b j a' c) -
        (∑ c ∈ range r, tableW X b j' a' c) := by
  have hz0 := fourierW_sub_eq_zero hp hq hr hpq hpr hqr hs hy hz hyP hyQ
    hyR hzP hzQ hzR hb hj hj'
  have hW : topR z + r - topR y = r := by
    have h1 := topR_lt hr.pos y
    omega
  rw [hW] at hz0
  have h := rowsum_eq_of_fourier hp hr hpr
    (not_dvd_top_diff (topP_lt hp.pos y) (topP_lt hp.pos z) htopP)
    hz0 ha ha'
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h
  omega

/-- **纯 r 比较 ⇒ 列和差恒定**：顶 r 异、顶 p 同。 -/
theorem tableW_colsum_diff (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {y z : Sq p q r} (hy : y ∈ Y) (hz : z ∈ Y)
    (hyP : lowP y = 0) (hyQ : lowQ y ≠ 0) (hyR : lowR y = 0)
    (hzP : lowP z = 0) (hzQ : lowQ z = 0) (hzR : lowR z = 0)
    (htopP : topP y = topP z) (htopR : topR y ≠ topR z)
    {b : ℕ} (hb : b < q) {j j' : ℕ} (hj : j < q) (hj' : j' < q)
    {c c' : ℕ} (hc : c < r) (hc' : c' < r) :
    (∑ a ∈ range p, tableW X b j a c) -
        (∑ a ∈ range p, tableW X b j' a c) =
      (∑ a ∈ range p, tableW X b j a c') -
        (∑ a ∈ range p, tableW X b j' a c') := by
  have hz0 := fourierW_sub_eq_zero hp hq hr hpq hpr hqr hs hy hz hyP hyQ
    hyR hzP hzQ hzR hb hj hj'
  have hU : topP z + p - topP y = p := by
    have h1 := topP_lt hp.pos y
    omega
  rw [hU] at hz0
  have h := colsum_eq_of_fourier hp hr hpr
    (not_dvd_top_diff (topR_lt hr.pos y) (topR_lt hr.pos z) htopR)
    hz0 hc hc'
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h
  omega

/-- **纯满 q 比较 + 纯顶 q ⇒ `q^2 ∣ N`**（218 §3 内投影支：
标记层 2 由纯满比较、层 1 由纯顶比较，经 rotate 搬运）。 -/
theorem sq_dvd_card_of_pureTopQ_fullQ (hq : q.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPure : PureTopQ Y) {y z : Sq p q r} (hy : y ∈ Y) (hz : z ∈ Y)
    (h1 : y.1 = z.1) (h2 : y.2.2 = z.2.2)
    (hlow : lowQ y ≠ lowQ z) : q ^ 2 ∣ X.card := by
  have hs' := spectralPair_rotate hs
  obtain ⟨w, hw, w', hw', hother, hlow', htop'⟩ :=
    SquareBatch2A.pureTopP_image_rotate_of_pureTopQ hPure
  have hmark1 : SquareBatch3B.MarkP1 (X.image rotate) :=
    SquareBatch3B.markP1_of_topP_ne hq hs'.symm hw hw'
      (congrArg Prod.fst hother) (congrArg Prod.snd hother) hlow' htop'
  have hmark2 : SquareBatch3B.MarkP2 (X.image rotate) :=
    SquareBatch3B.markP2_of_lowP_ne hq hs'.symm
      (mem_image.mpr ⟨y, hy, rfl⟩) (mem_image.mpr ⟨z, hz, rfl⟩)
      h2 h1 hlow
  have h := SquareBatch3B.sq_dvd_card_of_marks hq hmark1 hmark2
  rwa [card_image_of_injective _ rotate_injective] at h

/-! ## 5. 残余循环投影：孔洞刻画（218 §3）

残余 `R` 是循环区间模型 `mkTop 0 0 0 i j t ∈ R ↔
InCyclicInterval (α i) (β j) (γ t)`。投影到 `(topP, topR)`：
`(i,t)` 在投影内 iff 非孔洞 `γ t ≠ α i - 1 (mod k)`。 -/

/-- 循环投影孔洞：`γ t = α i - 1`（模 `k`）。 -/
def CyclicHole {k m n : ℕ} (α : Fin m → Fin k) (γ : Fin n → Fin k)
    (i : Fin m) (t : Fin n) : Prop :=
  (γ t).val + 1 = (α i).val ∨ ((α i).val = 0 ∧ (γ t).val + 1 = k)

theorem alpha_val_eq_of_hole_same_t {k m n : ℕ}
    {α : Fin m → Fin k} {γ : Fin n → Fin k} {i i' : Fin m} {t : Fin n}
    (h : CyclicHole α γ i t) (h' : CyclicHole α γ i' t) :
    (α i).val = (α i').val := by
  have h1 := (α i).isLt
  have h2 := (α i').isLt
  have h3 := (γ t).isLt
  rcases h with h | h <;> rcases h' with h' | h' <;> omega

theorem gamma_val_eq_of_hole_same_i {k m n : ℕ}
    {α : Fin m → Fin k} {γ : Fin n → Fin k} {i : Fin m} {t t' : Fin n}
    (h : CyclicHole α γ i t) (h' : CyclicHole α γ i t') :
    (γ t).val = (γ t').val := by
  have h1 := (α i).isLt
  have h2 := (γ t).isLt
  have h3 := (γ t').isLt
  rcases h with h | h <;> rcases h' with h' | h' <;> omega

/-- α 满射、孔洞 `(i,t)` ⇒ 有 `i' ≠ i` 非孔洞（纯 p 比较点存在）。 -/
theorem exists_not_hole_left {k m n : ℕ} (hk : 2 ≤ k)
    {α : Fin m → Fin k} {γ : Fin n → Fin k}
    (hα : Function.Surjective α) {i : Fin m} {t : Fin n}
    (h : CyclicHole α γ i t) :
    ∃ i' : Fin m, i' ≠ i ∧ ¬ CyclicHole α γ i' t := by
  by_contra hcon
  push Not at hcon
  have hconst : ∀ i' : Fin m, (α i').val = (α i).val := by
    intro i'
    by_cases hi' : i' = i
    · rw [hi']
    · exact alpha_val_eq_of_hole_same_t (hcon i' hi') h
  obtain ⟨i0, hi0⟩ := hα ⟨0, by omega⟩
  obtain ⟨i1, hi1⟩ := hα ⟨1, by omega⟩
  have h0 : (α i0).val = 0 := by rw [hi0]
  have h1 : (α i1).val = 1 := by rw [hi1]
  rw [hconst i0] at h0
  rw [hconst i1] at h1
  omega

/-- γ 满射、孔洞 `(i,t)` ⇒ 有 `t' ≠ t` 非孔洞（纯 r 比较点存在）。 -/
theorem exists_not_hole_right {k m n : ℕ} (hk : 2 ≤ k)
    {α : Fin m → Fin k} {γ : Fin n → Fin k}
    (hγ : Function.Surjective γ) {i : Fin m} {t : Fin n}
    (h : CyclicHole α γ i t) :
    ∃ t' : Fin n, t' ≠ t ∧ ¬ CyclicHole α γ i t' := by
  by_contra hcon
  push Not at hcon
  have hconst : ∀ t' : Fin n, (γ t').val = (γ t).val := by
    intro t'
    by_cases ht' : t' = t
    · rw [ht']
    · exact gamma_val_eq_of_hole_same_i (hcon t' ht') h
  obtain ⟨t0, ht0⟩ := hγ ⟨0, by omega⟩
  obtain ⟨t1, ht1⟩ := hγ ⟨1, by omega⟩
  have h0 : (γ t0).val = 0 := by rw [ht0]
  have h1 : (γ t1).val = 1 := by rw [ht1]
  rw [hconst t0] at h0
  rw [hconst t1] at h1
  omega

/-- 孔洞的循环距离刻画：`((γ t).val + k - (α i).val) % k = k - 1`。 -/
theorem cyclicDist_eq_of_hole {k m n : ℕ} (hk : 2 ≤ k)
    {α : Fin m → Fin k} {γ : Fin n → Fin k} {i : Fin m} {t : Fin n}
    (h : CyclicHole α γ i t) :
    ((γ t).val + k - (α i).val) % k = k - 1 := by
  have hαlt := (α i).isLt
  have hγlt := (γ t).isLt
  rcases h with h | ⟨h1, h2⟩
  · have heq : (γ t).val + k - (α i).val = k - 1 := by omega
    rw [heq, Nat.mod_eq_of_lt (by omega)]
  · have heq : (γ t).val + k - (α i).val = 2 * k - 1 := by omega
    rw [heq, show 2 * k - 1 = (k - 1) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- 非孔洞 ⇒ 循环距离 `< k - 1`。 -/
theorem cyclicDist_lt_of_not_hole {k m n : ℕ} (hk : 2 ≤ k)
    {α : Fin m → Fin k} {γ : Fin n → Fin k} {i : Fin m} {t : Fin n}
    (h : ¬ CyclicHole α γ i t) :
    ((γ t).val + k - (α i).val) % k < k - 1 := by
  have hαlt := (α i).isLt
  have hγlt := (γ t).isLt
  have hlt : ((γ t).val + k - (α i).val) % k < k :=
    Nat.mod_lt _ (by omega)
  by_contra hcon
  push Not at hcon
  have heq : ((γ t).val + k - (α i).val) % k = k - 1 := by omega
  apply h
  -- 由距离 = k-1 反推孔洞
  by_cases hle : (α i).val ≤ (γ t).val
  · have hdist : ((γ t).val + k - (α i).val) % k =
        (γ t).val - (α i).val := by
      rw [show (γ t).val + k - (α i).val =
          ((γ t).val - (α i).val) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hdist] at heq
    right
    omega
  · push Not at hle
    have hdist : ((γ t).val + k - (α i).val) % k =
        (γ t).val + k - (α i).val :=
      Nat.mod_eq_of_lt (by omega)
    rw [hdist] at heq
    left
    omega

/-- **残余投影刻画**：`(i,t)` 是残余点的 `(topP, topR)` iff 非孔洞。 -/
theorem exists_mem_R_iff_not_hole (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {R : Finset (Sq p q r)} {k : ℕ} (hk : 2 ≤ k)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hβ : Function.Surjective β)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      SquareBatch2A.mkTop (p := p) (q := q) (r := r) 0 0 0
          i.val j.val t.val ∈ R ↔
        SquareBatch2A.InCyclicInterval (α i) (β j) (γ t))
    (hRlow : ∀ z ∈ R, lowP z = 0 ∧ lowQ z = 0 ∧ lowR z = 0)
    (i : Fin p) (t : Fin r) :
    (∃ z ∈ R, topP z = i.val ∧ topR z = t.val) ↔
      ¬ CyclicHole α γ i t := by
  constructor
  · rintro ⟨z, hzR, hzP, hzR'⟩ hhole
    obtain ⟨hzlowP, hzlowQ, hzlowR⟩ := hRlow z hzR
    have hzcube : z ∈ cube R 0 0 0 :=
      mem_filter.mpr ⟨hzR, hzlowP, hzlowQ, hzlowR⟩
    have hzeq := SquareBatch2A.eq_mkTop_of_mem_cube hp.pos hq.pos hr.pos
      hzcube
    set j : Fin q := ⟨topQ z, topQ_lt hq.pos z⟩ with hj
    have hmemz : SquareBatch2A.mkTop (p := p) (q := q) (r := r) 0 0 0
        i.val j.val t.val ∈ R := by
      rw [← hzP, ← hzR']
      rw [← hzeq]
      exact hzR
    have hinterval := (hmem i j t).mp hmemz
    unfold SquareBatch2A.InCyclicInterval at hinterval
    rw [cyclicDist_eq_of_hole hk hhole] at hinterval
    have hlt : ((β j).val + k - (α i).val) % k < k :=
      Nat.mod_lt _ (by omega)
    omega
  · intro hnot
    -- 取 β j = α i - 1 使区间右端 = k - 1
    obtain ⟨j, hj⟩ := hβ ⟨((α i).val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    have hdist := cyclicDist_lt_of_not_hole hk hnot
    have hright : ((β j).val + k - (α i).val) % k = k - 1 := by
      have hαlt := (α i).isLt
      have hjval : (β j).val = ((α i).val + k - 1) % k := by rw [hj]
      rw [hjval]
      by_cases hα0 : (α i).val = 0
      · rw [hα0]
        simp only [zero_add]
        rw [Nat.mod_eq_of_lt (show k - 1 < k by omega),
          show k - 1 + k - 0 = (k - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · have h1 : ((α i).val + k - 1) % k = (α i).val - 1 := by
          rw [show (α i).val + k - 1 = ((α i).val - 1) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show (α i).val - 1 + k - (α i).val = k - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
    refine ⟨SquareBatch2A.mkTop (p := p) (q := q) (r := r) 0 0 0
      i.val j.val t.val, (hmem i j t).mpr ?_,
      SquareBatch2A.topP_mkTop hp.pos i.isLt 0 0 j.val t.val,
      SquareBatch2A.topR_mkTop hr.pos t.isLt 0 0 i.val j.val⟩
    unfold SquareBatch2A.InCyclicInterval
    rw [hright]
    exact hdist

/-! ## 6. 混合比较 ⇒ 表常数 ⇒ 整顶周期（218 §3 孔洞支） -/

theorem cube_card_eq_sum_tableW (hq0 : 0 < q) (X : Finset (Sq p q r))
    (a b c : ℕ) :
    ((cube X a b c).card : ℤ) = ∑ j ∈ range q, tableW X b j a c := by
  classical
  rw [card_eq_sum_card_fiberwise (s := cube X a b c) (t := range q)
    (f := topQ) (fun x _ => mem_range.mpr (topQ_lt hq0 x))]
  push_cast
  apply sum_congr rfl
  intro j _
  rfl

theorem slice_card_eq_sum_cube (X : Finset (Sq p q r)) (b : ℕ) :
    (X.filter fun x => lowQ x = b).card =
      ∑ a ∈ range p, ∑ c ∈ range r, (cube X a b c).card := by
  classical
  rw [card_eq_sum_card_fiberwise (s := X.filter fun x => lowQ x = b)
    (t := range p ×ˢ range r) (f := fun x => (lowP x, lowR x))
    (fun x _ => mem_product.mpr
      ⟨mem_range.mpr (lowP_lt (NeZero.pos p) x),
        mem_range.mpr (lowR_lt (NeZero.pos r) x)⟩), sum_product]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro c _
  congr 1
  ext x
  simp only [cube, mem_filter, Prod.ext_iff]
  tauto

/-- **孔洞支周期结论**：臂点 `y` 有混合比较点 `zM` 与纯 p / 纯 r
比较点 `zP / zR`（皆中心低位）⇒ 每切片 W 表常数 ⇒ 每立方同基数
`k = p` ⇒ `PeriodP X`。`p` 奇时用 `p^2 ∣ N` 定 `k`，`p = 2` 时
纯顶见证立方基数 `≥ 2`。 -/
theorem periodP_of_mixed_comparator (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hq2 : q ≠ 2)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hPure : PureTopP X) (hPureQY : PureTopQ Y)
    (hXne : X.Nonempty) (hkp : p = 2 ∨ p ^ 2 ∣ X.card)
    {y zP zR zM : Sq p q r} (hy : y ∈ Y) (hzP : zP ∈ Y)
    (hzR : zR ∈ Y) (hzM : zM ∈ Y)
    (hyP : lowP y = 0) (hyQ : lowQ y ≠ 0) (hyR : lowR y = 0)
    (hzP0 : lowP zP = 0) (hzPQ : lowQ zP = 0) (hzPR : lowR zP = 0)
    (hzR0 : lowP zR = 0) (hzRQ : lowQ zR = 0) (hzRR : lowR zR = 0)
    (hzM0 : lowP zM = 0) (hzMQ : lowQ zM = 0) (hzMR : lowR zM = 0)
    (htopP : topP y ≠ topP zP) (htopPR : topR y = topR zP)
    (htopR : topR y ≠ topR zR) (htopRP : topP y = topP zR)
    (htopMP : topP y ≠ topP zM) (htopMR : topR y ≠ topR zM) :
    PeriodP X := by
  classical
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  -- 低位 q 切片皆非空（纯顶 q ⇒ X 低位 q 边际均匀）
  have hslice_ne : ∀ b < q, (X.filter fun x => lowQ x = b).Nonempty := by
    intro b hb
    obtain ⟨x0, hx0⟩ := hXne
    have hcard := lowQ_card_eq_of_pureTopQ hq hs.symm hPureQY hb
      (lowQ_lt hq.pos x0)
    apply card_pos.mp
    rw [hcard]
    exact card_pos.mpr ⟨x0, mem_filter.mpr ⟨hx0, rfl⟩⟩
  -- 每切片表常数 ⇒ 每立方同基数 kb
  have hper : ∀ b : Fin q, ∃ k : ℤ, 0 < k ∧
      ∀ a : Fin p, ∀ c : Fin r, ((cube X a.val b.val c.val).card : ℤ) = k := by
    intro b
    obtain ⟨j0, k, hkpos, hkconst, hkzero⟩ :=
      exists_constant_table hq3
        (W := fun j a c => tableW X b.val j.val a.val c.val)
        (fun j a c => Int.natCast_nonneg _)
        (by
          intro a c j j' hjj
          by_contra hcon
          push Not at hcon
          obtain ⟨x, hx⟩ : ((cube X a.val b.val c.val).filter
              (fun x => topQ x = j.val)).Nonempty :=
            card_pos.mp (by
              exact_mod_cast lt_of_le_of_ne (Int.natCast_nonneg _)
                (Ne.symm hcon.1))
          obtain ⟨xw, hxw⟩ : ((cube X a.val b.val c.val).filter
              (fun x => topQ x = j'.val)).Nonempty :=
            card_pos.mp (by
              exact_mod_cast lt_of_le_of_ne (Int.natCast_nonneg _)
                (Ne.symm hcon.2))
          obtain ⟨hxcube, hxtop⟩ := mem_filter.mp hx
          obtain ⟨xwcube, xwtop⟩ := mem_filter.mp hxw
          obtain ⟨hxX, hxlowP, hxlowQ, hxlowR⟩ := mem_filter.mp hxcube
          obtain ⟨xwX, xwlowP, xwlowQ, xwlowR⟩ := mem_filter.mp xwcube
          have hlP : lowP x = lowP xw := by rw [hxlowP, xwlowP]
          have hlQ : lowQ x = lowQ xw := by rw [hxlowQ, xwlowQ]
          have hlR : lowR x = lowR xw := by rw [hxlowR, xwlowR]
          have htopQR := (SquareBatch2B.topQR_eq_of_pureTopP hp hq hr hpq
            hpr hqr hs hY hPure hxX xwX hlP hlQ hlR).1
          have hval : j.val = j'.val := by rw [← hxtop, ← xwtop, htopQR]
          exact hjj (Fin.ext hval))
        (fun j j' a a' c c' =>
          tableW_mixed_contrast hp hq hr hpq hpr hqr hs hy hzM hyP hyQ hyR
            hzM0 hzMQ hzMR htopMP htopMR b.isLt j.isLt j'.isLt a.isLt
            a'.isLt c.isLt c'.isLt)
        (by
          intro j j' a a'
          rw [Fin.sum_univ_eq_sum_range
              (fun c => tableW X b.val j.val a.val c) r,
            Fin.sum_univ_eq_sum_range
              (fun c => tableW X b.val j'.val a.val c) r,
            Fin.sum_univ_eq_sum_range
              (fun c => tableW X b.val j.val a'.val c) r,
            Fin.sum_univ_eq_sum_range
              (fun c => tableW X b.val j'.val a'.val c) r]
          exact tableW_rowsum_diff hp hq hr hpq hpr hqr hs hy hzP hyP hyQ
            hyR hzP0 hzPQ hzPR htopP htopPR b.isLt j.isLt j'.isLt a.isLt
            a'.isLt)
        (by
          intro j j' c c'
          rw [Fin.sum_univ_eq_sum_range
              (fun a => tableW X b.val j.val a c.val) p,
            Fin.sum_univ_eq_sum_range
              (fun a => tableW X b.val j'.val a c.val) p,
            Fin.sum_univ_eq_sum_range
              (fun a => tableW X b.val j.val a c'.val) p,
            Fin.sum_univ_eq_sum_range
              (fun a => tableW X b.val j'.val a c'.val) p]
          exact tableW_colsum_diff hp hq hr hpq hpr hqr hs hy hzR hyP hyQ
            hyR hzR0 hzRQ hzRR htopRP htopR b.isLt j.isLt j'.isLt c.isLt
            c'.isLt)
        (by
          obtain ⟨x, hx⟩ := hslice_ne b.val b.isLt
          obtain ⟨hxX, hxb⟩ := mem_filter.mp hx
          refine ⟨⟨topQ x, topQ_lt hq.pos x⟩, ⟨lowP x, lowP_lt hp.pos x⟩,
            ⟨lowR x, lowR_lt hr.pos x⟩, ?_⟩
          show 0 < tableW X b.val (topQ x) (lowP x) (lowR x)
          have hxmem : x ∈ (cube X (lowP x) b.val (lowR x)).filter
              (fun w => topQ w = topQ x) :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨hxX, rfl, hxb, rfl⟩, rfl⟩
          unfold tableW
          exact_mod_cast card_pos.mpr ⟨x, hxmem⟩)
    refine ⟨k, hkpos, fun a c => ?_⟩
    rw [cube_card_eq_sum_tableW hq.pos X a.val b.val c.val,
      Finset.sum_eq_single j0.val
        (fun j hj hjne => hkzero ⟨j, mem_range.mp hj⟩
          (Fin.ne_of_val_ne hjne) a c)
        (fun h => absurd (mem_range.mpr j0.isLt) h)]
    exact hkconst a c
  choose kb hkb using hper
  -- 切片基数公式 ⇒ kb 与切片无关
  have hslice_card : ∀ b : Fin q,
      ((X.filter fun x => lowQ x = b.val).card : ℤ) =
        p * r * kb b := by
    intro b
    rw [slice_card_eq_sum_cube]
    push_cast
    rw [sum_congr rfl (g := fun _ => (r : ℤ) * kb b) (fun a ha => by
      rw [sum_congr rfl (g := fun _ => kb b) (fun c hc =>
        (hkb b).2 ⟨a, mem_range.mp ha⟩ ⟨c, mem_range.mp hc⟩),
        Finset.sum_const, card_range, nsmul_eq_mul]),
      Finset.sum_const, card_range, nsmul_eq_mul]
    ring
  have hkb_const : ∀ b b' : Fin q, kb b = kb b' := by
    intro b b'
    have hcard : (X.filter fun x => lowQ x = b.val).card =
        (X.filter fun x => lowQ x = b'.val).card :=
      lowQ_card_eq_of_pureTopQ hq hs.symm hPureQY b.isLt b'.isLt
    have h : (p : ℤ) * r * kb b = p * r * kb b' := by
      rw [← hslice_card b, ← hslice_card b', hcard]
    exact mul_left_cancel₀ (by
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
      have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr.pos.ne'
      exact mul_ne_zero hp0 hr0) h
  set K := kb ⟨0, hq.pos⟩ with hKdef
  have hKpos : 0 < K := (hkb ⟨0, hq.pos⟩).1
  have hcubeK : ∀ a < p, ∀ b < q, ∀ c < r,
      ((cube X a b c).card : ℤ) = K := by
    intro a ha b hb c hc
    rw [hKdef, ← hkb_const ⟨b, hb⟩ ⟨0, hq.pos⟩]
    exact (hkb ⟨b, hb⟩).2 ⟨a, ha⟩ ⟨c, hc⟩
  -- K = p
  have hKle : K ≤ p := by
    have h1 := SquareBatch2B.card_cube_le_p hp hq hr hpq hpr hqr hs hY
      hPure 0 0 0
    have h2 := hcubeK 0 hp.pos 0 hq.pos 0 hr.pos
    rw [← h2]
    exact_mod_cast h1
  have hKge : (p : ℤ) ≤ K := by
    rcases hkp with hp2 | hdvd
    · obtain ⟨x, hx, x', hx', hother, hlow, htop⟩ := hPure
      have hne : x ≠ x' := fun e => htop (by rw [e])
      have hsub : {x, x'} ⊆ cube X (lowP x) (lowQ x) (lowR x) := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_filter.mpr ⟨hx, rfl, rfl, rfl⟩
        · have hq1 : x.2.1 = w.2.1 := congrArg Prod.fst hother
          have hr1 : x.2.2 = w.2.2 := congrArg Prod.snd hother
          refine mem_filter.mpr ⟨hx', hlow.symm, ?_, ?_⟩
          · unfold lowQ; rw [← hq1]
          · unfold lowR; rw [← hr1]
      have hcard2 : 2 ≤ (cube X (lowP x) (lowQ x) (lowR x)).card := by
        rw [← card_pair hne]
        exact card_le_card hsub
      have h2 := hcubeK (lowP x) (lowP_lt hp.pos x) (lowQ x)
        (lowQ_lt hq.pos x) (lowR x) (lowR_lt hr.pos x)
      rw [hp2]
      rw [← h2]
      exact_mod_cast hcard2
    · -- N = p q r K.toNat 且 p^2 ∣ N ⇒ p ∣ K.toNat
      have hslice_nat : ∀ b < q,
          (X.filter fun x => lowQ x = b).card = p * r * K.toNat := by
        intro b hb
        have h := hslice_card ⟨b, hb⟩
        rw [hkb_const ⟨b, hb⟩ ⟨0, hq.pos⟩, ← hKdef] at h
        have h' : ((X.filter fun x => lowQ x = b).card : ℤ) =
            ((p * r * K.toNat : ℕ) : ℤ) := by
          rw [h]
          push_cast
          rw [Int.toNat_of_nonneg hKpos.le]
        exact_mod_cast h'
      have hN : X.card = q * (p * r * K.toNat) := by
        rw [card_eq_sum_card_fiberwise (s := X) (t := range q) (f := lowQ)
          (fun x _ => mem_range.mpr (lowQ_lt hq.pos x)),
          sum_congr rfl (g := fun _ => p * r * K.toNat)
            (fun b hb => hslice_nat b (mem_range.mp hb)),
          Finset.sum_const, card_range, smul_eq_mul]
      have hdvd' : p ∣ (q * r) * K.toNat := by
        obtain ⟨t, ht⟩ := hdvd
        have heq : p * ((q * r) * K.toNat) = p * (p * t) := by
          have ht' : q * (p * r * K.toNat) = p ^ 2 * t := by
            rw [← hN]; exact ht
          linear_combination ht'
        exact ⟨t, Nat.eq_of_mul_eq_mul_left hp.pos heq⟩
      have hcop : Nat.Coprime p (q * r) :=
        Nat.Coprime.mul_right ((Nat.coprime_primes hp hq).mpr hpq)
          ((Nat.coprime_primes hp hr).mpr hpr)
      have hdvdK : p ∣ K.toNat := hcop.dvd_of_dvd_mul_left hdvd'
      have hKnat : p ≤ K.toNat :=
        Nat.le_of_dvd (by omega) hdvdK
      have hKeq : ((K.toNat : ℕ) : ℤ) = K :=
        Int.toNat_of_nonneg hKpos.le
      rw [← hKeq]
      exact_mod_cast hKnat
  have hKp : K = p := le_antisymm hKle hKge
  exact SquareBatch2B.periodP_of_cube_card hp hq hr hpq hpr hqr hs hY
    hPure (fun lam _ => by
      have h := hcubeK lam.1.val lam.1.isLt lam.2.1.val lam.2.1.isLt
        lam.2.2.val lam.2.2.isLt
      rw [hKp] at h
      show (cube X lam.1.val lam.2.1.val lam.2.2.val).card = p
      exact_mod_cast h)

/-! ## 7. 218 残余二分主定理（q 轴）与中位供给闭合 -/

theorem exists_ne_ne_of_three_le {m : ℕ} (hm : 3 ≤ m) (i i' : Fin m) :
    ∃ i'', i'' ≠ i ∧ i'' ≠ i' := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ {i, i'} := by
    intro x _
    by_cases hx : x = i
    · simp [hx]
    · simp [hcon x hx]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have h2 : ({i, i'} : Finset (Fin m)).card ≤ 2 := by
    refine le_trans (Finset.card_insert_le i {i'}) ?_
    simp
  omega

/-- 无混合比较时 α 值被迫相等（`p ≥ 3` 支，218 §3 例外分析）。 -/
theorem alpha_eq_of_hole_rows {k m n : ℕ} {α : Fin m → Fin k}
    {γ : Fin n → Fin k} {i i' : Fin m} {t t' : Fin n}
    (hm : 3 ≤ m) (_hii : i ≠ i')
    (h1 : ∀ i'', i'' ≠ i → CyclicHole α γ i'' t')
    (h2 : ∀ i'', i'' ≠ i' → CyclicHole α γ i'' t)
    (hit : CyclicHole α γ i t) (hit' : CyclicHole α γ i' t') :
    (α i).val = (α i').val := by
  obtain ⟨i'', hi''i, hi''i'⟩ := exists_ne_ne_of_three_le hm i i'
  have e1 := alpha_val_eq_of_hole_same_t hit (h2 i'' hi''i')
  have e2 := alpha_val_eq_of_hole_same_t hit' (h1 i'' hi''i)
  omega

/-- 无混合比较时 γ 值被迫相等（`r ≥ 3` 支）。 -/
theorem gamma_eq_of_hole_cols {k m n : ℕ} {α : Fin m → Fin k}
    {γ : Fin n → Fin k} {i i' : Fin m} {t t' : Fin n}
    (hn : 3 ≤ n) (_htt : t ≠ t')
    (h1 : ∀ t'', t'' ≠ t → CyclicHole α γ i' t'')
    (h2 : ∀ t'', t'' ≠ t' → CyclicHole α γ i t'')
    (hit : CyclicHole α γ i t) (hit' : CyclicHole α γ i' t') :
    (γ t).val = (γ t').val := by
  obtain ⟨t'', ht''t, ht''t'⟩ := exists_ne_ne_of_three_le hn t t'
  have e1 := gamma_val_eq_of_hole_same_i hit (h2 t'' ht''t')
  have e2 := gamma_val_eq_of_hole_same_i hit' (h1 t'' ht''t)
  omega

/-- **218 残余二分（q 轴本体）**：`q` 奇时整顶 p 周期或 `q^2 ∣ N`。
内投影 ⇒ 纯满 q 比较整除；孔洞 + 混合比较 ⇒ 表常数周期；
全孔洞无混合 ⇒ 臂顶位标签唯一 ⇒ 纯满 q 比较整除。 -/
theorem residual218_q_axis (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    {L R : Finset (Sq p q r)} (hL : L ⊆ centerCube Y)
    (hR : R ⊆ centerCube Y) (hdisj : Disjoint L R)
    (hunion : L ∪ R = centerCube Y) (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (htop : topMoment R = 0) (hRne : R.Nonempty) (hq2 : q ≠ 2) :
    PeriodP X ∨ q ^ 2 ∣ X.card := by
  classical
  obtain ⟨-, hPureQY, -, hp2dvd, -, -⟩ :=
    SquareBatch4C.residual218_pureTop_odd_axes hp hq hr hpq hpr hqr hs
      hX hY hPure hL hR hdisj hunion hline hfree htop hRne
  have hPureQY : PureTopQ Y := hPureQY hq2
  have hscaled : ∀ u v w : ℕ, ¬ p ∣ u → ¬ q ∣ v → ¬ r ∣ w →
      SquareBatch2A.scaledTopMoment R u v w = 0 := by
    intro u v w hu hv hw
    have hcenter : SquareBatch2A.scaledTopMoment (cube Y 0 0 0) u v w = 0 :=
      SquareBatch2A.scaledTopMoment_cube_eq_zero_of_fullPrim hp hq hr
        hpq hpr hqr hs hX hp.pos hq.pos hr.pos hu hv hw
    have hL0 : SquareBatch2A.scaledTopMoment L u v w = 0 :=
      SquareBatch2A.scaledTopMoment_lineUnion hp hq hr hline hu hv hw
    have hunion' : SquareBatch2A.scaledTopMoment (L ∪ R) u v w = 0 := by
      rw [hunion]
      exact hcenter
    rw [SquareBatch2A.scaledTopMoment_union_disjoint hdisj, hL0,
      zero_add] at hunion'
    exact hunion'
  obtain ⟨k, -, -, -, hk2, α, β, γ, hα, hβ, hγ, hmem⟩ :=
    SquareBatch3A.cyclicClassification214_proved hp hq hr hpq hpr hqr
      hp.pos hq.pos hr.pos hR hRne hfree hscaled
  have hRlow : ∀ z ∈ R, lowP z = 0 ∧ lowQ z = 0 ∧ lowR z = 0 :=
    fun z hz => (mem_filter.mp (hR hz)).2
  have hRY : R ⊆ Y := fun z hz => (mem_filter.mp (hR hz)).1
  have hproj : ∀ i t, (∃ z ∈ R, topP z = i.val ∧ topR z = t.val) ↔
      ¬ CyclicHole α γ i t :=
    fun i t => exists_mem_R_iff_not_hole hp hq hr hk2 hβ hmem hRlow i t
  by_cases hinside : ∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
      ¬ CyclicHole α γ ⟨topP y, topP_lt hp.pos y⟩
        ⟨topR y, topR_lt hr.pos y⟩
  · -- 内投影支：纯满 q 比较
    obtain ⟨y, hy, hyP, hyQ, hyR, hnot⟩ := hinside
    obtain ⟨z, hzR, hzPtop, hzRtop⟩ := (hproj _ _).mpr hnot
    refine Or.inr (sq_dvd_card_of_pureTopQ_fullQ hq hs hPureQY hy
      (hRY hzR) ?_ ?_ ?_)
    · rw [coordP_eq_cast y, coordP_eq_cast z, hyP, (hRlow z hzR).1,
        hzPtop]
    · rw [coordR_eq_cast y, coordR_eq_cast z, hyR, (hRlow z hzR).2.2,
        hzRtop]
    · rw [(hRlow z hzR).2.1]; exact hyQ
  · push Not at hinside
    -- hinside : 每臂点皆孔洞
    by_cases hmix : ∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
        ∃ z ∈ R, topP z ≠ topP y ∧ topR z ≠ topR y
    · -- 孔洞 + 混合比较支：表常数周期
      obtain ⟨y, hy, hyP, hyQ, hyR, zM, hzMR, hmP, hmR⟩ := hmix
      have hholey := hinside y hy hyP hyQ hyR
      obtain ⟨iP, hiPne, hiPnot⟩ := exists_not_hole_left hk2 hα hholey
      obtain ⟨zP, hzPR, hzPtop, hzRtopP⟩ :=
        (hproj iP ⟨topR y, topR_lt hr.pos y⟩).mpr hiPnot
      obtain ⟨tR, htRne, htRnot⟩ := exists_not_hole_right hk2 hγ hholey
      obtain ⟨zR, hzRR, hzPtopR, hzRtop⟩ :=
        (hproj ⟨topP y, topP_lt hp.pos y⟩ tR).mpr htRnot
      obtain ⟨x0, hx0, -⟩ := hX
      have hkp : p = 2 ∨ p ^ 2 ∣ X.card := by
        by_cases hp2 : p = 2
        · exact Or.inl hp2
        · exact Or.inr (hp2dvd hp2)
      refine Or.inl (periodP_of_mixed_comparator hp hq hr hpq hpr hqr
        hq2 hs hY hPure hPureQY ⟨x0, hx0⟩ hkp hy (hRY hzPR) (hRY hzRR)
        (hRY hzMR) hyP hyQ hyR (hRlow zP hzPR).1 (hRlow zP hzPR).2.1
        (hRlow zP hzPR).2.2 (hRlow zR hzRR).1 (hRlow zR hzRR).2.1
        (hRlow zR hzRR).2.2 (hRlow zM hzMR).1 (hRlow zM hzMR).2.1
        (hRlow zM hzMR).2.2 ?_ ?_ ?_ ?_ (Ne.symm hmP) (Ne.symm hmR))
      · intro htopEq
        apply hiPne
        apply Fin.ext
        show iP.val = topP y
        rw [← hzPtop]
        exact htopEq.symm
      · exact hzRtopP.symm
      · intro htopEq
        apply htRne
        apply Fin.ext
        show tR.val = topR y
        rw [← hzRtop]
        exact htopEq.symm
      · exact hzPtopR.symm
    · push Not at hmix
      -- hmix : 无混合比较；臂顶位标签唯一
      have htops : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          ∀ y' ∈ Y, lowP y' = 0 → lowQ y' ≠ 0 → lowR y' = 0 →
          topP y = topP y' ∧ topR y = topR y' := by
        intro y hy hyP hyQ hyR y' hy' hy'P hy'Q hy'R
        by_contra hne
        have hholey := hinside y hy hyP hyQ hyR
        have hholey' := hinside y' hy' hy'P hy'Q hy'R
        obtain ⟨iP, hiPne, hiPnot⟩ := exists_not_hole_left hk2 hα hholey
        obtain ⟨zP, hzPR, hzPtop, hzRtopP⟩ :=
          (hproj iP ⟨topR y, topR_lt hr.pos y⟩).mpr hiPnot
        obtain ⟨tR, htRne, htRnot⟩ := exists_not_hole_right hk2 hγ hholey
        obtain ⟨zR, hzRR, hzPtopR, hzRtop⟩ :=
          (hproj ⟨topP y, topP_lt hp.pos y⟩ tR).mpr htRnot
        have hmix' := hmix y' hy' hy'P hy'Q hy'R
        by_cases htopP : topP y = topP y'
        · -- topR 必异，zP 对 y' 混合
          have htopR : topR y ≠ topR y' := fun h => hne ⟨htopP, h⟩
          have hneP : topP zP ≠ topP y' := by
            intro hEq
            apply hiPne
            apply Fin.ext
            show iP.val = topP y
            rw [← hzPtop, hEq, htopP]
          exact htopR (hzRtopP.symm.trans (hmix' zP hzPR hneP))
        · by_cases htopR : topR y = topR y'
          · -- zR 对 y' 混合
            by_cases hEq : topP zR = topP y'
            · exact htopP (hzPtopR.symm.trans hEq)
            · have h := hmix' zR hzRR hEq
              apply htRne
              apply Fin.ext
              show tR.val = topR y
              rw [← hzRtop, h, htopR]
          · -- 两顶皆异：p ≥ 3 或 r ≥ 3 定 α/γ 值
            by_cases hp3 : 3 ≤ p
            · have hαeq : (α ⟨topP y, topP_lt hp.pos y⟩).val =
                  (α ⟨topP y', topP_lt hp.pos y'⟩).val := by
                apply alpha_eq_of_hole_rows hp3
                  (Fin.ne_of_val_ne htopP) _ _ hholey hholey'
                · intro i'' hi''ne
                  by_contra hnot
                  obtain ⟨z, hzR, hzPtop, hzRtop⟩ :=
                    (hproj i'' ⟨topR y', topR_lt hr.pos y'⟩).mpr hnot
                  by_cases hEq : topP z = topP y
                  · apply hi''ne
                    apply Fin.ext
                    show i''.val = topP y
                    rw [← hzPtop]
                    exact hEq
                  · have h := hmix y hy hyP hyQ hyR z hzR hEq
                    exact htopR (hzRtop.symm.trans h).symm
                · intro i'' hi''ne
                  by_contra hnot
                  obtain ⟨z, hzR, hzPtop, hzRtop⟩ :=
                    (hproj i'' ⟨topR y, topR_lt hr.pos y⟩).mpr hnot
                  by_cases hEq : topP z = topP y'
                  · apply hi''ne
                    apply Fin.ext
                    show i''.val = topP y'
                    rw [← hzPtop]
                    exact hEq
                  · have h := hmix' z hzR hEq
                    exact htopR (hzRtop.symm.trans h)
              by_cases hEq : topP zP = topP y'
              · have hiPeq : iP = ⟨topP y', topP_lt hp.pos y'⟩ :=
                  Fin.ext (by
                    show iP.val = topP y'
                    rw [← hzPtop]
                    exact hEq)
                apply hiPnot
                rw [hiPeq]
                unfold CyclicHole at hholey ⊢
                rcases hholey with h1 | ⟨h1, h2⟩
                · left; omega
                · right; exact ⟨by omega, h2⟩
              · exact htopR (hzRtopP.symm.trans (hmix' zP hzPR hEq))
            · have hr3 : 3 ≤ r := by
                have hp2le := hp.two_le
                have hr2le := hr.two_le
                omega
              have hγeq : (γ ⟨topR y, topR_lt hr.pos y⟩).val =
                  (γ ⟨topR y', topR_lt hr.pos y'⟩).val := by
                apply gamma_eq_of_hole_cols hr3
                  (Fin.ne_of_val_ne htopR) _ _ hholey hholey'
                · intro t'' ht''ne
                  by_contra hnot
                  obtain ⟨z, hzR, hzPtop, hzRtop⟩ :=
                    (hproj ⟨topP y', topP_lt hp.pos y'⟩ t'').mpr hnot
                  by_cases hEq : topP z = topP y
                  · exact htopP (hzPtop.symm.trans hEq).symm
                  · have h := hmix y hy hyP hyQ hyR z hzR hEq
                    apply ht''ne
                    apply Fin.ext
                    show t''.val = topR y
                    rw [← hzRtop]
                    exact h
                · intro t'' ht''ne
                  by_contra hnot
                  obtain ⟨z, hzR, hzPtop, hzRtop⟩ :=
                    (hproj ⟨topP y, topP_lt hp.pos y⟩ t'').mpr hnot
                  by_cases hEq : topP z = topP y'
                  · exact htopP (hzPtop.symm.trans hEq)
                  · have h := hmix' z hzR hEq
                    apply ht''ne
                    apply Fin.ext
                    show t''.val = topR y'
                    rw [← hzRtop]
                    exact h
              by_cases hEq : topP zR = topP y'
              · exact htopP (hzPtopR.symm.trans hEq)
              · have h := hmix' zR hzRR hEq
                have htReq : tR = ⟨topR y', topR_lt hr.pos y'⟩ :=
                  Fin.ext (by
                    show tR.val = topR y'
                    rw [← hzRtop]
                    exact h)
                apply htRnot
                rw [htReq]
                unfold CyclicHole at hholey ⊢
                rcases hholey with h1 | ⟨h1, h2⟩
                · left; omega
                · right; exact ⟨h1, by omega⟩
      -- 两不同低位 q 标签臂点同顶位 ⇒ 纯满 q 比较
      have hq3 : 3 ≤ q := by
        have := hq.two_le
        omega
      obtain ⟨y1, hy1, hy1P, hy1Q, hy1R⟩ :=
        hY.2.2.1 1 (by omega) (by norm_num)
      obtain ⟨y2, hy2, hy2P, hy2Q, hy2R⟩ :=
        hY.2.2.1 2 (by omega) (by norm_num)
      obtain ⟨htopP, htopR⟩ := htops y1 hy1 hy1P (by rw [hy1Q]; norm_num)
        hy1R y2 hy2 hy2P (by rw [hy2Q]; norm_num) hy2R
      refine Or.inr (sq_dvd_card_of_pureTopQ_fullQ hq hs hPureQY hy1 hy2
        ?_ ?_ ?_)
      · rw [coordP_eq_cast y1, coordP_eq_cast y2, hy1P, hy2P, htopP]
      · rw [coordR_eq_cast y1, coordR_eq_cast y2, hy1R, hy2R, htopR]
      · rw [hy1Q, hy2Q]; norm_num

/-! ## 8. swap23 搬运：r 轴二分与中位供给闭合 -/

theorem swap23_swap23 (x : Sq p q r) : swap23 (swap23 x) = x := rfl

theorem isTopLine_image_swap23 {ℓ : Finset (Sq p q r)}
    (h : IsTopLine ℓ) : IsTopLine (ℓ.image swap23) := by
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · refine Or.inl ⟨swap23 x, ?_⟩
    unfold lineP
    rw [Finset.image_image]
    rfl
  · refine Or.inr (Or.inr ⟨swap23 x, ?_⟩)
    unfold lineQ lineR
    rw [Finset.image_image]
    rfl
  · refine Or.inr (Or.inl ⟨swap23 x, ?_⟩)
    unfold lineR lineQ
    rw [Finset.image_image]
    rfl

theorem lineUnion_image_swap23 {S : Finset (Sq p q r)}
    (h : LineUnion S) : LineUnion (S.image swap23) := by
  obtain ⟨lines, hline, hdisj, heq⟩ := h
  refine ⟨lines.image (Finset.image swap23), ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨ℓ0, hℓ0, rfl⟩ := mem_image.mp hℓ
    exact isTopLine_image_swap23 (hline ℓ0 hℓ0)
  · intro ℓ1 hℓ1 ℓ2 hℓ2 hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hℓ1
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hℓ2
    have hab : a ≠ b := fun e => hne (by rw [e])
    have hdisj' : Disjoint a b := hdisj ha hb hab
    show Disjoint (a.image swap23) (b.image swap23)
    rw [Finset.disjoint_left] at hdisj' ⊢
    intro z hz1 hz2
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz1
    obtain ⟨w', hw', hww⟩ := mem_image.mp hz2
    have hww' : w' = w := swap23_injective hww
    subst hww'
    exact hdisj' hw hw'
  · rw [heq, Finset.image_biUnion, Finset.biUnion_image]
    rfl

theorem fullLowStar_image_swap23 {Y : Finset (Sq p q r)}
    (h : FullLowStar Y) : FullLowStar (Y.image swap23) := by
  obtain ⟨hlow, harmP, harmQ, harmR⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    rcases hlow y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmP a ha ha0
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩, h1, h3, h2⟩
  · intro b hb hb0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmR b hb hb0
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩, h1, h3, h2⟩
  · intro c hc hc0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmQ c hc hc0
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩, h1, h3, h2⟩

theorem fullPrimPair_image_swap23 {X : Finset (Sq p q r)}
    (h : FullPrimPair X) : FullPrimPair (X.image swap23) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := h
  exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩, swap23 x',
    mem_image.mpr ⟨x', hx', rfl⟩, h1, h3, h2⟩

theorem pureTopP_image_swap23 {X : Finset (Sq p q r)}
    (h : PureTopP X) : PureTopP (X.image swap23) := by
  obtain ⟨x, hx, x', hx', hother, hlow, htop⟩ := h
  refine ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩, swap23 x',
    mem_image.mpr ⟨x', hx', rfl⟩, ?_, hlow, htop⟩
  exact Prod.ext (congrArg Prod.snd hother) (congrArg Prod.fst hother)

theorem centerCube_image_swap23 (Y : Finset (Sq p q r)) :
    centerCube (Y.image swap23) = (centerCube Y).image swap23 := by
  ext z
  constructor
  · intro hz
    obtain ⟨hzY, h1, h2, h3⟩ := mem_filter.mp hz
    obtain ⟨w, hwY, rfl⟩ := mem_image.mp hzY
    exact mem_image.mpr ⟨w, mem_filter.mpr ⟨hwY, h1, h3, h2⟩, rfl⟩
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨hwY, h1, h2, h3⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_image.mpr ⟨w, hwY, rfl⟩, h1, h3, h2⟩

theorem topMoment_image_swap23 (R : Finset (Sq p q r)) :
    topMoment (R.image swap23) = topMoment R := by
  unfold topMoment
  rw [sum_image (fun x _ y _ h => swap23_injective h)]
  apply sum_congr rfl
  intro z _
  show (ZMod.stdAddChar (1 : ZMod p)) ^ topP z *
      (ZMod.stdAddChar (1 : ZMod r)) ^ topR z *
      (ZMod.stdAddChar (1 : ZMod q)) ^ topQ z =
    (ZMod.stdAddChar (1 : ZMod p)) ^ topP z *
      (ZMod.stdAddChar (1 : ZMod q)) ^ topQ z *
      (ZMod.stdAddChar (1 : ZMod r)) ^ topR z
  ring

theorem periodP_of_periodP_image_swap23 {X : Finset (Sq p q r)}
    (h : PeriodP (X.image swap23)) : PeriodP X := by
  intro x hx i hi
  have hmem := h (swap23 x) (mem_image.mpr ⟨x, hx, rfl⟩) i hi
  obtain ⟨w, hw, hwEq⟩ := mem_image.mp hmem
  have hweq : w = shiftTopP x i := swap23_injective hwEq
  rw [← hweq]
  exact hw

/-- **218 残余二分（r 轴）**：经 swap23 搬运 q 轴本体。 -/
theorem residual218_r_axis (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    {L R : Finset (Sq p q r)} (hL : L ⊆ centerCube Y)
    (hR : R ⊆ centerCube Y) (hdisj : Disjoint L R)
    (hunion : L ∪ R = centerCube Y) (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (htop : topMoment R = 0) (hRne : R.Nonempty) (hr2 : r ≠ 2) :
    PeriodP X ∨ r ^ 2 ∣ X.card := by
  classical
  have hdisj' : Disjoint (L.image swap23) (R.image swap23) := by
    rw [Finset.disjoint_left] at hdisj ⊢
    intro z hz1 hz2
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz1
    obtain ⟨w', hw', hww⟩ := mem_image.mp hz2
    have hww' : w' = w := swap23_injective hww
    subst hww'
    exact hdisj hw hw'
  have hunion' : L.image swap23 ∪ R.image swap23 =
      centerCube (Y.image swap23) := by
    rw [centerCube_image_swap23, ← Finset.image_union, hunion]
  have hfree' : ∀ ℓ : Finset (Sq p r q), IsTopLine ℓ →
      ¬ ℓ ⊆ R.image swap23 := by
    intro ℓ hℓ hℓsub
    apply hfree (ℓ.image (swap23 (p := p) (q := r) (r := q)))
      (isTopLine_image_swap23 hℓ)
    intro w hw
    obtain ⟨z, hzℓ, rfl⟩ := mem_image.mp hw
    obtain ⟨u, huR, huEq⟩ := mem_image.mp (hℓsub hzℓ)
    rw [← huEq, swap23_swap23]
    exact huR
  have h := residual218_q_axis (p := p) (q := r) (r := q) hp hr hq hpr
    hpq (Ne.symm hqr) (spectralPair_swap23 hs)
    (fullPrimPair_image_swap23 hX) (fullLowStar_image_swap23 hY)
    (pureTopP_image_swap23 hPure)
    (by rw [centerCube_image_swap23]
        exact Finset.image_subset_image hL)
    (by rw [centerCube_image_swap23]
        exact Finset.image_subset_image hR)
    hdisj' hunion' (lineUnion_image_swap23 hline) hfree'
    (by rw [topMoment_image_swap23]; exact htop)
    (hRne.image _) hr2
  rcases h with h | h
  · exact Or.inl (periodP_of_periodP_image_swap23 h)
  · refine Or.inr ?_
    rwa [card_image_of_injective _ swap23_injective] at h

/-- **`Residual218MedianSupply` 本体闭合**（218 §2–3）。 -/
theorem residual218MedianSupply_proved :
    SquareBatch4C.Residual218MedianSupply := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hPure
    L R hL hR hdisj hunion hline hfree htop hRne
  exact ⟨fun hq2 => residual218_q_axis hp hq hr hpq hpr hqr hs hX hY
      hPure hL hR hdisj hunion hline hfree htop hRne hq2,
    fun hr2 => residual218_r_axis hp hq hr hpq hpr hqr hs hX hY
      hPure hL hR hdisj hunion hline hfree htop hRne hr2⟩

/-! ## 9. 二元轴缩减、220 对比⇒网格、219/221 核心登记 -/

/-- **218 二元轴子情形**：`q = 2` 且两侧皆有纯顶 q ⇒ `4 ∣ N`
（共同纯顶）。纸面 218 只给奇轴；二元轴剩余核心见下。 -/
theorem binary218_of_pureTopQ_both (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hQY : PureTopQ Y) (_hq2 : q = 2) :
    PeriodP X ∨ q ^ 2 ∣ X.card :=
  Or.inr (SquareBatch2A.sq_dvd_card_of_common_pureTopQ hp hq hr hpq hqr
    hs hQX hQY)

/-- **218 二元轴剩余核心（未证）**：字面 `Residual218BinaryAxisSupply`
在共同纯顶子情形之外的部分。卡点：`D = 2` 时残余无纯顶 q
（循环 `k = 2`）、低位 q 切片不均匀、臂标签唯一使例外支
无两标签纯满比较；表常数步本身 `D = 2` 可行（下节
`constant_table_of_contrasts`），缺的是切片均匀与纯顶 q。 -/
def Residual218BinaryCoreSupply : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → PureTopP X →
    ∀ L R : Finset (Sq p q r), L ⊆ centerCube Y → R ⊆ centerCube Y →
    Disjoint L R → L ∪ R = centerCube Y → LineUnion L →
    (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) →
    topMoment R = 0 → R.Nonempty →
    (¬ (PureTopQ X ∧ PureTopQ Y) → q = 2 →
      PeriodP X ∨ q ^ 2 ∣ X.card) ∧
      (¬ (PureTopR X ∧ PureTopR Y) → r = 2 →
        PeriodP X ∨ r ^ 2 ∣ X.card)

/-- 二元核心 ⇒ 字面二元轴供给（共同纯顶子情形已证）。 -/
theorem binaryAxisSupply_of_core (hcore : Residual218BinaryCoreSupply) :
    SquareBatch4C.Residual218BinaryAxisSupply := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hPure
    L R hL hR hdisj hunion hline hfree htop hRne
  obtain ⟨hcoreQ, hcoreR⟩ := hcore hp hq hr hpq hpr hqr hs hX hY hPure
    L R hL hR hdisj hunion hline hfree htop hRne
  constructor
  · intro hq2
    by_cases hQ : PureTopQ X ∧ PureTopQ Y
    · exact binary218_of_pureTopQ_both hp hq hr hpq hqr hs hQ.1 hQ.2 hq2
    · exact hcoreQ hQ hq2
  · intro hr2
    by_cases hR' : PureTopR X ∧ PureTopR Y
    · exact Or.inr (SquareBatch2A.sq_dvd_card_of_common_pureTopR hp hq hr
        hpr hqr hs hR'.1 hR'.2)
    · exact hcoreR hR' hr2

/-- **对比⇒常数表（`D ≥ 2` 版）**：混合对比全同 + 行/列和差恒定
+ 每格有零表 ⇒ 每表恒定。不需不交支撑/中位引理：差表
`Δ = W d - W d'` 混合对比零 ⇒ 加性，行/列和恒定 ⇒ `Δ` 恒定。
220 §1 与 218 二元轴表步共用。 -/
theorem constant_table_of_contrasts {D E F : ℕ} [NeZero E] [NeZero F]
    (hD : 2 ≤ D) {W : Fin D → Fin E → Fin F → ℤ}
    (hnonneg : ∀ d e f, 0 ≤ W d e f)
    (hmixed : ∀ d d' e e' f f',
      W d e f - W d e' f - W d e f' + W d e' f' =
        W d' e f - W d' e' f - W d' e f' + W d' e' f')
    (hrow : ∀ d d' e e',
      (∑ f, W d e f) - (∑ f, W d' e f) =
        (∑ f, W d e' f) - (∑ f, W d' e' f))
    (hcol : ∀ d d' f f',
      (∑ e, W d e f) - (∑ e, W d' e f) =
        (∑ e, W d e f') - (∑ e, W d' e f'))
    (hzero : ∀ e f, ∃ d, W d e f = 0) :
    ∀ d e f e' f', W d e f = W d e' f' := by
  classical
  have hdiff : ∀ d d' e f e' f',
      W d e f - W d' e f = W d e' f' - W d' e' f' := by
    intro d d' e f e' f'
    set Δ : Fin E → Fin F → ℤ := fun e f => W d e f - W d' e f with hΔ
    set e0 : Fin E := ⟨0, NeZero.pos E⟩
    set f0 : Fin F := ⟨0, NeZero.pos F⟩
    have hcontrast : ∀ e e' f f',
        Δ e f - Δ e' f - Δ e f' + Δ e' f' = 0 := by
      intro e e' f f'
      have h := hmixed d d' e e' f f'
      simp only [hΔ]
      omega
    have hdecomp : ∀ e f, Δ e f = Δ e f0 + Δ e0 f - Δ e0 f0 := by
      intro e f
      have h := hcontrast e e0 f f0
      omega
    have hrowΔ : ∀ e e', (∑ f, Δ e f) = ∑ f, Δ e' f := by
      intro e e'
      have h := hrow d d' e e'
      have hsum : ∀ e, (∑ f, Δ e f) =
          (∑ f, W d e f) - ∑ f, W d' e f := by
        intro e
        rw [← Finset.sum_sub_distrib]
      rw [hsum e, hsum e']
      omega
    have hcolΔ : ∀ f f', (∑ e, Δ e f) = ∑ e, Δ e f' := by
      intro f f'
      have h := hcol d d' f f'
      have hsum : ∀ f, (∑ e, Δ e f) =
          (∑ e, W d e f) - ∑ e, W d' e f := by
        intro f
        rw [← Finset.sum_sub_distrib]
      rw [hsum f, hsum f']
      omega
    have hΔe : ∀ e, Δ e f0 = Δ e0 f0 := by
      intro e
      have h := hrowΔ e e0
      have hsum : ∀ e, (∑ f, Δ e f) =
          F * Δ e f0 + ((∑ f, Δ e0 f) - F * Δ e0 f0) := by
        intro e
        rw [sum_congr rfl (g := fun f =>
            Δ e f0 + (Δ e0 f - Δ e0 f0)) (fun f _ => by
          rw [hdecomp e f]; ring), Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum e, hsum e0] at h
      have hF : (F : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne F
      have : (F : ℤ) * Δ e f0 = F * Δ e0 f0 := by linear_combination h
      exact mul_left_cancel₀ hF this
    have hΔf : ∀ f, Δ e0 f = Δ e0 f0 := by
      intro f
      have h := hcolΔ f f0
      have hsum : ∀ f, (∑ e, Δ e f) =
          E * Δ e0 f + ((∑ e, Δ e f0) - E * Δ e0 f0) := by
        intro f
        rw [sum_congr rfl (g := fun e =>
            Δ e0 f + (Δ e f0 - Δ e0 f0)) (fun e _ => by
          rw [hdecomp e f]; ring), Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum f, hsum f0] at h
      have hE : (E : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne E
      have : (E : ℤ) * Δ e0 f = E * Δ e0 f0 := by linear_combination h
      exact mul_left_cancel₀ hE this
    have hΔconst : ∀ e f, Δ e f = Δ e0 f0 := by
      intro e f
      rw [hdecomp e f, hΔe e, hΔf f]
      omega
    have h1 := hΔconst e f
    have h2 := hΔconst e' f'
    simp only [hΔ] at h1 h2
    omega
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  exact SquareBatch4C.constant_of_diff_constant hnonneg hdiff hzero

/-- **220 §1 网格导出（比较点版）**：臂点 `y` 有混合/纯 p/纯 r
比较点（中心低位）、每立方基数 `< q`、纯顶 q 在 Y（切片均匀）
⇒ 正则网格。剩余本体 = 比较点存在性（最大轴孔洞通用支 +
二元例外审计，见下核心登记）。 -/
theorem regularGrid220_of_comparators (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPureQY : PureTopQ Y) (hXne : X.Nonempty)
    {y zP zR zM : Sq p q r} (hy : y ∈ Y) (hzP : zP ∈ Y)
    (hzR : zR ∈ Y) (hzM : zM ∈ Y)
    (hyP : lowP y = 0) (hyQ : lowQ y ≠ 0) (hyR : lowR y = 0)
    (hzP0 : lowP zP = 0) (hzPQ : lowQ zP = 0) (hzPR : lowR zP = 0)
    (hzR0 : lowP zR = 0) (hzRQ : lowQ zR = 0) (hzRR : lowR zR = 0)
    (hzM0 : lowP zM = 0) (hzMQ : lowQ zM = 0) (hzMR : lowR zM = 0)
    (htopP : topP y ≠ topP zP) (htopPR : topR y = topR zP)
    (htopR : topR y ≠ topR zR) (htopRP : topP y = topP zR)
    (htopMP : topP y ≠ topP zM) (htopMR : topR y ≠ topR zM)
    (hcube : ∀ a b c, (cube X a b c).card < q) :
    SquareBatch4C.RegularGrid220 p q r X := by
  classical
  have hslice_ne : ∀ b < q, (X.filter fun x => lowQ x = b).Nonempty := by
    intro b hb
    obtain ⟨x0, hx0⟩ := hXne
    have hcard := lowQ_card_eq_of_pureTopQ hq hs.symm hPureQY hb
      (lowQ_lt hq.pos x0)
    apply card_pos.mp
    rw [hcard]
    exact card_pos.mpr ⟨x0, mem_filter.mpr ⟨hx0, rfl⟩⟩
  -- 每切片立方基数恒定
  have hper : ∀ b : Fin q, ∃ k : ℤ, 0 < k ∧
      ∀ a : Fin p, ∀ c : Fin r, ((cube X a.val b.val c.val).card : ℤ) = k := by
    intro b
    have hconst := constant_table_of_contrasts hq.two_le
      (W := fun j a c => tableW X b.val j.val a.val c.val)
      (fun j a c => Int.natCast_nonneg _)
      (fun j j' a a' c c' =>
        tableW_mixed_contrast hp hq hr hpq hpr hqr hs hy hzM hyP hyQ hyR
          hzM0 hzMQ hzMR htopMP htopMR b.isLt j.isLt j'.isLt a.isLt
          a'.isLt c.isLt c'.isLt)
      (by
        intro j j' a a'
        rw [Fin.sum_univ_eq_sum_range
            (fun c => tableW X b.val j.val a.val c) r,
          Fin.sum_univ_eq_sum_range
            (fun c => tableW X b.val j'.val a.val c) r,
          Fin.sum_univ_eq_sum_range
            (fun c => tableW X b.val j.val a'.val c) r,
          Fin.sum_univ_eq_sum_range
            (fun c => tableW X b.val j'.val a'.val c) r]
        exact tableW_rowsum_diff hp hq hr hpq hpr hqr hs hy hzP hyP hyQ
          hyR hzP0 hzPQ hzPR htopP htopPR b.isLt j.isLt j'.isLt a.isLt
          a'.isLt)
      (by
        intro j j' c c'
        rw [Fin.sum_univ_eq_sum_range
            (fun a => tableW X b.val j.val a c.val) p,
          Fin.sum_univ_eq_sum_range
            (fun a => tableW X b.val j'.val a c.val) p,
          Fin.sum_univ_eq_sum_range
            (fun a => tableW X b.val j.val a c'.val) p,
          Fin.sum_univ_eq_sum_range
            (fun a => tableW X b.val j'.val a c'.val) p]
        exact tableW_colsum_diff hp hq hr hpq hpr hqr hs hy hzR hyP hyQ
          hyR hzR0 hzRQ hzRR htopRP htopR b.isLt j.isLt j'.isLt c.isLt
          c'.isLt)
      (by
        intro a c
        by_contra hcon
        push Not at hcon
        have hge : (q : ℤ) ≤ ((cube X a.val b.val c.val).card : ℤ) := by
          rw [cube_card_eq_sum_tableW hq.pos]
          calc (q : ℤ) = ∑ _j ∈ range q, (1 : ℤ) := by
                rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
            _ ≤ ∑ j ∈ range q, tableW X b.val j a.val c.val := by
                apply Finset.sum_le_sum
                intro j hj
                have hne : tableW X b.val j a.val c.val ≠ 0 :=
                  hcon ⟨j, mem_range.mp hj⟩
                have hnn : 0 ≤ tableW X b.val j a.val c.val :=
                  Int.natCast_nonneg _
                omega
        have hlt := hcube a.val b.val c.val
        have hlt' : ((cube X a.val b.val c.val).card : ℤ) < q := by
          exact_mod_cast hlt
        omega)
    refine ⟨((cube X 0 b.val 0).card : ℤ), ?_, fun a c => ?_⟩
    · -- 切片非空 + 立方基数恒定 ⇒ 基数正
      obtain ⟨x, hx⟩ := hslice_ne b.val b.isLt
      obtain ⟨hxX, hxb⟩ := mem_filter.mp hx
      have hcard_eq : ((cube X 0 b.val 0).card : ℤ) =
          ((cube X (lowP x) b.val (lowR x)).card : ℤ) := by
        rw [cube_card_eq_sum_tableW hq.pos, cube_card_eq_sum_tableW hq.pos]
        apply Finset.sum_congr rfl
        intro j hj
        exact hconst ⟨j, mem_range.mp hj⟩ ⟨0, hp.pos⟩ ⟨0, hr.pos⟩
          ⟨lowP x, lowP_lt hp.pos x⟩ ⟨lowR x, lowR_lt hr.pos x⟩
      have hpos : 0 < (cube X (lowP x) b.val (lowR x)).card :=
        card_pos.mpr ⟨x, mem_filter.mpr ⟨hxX, rfl, hxb, rfl⟩⟩
      rw [hcard_eq]
      exact_mod_cast hpos
    · rw [cube_card_eq_sum_tableW hq.pos, cube_card_eq_sum_tableW hq.pos]
      apply Finset.sum_congr rfl
      intro j hj
      exact hconst ⟨j, mem_range.mp hj⟩ a c ⟨0, hp.pos⟩ ⟨0, hr.pos⟩
  choose kb hkb using hper
  have hslice_card : ∀ b : Fin q,
      ((X.filter fun x => lowQ x = b.val).card : ℤ) = p * r * kb b := by
    intro b
    rw [slice_card_eq_sum_cube]
    push_cast
    rw [sum_congr rfl (g := fun _ => (r : ℤ) * kb b) (fun a ha => by
      rw [sum_congr rfl (g := fun _ => kb b) (fun c hc =>
        (hkb b).2 ⟨a, mem_range.mp ha⟩ ⟨c, mem_range.mp hc⟩),
        Finset.sum_const, card_range, nsmul_eq_mul]),
      Finset.sum_const, card_range, nsmul_eq_mul]
    ring
  have hkb_const : ∀ b b' : Fin q, kb b = kb b' := by
    intro b b'
    have hcard : (X.filter fun x => lowQ x = b.val).card =
        (X.filter fun x => lowQ x = b'.val).card :=
      lowQ_card_eq_of_pureTopQ hq hs.symm hPureQY b.isLt b'.isLt
    have h : (p : ℤ) * r * kb b = p * r * kb b' := by
      rw [← hslice_card b, ← hslice_card b', hcard]
    exact mul_left_cancel₀ (by
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
      have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr.pos.ne'
      exact mul_ne_zero hp0 hr0) h
  have hpos : 0 < kb ⟨0, hq.pos⟩ := (hkb ⟨0, hq.pos⟩).1
  refine ⟨(kb ⟨0, hq.pos⟩).toNat, by omega, fun a ha b hb c hc => ?_⟩
  have h := (hkb ⟨b, hb⟩).2 ⟨a, ha⟩ ⟨c, hc⟩
  rw [hkb_const ⟨b, hb⟩ ⟨0, hq.pos⟩] at h
  have h' : ((cube X a b c).card : ℤ) =
      (((kb ⟨0, hq.pos⟩).toNat : ℕ) : ℤ) := by
    rw [h, Int.toNat_of_nonneg hpos.le]
  exact_mod_cast h'

/-- **220 网格导出剩余核心（未证）**：比较点存在性。纸面 §1：
取最大轴 `D`，残余投影孔洞通用支给混合/纯比较点，内投影支给
`D^2 ∣ N` 共指标铺砌，例外孔洞给纯满比较，二元奇基数例外
`N = D^2 F` 单独审计。本核心登记为：网格导出假设下，或已铺砌，
或存在 q 轴比较点组 + 纯顶 q + 立方基数 `< q`（最大轴选择与
孔洞分流未形式化；比较点 ⇒ 网格已证如上）。 -/
def Grid220ComparatorSupply : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    (SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) ∨
      (PureTopQ Y ∧ X.Nonempty ∧
        (∀ a b c, (cube X a b c).card < q) ∧
        ∃ y zP zR zM : Sq p q r, y ∈ Y ∧ zP ∈ Y ∧ zR ∈ Y ∧ zM ∈ Y ∧
          lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
          lowP zP = 0 ∧ lowQ zP = 0 ∧ lowR zP = 0 ∧
          lowP zR = 0 ∧ lowQ zR = 0 ∧ lowR zR = 0 ∧
          lowP zM = 0 ∧ lowQ zM = 0 ∧ lowR zM = 0 ∧
          topP y ≠ topP zP ∧ topR y = topR zP ∧
          topR y ≠ topR zR ∧ topP y = topP zR ∧
          topP y ≠ topP zM ∧ topR y ≠ topR zM)

/-- 比较点核心 ⇒ `GridDerivation220Supply`。 -/
theorem gridDerivation220Supply_of_comparator
    (hcore : Grid220ComparatorSupply) :
    SquareBatch4C.GridDerivation220Supply := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR hres
  rcases hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres with
    htiles | ⟨hPureQY, hXne, hcube, y, zP, zR, zM, hy, hzP, hzR, hzM,
      hyP, hyQ, hyR, hzP0, hzPQ, hzPR, hzR0, hzRQ, hzRR, hzM0, hzMQ,
      hzMR, htopP, htopPR, htopR, htopRP, htopMP, htopMR⟩
  · exact Or.inr htiles
  · exact Or.inl (regularGrid220_of_comparators hp hq hr hpq hpr hqr hs
      hPureQY hXne hy hzP hzR hzM hyP hyQ hyR hzP0 hzPQ hzPR hzR0 hzRQ
      hzRR hzM0 hzMQ hzMR htopP htopPR htopR htopRP htopMP htopMR hcube)

/-! ## 10. 219 平面投影：立方界与核心拆分 -/

/-- 平面匹配立方基数界：某轴顶位单射 ⇒ 基数 ≤ 该轴素数。 -/
theorem planarCube_card_le {C : Finset (Sq p q r)}
    (hC : SquareBatch4C.PlanarCube C) :
    C.card ≤ p ∨ C.card ≤ q ∨ C.card ≤ r := by
  have hbound : ∀ (f : Sq p q r → ℕ) (ℓ : ℕ),
      (∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → f x ≠ f x') →
      (∀ x ∈ C, f x < ℓ) → C.card ≤ ℓ := by
    intro f ℓ hinj hlt
    calc C.card = (C.image f).card :=
          (card_image_of_injOn (fun x hx x' hx' hEq => by
            by_contra hne
            exact hinj x hx x' hx' hne hEq)).symm
      _ ≤ (range ℓ).card :=
          card_le_card (fun v hv => by
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
            exact mem_range.mpr (hlt x hx))
      _ = ℓ := card_range ℓ
  rcases hC with ⟨hinj, -⟩ | ⟨hinj, -⟩ | ⟨hinj, -⟩
  · exact Or.inl (hbound topP p hinj (fun x _ => topP_lt (NeZero.pos p) x))
  · exact Or.inr (Or.inl (hbound topQ q hinj
      (fun x _ => topQ_lt (NeZero.pos q) x)))
  · exact Or.inr (Or.inr (hbound topR r hinj
      (fun x _ => topR_lt (NeZero.pos r) x)))

/-- **219 核心一（未证）**：平面立方基数 `≥ 2` 不可能
（note-219 §2 臂投影特征值 `α = D a_D / N ∈ (0,1)` 与幂等矛盾；
标量 Fourier 方程与模态支撑未形式化）。 -/
def Planar219CubeCore : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → (centerCube Y).card = 0 →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∀ a b c : ℕ, SquareBatch4C.PlanarCube (cube X a b c)) →
    ∀ a b c : ℕ, (cube X a b c).card ≤ 1

/-- **219 核心二（未证）**：单点立方耦合不可能
（note-219 §3 直线分量对角标量 `|Y_D|/N ∈ (0,1)` 与幂等矛盾）。 -/
def Planar219SingletonCore : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → (centerCube Y).card = 0 →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∀ a b c : ℕ, SquareBatch4C.PlanarCube (cube X a b c)) →
    (∀ a b c : ℕ, (cube X a b c).card ≤ 1) → False

/-- 两核心 ⇒ `Planar219Supply`。 -/
theorem planar219Supply_of_cores (h1 : Planar219CubeCore)
    (h2 : Planar219SingletonCore) : SquareBatch4C.Planar219Supply := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR hplanar
  exact h2 hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR hplanar
    (h1 hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR hplanar)

/-! ## 11. 221 五案：三对型算术限制与核心登记 -/

/-- 三对型中心质量符号 ⇒ 素数只能是 `{2,3,5}` 的置换
（note-221 §1：`pqr < qr + pr + pq`，不同素数）。 -/
theorem eq_two_three_five_of_lt (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hlt : p * q * r < q * r + p * r + p * q) :
    (p = 2 ∧ q = 3 ∧ r = 5) ∨ (p = 2 ∧ q = 5 ∧ r = 3) ∨
    (p = 3 ∧ q = 2 ∧ r = 5) ∨ (p = 3 ∧ q = 5 ∧ r = 2) ∨
    (p = 5 ∧ q = 2 ∧ r = 3) ∨ (p = 5 ∧ q = 3 ∧ r = 2) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  -- 一素数必为 2
  have hsome2 : p = 2 ∨ q = 2 ∨ r = 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hp3, hq3, hr3⟩ := hcon
    -- 全奇：至多一等于 3，其余 ≥ 5
    have hple : p = 3 ∨ 5 ≤ p := by
      by_cases h : p = 3
      · exact Or.inl h
      · right
        by_contra hlt5
        push Not at hlt5
        interval_cases p <;> revert hp hp3 h <;> decide
    have hqle : q = 3 ∨ 5 ≤ q := by
      by_cases h : q = 3
      · exact Or.inl h
      · right
        by_contra hlt5
        push Not at hlt5
        interval_cases q <;> revert hq hq3 h <;> decide
    have hrle : r = 3 ∨ 5 ≤ r := by
      by_cases h : r = 3
      · exact Or.inl h
      · right
        by_contra hlt5
        push Not at hlt5
        interval_cases r <;> revert hr hr3 h <;> decide
    rcases hple with rfl | hp5 <;> rcases hqle with rfl | hq5 <;>
      rcases hrle with rfl | hr5
    · exact hpq rfl
    · exact hpq rfl
    · exact hpr rfl
    · nlinarith [Nat.mul_le_mul hq5 hr5, Nat.mul_le_mul hp2 hr5,
        Nat.mul_le_mul hp2 hq5]
    · exact hqr rfl
    · nlinarith [Nat.mul_le_mul hp5 hr5, Nat.mul_le_mul hq2 hr5,
        Nat.mul_le_mul hq2 hp5]
    · nlinarith [Nat.mul_le_mul hp5 hq5, Nat.mul_le_mul hr2 hq5,
        Nat.mul_le_mul hr2 hp5]
    · nlinarith [Nat.mul_le_mul hq5 hr5, Nat.mul_le_mul hp5 hr5,
        Nat.mul_le_mul hp5 hq5]
  -- 含 2 时另两素数只能 3,5
  have h35 : ∀ {a b : ℕ}, a.Prime → b.Prime → a ≠ b → a ≠ 2 → b ≠ 2 →
      2 * a * b < a * b + 2 * b + 2 * a →
      (a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3) := by
    intro a b ha hb hab ha2 hb2 hlt'
    have ha3 : 3 ≤ a := by
      have := ha.two_le; omega
    have hb3 : 3 ≤ b := by
      have := hb.two_le; omega
    have ha5 : a ≤ 5 := by
      by_contra hcon
      push Not at hcon
      have h1 : a * b ≥ 6 * b := Nat.mul_le_mul_right b hcon
      nlinarith
    have hb5 : b ≤ 5 := by
      by_contra hcon
      push Not at hcon
      have h1 : a * b ≥ a * 6 := Nat.mul_le_mul_left a hcon
      nlinarith
    interval_cases a <;> interval_cases b <;>
      revert ha hb hab ha2 hb2 hlt' <;> decide
  rcases hsome2 with rfl | rfl | rfl
  · rcases h35 hq hr hqr (fun h => hpq h.symm) (fun h => hpr h.symm)
      (by nlinarith [hlt]) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨rfl, h1, h2⟩
    · exact Or.inr (Or.inl ⟨rfl, h1, h2⟩)
  · rcases h35 hp hr hpr (fun h => hpq h) (fun h => hqr h.symm)
      (by nlinarith [hlt]) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, rfl, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl, h2⟩))))
  · rcases h35 hp hq hpq (fun h => hpr h) (fun h => hqr h)
      (by nlinarith [hlt]) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, rfl⟩))))

/-- **221 三对型算术限制**：全剥离正中心 + 三对型全出现
⇒ 素数为 `{2,3,5}` 置换（note-221 §1 前半；剩余投影特征值
排除未形式化，登记在分案核心）。 -/
theorem peeled221_three_types_primes (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hcenter : 0 < (centerCube Y).card)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (h12 : SquareBatch4C.PairType12 X) :
    (p = 2 ∧ q = 3 ∧ r = 5) ∨ (p = 2 ∧ q = 5 ∧ r = 3) ∨
    (p = 3 ∧ q = 2 ∧ r = 5) ∨ (p = 3 ∧ q = 5 ∧ r = 2) ∨
    (p = 5 ∧ q = 2 ∧ r = 3) ∨ (p = 5 ∧ q = 3 ∧ r = 2) :=
  eq_two_three_five_of_lt hp hq hr hpq hpr hqr
    (SquareBatch2B.all_pair_types_center_pos_lt hp hq hr hpq hpr hqr hs
      hY hcenter h01 h02 h12)

/-! ## 12. 220 网格铺砌 / 221 分案核心登记 -/

/-- **220 网格铺砌核心一（未证）**：`topQ` 逐切片恒定
（note-220 §2 Dtop 单射层 product 图 / shear 补集本体）。 -/
def GridTiles220InjectiveCore : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    SquareBatch4C.RegularGrid220 p q r X →
    (∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      tableW X b j a c = (cube X a b c).card) →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- **220 网格铺砌核心二（未证）**：非单射层
（note-220 §4 pair-only 替代二元估值 + §5 二元奇例外
`N = D^2 F` 特征二关联/shear 补集本体）。 -/
def GridTiles220NonInjectiveCore : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    SquareBatch4C.RegularGrid220 p q r X →
    ¬ (∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      tableW X b j a c = (cube X a b c).card) →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 两核心 ⇒ `GridTiles220Supply`。 -/
theorem gridTiles220Supply_of_cores (h1 : GridTiles220InjectiveCore)
    (h2 : GridTiles220NonInjectiveCore) :
    SquareBatch4C.GridTiles220Supply := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres hgrid
  by_cases hinj : ∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      tableW X b j a c = (cube X a b c).card
  · exact h1 hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres hgrid hinj
  · exact h2 hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres hgrid hinj

/-- **221 分案核心登记**：`Peeled221CaseSupply` 五案中三对型已
缩到 `{2,3,5}` 置换（上节）；其余四案本体分别为 §1 三重型
投影特征值、§2 恰一对型显式铺砌/奇旁观者降阶、§§3–5 恰二对型
否决（算术核心 4C `two_type_common_smallest_veto` 已证）、
§1 无对型单点立方投影。分案供给本身即最小卡点签名，
`SquareBatch4C.pureFreePeeled_of_case_supply` 已证组装。 -/
theorem peeled221_case_supply_signature :
    SquareBatch4C.Peeled221CaseSupply → SquareBatch4C.Peeled221CaseSupply :=
  id

/-! ## 13. 含 2 真调用例与验收 -/

/-- 例一（含 2）：`Sq 2 3 5` 残余中位供给真调用，
q 轴结论 `PeriodP X ∨ 3^2 ∣ N`。 -/
theorem example_median_235 {X Y L R : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hY : FullLowStar Y) (hPure : PureTopP X)
    (hL : L ⊆ centerCube Y) (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq 2 3 5), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (htop : topMoment R = 0) (hRne : R.Nonempty) :
    PeriodP X ∨ 3 ^ 2 ∣ X.card :=
  (residual218MedianSupply_proved (p := 2) (q := 3) (r := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hX hY hPure L R hL hR hdisj hunion
    hline hfree htop hRne).1 (by norm_num)

/-- 例二（含 2）：`Sq 2 3 5` r 轴结论 `PeriodP X ∨ 5^2 ∣ N`。 -/
theorem example_median_235_r {X Y L R : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hY : FullLowStar Y) (hPure : PureTopP X)
    (hL : L ⊆ centerCube Y) (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq 2 3 5), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (htop : topMoment R = 0) (hRne : R.Nonempty) :
    PeriodP X ∨ 5 ^ 2 ∣ X.card :=
  (residual218MedianSupply_proved (p := 2) (q := 3) (r := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hX hY hPure L R hL hR hdisj hunion
    hline hfree htop hRne).2 (by norm_num)

/-- 例三（含 2）：`D = 2` 对比常数表真调用（中位引理需 `D ≥ 3`，
对比版 `D = 2` 可行）。 -/
theorem example_constant_table_two :
    ∀ (d : Fin 2) (e : Fin 2) (f : Fin 3) (e' : Fin 2) (f' : Fin 3),
      (fun _ _ _ => (0 : ℤ)) d e f =
      (fun _ _ _ => (0 : ℤ)) d e' f' :=
  constant_table_of_contrasts (D := 2) (E := 2) (F := 3) (by norm_num)
    (fun _ _ _ => le_refl 0) (fun _ _ _ _ _ _ => by norm_num)
    (fun _ _ _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
    (fun _ _ => ⟨0, rfl⟩)

#check @residual218MedianSupply_proved
#check @residual218_q_axis
#check @residual218_r_axis
#check @fourier_eq_armQ
#check @regularGrid220_of_comparators
#check @gridDerivation220Supply_of_comparator
#check @planar219Supply_of_cores
#check @peeled221_three_types_primes
#check @example_median_235

#print axioms residual218MedianSupply_proved
#print axioms residual218_q_axis
#print axioms fourier_eq_armQ
#print axioms constant_table_of_contrasts
#print axioms regularGrid220_of_comparators
#print axioms gridDerivation220Supply_of_comparator
#print axioms planar219Supply_of_cores
#print axioms peeled221_three_types_primes
#print axioms example_median_235
#print axioms example_constant_table_two

end PaqBRC.SquareBatch5C
