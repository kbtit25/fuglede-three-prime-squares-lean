module

public import PaqBRC.ReverseT1

@[expose] public section

/-!
# 反向缺口 2：铺砌 ⇒ (T2)（Łaba–Londner splitting）——mask 桥与最小剩余签名

文献：
- I. Łaba, I. Londner, *Splitting for integer tilings*,
  arXiv:2407.11374v1（22 页；IMRN 2025, rnaf090）。**Theorem 1.2**：
  `M = p₁^{n₁} M₁`、`p₁ ∤ M₁`、一切 `M' ∣ M₁` 的铺砌两边满足 (T2)、
  且 `p₁ > D(M₁) = M₁ / ∏_{p∣M₁} p`，则 `A ⊕ B = ℤ_M` 两边满足 (T2)。
  **Corollary 1.5** 第一项：`M = p₁^{n₁} p₂^{n₂} p₃^{n₃}`、
  `p₁ > p₂^{n₂-1} p₃^{n₃-1}` ⇒ 两边 (T2)；取
  `(p₁,p₂,p₃) = (r,p,q)` 即本定理门槛。证明结构：§3 divisor
  isometries 与 box product、§4 splitting、§5 tiling reductions
  （slab reduction）、§6 Thm 1.2/Cor 1.4 证明、§7 splitting
  consistency——整篇论文级工作量，本文件不冒充形式化其本体。
- E. M. Coven, A. Meyerowitz, arXiv:math/9802122v1 **Theorem B2**：
  `|A|` 至多两个素因子时铺砌 ⇒ (T2)。它供给 Thm 1.2 中
  `M' ∣ p^a q^b` 的两素数因子及约数 (T2) 输入（`DEPENDENCIES.md` §1.1）。

原始输入：`ReverseDirection.FiniteT2` / `fourier`、`ReverseT1` 的
`finiteT1_of_tiles`（缺口 1 已关闭）与轴 mask 纯层级桥、
`CRTBridge.crtPhi₃/crtPsi₃`（点侧 CRT、频率侧单位缩放，角色顺序
不可交换）、`exists_complement_pureZero_or` 纯阶分裂。

⚠️ **现有 `FiniteT2` 定义有误（本文件不改现有定义，只报告并绕开）**：
`α = β = γ = 0`、`y = 0` 时它要求 `fourier X 0 = 0`，即 `|X| = 0`，
对非空 `X` 不可满足（`not_finiteT2_of_nonempty`）。故
`T2NecessaryThreshold` 字面为假（`not_t2NecessaryThreshold`），
`spectralOfFiniteT1T2_proved` 与条件组装因此是空真。本文件给出修正版
`FiniteT2'`（多一条 `0 < α + β + γ`，对应 mask (T2) 中
`s₁,…,s_k ∈ S_A` 非空乘积）、重证谱构造
`exists_spectralPair_of_finiteT1_finiteT2'`（digit 差非零给出某层级
非零，正是原证明丢弃的 `y ≠ z` 用处），coordinator 修正
`ReverseDirection.FiniteT2` 时可直接替换。

证明产物（mask 桥五条，`DEPENDENCIES.md` §5，逐条状态）：
1. 周期提升 ✅ `tiles_cyclicRep_iff`：CRT 铺砌 ⟺ 代表元集
   `cyclicRep X ⊂ ℤ_M`（`M = p^a q^b r^c`）循环铺砌；代表元是集合
   非多重集（`val_injOn_cyclicRep`）、基数保留。
2. 纯层级对应 ✅ `cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero`
   三轴：`Φ_{p^α} ∣ mask (cyclicRep X) ↔ PureZero X 0 α`（`1≤α≤a`，余类推）。
3. 混合层级对应 ✅ `cyclotomic_dvd_mask_cyclicRep_iff_forall_fourier`：
   `Φ_{p^α q^β r^γ} ∣ mask ⟺` 一切轴阶恰为 `p^α,q^β,r^γ` 的频率
   Fourier 消失（Galois 共轭经本原根求值一次处理全部同阶频率）。
4. 层级范围 ✅ `prime_pow_dvd_mask_cyclicRep_of_tiles`：铺砌时
   `Φ_{s^k} ∣ mask`（`s` 素数、`k≥1`）⇒ `(s,k)` 是三轴之一且
   `k ≤` 该轴指数。证法是 (T1) 计数：额外分圆因子与全部纯层级因子
   两两互素、乘积整除 mask、在 `1` 处求值多出一个素因子，与
   `FiniteT1` 矛盾。
5. (T1)/(T2) 等价 ✅ `maskT2Three_cyclicRep_iff_finiteT2'`（铺砌下）：
   mask 版 (T2) ⟺ 修正版 `FiniteT2'`；(T1) 侧由 `ReverseT1` 的
   `finiteT1_of_tiles` + 第 2/4 条给出 `S_A` 恰为纯层级素数幂集
   （`Φ_{s^k}(1) = s` 见 `ReverseT1.eval_one_cyclotomic_prime_pow'`）。

(T2) 本体已证子情形：单轴纯零点给同阶频率消失
（`fourier_eq_zero_of_pureZero_fst/snd/thd`）；至多一轴有纯层级时
`FiniteT2'` 成立（`finiteT2'_of_pureLevels_empty`，即 CM「`|A|` 素数幂
时 (T2) 由 (T1) 推出」的有限群形式，`ReverseT1` 已给 (T1)）。

剩余缺口缩到两个显式 `Prop` 签名（未证明、非公理、非 typeclass）：
- `TwoPrimeT2Necessary`：CM B2 的精确子结论（两素数周期铺砌 ⇒
  mask (T2) 两素数版 `MaskT2Two`，指数可为 0 以覆盖全部约数
  `p^{a'} q^{b'}`，`a'≤a, b'≤b`）。
- `SplittingCore`：LL Thm 1.2/Cor 1.5 的精确子结论（约数 (T2) 输入
  + 门槛 `r > p^{a-1} q^{b-1}` ⇒ 三素数 `FiniteT2'`）。
条件组装已证：`t2NecessaryThreshold'_of_splittingCore`、
`thresholdTilingSpectral_of_splittingCore_and_B2`（用已证的 (T1) 与
修正版谱构造）。卡点证据：`SplittingCore` 的纸面证明即 LL 全文
§§3–7 的 splitting 机制（box product、slab reduction、splitting
consistency），`TwoPrimeT2Necessary` 是 CM B2 的结构理论
（原文 §4 sketch）；两者都不是 mask 桥式的翻译层，见文件尾注。

下一站：形式化 CM B2 或 LL splitting 本体（二选一先行），或修正
`ReverseDirection.FiniteT2` 定义后把本文件并入入口。
-/

namespace PaqBRC.ReverseT2

open ReverseDirection ReverseT1 Polynomial

variable {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 现有 `FiniteT2` 的全零层级缺陷 -/

/-- 现有 `FiniteT2` 对非空集不可满足：`α=β=γ=0, y=0` 要求
`fourier X 0 = |X| = 0`。 -/
theorem not_finiteT2_of_nonempty
    {X : Finset (CRTBox.Crt p q r a b c)} (hX : X.Nonempty) :
    ¬ FiniteT2 X := by
  intro h
  have h0 := h 0 0 0 (Nat.zero_le a) (Nat.zero_le b) (Nat.zero_le c)
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) 0 (by simp) (by simp) (by simp)
  rw [fourier_zero] at h0
  have hcard : 0 < X.card := Finset.card_pos.mpr hX
  simp only [Nat.cast_eq_zero] at h0
  omega

/-- 故 `T2NecessaryThreshold` 字面为假（取 `p=2,q=3,r=7,a=b=c=1`、
`X = univ` 铺砌）。修正版见 `FiniteT2'` / `T2NecessaryThreshold'`。 -/
theorem not_t2NecessaryThreshold : ¬ T2NecessaryThreshold := by
  intro h
  have hTiles : CRTBox.Tiles
      (Finset.univ : Finset (CRTBox.Crt 2 3 7 1 1 1)) :=
    ReflectDigit.tiles_univ
  exact not_finiteT2_of_nonempty Finset.univ_nonempty
    (h 2 3 7 1 1 1 Nat.prime_two (by decide) (by decide)
      (by norm_num) (by norm_num) one_pos one_pos one_pos (by norm_num)
      Finset.univ Finset.univ_nonempty hTiles)

/-- 修正版有限群 (T2)：多一条层级不全为零（mask (T2) 中乘积非空）。 -/
def FiniteT2' (X : Finset (CRTBox.Crt p q r a b c)) : Prop :=
  ∀ α β γ : ℕ, α ≤ a → β ≤ b → γ ≤ c →
    (α = 0 ∨ CRTBox.PureZero X 0 α) →
    (β = 0 ∨ CRTBox.PureZero X 1 β) →
    (γ = 0 ∨ CRTBox.PureZero X 2 γ) →
    0 < α + β + γ →
    ∀ y : CRTBox.Crt p q r a b c,
      addOrderOf y.1 = p ^ α → addOrderOf y.2.1 = q ^ β →
      addOrderOf y.2.2 = r ^ γ → fourier X y = 0

/-- 修正版缺口 2 签名（与 `T2NecessaryThreshold` 同形，结论换
`FiniteT2'`）。 -/
def T2NecessaryThreshold' : Prop :=
  ∀ (p q r a b c : ℕ) [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    0 < a → 0 < b → 0 < c →
    p ^ (a - 1) * q ^ (b - 1) < r →
    ∀ X : Finset (CRTBox.Crt p q r a b c),
      X.Nonempty → CRTBox.Tiles X → FiniteT2' X

/-! ## mask 多项式（代表元集，集合非多重集） -/

/-- 循环群子集 `A ⊂ ℤ_M` 的 mask 多项式 `∑_{x∈A} Y^{x.val}`，
代表元取 `0 ≤ val < M`，指数两两不同（集合非多重集）。 -/
noncomputable def mask {M : ℕ} (A : Finset (ZMod M)) : ℤ[X] :=
  ∑ x ∈ A, Polynomial.X ^ (x.val)

theorem mask_eval_one {M : ℕ} (A : Finset (ZMod M)) :
    (mask A).eval 1 = A.card := by
  simp [mask, eval_finsetSum]

/-- mask 桥求值核心：`Φ_d ∣ mask A` 当且仅当在任一本原 `d` 次根处
求值消失（最小多项式 + 整闭性，与 `marks_dvd` 同一机制）。
Galois 共轭由此一次处理：一个本原根消失 ⟺ 全部本原根消失。 -/
theorem cyclotomic_dvd_mask_iff_eval_sum_eq_zero
    {M d : ℕ} (hd : 0 < d) {A : Finset (ZMod M)} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ d) :
    cyclotomic d ℤ ∣ mask A ↔ ∑ x ∈ A, ζ ^ (x.val) = 0 := by
  rw [cyclotomic_eq_minpoly hζ hd,
    ← minpoly.isIntegrallyClosed_dvd_iff (hζ.isIntegral hd)]
  simp [mask]

/-! ## 阶的辅助引理 -/

theorem addOrderOf_prod_lcm {G H : Type*} [AddGroup G] [AddGroup H]
    (x : G) (y : H) :
    addOrderOf (x, y) = Nat.lcm (addOrderOf x) (addOrderOf y) := by
  apply dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    apply Prod.ext
    · show Nat.lcm (addOrderOf x) (addOrderOf y) • x = 0
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_lcm_left _ _)
    · show Nat.lcm (addOrderOf x) (addOrderOf y) • y = 0
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_lcm_right _ _)
  · apply Nat.lcm_dvd
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      have h : addOrderOf (x, y) • (x, y) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
      have := congrArg Prod.fst h
      simpa using this
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      have h : addOrderOf (x, y) • (x, y) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
      have := congrArg Prod.snd h
      simpa using this

theorem addOrderOf_addEquiv_apply {G H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) (x : G) : addOrderOf (e x) = addOrderOf x := by
  apply dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul]
    have h : addOrderOf x • x = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
    rw [h, map_zero]
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    have h : addOrderOf (e x) • e x = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
    rw [← map_nsmul] at h
    have := e.injective (a₁ := addOrderOf (e x) • x) (a₂ := 0)
      (by rw [h, map_zero])
    exact this

/-- 单位乘法保阶（频率侧单位缩放 `crtPsi₃` 不改变轴阶的代数核心）。 -/
theorem addOrderOf_unit_mul {R : Type*} [CommRing R] {c w : R}
    (hc : IsUnit c) : addOrderOf (c * w) = addOrderOf w := by
  apply dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    have h : addOrderOf w • w = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
    calc addOrderOf w • (c * w) = c * (addOrderOf w • w) := by
          simp [nsmul_eq_mul]; ring
      _ = 0 := by rw [h, mul_zero]
  · obtain ⟨U, rfl⟩ := hc
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    have h : addOrderOf (U.val * w) • (U.val * w) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
    calc addOrderOf (U.val * w) • w
        = (U⁻¹).val * (addOrderOf (U.val * w) • (U.val * w)) := by
          simp [nsmul_eq_mul]
          calc (addOrderOf (U.val * w) : R) * w
              = ((U⁻¹).val * U.val)
                * ((addOrderOf (U.val * w) : R) * w) := by
                simp
            _ = (U⁻¹).val * ((addOrderOf (U.val * w) : R) * (U.val * w)) := by
                ring
      _ = 0 := by rw [h, mul_zero]

theorem isUnit_inv_zmod {N : ℕ} {u : ZMod N} (hu : IsUnit u) :
    IsUnit u⁻¹ := by
  obtain ⟨U, rfl⟩ := hu
  refine ⟨U⁻¹, ?_⟩
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  simp

/-- `s^(e-α)` 在 `ZMod (s^e)` 中的阶是 `s^α`（`α ≤ e`）。 -/
theorem addOrderOf_natCast_prime_pow_sub {s e α : ℕ} (hs : s.Prime)
    (hα : α ≤ e) :
    addOrderOf (((s ^ (e - α) : ℕ) : ZMod (s ^ e))) = s ^ α := by
  rw [ZMod.addOrderOf_coe _ (pow_ne_zero e hs.pos.ne')]
  have hgcd : Nat.gcd (s ^ e) (s ^ (e - α)) = s ^ (e - α) :=
    Nat.gcd_eq_right (pow_dvd_pow s (by omega))
  rw [hgcd, show s ^ e = s ^ (e - α) * s ^ α by
    rw [← pow_add]; congr 1; omega]
  exact Nat.mul_div_cancel_left _ (pow_pos hs.pos _)

theorem prime_pow_ne_prime_pow {s t α β : ℕ} (hs : s.Prime) (ht : t.Prime)
    (hst : s ≠ t) (hα : 1 ≤ α) : s ^ α ≠ t ^ β := by
  intro h
  have hdvd : s ∣ t ^ β := by
    rw [← h]
    exact dvd_pow_self s (by omega : α ≠ 0)
  have hst' : s ∣ t := hs.dvd_of_dvd_pow hdvd
  exact hst ((Nat.prime_dvd_prime_iff_eq hs ht).mp hst')

/-! ## mask 桥第 1 条：周期提升（代表元集） -/

/-- 不同素数幂互素（`crtPhi₃/crtPsi₃` 的输入打包）。 -/
theorem coprimePow {s t e f : ℕ} (hs : s.Prime) (ht : t.Prime)
    (h : s ≠ t) : (s ^ e).Coprime (t ^ f) :=
  ((Nat.coprime_primes hs ht).mpr h).pow e f

/-- CRT 集 `X` 的循环代表元集：经点侧 `Φ₃` 的逆搬到
`ℤ_{p^a q^b r^c}`。频率侧必须用单位缩放的 `Ψ₃`（角色顺序：
点用 `Φ₃`、频率用 `Ψ₃`，不可交换，见 `CRTBridge` 文件头）。 -/
noncomputable def cyclicRep (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (X : Finset (CRTBox.Crt p q r a b c)) :
    Finset (ZMod (p ^ a * q ^ b * r ^ c)) :=
  X.image (CRTBridge.crtPhi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).symm.toEquiv.toEmbedding

omit [NeZero p] [NeZero q] [NeZero r] in
theorem card_cyclicRep (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (X : Finset (CRTBox.Crt p q r a b c)) :
    (cyclicRep hp hq hr hpq hpr hqr X).card = X.card := by
  rw [cyclicRep, Finset.card_image_of_injective]
  exact (CRTBridge.crtPhi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).symm.injective

/-- 代表元指数两两不同：mask 是集合的 mask，非多重集。 -/
theorem val_injOn_cyclicRep (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (X : Finset (CRTBox.Crt p q r a b c)) :
    Set.InjOn (ZMod.val (n := p ^ a * q ^ b * r ^ c)) ↑(cyclicRep hp hq hr hpq hpr hqr X) := by
  intro x _ y _ h
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, h]

omit [NeZero p] [NeZero q] [NeZero r] in
/-- **mask 桥第 1 条**：CRT 铺砌 ⟺ 代表元集循环铺砌
（`A ⊕ B = ℤ_M` 形式；补集存在性由 `ReflectDigit.Tiles` 定义给出）。 -/
theorem tiles_cyclicRep_iff (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (X : Finset (CRTBox.Crt p q r a b c)) :
    CRTBox.Tiles X
      ↔ ReflectDigit.Tiles (cyclicRep hp hq hr hpq hpr hqr X) := by
  have himage : (cyclicRep hp hq hr hpq hpr hqr X).image
      (CRTBridge.crtPhi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr)
        (coprimePow hq hr hqr)) = X := by
    rw [cyclicRep, Finset.image_image]
    simp [Function.comp_def]
  constructor
  · intro h
    rw [← himage] at h
    exact (CRTBridge.tiles_crt₃_iff (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).mpr h
  · intro h
    have h' := (CRTBridge.tiles_crt₃_iff (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).mp h
    rwa [himage] at h'

/-- Fourier 和 = mask 在频率字符处的求值和（点 `Φ₃`、频率 `Ψ₃`）。 -/
theorem fourier_eq_mask_sum (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (X : Finset (CRTBox.Crt p q r a b c))
    (y : CRTBox.Crt p q r a b c) :
    fourier X y
      = ∑ z ∈ cyclicRep hp hq hr hpq hpr hqr X,
          (ZMod.stdAddChar ((CRTBridge.crtPsi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).symm y)) ^ (z.val) := by
  rw [fourier, cyclicRep, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x _
    have key := CRTBridge.productChar_crtPhi₃_crtPsi₃
      (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)
      ((CRTBridge.crtPhi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).symm x) ((CRTBridge.crtPsi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).symm y)
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at key
    rw [key, ← ZMod.natCast_zmod_val ((CRTBridge.crtPhi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).symm x),
      ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    rfl
  · intro x _ x' _ h
    exact (CRTBridge.crtPhi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).symm.injective h

/-! ## mask 桥第 3 条：混合层级对应 -/

/-- 频率分量阶计算：单位缩放乘 `s^(e-α)` 的倍数，阶为 `s^α`。 -/
theorem addOrderOf_inv_mul_natCast {s e α u v : ℕ} (hs : s.Prime)
    (hα : α ≤ e) (hu : Nat.Coprime u (s ^ e))
    (hv : Nat.Coprime v (s ^ e)) :
    addOrderOf (((u : ℕ) : ZMod (s ^ e))⁻¹
      * ((s ^ (e - α) * v : ℕ) : ZMod (s ^ e))) = s ^ α := by
  have hcast : ((s ^ (e - α) * v : ℕ) : ZMod (s ^ e))
      = (v : ZMod (s ^ e)) * ((s ^ (e - α) : ℕ) : ZMod (s ^ e)) := by
    push_cast
    ring
  rw [hcast, ← mul_assoc, addOrderOf_unit_mul]
  · exact addOrderOf_natCast_prime_pow_sub hs hα
  · exact IsUnit.mul
      (isUnit_inv_zmod ((ZMod.isUnit_iff_coprime u (s ^ e)).mpr hu))
      ((ZMod.isUnit_iff_coprime v (s ^ e)).mpr hv)

/-- **mask 桥第 3 条**：`Φ_{p^α q^β r^γ} ∣ mask (cyclicRep X)`
当且仅当一切轴阶恰为 `p^α, q^β, r^γ` 的混合频率都是 Fourier 零点。
正向用任意同阶频率的字符是本原 `p^α q^β r^γ` 次根（阶 =
lcm，三素数幂两两互素）；反向取频率 `Ψ₃(M/d)`，其轴阶由
`crtPsi₃_apply` 的单位缩放 + `addOrderOf_inv_mul_natCast` 给出。 -/
theorem cyclotomic_dvd_mask_cyclicRep_iff_forall_fourier
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} {α β γ : ℕ}
    (hα : α ≤ a) (hβ : β ≤ b) (hγ : γ ≤ c) :
    cyclotomic (p ^ α * q ^ β * r ^ γ) ℤ
        ∣ mask (cyclicRep hp hq hr hpq hpr hqr X)
      ↔ ∀ y : CRTBox.Crt p q r a b c,
          addOrderOf y.1 = p ^ α → addOrderOf y.2.1 = q ^ β →
          addOrderOf y.2.2 = r ^ γ → fourier X y = 0 := by
  constructor
  · intro hdvd y hy1 hy2 hy3
    obtain ⟨y1, y2, y3⟩ := y
    have ht : addOrderOf ((CRTBridge.crtPsi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).symm (y1, y2, y3))
        = p ^ α * q ^ β * r ^ γ := by
      have h1 : addOrderOf ((CRTBridge.crtPsi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)) ((CRTBridge.crtPsi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).symm (y1, y2, y3)))
          = addOrderOf ((CRTBridge.crtPsi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).symm (y1, y2, y3)) :=
        addOrderOf_addEquiv_apply _ _
      rw [AddEquiv.apply_symm_apply] at h1
      rw [← h1, addOrderOf_prod_lcm, addOrderOf_prod_lcm, hy1, hy2, hy3,
        Nat.Coprime.lcm_eq_mul (coprimePow hq hr hqr),
        Nat.Coprime.lcm_eq_mul
          (Nat.Coprime.mul_right (coprimePow hp hq hpq)
            (coprimePow hp hr hpr)), mul_assoc]
    have hξ : IsPrimitiveRoot
        (ZMod.stdAddChar ((CRTBridge.crtPsi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).symm (y1, y2, y3)))
        (p ^ α * q ^ β * r ^ γ) := by
      have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder
        ((CRTBridge.crtPsi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)).symm (y1, y2, y3))
      rwa [ht] at h
    rw [fourier_eq_mask_sum hp hq hr hpq hpr hqr]
    exact (cyclotomic_dvd_mask_iff_eval_sum_eq_zero
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos α) (pow_pos hq.pos β))
        (pow_pos hr.pos γ)) hξ).mp hdvd
  · intro hfourier
    -- 特定频率 `y₀ = Ψ₃(k)`，`k = p^(a-α) q^(b-β) r^(c-γ) = M/d`。
    set k := p ^ (a - α) * q ^ (b - β) * r ^ (c - γ) with hk
    set t0 : ZMod (p ^ a * q ^ b * r ^ c) := (k : ZMod (p ^ a * q ^ b * r ^ c)) with ht0
    have hM : p ^ a * q ^ b * r ^ c
        = k * (p ^ α * q ^ β * r ^ γ) := by
      rw [hk]
      calc p ^ a * q ^ b * r ^ c
          = (p ^ (a - α) * p ^ α) * (q ^ (b - β) * q ^ β)
            * (r ^ (c - γ) * r ^ γ) := by
            rw [← pow_add, ← pow_add, ← pow_add,
              Nat.sub_add_cancel hα, Nat.sub_add_cancel hβ,
              Nat.sub_add_cancel hγ]
        _ = (p ^ (a - α) * q ^ (b - β) * r ^ (c - γ))
            * (p ^ α * q ^ β * r ^ γ) := by ring
    have horder_t0 : addOrderOf t0 = p ^ α * q ^ β * r ^ γ := by
      rw [ht0, ZMod.addOrderOf_coe _
        (Nat.mul_ne_zero (Nat.mul_ne_zero (pow_ne_zero a hp.pos.ne')
          (pow_ne_zero b hq.pos.ne')) (pow_ne_zero c hr.pos.ne'))]
      have hk_dvd : k ∣ p ^ a * q ^ b * r ^ c :=
        ⟨p ^ α * q ^ β * r ^ γ, hM⟩
      rw [Nat.gcd_eq_right hk_dvd, hM]
      have hkpos : 0 < k := by
        rw [hk]
        exact Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
          (pow_pos hr.pos _)
      exact Nat.mul_div_cancel_left _ hkpos
    have hξ : IsPrimitiveRoot (ZMod.stdAddChar t0)
        (p ^ α * q ^ β * r ^ γ) := by
      have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder t0
      rwa [horder_t0] at h
    -- `y₀` 的三轴阶。
    have hy0 := hfourier ((CRTBridge.crtPsi₃ (coprimePow hp hq hpq) (coprimePow hp hr hpr) (coprimePow hq hr hqr)) t0) ?_ ?_ ?_
    · rw [fourier_eq_mask_sum hp hq hr hpq hpr hqr,
        AddEquiv.symm_apply_apply] at hy0
      exact (cyclotomic_dvd_mask_iff_eval_sum_eq_zero
        (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos α) (pow_pos hq.pos β))
          (pow_pos hr.pos γ)) hξ).mpr hy0
    · rw [CRTBridge.crtPsi₃_apply]
      show addOrderOf (((q ^ b * r ^ c : ℕ) : ZMod (p ^ a))⁻¹
        * ZMod.castHom _ (ZMod (p ^ a)) t0) = p ^ α
      rw [ht0, map_natCast]
      have hkeq : k = p ^ (a - α) * (q ^ (b - β) * r ^ (c - γ)) := by
        rw [hk]; ring
      rw [hkeq]
      exact addOrderOf_inv_mul_natCast hp hα
        (Nat.Coprime.mul_left (coprimePow hq hp (Ne.symm hpq))
          (coprimePow hr hp (Ne.symm hpr)))
        (Nat.Coprime.mul_left (coprimePow hq hp (Ne.symm hpq))
          (coprimePow hr hp (Ne.symm hpr)))
    · rw [CRTBridge.crtPsi₃_apply]
      show addOrderOf (((p ^ a * r ^ c : ℕ) : ZMod (q ^ b))⁻¹
        * ZMod.castHom _ (ZMod (q ^ b)) t0) = q ^ β
      rw [ht0, map_natCast]
      have hkeq : k = q ^ (b - β) * (p ^ (a - α) * r ^ (c - γ)) := by
        rw [hk]; ring
      rw [hkeq]
      exact addOrderOf_inv_mul_natCast hq hβ
        (Nat.Coprime.mul_left (coprimePow hp hq hpq)
          (coprimePow hr hq (Ne.symm hqr)))
        (Nat.Coprime.mul_left (coprimePow hp hq hpq)
          (coprimePow hr hq (Ne.symm hqr)))
    · rw [CRTBridge.crtPsi₃_apply]
      show addOrderOf (((p ^ a * q ^ b : ℕ) : ZMod (r ^ c))⁻¹
        * ZMod.castHom _ (ZMod (r ^ c)) t0) = r ^ γ
      rw [ht0, map_natCast]
      have hkeq : k = r ^ (c - γ) * (p ^ (a - α) * q ^ (b - β)) := by
        rw [hk]; ring
      rw [hkeq]
      exact addOrderOf_inv_mul_natCast hr hγ
        (Nat.Coprime.mul_left (coprimePow hp hr hpr)
          (coprimePow hq hr hqr))
        (Nat.Coprime.mul_left (coprimePow hp hr hpr)
          (coprimePow hq hr hqr))

/-! ## 单轴纯零点 ⇒ 同阶频率消失；mask 桥第 2 条 -/

/-- 纯零点 ⇒ 轴 mask 在任一同阶本原根处求值消失。 -/
theorem sum_pow_eq_zero_of_pureZero
    {X : Finset (CRTBox.Crt p q r a b c)} {i : Fin 3} {k : ℕ}
    (hk : 1 ≤ k) (hPure : CRTBox.PureZero X i k) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ ((CRTBox.axes p q r i) ^ k)) :
    ∑ x ∈ X, ξ ^ ((CRTBox.equiv p q r a b c x i).val) = 0 := by
  obtain ⟨F, hF⟩ := (cyclotomic_dvd_axisMask_iff_pureZero hk).mpr hPure
  have h0 : aeval ξ (axisMask X i) = 0 := by
    rw [hF, map_mul, aeval_def, ← eval_map, map_cyclotomic,
      hξ.isRoot_cyclotomic (pow_pos (NeZero.pos _) k), zero_mul]
  simpa [axisMask] using h0

theorem fourier_eq_zero_of_pureZero_fst
    {X : Finset (CRTBox.Crt p q r a b c)} {α : ℕ} (hα : 1 ≤ α)
    (hPure : CRTBox.PureZero X 0 α) {y : CRTBox.Crt p q r a b c}
    (hy1 : addOrderOf y.1 = p ^ α) (hy2 : y.2.1 = 0) (hy3 : y.2.2 = 0) :
    fourier X y = 0 := by
  have hξ : IsPrimitiveRoot (ZMod.stdAddChar y.1) (p ^ α) := by
    have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder y.1
    rwa [hy1] at h
  have hsum := sum_pow_eq_zero_of_pureZero (i := 0) hα hPure
    (ξ := ZMod.stdAddChar y.1) (by simpa [CRTBox.axes] using hξ)
  rw [fourier]
  refine (Finset.sum_congr rfl fun x _ => ?_).symm.trans hsum
  show (ZMod.stdAddChar y.1) ^ ((CRTBox.equiv p q r a b c x 0).val)
    = productChar x y
  have hequiv : CRTBox.equiv p q r a b c x 0 = x.1 := rfl
  rw [hequiv, productChar, hy2, hy3]
  simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
  rw [← ZMod.natCast_zmod_val x.1, ← nsmul_eq_mul,
    AddChar.map_nsmul_eq_pow]
  congr 1
  exact ZMod.val_natCast_of_lt (ZMod.val_lt _)

theorem fourier_eq_zero_of_pureZero_snd
    {X : Finset (CRTBox.Crt p q r a b c)} {β : ℕ} (hβ : 1 ≤ β)
    (hPure : CRTBox.PureZero X 1 β) {y : CRTBox.Crt p q r a b c}
    (hy1 : y.1 = 0) (hy2 : addOrderOf y.2.1 = q ^ β) (hy3 : y.2.2 = 0) :
    fourier X y = 0 := by
  have hξ : IsPrimitiveRoot (ZMod.stdAddChar y.2.1) (q ^ β) := by
    have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder y.2.1
    rwa [hy2] at h
  have hsum := sum_pow_eq_zero_of_pureZero (i := 1) hβ hPure
    (ξ := ZMod.stdAddChar y.2.1) (by simpa [CRTBox.axes] using hξ)
  rw [fourier]
  refine (Finset.sum_congr rfl fun x _ => ?_).symm.trans hsum
  show (ZMod.stdAddChar y.2.1) ^ ((CRTBox.equiv p q r a b c x 1).val)
    = productChar x y
  have hequiv : CRTBox.equiv p q r a b c x 1 = x.2.1 := rfl
  rw [hequiv, productChar, hy1, hy3]
  simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, mul_one]
  rw [← ZMod.natCast_zmod_val x.2.1, ← nsmul_eq_mul,
    AddChar.map_nsmul_eq_pow]
  congr 1
  exact ZMod.val_natCast_of_lt (ZMod.val_lt _)

theorem fourier_eq_zero_of_pureZero_thd
    {X : Finset (CRTBox.Crt p q r a b c)} {γ : ℕ} (hγ : 1 ≤ γ)
    (hPure : CRTBox.PureZero X 2 γ) {y : CRTBox.Crt p q r a b c}
    (hy1 : y.1 = 0) (hy2 : y.2.1 = 0)
    (hy3 : addOrderOf y.2.2 = r ^ γ) :
    fourier X y = 0 := by
  have hξ : IsPrimitiveRoot (ZMod.stdAddChar y.2.2) (r ^ γ) := by
    have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder y.2.2
    rwa [hy3] at h
  have hsum := sum_pow_eq_zero_of_pureZero (i := 2) hγ hPure
    (ξ := ZMod.stdAddChar y.2.2) (by simpa [CRTBox.axes] using hξ)
  rw [fourier]
  refine (Finset.sum_congr rfl fun x _ => ?_).symm.trans hsum
  show (ZMod.stdAddChar y.2.2) ^ ((CRTBox.equiv p q r a b c x 2).val)
    = productChar x y
  have hequiv : CRTBox.equiv p q r a b c x 2 = x.2.2 := rfl
  rw [hequiv, productChar, hy1, hy2]
  simp only [mul_zero, AddChar.map_zero_eq_one, one_mul]
  rw [← ZMod.natCast_zmod_val x.2.2, ← nsmul_eq_mul,
    AddChar.map_nsmul_eq_pow]
  congr 1
  exact ZMod.val_natCast_of_lt (ZMod.val_lt _)

/-- **mask 桥第 2 条（p 轴）**：`Φ_{p^α} ∣ mask (cyclicRep X)`
当且仅当 `PureZero X 0 α`（`1 ≤ α ≤ a`）。混合桥取 `β=γ=0`。 -/
theorem cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_fst
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} {α : ℕ}
    (hα1 : 1 ≤ α) (hα : α ≤ a) :
    cyclotomic (p ^ α) ℤ ∣ mask (cyclicRep hp hq hr hpq hpr hqr X)
      ↔ CRTBox.PureZero X 0 α := by
  have hmixed := cyclotomic_dvd_mask_cyclicRep_iff_forall_fourier
    hp hq hr hpq hpr hqr (X := X) (α := α) (β := 0) (γ := 0)
    hα (Nat.zero_le b) (Nat.zero_le c)
  simp only [pow_zero, mul_one] at hmixed
  constructor
  · intro hdvd
    have hfourier := hmixed.mp hdvd
      (((p ^ (a - α) : ℕ) : ZMod (p ^ a)), 0, 0)
      (addOrderOf_natCast_prime_pow_sub hp hα) (by simp) (by simp)
    rw [CRTBox.pureZero_iff]
    refine (Finset.sum_congr rfl fun x _ => ?_).symm.trans hfourier
    show productChar x (((p ^ (a - α) : ℕ) : ZMod (p ^ a)), 0, 0)
      = ZMod.stdAddChar
          (((CRTBox.equiv p q r a b c x 0).val : ℕ) : ZMod (p ^ α))
    have hequiv : CRTBox.equiv p q r a b c x 0 = x.1 := rfl
    rw [hequiv, productChar]
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
    exact stdAddChar_mul_pow_cast hα x.1
  · intro hPure
    apply hmixed.mpr
    intro y hy1 hy2 hy3
    have hy2' : y.2.1 = 0 :=
      AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hy2)
    have hy3' : y.2.2 = 0 :=
      AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hy3)
    exact fourier_eq_zero_of_pureZero_fst hα1 hPure hy1 hy2' hy3'

/-- **mask 桥第 2 条（q 轴）**。 -/
theorem cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_snd
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} {β : ℕ}
    (hβ1 : 1 ≤ β) (hβ : β ≤ b) :
    cyclotomic (q ^ β) ℤ ∣ mask (cyclicRep hp hq hr hpq hpr hqr X)
      ↔ CRTBox.PureZero X 1 β := by
  have hmixed := cyclotomic_dvd_mask_cyclicRep_iff_forall_fourier
    hp hq hr hpq hpr hqr (X := X) (α := 0) (β := β) (γ := 0)
    (Nat.zero_le a) hβ (Nat.zero_le c)
  simp only [pow_zero, one_mul, mul_one] at hmixed
  constructor
  · intro hdvd
    have hfourier := hmixed.mp hdvd
      (0, ((q ^ (b - β) : ℕ) : ZMod (q ^ b)), 0)
      (by simp) (addOrderOf_natCast_prime_pow_sub hq hβ) (by simp)
    rw [CRTBox.pureZero_iff]
    refine (Finset.sum_congr rfl fun x _ => ?_).symm.trans hfourier
    show productChar x (0, ((q ^ (b - β) : ℕ) : ZMod (q ^ b)), 0)
      = ZMod.stdAddChar
          (((CRTBox.equiv p q r a b c x 1).val : ℕ) : ZMod (q ^ β))
    have hequiv : CRTBox.equiv p q r a b c x 1 = x.2.1 := rfl
    rw [hequiv, productChar]
    simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, mul_one]
    exact stdAddChar_mul_pow_cast hβ x.2.1
  · intro hPure
    apply hmixed.mpr
    intro y hy1 hy2 hy3
    have hy1' : y.1 = 0 :=
      AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hy1)
    have hy3' : y.2.2 = 0 :=
      AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hy3)
    exact fourier_eq_zero_of_pureZero_snd hβ1 hPure hy1' hy2 hy3'

/-- **mask 桥第 2 条（r 轴）**。 -/
theorem cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_thd
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} {γ : ℕ}
    (hγ1 : 1 ≤ γ) (hγ : γ ≤ c) :
    cyclotomic (r ^ γ) ℤ ∣ mask (cyclicRep hp hq hr hpq hpr hqr X)
      ↔ CRTBox.PureZero X 2 γ := by
  have hmixed := cyclotomic_dvd_mask_cyclicRep_iff_forall_fourier
    hp hq hr hpq hpr hqr (X := X) (α := 0) (β := 0) (γ := γ)
    (Nat.zero_le a) (Nat.zero_le b) hγ
  simp only [pow_zero, one_mul] at hmixed
  constructor
  · intro hdvd
    have hfourier := hmixed.mp hdvd
      (0, 0, ((r ^ (c - γ) : ℕ) : ZMod (r ^ c)))
      (by simp) (by simp) (addOrderOf_natCast_prime_pow_sub hr hγ)
    rw [CRTBox.pureZero_iff]
    refine (Finset.sum_congr rfl fun x _ => ?_).symm.trans hfourier
    show productChar x (0, 0, ((r ^ (c - γ) : ℕ) : ZMod (r ^ c)))
      = ZMod.stdAddChar
          (((CRTBox.equiv p q r a b c x 2).val : ℕ) : ZMod (r ^ γ))
    have hequiv : CRTBox.equiv p q r a b c x 2 = x.2.2 := rfl
    rw [hequiv, productChar]
    simp only [mul_zero, AddChar.map_zero_eq_one, one_mul]
    exact stdAddChar_mul_pow_cast hγ x.2.2
  · intro hPure
    apply hmixed.mpr
    intro y hy1 hy2 hy3
    have hy1' : y.1 = 0 :=
      AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hy1)
    have hy2' : y.2.1 = 0 :=
      AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hy2)
    exact fourier_eq_zero_of_pureZero_thd hγ1 hPure hy1' hy2' hy3

/-! ## (T2) 单轴子情形（CM：素数幂点数时 (T2) 由 (T1) 推出） -/

theorem eq_zero_of_pureLevels_empty
    {X : Finset (CRTBox.Crt p q r a b c)} {i : Fin 3} {k : ℕ}
    (hempty : pureLevels X i = ∅) (hk : k ≤ CRTBox.axes a b c i)
    (hPure : k = 0 ∨ CRTBox.PureZero X i k) : k = 0 := by
  rcases hPure with rfl | hP
  · rfl
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rfl
    · exfalso
      have hmem : k ∈ pureLevels X i :=
        mem_pureLevels.mpr ⟨hkpos, hk, hP⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty k hmem

/-- 只有 p 轴可能有纯层级时 `FiniteT2'` 成立。 -/
theorem finiteT2'_of_only_fst_pureLevels
    {X : Finset (CRTBox.Crt p q r a b c)}
    (h1 : pureLevels X 1 = ∅) (h2 : pureLevels X 2 = ∅) :
    FiniteT2' X := by
  intro α β γ hα hβ hγ hPureα hPureβ hPureγ hpos y hy1 hy2 hy3
  have hβ0 : β = 0 := eq_zero_of_pureLevels_empty h1
    (by simpa [CRTBox.axes] using hβ) hPureβ
  have hγ0 : γ = 0 := eq_zero_of_pureLevels_empty h2
    (by simpa [CRTBox.axes] using hγ) hPureγ
  subst hβ0; subst hγ0
  have hα1 : 1 ≤ α := by omega
  have hPure : CRTBox.PureZero X 0 α := by
    rcases hPureα with h | h
    · omega
    · exact h
  have hy2' : y.2.1 = 0 :=
    AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hy2)
  have hy3' : y.2.2 = 0 :=
    AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hy3)
  exact fourier_eq_zero_of_pureZero_fst hα1 hPure hy1 hy2' hy3'

/-- 只有 q 轴可能有纯层级时 `FiniteT2'` 成立。 -/
theorem finiteT2'_of_only_snd_pureLevels
    {X : Finset (CRTBox.Crt p q r a b c)}
    (h0 : pureLevels X 0 = ∅) (h2 : pureLevels X 2 = ∅) :
    FiniteT2' X := by
  intro α β γ hα hβ hγ hPureα hPureβ hPureγ hpos y hy1 hy2 hy3
  have hα0 : α = 0 := eq_zero_of_pureLevels_empty h0
    (by simpa [CRTBox.axes] using hα) hPureα
  have hγ0 : γ = 0 := eq_zero_of_pureLevels_empty h2
    (by simpa [CRTBox.axes] using hγ) hPureγ
  subst hα0; subst hγ0
  have hβ1 : 1 ≤ β := by omega
  have hPure : CRTBox.PureZero X 1 β := by
    rcases hPureβ with h | h
    · omega
    · exact h
  have hy1' : y.1 = 0 :=
    AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hy1)
  have hy3' : y.2.2 = 0 :=
    AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hy3)
  exact fourier_eq_zero_of_pureZero_snd hβ1 hPure hy1' hy2 hy3'

/-- 只有 r 轴可能有纯层级时 `FiniteT2'` 成立。 -/
theorem finiteT2'_of_only_thd_pureLevels
    {X : Finset (CRTBox.Crt p q r a b c)}
    (h0 : pureLevels X 0 = ∅) (h1 : pureLevels X 1 = ∅) :
    FiniteT2' X := by
  intro α β γ hα hβ hγ hPureα hPureβ hPureγ hpos y hy1 hy2 hy3
  have hα0 : α = 0 := eq_zero_of_pureLevels_empty h0
    (by simpa [CRTBox.axes] using hα) hPureα
  have hβ0 : β = 0 := eq_zero_of_pureLevels_empty h1
    (by simpa [CRTBox.axes] using hβ) hPureβ
  subst hα0; subst hβ0
  have hγ1 : 1 ≤ γ := by omega
  have hPure : CRTBox.PureZero X 2 γ := by
    rcases hPureγ with h | h
    · omega
    · exact h
  have hy1' : y.1 = 0 :=
    AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hy1)
  have hy2' : y.2.1 = 0 :=
    AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hy2)
  exact fourier_eq_zero_of_pureZero_thd hγ1 hPure hy1' hy2' hy3



/-! ## mask 桥第 4 条：层级范围 -/

/-- **mask 桥第 4 条**：铺砌时 mask 的素数幂分圆因子只能来自三轴
且层级不超轴指数，即 `S_A` 恰为纯层级素数幂集（结合第 2 条）。
证法：若有额外因子 `Φ_{s^k}`，它与全部纯层级因子两两互素，
乘积整除 mask，在 `1` 处求值给出 `U * s ∣ |X| = U`（`FiniteT1`），
与 `s ≥ 2` 矛盾。 -/
theorem prime_pow_dvd_mask_cyclicRep_of_tiles
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (hTiles : CRTBox.Tiles X)
    {s k : ℕ} (hs : s.Prime) (hk : 1 ≤ k)
    (hdvd : cyclotomic (s ^ k) ℤ
      ∣ mask (cyclicRep hp hq hr hpq hpr hqr X)) :
    (s = p ∧ k ≤ a) ∨ (s = q ∧ k ≤ b) ∨ (s = r ∧ k ≤ c) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hcon0, hcon1, hcon2⟩ := hcon
  set A0 := (pureLevels X 0).image (fun α => p ^ α) with hA0
  set A1 := (pureLevels X 1).image (fun β => q ^ β) with hA1
  set A2 := (pureLevels X 2).image (fun γ => r ^ γ) with hA2
  -- `s^k` 不在任一纯层级像中。
  have hnotmem0 : s ^ k ∉ A0 := by
    intro hmem
    obtain ⟨α, hα, hαeq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hα1, hαa, -⟩ := mem_pureLevels.mp hα
    simp only [CRTBox.axes, Matrix.cons_val_zero] at hαa
    have hsdvd : s ∣ p := by
      apply hs.dvd_of_dvd_pow (n := α)
      rw [hαeq]
      exact dvd_pow_self s (by omega : k ≠ 0)
    have hsp : s = p := (Nat.prime_dvd_prime_iff_eq hs hp).mp hsdvd
    have hlt := hcon0 hsp
    subst hsp
    have hka : k = α := Nat.pow_right_injective hp.two_le hαeq.symm
    omega
  have hnotmem1 : s ^ k ∉ A1 := by
    intro hmem
    obtain ⟨β, hβ, hβeq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hβ1, hβb, -⟩ := mem_pureLevels.mp hβ
    simp only [CRTBox.axes, Matrix.cons_val_one, Matrix.cons_val_zero] at hβb
    have hsdvd : s ∣ q := by
      apply hs.dvd_of_dvd_pow (n := β)
      rw [hβeq]
      exact dvd_pow_self s (by omega : k ≠ 0)
    have hsq : s = q := (Nat.prime_dvd_prime_iff_eq hs hq).mp hsdvd
    have hlt := hcon1 hsq
    subst hsq
    have hkb : k = β := Nat.pow_right_injective hq.two_le hβeq.symm
    omega
  have hnotmem2 : s ^ k ∉ A2 := by
    intro hmem
    obtain ⟨γ, hγ, hγeq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hγ1, hγc, -⟩ := mem_pureLevels.mp hγ
    simp only [CRTBox.axes, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hγc
    have hsdvd : s ∣ r := by
      apply hs.dvd_of_dvd_pow (n := γ)
      rw [hγeq]
      exact dvd_pow_self s (by omega : k ≠ 0)
    have hsr : s = r := (Nat.prime_dvd_prime_iff_eq hs hr).mp hsdvd
    have hlt := hcon2 hsr
    subst hsr
    have hkc : k = γ := Nat.pow_right_injective hr.two_le hγeq.symm
    omega
  -- 三个纯层级像两两不交。
  have hdisj01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro t ht0 ht1
    obtain ⟨α, hα, hαeq⟩ := Finset.mem_image.mp ht0
    obtain ⟨β, hβ, hβeq⟩ := Finset.mem_image.mp ht1
    have hα1 : 1 ≤ α := (mem_pureLevels.mp hα).1
    exact prime_pow_ne_prime_pow hp hq hpq hα1 (hαeq.trans hβeq.symm)
  have hdisj02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]
    intro t ht0 ht2
    obtain ⟨α, hα, hαeq⟩ := Finset.mem_image.mp ht0
    obtain ⟨γ, hγ, hγeq⟩ := Finset.mem_image.mp ht2
    have hα1 : 1 ≤ α := (mem_pureLevels.mp hα).1
    exact prime_pow_ne_prime_pow hp hr hpr hα1 (hαeq.trans hγeq.symm)
  have hdisj12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨β, hβ, hβeq⟩ := Finset.mem_image.mp ht1
    obtain ⟨γ, hγ, hγeq⟩ := Finset.mem_image.mp ht2
    have hβ1 : 1 ≤ β := (mem_pureLevels.mp hβ).1
    exact prime_pow_ne_prime_pow hq hr hqr hβ1 (hβeq.trans hγeq.symm)
  -- 每个因子整除 mask。
  have hdvd_all : ∀ t ∈ A0 ∪ A1 ∪ A2 ∪ {s ^ k},
      cyclotomic t ℤ ∣ mask (cyclicRep hp hq hr hpq hpr hqr X) := by
    intro t ht
    simp only [Finset.mem_union, Finset.mem_singleton] at ht
    rcases ht with ((ht | ht) | ht) | ht
    · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hα1, hαa, hPure⟩ := mem_pureLevels.mp hα
      simp only [CRTBox.axes, Matrix.cons_val_zero] at hαa
      exact (cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_fst
        hp hq hr hpq hpr hqr hα1 hαa).mpr hPure
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hβ1, hβb, hPure⟩ := mem_pureLevels.mp hβ
      simp only [CRTBox.axes, Matrix.cons_val_one, Matrix.cons_val_zero] at hβb
      exact (cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_snd
        hp hq hr hpq hpr hqr hβ1 hβb).mpr hPure
    · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hγ1, hγc, hPure⟩ := mem_pureLevels.mp hγ
      simp only [CRTBox.axes, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hγc
      exact (cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_thd
        hp hq hr hpq hpr hqr hγ1 hγc).mpr hPure
    · rw [ht]
      exact hdvd
  have htpos : ∀ t ∈ A0 ∪ A1 ∪ A2 ∪ {s ^ k}, 0 < t := by
    intro t ht
    simp only [Finset.mem_union, Finset.mem_singleton] at ht
    rcases ht with ((ht | ht) | ht) | ht
    · obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp ht
      exact pow_pos hp.pos α
    · obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp ht
      exact pow_pos hq.pos β
    · obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp ht
      exact pow_pos hr.pos γ
    · rw [ht]
      exact pow_pos hs.pos k
  have hprod_dvd : (∏ t ∈ A0 ∪ A1 ∪ A2 ∪ {s ^ k}, cyclotomic t ℤ)
      ∣ mask (cyclicRep hp hq hr hpq hpr hqr X) :=
    Finset.prod_dvd_of_isRelPrime
      (fun t ht t' ht' hne => SupportTiling.cyclotomic_isRelPrime_int
        (htpos t ht) (htpos t' ht') hne)
      hdvd_all
  -- 在 `1` 处求值：乘积 = U * s，mask = |X| = U。
  have he0 : ∏ t ∈ A0, (cyclotomic t ℤ).eval 1
      = (p : ℤ) ^ (pureLevels X 0).card := by
    rw [hA0, Finset.prod_image
      (fun α _ β _ h => Nat.pow_right_injective hp.two_le h)]
    calc ∏ α ∈ pureLevels X 0, (cyclotomic (p ^ α) ℤ).eval 1
        = ∏ _α ∈ pureLevels X 0, (p : ℤ) :=
          Finset.prod_congr rfl fun α hα =>
            eval_one_cyclotomic_prime_pow' hp (mem_pureLevels.mp hα).1
      _ = (p : ℤ) ^ (pureLevels X 0).card := Finset.prod_const (p : ℤ)
  have he1 : ∏ t ∈ A1, (cyclotomic t ℤ).eval 1
      = (q : ℤ) ^ (pureLevels X 1).card := by
    rw [hA1, Finset.prod_image
      (fun α _ β _ h => Nat.pow_right_injective hq.two_le h)]
    calc ∏ β ∈ pureLevels X 1, (cyclotomic (q ^ β) ℤ).eval 1
        = ∏ _β ∈ pureLevels X 1, (q : ℤ) :=
          Finset.prod_congr rfl fun β hβ =>
            eval_one_cyclotomic_prime_pow' hq (mem_pureLevels.mp hβ).1
      _ = (q : ℤ) ^ (pureLevels X 1).card := Finset.prod_const (q : ℤ)
  have he2 : ∏ t ∈ A2, (cyclotomic t ℤ).eval 1
      = (r : ℤ) ^ (pureLevels X 2).card := by
    rw [hA2, Finset.prod_image
      (fun α _ β _ h => Nat.pow_right_injective hr.two_le h)]
    calc ∏ γ ∈ pureLevels X 2, (cyclotomic (r ^ γ) ℤ).eval 1
        = ∏ _γ ∈ pureLevels X 2, (r : ℤ) :=
          Finset.prod_congr rfl fun γ hγ =>
            eval_one_cyclotomic_prime_pow' hr (mem_pureLevels.mp hγ).1
      _ = (r : ℤ) ^ (pureLevels X 2).card := Finset.prod_const (r : ℤ)
  have hdisj012 : Disjoint (A0 ∪ A1) A2 :=
    Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩
  have hdisjs : Disjoint (A0 ∪ A1 ∪ A2) {s ^ k} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨hnotmem0, hnotmem1⟩, hnotmem2⟩
  set U := ∏ i, (CRTBox.axes p q r i) ^ (pureLevels X i).card with hU
  have heval : (∏ t ∈ A0 ∪ A1 ∪ A2 ∪ {s ^ k}, cyclotomic t ℤ).eval 1
      = ((U * s : ℕ) : ℤ) := by
    rw [eval_prod, Finset.prod_union hdisjs, Finset.prod_union hdisj012,
      Finset.prod_union hdisj01, Finset.prod_singleton, he0, he1, he2,
      eval_one_cyclotomic_prime_pow' hs hk, hU, Fin.prod_univ_three]
    simp only [CRTBox.axes, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Nat.cast_mul, Nat.cast_pow]
  have hcard : X.card = U :=
    finiteT1_of_tiles hp hq hr hpq hpr hqr hTiles
  obtain ⟨F, hF⟩ := hprod_dvd
  have heval2 := congrArg (fun f : ℤ[X] => f.eval 1) hF
  rw [eval_mul, heval, mask_eval_one,
    card_cyclicRep hp hq hr hpq hpr hqr] at heval2
  -- `U * s ∣ U`（自然数），与 `s ≥ 2, U ≥ 1` 矛盾。
  have hdvd_nat : U * s ∣ U := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨F.eval 1, ?_⟩
    rw [← heval2, hcard]
  have hUpos : 0 < U := by
    rw [hU]
    apply Finset.prod_pos
    intro i _
    apply pow_pos
    fin_cases i
    · simpa [CRTBox.axes] using hp.pos
    · simpa [CRTBox.axes] using hq.pos
    · simpa [CRTBox.axes] using hr.pos
  have hle : U * s ≤ U := Nat.le_of_dvd hUpos hdvd_nat
  have hge : U * 2 ≤ U * s := Nat.mul_le_mul_left U hs.two_le
  omega



/-! ## mask 桥第 5 条：mask (T2) ⟺ `FiniteT2'` -/

/-- mask 版 (T2)（三素数）：纯素数幂分圆因子都在 mask 中时，
乘积层级的分圆因子也在。层级不全为零对应 CM (T2) 中
`s₁,…,s_k ∈ S_A` 的乘积非空。 -/
def MaskT2Three (p q r : ℕ) {M : ℕ} (A : Finset (ZMod M)) : Prop :=
  ∀ α β γ : ℕ,
    (α = 0 ∨ cyclotomic (p ^ α) ℤ ∣ mask A) →
    (β = 0 ∨ cyclotomic (q ^ β) ℤ ∣ mask A) →
    (γ = 0 ∨ cyclotomic (r ^ γ) ℤ ∣ mask A) →
    0 < α + β + γ →
    cyclotomic (p ^ α * q ^ β * r ^ γ) ℤ ∣ mask A

/-- mask 版 (T2)（两素数）：CM B2 / LL Thm 1.2 约数输入的形状。 -/
def MaskT2Two (p q : ℕ) {M : ℕ} (A : Finset (ZMod M)) : Prop :=
  ∀ α β : ℕ,
    (α = 0 ∨ cyclotomic (p ^ α) ℤ ∣ mask A) →
    (β = 0 ∨ cyclotomic (q ^ β) ℤ ∣ mask A) →
    0 < α + β →
    cyclotomic (p ^ α * q ^ β) ℤ ∣ mask A

/-- **mask 桥第 5 条（(T2) 侧）**：铺砌下代表元 mask 的 (T2)
当且仅当修正版 `FiniteT2'`。正向用纯层级桥（第 2 条）+ 混合桥
（第 3 条）；反向还要层级范围（第 4 条）把任意层级压回轴指数内。
(T1) 侧：`ReverseT1.finiteT1_of_tiles` + 第 2/4 条即
`|X| = ∏_{s∈S_A} Φ_s(1)`，`S_A` 为纯层级素数幂集。 -/
theorem maskT2Three_cyclicRep_iff_finiteT2'
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b c)} (hTiles : CRTBox.Tiles X) :
    MaskT2Three p q r (cyclicRep hp hq hr hpq hpr hqr X)
      ↔ FiniteT2' X := by
  constructor
  · intro hMask α β γ hα hβ hγ hPureα hPureβ hPureγ hpos y hy1 hy2 hy3
    have hdvdα : α = 0 ∨ cyclotomic (p ^ α) ℤ
        ∣ mask (cyclicRep hp hq hr hpq hpr hqr X) := by
      rcases hPureα with rfl | hPure
      · exact Or.inl rfl
      · rcases Nat.eq_zero_or_pos α with rfl | hα1
        · exact Or.inl rfl
        · exact Or.inr
            ((cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_fst
              hp hq hr hpq hpr hqr hα1 hα).mpr hPure)
    have hdvdβ : β = 0 ∨ cyclotomic (q ^ β) ℤ
        ∣ mask (cyclicRep hp hq hr hpq hpr hqr X) := by
      rcases hPureβ with rfl | hPure
      · exact Or.inl rfl
      · rcases Nat.eq_zero_or_pos β with rfl | hβ1
        · exact Or.inl rfl
        · exact Or.inr
            ((cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_snd
              hp hq hr hpq hpr hqr hβ1 hβ).mpr hPure)
    have hdvdγ : γ = 0 ∨ cyclotomic (r ^ γ) ℤ
        ∣ mask (cyclicRep hp hq hr hpq hpr hqr X) := by
      rcases hPureγ with rfl | hPure
      · exact Or.inl rfl
      · rcases Nat.eq_zero_or_pos γ with rfl | hγ1
        · exact Or.inl rfl
        · exact Or.inr
            ((cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_thd
              hp hq hr hpq hpr hqr hγ1 hγ).mpr hPure)
    have hdvd_mixed := hMask α β γ hdvdα hdvdβ hdvdγ hpos
    exact (cyclotomic_dvd_mask_cyclicRep_iff_forall_fourier
      hp hq hr hpq hpr hqr hα hβ hγ).mp hdvd_mixed y hy1 hy2 hy3
  · intro hT2 α β γ hdvdα hdvdβ hdvdγ hpos
    have keyα : α ≤ a ∧ (α = 0 ∨ CRTBox.PureZero X 0 α) := by
      rcases hdvdα with rfl | hdvd
      · exact ⟨Nat.zero_le a, Or.inl rfl⟩
      · rcases Nat.eq_zero_or_pos α with rfl | hα1
        · exact ⟨Nat.zero_le a, Or.inl rfl⟩
        · have hrange := prime_pow_dvd_mask_cyclicRep_of_tiles
            hp hq hr hpq hpr hqr hTiles hp hα1 hdvd
          rcases hrange with ⟨-, hαa⟩ | ⟨hcontra, -⟩ | ⟨hcontra, -⟩
          · exact ⟨hαa, Or.inr
              ((cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_fst
                hp hq hr hpq hpr hqr hα1 hαa).mp hdvd)⟩
          · exact absurd hcontra hpq
          · exact absurd hcontra hpr
    have keyβ : β ≤ b ∧ (β = 0 ∨ CRTBox.PureZero X 1 β) := by
      rcases hdvdβ with rfl | hdvd
      · exact ⟨Nat.zero_le b, Or.inl rfl⟩
      · rcases Nat.eq_zero_or_pos β with rfl | hβ1
        · exact ⟨Nat.zero_le b, Or.inl rfl⟩
        · have hrange := prime_pow_dvd_mask_cyclicRep_of_tiles
            hp hq hr hpq hpr hqr hTiles hq hβ1 hdvd
          rcases hrange with ⟨hcontra, -⟩ | ⟨-, hβb⟩ | ⟨hcontra, -⟩
          · exact absurd hcontra (Ne.symm hpq)
          · exact ⟨hβb, Or.inr
              ((cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_snd
                hp hq hr hpq hpr hqr hβ1 hβb).mp hdvd)⟩
          · exact absurd hcontra hqr
    have keyγ : γ ≤ c ∧ (γ = 0 ∨ CRTBox.PureZero X 2 γ) := by
      rcases hdvdγ with rfl | hdvd
      · exact ⟨Nat.zero_le c, Or.inl rfl⟩
      · rcases Nat.eq_zero_or_pos γ with rfl | hγ1
        · exact ⟨Nat.zero_le c, Or.inl rfl⟩
        · have hrange := prime_pow_dvd_mask_cyclicRep_of_tiles
            hp hq hr hpq hpr hqr hTiles hr hγ1 hdvd
          rcases hrange with ⟨hcontra, -⟩ | ⟨hcontra, -⟩ | ⟨-, hγc⟩
          · exact absurd hcontra (Ne.symm hpr)
          · exact absurd hcontra (Ne.symm hqr)
          · exact ⟨hγc, Or.inr
              ((cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_thd
                hp hq hr hpq hpr hqr hγ1 hγc).mp hdvd)⟩
    exact (cyclotomic_dvd_mask_cyclicRep_iff_forall_fourier
      hp hq hr hpq hpr hqr keyα.1 keyβ.1 keyγ.1).mpr
      (fun y hy1 hy2 hy3 => hT2 α β γ keyα.1 keyβ.1 keyγ.1
        keyα.2 keyβ.2 keyγ.2 hpos y hy1 hy2 hy3)

/-! ## 修正版谱构造：`FiniteT1 + FiniteT2' ⇒ 谱`

与 `ReverseDirection.spectralOfFiniteT1T2_proved` 同一 digit 谱集，
但保留 `y ≠ z` 推出层级不全为零，故只需修正版 `FiniteT2'`
（原版因 `FiniteT2` 不可满足而空真）。 -/

theorem exists_spectralPair_of_finiteT1_finiteT2'
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X : Finset (CRTBox.Crt p q r a b c)}
    (hT1 : FiniteT1 X) (hT2 : FiniteT2' X) :
    ∃ Y : Finset (CRTBox.Crt p q r a b c),
      Y.Nonempty ∧ IsSpectralPair X Y := by
  classical
  have hLp : ∀ α ∈ pureLevels X 0, 1 ≤ α ∧ α ≤ a := by
    intro α hα
    simp only [pureLevels, Finset.mem_filter, Finset.mem_Icc,
      CRTBox.axes, Matrix.cons_val_zero] at hα
    exact ⟨hα.1.1, hα.1.2⟩
  have hLq : ∀ α ∈ pureLevels X 1, 1 ≤ α ∧ α ≤ b := by
    intro α hα
    simp only [pureLevels, Finset.mem_filter, Finset.mem_Icc,
      CRTBox.axes, Matrix.cons_val_one, Matrix.cons_val_zero] at hα
    exact ⟨hα.1.1, hα.1.2⟩
  have hLr : ∀ α ∈ pureLevels X 2, 1 ≤ α ∧ α ≤ c := by
    intro α hα
    simp only [pureLevels, Finset.mem_filter, Finset.mem_Icc,
      CRTBox.axes, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hα
    exact ⟨hα.1.1, hα.1.2⟩
  have hPure0 : ∀ α ∈ pureLevels X 0, CRTBox.PureZero X 0 α :=
    fun α hα => (Finset.mem_filter.mp hα).2
  have hPure1 : ∀ α ∈ pureLevels X 1, CRTBox.PureZero X 1 α :=
    fun α hα => (Finset.mem_filter.mp hα).2
  have hPure2 : ∀ α ∈ pureLevels X 2, CRTBox.PureZero X 2 α :=
    fun α hα => (Finset.mem_filter.mp hα).2
  let Y : Finset (CRTBox.Crt p q r a b c) := Finset.univ.image
    (fun ε : (pureLevels X 0 → Fin p) × (pureLevels X 1 → Fin q)
        × (pureLevels X 2 → Fin r) =>
      (digitSum a ε.1, digitSum b ε.2.1, digitSum c ε.2.2))
  have hYinj : Function.Injective
      (fun ε : (pureLevels X 0 → Fin p) × (pureLevels X 1 → Fin q)
          × (pureLevels X 2 → Fin r) =>
        (digitSum a ε.1, digitSum b ε.2.1, digitSum c ε.2.2)) := by
    intro ε δ h
    have h1 : digitSum a ε.1 = digitSum a δ.1 := congrArg Prod.fst h
    have h2 : digitSum b ε.2.1 = digitSum b δ.2.1 :=
      congrArg (fun z => z.2.1) h
    have h3 : digitSum c ε.2.2 = digitSum c δ.2.2 :=
      congrArg (fun z => z.2.2) h
    exact Prod.ext (digitSum_injective hp hLp h1)
      (Prod.ext (digitSum_injective hq hLq h2)
        (digitSum_injective hr hLr h3))
  refine ⟨Y, Finset.Nonempty.image Finset.univ_nonempty _, ?_⟩
  rw [isSpectralPair_iff_fourier]
  constructor
  · have hcardY : Y.card
        = p ^ (pureLevels X 0).card * q ^ (pureLevels X 1).card
          * r ^ (pureLevels X 2).card := by
      rw [Finset.card_image_of_injective _ hYinj, Finset.card_univ]
      simp [Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
        Fintype.card_fin, mul_assoc]
    rw [hcardY, hT1, Fin.prod_univ_three]
    simp [CRTBox.axes, mul_assoc]
  · intro y hy z hz hyz
    obtain ⟨ε, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨δ, -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨α, hα, hoα⟩ := digitSum_sub_addOrderOf hp hLp δ.1 ε.1
    obtain ⟨β, hβ, hoβ⟩ := digitSum_sub_addOrderOf hq hLq δ.2.1 ε.2.1
    obtain ⟨γ, hγ, hoγ⟩ := digitSum_sub_addOrderOf hr hLr δ.2.2 ε.2.2
    -- `y ≠ z` ⇒ digit 向量不同 ⇒ 层级不全为零（修正版多出的条件）。
    have hpos : 0 < α + β + γ := by
      by_contra hcon
      push Not at hcon
      have hα0 : α = 0 := by omega
      have hβ0 : β = 0 := by omega
      have hγ0 : γ = 0 := by omega
      subst hα0; subst hβ0; subst hγ0
      have hd1 : digitSum a δ.1 = digitSum a ε.1 := by
        have h1 : addOrderOf (digitSum a δ.1 - digitSum a ε.1) = 1 := by
          simpa using hoα
        exact sub_eq_zero.mp
          (AddMonoid.addOrderOf_eq_one_iff.mp h1)
      have hd2 : digitSum b δ.2.1 = digitSum b ε.2.1 := by
        have h1 : addOrderOf (digitSum b δ.2.1 - digitSum b ε.2.1) = 1 := by
          simpa using hoβ
        exact sub_eq_zero.mp
          (AddMonoid.addOrderOf_eq_one_iff.mp h1)
      have hd3 : digitSum c δ.2.2 = digitSum c ε.2.2 := by
        have h1 : addOrderOf (digitSum c δ.2.2 - digitSum c ε.2.2) = 1 := by
          simpa using hoγ
        exact sub_eq_zero.mp
          (AddMonoid.addOrderOf_eq_one_iff.mp h1)
      have hεδ : ε = δ :=
        Prod.ext (digitSum_injective hp hLp hd1.symm)
          (Prod.ext (digitSum_injective hq hLq hd2.symm)
            (digitSum_injective hr hLr hd3.symm))
      subst hεδ
      exact hyz rfl
    refine hT2 α β γ ?_ ?_ ?_ ?_ ?_ ?_ hpos _ hoα hoβ hoγ
    · rcases hα with rfl | hαmem
      · exact Nat.zero_le a
      · exact (hLp α hαmem).2
    · rcases hβ with rfl | hβmem
      · exact Nat.zero_le b
      · exact (hLq β hβmem).2
    · rcases hγ with rfl | hγmem
      · exact Nat.zero_le c
      · exact (hLr γ hγmem).2
    · rcases hα with rfl | hαmem
      · exact Or.inl rfl
      · exact Or.inr (hPure0 α hαmem)
    · rcases hβ with rfl | hβmem
      · exact Or.inl rfl
      · exact Or.inr (hPure1 β hβmem)
    · rcases hγ with rfl | hγmem
      · exact Or.inl rfl
      · exact Or.inr (hPure2 γ hγmem)

/-! ## 剩余缺口的最小签名与条件组装 -/

/-- 缺口 2a（未证明）：Coven–Meyerowitz **Theorem B2** 的精确子结论。
两素数周期 `p^a q^b`（指数可为 0，覆盖 LL Thm 1.2 的全部约数
`p^{a'} q^{b'}`）的铺砌满足 mask (T2) 两素数版。原文 B2 条件是
`|A|` 至多两个素因子；此处 `|A| ∣ p^a q^b` 蕴含之。 -/
def TwoPrimeT2Necessary : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q],
    p.Prime → q.Prime → p ≠ q →
    ∀ A : Finset (ZMod (p ^ a * q ^ b)),
      ReflectDigit.Tiles A → MaskT2Two p q A

/-- 缺口 2b（未证明）：Łaba–Londner **Theorem 1.2 / Corollary 1.5**
的精确子结论。约数 `p^{a'} q^{b'}`（`a'≤a, b'≤b`）的 (T2) 输入
+ 门槛 `p^{a-1} q^{b-1} < r`（即 `r > D(p^a q^b)`）⇒ 三素数
`FiniteT2'`。其纸面证明是 splitting 本体（arXiv:2407.11374
§§3–7：box product、slab reduction、splitting consistency）。 -/
def SplittingCore : Prop :=
  ∀ (p q r a b c : ℕ) [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    0 < a → 0 < b → 0 < c →
    p ^ (a - 1) * q ^ (b - 1) < r →
    (∀ a' b' : ℕ, a' ≤ a → b' ≤ b →
      ∀ A : Finset (ZMod (p ^ a' * q ^ b')),
        ReflectDigit.Tiles A → MaskT2Two p q A) →
    ∀ X : Finset (CRTBox.Crt p q r a b c),
      X.Nonempty → CRTBox.Tiles X → FiniteT2' X

/-- 条件组装（真证明）：splitting 本体 + CM B2 约数输入 ⇒
修正版缺口 2。约数输入由 `TwoPrimeT2Necessary` 直接供给
（约数仍是两素数周期）。 -/
theorem t2NecessaryThreshold'_of_splittingCore
    (hcore : SplittingCore) (hB2 : TwoPrimeT2Necessary) :
    T2NecessaryThreshold' := by
  intro p q r a b c _ _ _ hp hq hr hpq hqr ha hb hc hthr X hX hTiles
  exact hcore p q r a b c hp hq hr hpq hqr ha hb hc hthr
    (fun a' b' _ _ A hA =>
      hB2 p q a' b' hp hq (ne_of_lt hpq) A hA)
    X hX hTiles

/-- 条件组装（真证明）：splitting 本体 + CM B2 ⇒ 反向顶层。
(T1) 已由 `ReverseT1.finiteT1_of_tiles` 关闭，谱构造由
`exists_spectralPair_of_finiteT1_finiteT2'` 给出；故反向只剩
`SplittingCore` 与 `TwoPrimeT2Necessary` 两个签名。
不得把本定理读作反向已形式化。 -/
theorem thresholdTilingSpectral_of_splittingCore_and_B2
    (hcore : SplittingCore) (hB2 : TwoPrimeT2Necessary) :
    ThresholdTilingSpectral := by
  intro p q r a b c _ _ _ hp hq hr hpq hqr ha hb hc hthr X hX hTiles
  exact exists_spectralPair_of_finiteT1_finiteT2' hp hq hr
    (finiteT1_of_tiles hp hq hr (ne_of_lt hpq)
      (ne_of_lt (hpq.trans hqr)) (ne_of_lt hqr) hTiles)
    ((t2NecessaryThreshold'_of_splittingCore hcore hB2)
      p q r a b c hp hq hr hpq hqr ha hb hc hthr X hX hTiles)

/-!
## 卡点说明（为何剩余两签名是论文级工作量）

已证的 Fourier 分裂（`ReverseDirection.exists_complement_of_tiles`）
只说每个非零频率至少在一边消失；纯层级计数（`ReverseT1`）能定
(T1) 是因为 `Φ_{s^k}(1) = s > 1` 给出大小约束。混合层级
`d = p^α q^β r^γ`（至少两个素因子时）有 `Φ_d(1) = 1`，大小论证
完全无信息：`Φ_d` 落在补集一边与一切已证结论相容，排除它正是
(T2) 的全部内容。纸面排除法：两素数情形靠 CM B2 的结构理论
（原文 §4）；门槛三素数情形靠 LL splitting——把铺砌按 divisor
isometry 切成 box product、用 slab reduction 降到约数铺砌、
以 `r > D(p^a q^b)` 的大小条件迫使 splitting parity 一致
（arXiv:2407.11374 §§3–7，共 22 页）。mask 桥五条已全部证完，
故剩余工作量不在翻译层，而在这两个本体。
-/

#check @not_finiteT2_of_nonempty
#check @not_t2NecessaryThreshold
#check @FiniteT2'
#check @T2NecessaryThreshold'
#check @mask_eval_one
#check @cyclotomic_dvd_mask_iff_eval_sum_eq_zero
#check @tiles_cyclicRep_iff
#check @card_cyclicRep
#check @val_injOn_cyclicRep
#check @fourier_eq_mask_sum
#check @cyclotomic_dvd_mask_cyclicRep_iff_forall_fourier
#check @fourier_eq_zero_of_pureZero_fst
#check @cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_fst
#check @cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_snd
#check @cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_thd
#check @finiteT2'_of_only_fst_pureLevels
#check @finiteT2'_of_only_snd_pureLevels
#check @finiteT2'_of_only_thd_pureLevels
#check @prime_pow_dvd_mask_cyclicRep_of_tiles
#check @MaskT2Three
#check @MaskT2Two
#check @maskT2Three_cyclicRep_iff_finiteT2'
#check @exists_spectralPair_of_finiteT1_finiteT2'
#check @TwoPrimeT2Necessary
#check @SplittingCore
#check @t2NecessaryThreshold'_of_splittingCore
#check @thresholdTilingSpectral_of_splittingCore_and_B2

#print axioms not_finiteT2_of_nonempty
#print axioms not_t2NecessaryThreshold
#print axioms mask_eval_one
#print axioms cyclotomic_dvd_mask_iff_eval_sum_eq_zero
#print axioms tiles_cyclicRep_iff
#print axioms fourier_eq_mask_sum
#print axioms cyclotomic_dvd_mask_cyclicRep_iff_forall_fourier
#print axioms fourier_eq_zero_of_pureZero_fst
#print axioms fourier_eq_zero_of_pureZero_snd
#print axioms fourier_eq_zero_of_pureZero_thd
#print axioms cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_fst
#print axioms cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_snd
#print axioms cyclotomic_prime_pow_dvd_mask_cyclicRep_iff_pureZero_thd
#print axioms finiteT2'_of_only_fst_pureLevels
#print axioms finiteT2'_of_only_snd_pureLevels
#print axioms finiteT2'_of_only_thd_pureLevels
#print axioms prime_pow_dvd_mask_cyclicRep_of_tiles
#print axioms maskT2Three_cyclicRep_iff_finiteT2'
#print axioms exists_spectralPair_of_finiteT1_finiteT2'
#print axioms t2NecessaryThreshold'_of_splittingCore
#print axioms thresholdTilingSpectral_of_splittingCore_and_B2


end PaqBRC.ReverseT2
