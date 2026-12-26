module

public import PaqBRC.InactiveCarry
public import PaqBRC.ReverseT1
public import PaqBRC.ReverseT2

@[expose] public section

/-!
# 三平方 batch13 E 路：被动删位回提真实平移族第 2 步
（shift / cyclotomic / T1 模块）

依据：`fuglede_github_repo/coordination/MUSE.md` 09:10 更新
「被动删位回提可走真实平移族，不用通用 FKMS」，先交第 2 步。
只在已有**真实被动切口**上用：本模块的切口是
`InactiveCarry` 的反射删位几何——原集
`X ⊂ ZMod m × ZMod k × ZMod (p^(B+1))`，删去第三轴第 `d` 位
（`d ≤ B`），每个原 `(L, i) = (low_d, dig_d)` 组独立平移高位
尾部 `σ L i`（`InactiveCarry.shiftedVariant d σ X`，平移量
`σ L i * p^d`），对岸小谱 `Y.image (deleteAxis (B-d))` 固定。
不与主动折叠混淆，不声称覆盖任意同谱族：平移族是真实谱对
这件事（第 1 步的 raw-per-bin 消去）在本几何由
`InactiveCarry.shifted_spectral_pair_of_zero_families` 给出，
其输入是真谱对 + 两条零族 `RowZeroFamily/ColZeroFamily`；
其它几何（missing / period 等）如何从各自的被动切口证据
得到零族，列为显式未证 Prop `Step1RawPerBinInput`（§6），
不写新公理。

## 第 2 步内容（本文件真证）

1. **等势**：每种平移 `X'_σ` 与 `X` 等势
   （`card_shiftedVariant`，单射性是第 1 步输入）。
2. **横向纯零点不变**：第一、二轴的全部 Fourier 纯和
   （任意频率）不随平移改变（`horizSum1_variant` /
   `horizSum2_variant`），故横向纯零点表逐字相同；
   `p` 轴低于（乃至等于）删除位 `d` 的纯零点不随平移改变
   （`InactiveCarry.pureMark_variant_of_le`，`ℓ ≤ d`）。
3. **较高阶分圆分离**：层级 `d < ℓ ≤ B` 的变体纯零点按真实
   `L` 分离（`perL_sum_eq_zero_of_pureMark`）：对每个 `L`，
   `Σ_{i<p} ζ^(σ L i) · P_{L,i}(ζ) = 0`，其中
   `ζ = zeta (p^(ℓ-d))` 阶 `p^(ℓ-d)`（以原层级
   `k = ℓ-1` 计即阶 `p^(k-d+1)`），`P_{L,i} = tailMask`
   是整数尾部计数 mask 多项式
   `Σ_{x ∈ dataFiber d X L i} X^(x.val / p^(d+1)) ∈ ℤ[X]`，
   且 `P_{L,i}(ζ) = bucketCoeff d X ℓ L i`
   （`tailMask_eval`）。证明：相对分圆基分离的 Galois 平均
   形式——扭转 `u_t = 1 + t·p^(ℓ-d)`（`t < p^d`）固定
   `ζ` 侧的桶系数与平移相位，只乘 `L` 相位
   `ζ_{p^d}^(tL)`，平均隔离每个 `L`。
4. **单项改一位、p 种贡献互异**：层级 `ℓ` 有非零桶单项
   `bucketCoeff d X ℓ L0 i0 ≠ 0` 时，只改 `σ L0 i0` 的
   新一位 `c ∈ range p`（增量 `c·p^(ℓ-1-d)`）：
   `p` 种总矩两两不同、至多一种为零
   （`pureMark_update_digit_unique`），且较低层级
   `ℓ' < ℓ` 的标记状态不受影响
   （`pureMark_update_digit_lower`）。按 `k` 递增造真实版本
   使纯零点表恰为所有版本交集：
   `exists_variant_pureMark_iff_forall`（交集版本；
   本质是 `InactiveCarry.exists_noAccidental_variant`
   的 forced 表 = 交集，本文件把交集刻画显式写出）。
5. **CM T1 固定标记数 ⇒ 全族表相同**：横向轴为素数幂
   `m = q^a`、`k = r^b`（`q r p` 两两不同素数）且每版本
   真铺砌时，`ReverseT1.finiteT1_of_tiles`（CM (T1) 本体
   已证）+ 等势 + 横向表不变 ⇒ 每版本 `p` 轴标记数相同
   （`pureMarks_card_variant_eq_of_tiles`），于是全族
   `p` 轴纯零点表相同、都等于 forced 表
   （`pureMarks_variant_eq_forced_of_tiles`）。
6. **共同补集**：实际 T2 + 数字补集给全族同一补集。
   T2 本体在低阶范围的现有真证明只覆盖部分范围
   （`ReverseT2` 的 `SplittingCore/TwoPrimeT2Necessary`
   仍是显式未证签名；Li 等 arXiv:2609.14026 的反向结果
   给铺砌 ⇒ T2 的一般输入），且库内尚无
   「T1+T2 ⇒ 数字补集铺砌」桥（batch13C §2 核对）。
   故两件都列为精确显式 Prop 输入
   （`LiT2Input`、`T2DigitalComplementInput`，§5），
   条件组装 `common_complement_of_t2_digital` 真证：
   输入齐备时全族共用补集 `F (forcedMarks d X B)`。
   不写新公理，不把 Prop 当已证。

## 第 1 / 3 步的连接状态

* 第 1 步：本几何已接（零族 ⇒ 每种平移给真实小谱对、
  固定同一 `Y'`，`step1_family_of_zero_families`）。
  残余是其它被动几何从自身证据导出零族，精确 Prop
  `Step1RawPerBinInput E`（`E` 是该几何的被动切口证据
  谓词，由调用方实例化；无证据的「任意谱对」版本为假，
  不声明）。
* 第 3 步：本几何已接且强于差集阶论证——共同补集
  `T'` 的全纤维原像即原岸补集，目标相关 carry
  （`InactiveCarry.existsUnique_lift_of_common_complement`，
  本文件 `step3_lift_of_common_complement` 转述）；
  镜像同理（`both_shores_tiles_of_canonical_recursion`）。
  09:10 的差集首次分叉论证是为没有 carry 机器的几何
  准备的替代路线；那种几何的精确输入形状列为
  `Step3DifferenceLiftInput`（§6），并验证本几何实例
  满足它（`step3_input_inactive`）。主动折叠不在覆盖内。

两线复用：门槛线 `~/workspace/fuglede_lean/` 有同一
`InactiveCarry/ReverseT1/ReverseT2` 模块（v18/V19A 基线），
本文件只依赖这三者的签名，可原样移植为门槛 V19B；
三平方线先行落 `SquareBatch13E`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch13E

open Finset
open PaqBRC.InactiveCarry
open PaqBRC.ReflectTrue
open PaqBRC.PrefixRankNorm
open PaqBRC.ReverseDirection

variable {p m k B d : ℕ} [NeZero p] [NeZero m] [NeZero k]

/-! ## 1. 等势与横向纯和不变 -/

/-- 各平移版本等势：`|X'_σ| = |X|`（单射性是第 1 步输入；
真谱对 + 零族时由 `injOn_shiftedPoint` 供给）。 -/
theorem card_shiftedVariant
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (σ : ℕ → ℕ → ℕ)
    (hinj : Set.InjOn (shiftedPoint d σ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1))))) :
    (shiftedVariant d σ X).card = X.card :=
  Finset.card_image_of_injOn hinj

/-- 第一轴（横向）纯 Fourier 和：频率 `a ∈ ZMod m` 处
`Σ_z stdAddChar (z.1 * a)`。纯零点即此和为零。 -/
noncomputable def horizSum1 {m k B p : ℕ} [NeZero m]
    (Z : Finset (ZMod m × ZMod k × ZMod (p ^ B))) (a : ZMod m) : ℂ :=
  ∑ z ∈ Z, ZMod.stdAddChar (z.1 * a)

/-- 第二轴（横向）纯 Fourier 和。 -/
noncomputable def horizSum2 {m k B p : ℕ} [NeZero k]
    (Z : Finset (ZMod m × ZMod k × ZMod (p ^ B))) (a : ZMod k) : ℂ :=
  ∑ z ∈ Z, ZMod.stdAddChar (z.2.1 * a)

/-- **横向纯和不随平移改变**（第一轴，任意频率）：
平移只动第三轴（`shiftedPoint_fst`），故横向纯零点表
逐字相同。 -/
theorem horizSum1_variant
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (σ : ℕ → ℕ → ℕ)
    (hinj : Set.InjOn (shiftedPoint d σ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    (a : ZMod m) :
    horizSum1 (shiftedVariant d σ X) a
      = ∑ x ∈ X, ZMod.stdAddChar (x.1 * a) := by
  unfold horizSum1 shiftedVariant
  rw [Finset.sum_image (fun x hx x' hx' he =>
    hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx') he)]
  exact Finset.sum_congr rfl fun x _ => by rw [shiftedPoint_fst]

/-- **横向纯和不随平移改变**（第二轴，任意频率）。 -/
theorem horizSum2_variant
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (σ : ℕ → ℕ → ℕ)
    (hinj : Set.InjOn (shiftedPoint d σ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    (a : ZMod k) :
    horizSum2 (shiftedVariant d σ X) a
      = ∑ x ∈ X, ZMod.stdAddChar (x.2.1 * a) := by
  unfold horizSum2 shiftedVariant
  rw [Finset.sum_image (fun x hx x' hx' he =>
    hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx') he)]
  exact Finset.sum_congr rfl fun x _ => by rw [shiftedPoint_snd]

/-- 第一轴层级纯和：`Σ_z stdAddChar ((z.1.val : ℕ) : ZMod s)`
（`s = q^ℓ` 时即 CRT 纯零点 `PureZero · 0 ℓ` 的和）。 -/
noncomputable def horizPure1 {m k B p s : ℕ} [NeZero s]
    (Z : Finset (ZMod m × ZMod k × ZMod (p ^ B))) : ℂ :=
  ∑ z ∈ Z, ZMod.stdAddChar ((z.1.val : ℕ) : ZMod s)

/-- 第二轴层级纯和。 -/
noncomputable def horizPure2 {m k B p s : ℕ} [NeZero s]
    (Z : Finset (ZMod m × ZMod k × ZMod (p ^ B))) : ℂ :=
  ∑ z ∈ Z, ZMod.stdAddChar ((z.2.1.val : ℕ) : ZMod s)

/-- 第一轴层级纯和不随平移改变（任意层级模数 `s`）。 -/
theorem horizPure1_variant {s : ℕ} [NeZero s]
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (σ : ℕ → ℕ → ℕ)
    (hinj : Set.InjOn (shiftedPoint d σ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1))))) :
    horizPure1 (s := s) (shiftedVariant d σ X)
      = ∑ x ∈ X, ZMod.stdAddChar ((x.1.val : ℕ) : ZMod s) := by
  unfold horizPure1 shiftedVariant
  rw [Finset.sum_image (fun x hx x' hx' he =>
    hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx') he)]
  exact Finset.sum_congr rfl fun x _ => by rw [shiftedPoint_fst]

/-- 第二轴层级纯和不随平移改变。 -/
theorem horizPure2_variant {s : ℕ} [NeZero s]
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (σ : ℕ → ℕ → ℕ)
    (hinj : Set.InjOn (shiftedPoint d σ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1))))) :
    horizPure2 (s := s) (shiftedVariant d σ X)
      = ∑ x ∈ X, ZMod.stdAddChar ((x.2.1.val : ℕ) : ZMod s) := by
  unfold horizPure2 shiftedVariant
  rw [Finset.sum_image (fun x hx x' hx' he =>
    hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx') he)]
  exact Finset.sum_congr rfl fun x _ => by rw [shiftedPoint_snd]


/-! ## 2. 尾部计数 mask 与按 `L` 的分圆分离 -/

/-- 整数尾部计数 mask：原组 `(L, i)` 的高位尾部计数
多项式 `P_{L,i} = Σ_{x ∈ dataFiber d X L i} X^(x.val / p^(d+1)) ∈ ℤ[X]`。 -/
noncomputable def tailMask (d : ℕ)
    (X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) (L i : ℕ) :
    Polynomial ℤ :=
  ∑ x ∈ dataFiber d X L i, Polynomial.X ^ (x.2.2.val / p ^ (d + 1))

/-- `P_{L,i}(ζ) = bucketCoeff d X ℓ L i`，其中
`ζ = zeta (p^(ℓ-d))` 阶 `p^(ℓ-d)`：桶系数正是尾部
计数 mask 在相对分圆根处的求值。 -/
theorem tailMask_eval (ℓ : ℕ)
    (X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) (L i : ℕ) :
    Polynomial.eval₂ (Int.castRingHom ℂ) (zeta (p ^ (ℓ - d)))
        (tailMask d X L i)
      = bucketCoeff d X ℓ L i := by
  unfold tailMask bucketCoeff
  rw [show Polynomial.eval₂ (Int.castRingHom ℂ) (zeta (p ^ (ℓ - d)))
        = Polynomial.eval₂RingHom (Int.castRingHom ℂ) (zeta (p ^ (ℓ - d)))
      from rfl, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp

/-- 扭转矩展开：变体在层级 `ℓ`（`d < ℓ ≤ B`）的
`u_t = 1 + t·p^(ℓ-d)` 扭转矩按组展开为
`Σ_L ζ_{p^ℓ}^L ζ_{p^d}^(tL) · C_L`，其中
`C_L = Σ_{i<p} ζ^(σ L i) P_{L,i}(ζ)`，
`ζ = zeta (p^(ℓ-d))`。扭转固定 `ζ` 侧，只动 `L` 相位。 -/
theorem variant_twist_moment_eq (hp : p.Prime) (hd : d ≤ B)
    (σ : ℕ → ℕ → ℕ)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : Set.InjOn (shiftedPoint d σ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    {ℓ : ℕ} (hdℓ : d < ℓ) (hℓ : ℓ ≤ B) (t : ℕ) :
    (∑ z ∈ shiftedVariant d σ X,
        zeta (p ^ ℓ) ^ ((1 + t * p ^ (ℓ - d)) * z.2.2.val))
      = ∑ L ∈ Finset.range (p ^ d),
          zeta (p ^ ℓ) ^ L * zeta (p ^ d) ^ (t * L)
            * ∑ i ∈ Finset.range p,
                zeta (p ^ (ℓ - d)) ^ (σ L i) * bucketCoeff d X ℓ L i := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  have hterm : ∀ x ∈ X,
      zeta (p ^ ℓ) ^ ((1 + t * p ^ (ℓ - d))
          * (shiftedPoint d σ x).2.2.val)
        = (zeta (p ^ ℓ) ^ (low d x)
            * zeta (p ^ d) ^ (t * low d x)
            * zeta (p ^ (ℓ - d)) ^ (σ (low d x) (dig d x)))
          * zeta (p ^ (ℓ - d)) ^ (x.2.2.val / p ^ (d + 1)) := by
    intro x _
    have hmod : (1 + t * p ^ (ℓ - d)) * (shiftedPoint d σ x).2.2.val
        ≡ low d x + (t * low d x) * p ^ (ℓ - d)
            + (x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x)) * p ^ d
          [MOD p ^ ℓ] := by
      have h1 := shifted_val_modEq hd σ x hℓ
      have h2 : (1 + t * p ^ (ℓ - d)) * (shiftedPoint d σ x).2.2.val
          ≡ (1 + t * p ^ (ℓ - d))
              * (low d x
                + (x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x)) * p ^ d)
            [MOD p ^ ℓ] :=
        Nat.ModEq.mul_left _ h1
      refine h2.trans ?_
      have hexp : (1 + t * p ^ (ℓ - d))
            * (low d x
              + (x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x)) * p ^ d)
          = (low d x + (t * low d x) * p ^ (ℓ - d)
              + (x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x)) * p ^ d)
            + (t * (x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x)))
              * p ^ ℓ := by
        have hpow : p ^ (ℓ - d) * p ^ d = p ^ ℓ := by
          rw [← pow_add]; congr 1; omega
        linear_combination
          (t * (x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x))) * hpow
      rw [hexp]
      have hdvd : p ^ ℓ ∣ (t * (x.2.2.val / p ^ (d + 1)
          + σ (low d x) (dig d x))) * p ^ ℓ := dvd_mul_left _ _
      exact ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
        (by simpa using hdvd)).symm
    rw [zeta_pow_modEq (pow_ne_zero ℓ hp0) hmod]
    have hphase1 : zeta (p ^ ℓ) ^ ((t * low d x) * p ^ (ℓ - d))
        = zeta (p ^ d) ^ (t * low d x) := by
      have h := zeta_pow_mul_div (s := p ^ d) (t := p ^ (ℓ - d))
        (k := t * low d x) (pow_ne_zero _ hp0) (pow_ne_zero _ hp0)
      rwa [← pow_add, show d + (ℓ - d) = ℓ by omega] at h
    have hphase2 : zeta (p ^ ℓ)
          ^ ((x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x)) * p ^ d)
        = zeta (p ^ (ℓ - d)) ^ (σ (low d x) (dig d x))
          * zeta (p ^ (ℓ - d)) ^ (x.2.2.val / p ^ (d + 1)) := by
      have h := zeta_pow_mul_div (s := p ^ (ℓ - d)) (t := p ^ d)
        (k := x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x))
        (pow_ne_zero _ hp0) (pow_ne_zero _ hp0)
      rw [← pow_add, show ℓ - d + d = ℓ by omega] at h
      rw [h, pow_add, mul_comm]
    rw [pow_add, pow_add, hphase1, hphase2]
    ring
  show (∑ z ∈ X.image (shiftedPoint d σ), _) = _
  rw [Finset.sum_image (fun x hx x' hx' he =>
    hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx') he),
    Finset.sum_congr rfl hterm,
    sum_bin_grouping X
      (fun L i => zeta (p ^ ℓ) ^ L * zeta (p ^ d) ^ (t * L)
        * zeta (p ^ (ℓ - d)) ^ (σ L i))
      (fun x => zeta (p ^ (ℓ - d)) ^ (x.2.2.val / p ^ (d + 1)))]
  apply Finset.sum_congr rfl
  intro L _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold bucketCoeff
  ring

/-- **按真实 `L` 分离**（第 2 步分圆核心）：层级
`d < ℓ ≤ B` 处变体 `X'_σ` 有纯零点，则对每个 `L`，
`Σ_{i<p} ζ^(σ L i) · P_{L,i}(ζ) = 0`，
`ζ = zeta (p^(ℓ-d))`（阶 `p^(ℓ-d)`，即原层级
`k = ℓ - 1` 的 `p^(k-d+1)`），`P_{L,i} = tailMask`。
证明：扭转 `u_t = 1 + t·p^(ℓ-d)` 的 Galois 共轭矩仍为
零（`conj_zero`），展开后对 `t ∈ range (p^d)` 以
`ζ_{p^d}^(-tL)` 平均，相对分圆基分离出每个 `L`。 -/
theorem perL_sum_eq_zero_of_pureMark (hp : p.Prime) (hd : d ≤ B)
    (σ : ℕ → ℕ → ℕ)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : Set.InjOn (shiftedPoint d σ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    {ℓ : ℕ} (hdℓ : d < ℓ) (hℓ : ℓ ≤ B)
    (hmark : PureMark (m := m) (n := k) (r := p) (B := B)
      (shiftedVariant d σ X) ℓ)
    (L : ℕ) :
    ∑ i ∈ Finset.range p,
        zeta (p ^ (ℓ - d)) ^ (σ L i)
          * Polynomial.eval₂ (Int.castRingHom ℂ) (zeta (p ^ (ℓ - d)))
              (tailMask d X L i)
      = 0 := by
  classical
  rw [Finset.sum_congr rfl (fun i _ => by rw [tailMask_eval])]
  by_cases hL : L < p ^ d
  · have hsum0 : (∑ z ∈ shiftedVariant d σ X,
        zeta (p ^ ℓ) ^ z.2.2.val) = 0 :=
      pureMark_iff_sum_zeta.mp hmark
    have htwist0 : ∀ t : ℕ,
        (∑ L' ∈ Finset.range (p ^ d),
            zeta (p ^ ℓ) ^ L' * zeta (p ^ d) ^ (t * L')
              * ∑ i ∈ Finset.range p,
                  zeta (p ^ (ℓ - d)) ^ (σ L' i)
                    * bucketCoeff d X ℓ L' i) = 0 := by
      intro t
      rw [← variant_twist_moment_eq hp hd σ hinj hdℓ hℓ t]
      have hcop_p : Nat.Coprime (1 + t * p ^ (ℓ - d)) p := by
        apply Nat.coprime_of_mul_modEq_one 1
        rw [mul_one]
        have hdvd : p ∣ t * p ^ (ℓ - d) :=
          dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t
        exact ((Nat.modEq_iff_dvd' (Nat.le_add_right 1 _)).mpr (by
          simpa using hdvd)).symm
      have hcop : Nat.Coprime (1 + t * p ^ (ℓ - d)) (p ^ ℓ) :=
        (Nat.coprime_pow_right_iff (by omega) _ _).mpr hcop_p
      exact conj_zero (pow_pos hp.pos ℓ) (shiftedVariant d σ X)
        (fun z => z.2.2.val) (zeta_primitive (pow_ne_zero _ hp.ne_zero))
        hsum0 hcop
    have havg : (∑ t ∈ Finset.range (p ^ d),
          (zeta (p ^ d) ^ L)⁻¹ ^ t
            * ∑ L' ∈ Finset.range (p ^ d),
                zeta (p ^ ℓ) ^ L' * zeta (p ^ d) ^ (t * L')
                  * ∑ i ∈ Finset.range p,
                      zeta (p ^ (ℓ - d)) ^ (σ L' i)
                        * bucketCoeff d X ℓ L' i) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      rw [htwist0 t, mul_zero]
    have hterm : ∀ t L',
        (zeta (p ^ d) ^ L)⁻¹ ^ t
            * (zeta (p ^ ℓ) ^ L' * zeta (p ^ d) ^ (t * L')
              * ∑ i ∈ Finset.range p,
                  zeta (p ^ (ℓ - d)) ^ (σ L' i)
                    * bucketCoeff d X ℓ L' i)
          = (zeta (p ^ ℓ) ^ L'
              * ∑ i ∈ Finset.range p,
                  zeta (p ^ (ℓ - d)) ^ (σ L' i)
                    * bucketCoeff d X ℓ L' i)
            * (zeta (p ^ d) ^ L' * (zeta (p ^ d) ^ L)⁻¹) ^ t := by
      intro t L'
      rw [mul_comm t L', pow_mul]
      have h1 : ((zeta (p ^ d) ^ L)⁻¹) ^ t * (zeta (p ^ d) ^ L') ^ t
          = (zeta (p ^ d) ^ L' * (zeta (p ^ d) ^ L)⁻¹) ^ t := by
        rw [← mul_pow, mul_comm]
      linear_combination
        (zeta (p ^ ℓ) ^ L'
          * ∑ i ∈ Finset.range p,
              zeta (p ^ (ℓ - d)) ^ (σ L' i)
                * bucketCoeff d X ℓ L' i) * h1
    rw [Finset.sum_congr rfl (g := fun t =>
        ∑ L' ∈ Finset.range (p ^ d),
          (zeta (p ^ ℓ) ^ L'
            * ∑ i ∈ Finset.range p,
                zeta (p ^ (ℓ - d)) ^ (σ L' i)
                  * bucketCoeff d X ℓ L' i)
          * (zeta (p ^ d) ^ L' * (zeta (p ^ d) ^ L)⁻¹) ^ t)
      (fun t _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun L' _ => hterm t L'),
      Finset.sum_comm] at havg
    rw [Finset.sum_congr rfl (g := fun L' =>
        (zeta (p ^ ℓ) ^ L'
          * ∑ i ∈ Finset.range p,
              zeta (p ^ (ℓ - d)) ^ (σ L' i)
                * bucketCoeff d X ℓ L' i)
        * ∑ t ∈ Finset.range (p ^ d),
            (zeta (p ^ d) ^ L' * (zeta (p ^ d) ^ L)⁻¹) ^ t)
      (fun L' _ => (Finset.mul_sum (s := Finset.range (p ^ d))
        (f := fun t => (zeta (p ^ d) ^ L' * (zeta (p ^ d) ^ L)⁻¹) ^ t)
        (a := zeta (p ^ ℓ) ^ L'
          * ∑ i ∈ Finset.range p,
              zeta (p ^ (ℓ - d)) ^ (σ L' i)
                * bucketCoeff d X ℓ L' i)).symm)] at havg
    rw [Finset.sum_eq_single L (fun L' hL' hne => by
        rw [geom_sum_zeta_ratio_eq_zero (pow_ne_zero _ hp.ne_zero)
          (Finset.mem_range.mp hL') hL hne, mul_zero])
      (fun h => absurd (Finset.mem_range.mpr hL) h)] at havg
    have hgeom : (∑ t ∈ Finset.range (p ^ d),
          (zeta (p ^ d) ^ L * (zeta (p ^ d) ^ L)⁻¹) ^ t)
        = (p ^ d : ℂ) := by
      rw [mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero _))]
      simp
    rw [hgeom] at havg
    rcases mul_eq_zero.mp havg with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ (zeta_ne_zero _))
      · exact h
    · exfalso
      exact (by exact_mod_cast pow_ne_zero d hp.ne_zero :
        (p ^ d : ℂ) ≠ 0) h
  · apply Finset.sum_eq_zero
    intro i hi
    rw [bucketCoeff_eq_zero_of_not_mem_range
      (fun h => hL h.1), mul_zero]

/-! ## 3. 单项改新一位：p 种贡献互异、较低层级不受影响 -/

/-- 只改单项 `(L0, i0)` 的新一位 `c`：新平移
`σ[L0,i0 ↦ σ L0 i0 + c·p^(ℓ-1-d)]`。 -/
def updateDigit (p d : ℕ) (σ : ℕ → ℕ → ℕ) (ℓ L0 i0 c : ℕ) : ℕ → ℕ → ℕ :=
  updateShift σ L0 i0 (σ L0 i0 + c * p ^ (ℓ - 1 - d))

/-- **p 种贡献互异、至多一种抵消**：层级 `d < ℓ ≤ B`
有非零桶单项 `bucketCoeff d X ℓ L0 i0 ≠ 0` 时，
`c ∈ range p` 的 `p` 种新一位选择中至多一种使变体
在层级 `ℓ` 有纯零点（总矩两两不同：相差
`ζ_{p^ℓ}^(L0 + σ L0 i0·p^d) · (ζ_p^c - ζ_p^c') · 单项 ≠ 0`）。 -/
theorem pureMark_update_digit_unique (hp : p.Prime) (hd : d ≤ B)
    (σ : ℕ → ℕ → ℕ)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    {ℓ L0 i0 : ℕ} (hdℓ : d < ℓ) (hℓ : ℓ ≤ B)
    (hA : bucketCoeff d X ℓ L0 i0 ≠ 0)
    {c c' : ℕ} (hc : c < p) (hc' : c' < p) (hne : c ≠ c') :
    ¬ (PureMark (m := m) (n := k) (r := p) (B := B)
          (shiftedVariant d (updateDigit p d σ ℓ L0 i0 c) X) ℓ
        ∧ PureMark (m := m) (n := k) (r := p) (B := B)
          (shiftedVariant d (updateDigit p d σ ℓ L0 i0 c') X) ℓ) := by
  classical
  rintro ⟨hmark, hmark'⟩
  have hrange : L0 < p ^ d ∧ i0 < p := by
    by_contra h
    exact hA (bucketCoeff_eq_zero_of_not_mem_range h)
  obtain ⟨hL0, hi0⟩ := hrange
  have hmom : (∑ z ∈ shiftedVariant d (updateDigit p d σ ℓ L0 i0 c) X,
      zeta (p ^ ℓ) ^ z.2.2.val) = 0 :=
    pureMark_iff_sum_zeta.mp hmark
  have hmom' : (∑ z ∈ shiftedVariant d (updateDigit p d σ ℓ L0 i0 c') X,
      zeta (p ^ ℓ) ^ z.2.2.val) = 0 :=
    pureMark_iff_sum_zeta.mp hmark'
  have hdiff := variant_moment_update_sub hd
    (updateDigit p d σ ℓ L0 i0 c') hinj (le_of_lt hdℓ) hℓ hL0 hi0
    (c := σ L0 i0 + c * p ^ (ℓ - 1 - d))
  have hupd : updateShift (updateDigit p d σ ℓ L0 i0 c') L0 i0
        (σ L0 i0 + c * p ^ (ℓ - 1 - d))
      = updateDigit p d σ ℓ L0 i0 c := by
    funext L i
    by_cases h : L = L0 ∧ i = i0
    · obtain ⟨rfl, rfl⟩ := h
      simp [updateDigit, updateShift]
    · simp [updateDigit, updateShift, h]
  rw [hupd, hmom, hmom', sub_zero] at hdiff
  have hbase : updateDigit p d σ ℓ L0 i0 c' L0 i0
      = σ L0 i0 + c' * p ^ (ℓ - 1 - d) := by
    simp [updateDigit, updateShift]
  rw [hbase] at hdiff
  have hinc : ∀ e : ℕ, e * p ^ (ℓ - 1 - d) * p ^ d = e * p ^ (ℓ - 1) := by
    intro e
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  have hphase : ∀ e : ℕ,
      zeta (p ^ ℓ) ^ (L0 + (σ L0 i0 + e * p ^ (ℓ - 1 - d)) * p ^ d)
        = zeta (p ^ ℓ) ^ (L0 + σ L0 i0 * p ^ d) * zeta p ^ e := by
    intro e
    have hexp : L0 + (σ L0 i0 + e * p ^ (ℓ - 1 - d)) * p ^ d
        = (L0 + σ L0 i0 * p ^ d) + e * p ^ (ℓ - 1) := by
      rw [add_mul, ← hinc e]; ring
    have hroot : zeta (p ^ ℓ) ^ (e * p ^ (ℓ - 1)) = zeta p ^ e := by
      have h := zeta_pow_mul_div (s := p) (t := p ^ (ℓ - 1)) (k := e)
        hp.ne_zero (pow_ne_zero _ hp.ne_zero)
      rwa [show p * p ^ (ℓ - 1) = p ^ ℓ by
        rw [← pow_succ']; congr 1; omega] at h
    rw [hexp, pow_add, hroot]
  rw [hphase c, hphase c'] at hdiff
  have hfactor : zeta (p ^ ℓ) ^ (L0 + σ L0 i0 * p ^ d) * zeta p ^ c
        - zeta (p ^ ℓ) ^ (L0 + σ L0 i0 * p ^ d) * zeta p ^ c'
      = zeta (p ^ ℓ) ^ (L0 + σ L0 i0 * p ^ d) * (zeta p ^ c - zeta p ^ c') := by
    ring
  rw [hfactor] at hdiff
  rcases mul_eq_zero.mp hdiff.symm with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (pow_ne_zero _ (zeta_ne_zero _))
    · have heq : zeta p ^ c = zeta p ^ c' := sub_eq_zero.mp h
      exact hne ((zeta_primitive hp.ne_zero).pow_inj hc hc' heq)
  · exact hA h

/-- **较低层级不受影响**：改新一位（增量
`c·p^(ℓ-1-d)`，在层级 `ℓ' < ℓ` 处不可见）不改变
一切 `ℓ' ≤ B`、`ℓ' < ℓ` 的标记状态。 -/
theorem pureMark_update_digit_lower (hp : p.Prime) (hd : d ≤ B)
    (σ : ℕ → ℕ → ℕ)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    {ℓ L0 i0 c : ℕ} (hdℓ : d < ℓ)
    (hA : bucketCoeff d X ℓ L0 i0 ≠ 0)
    {ℓ' : ℕ} (hℓ'B : ℓ' ≤ B) (hℓ'ℓ : ℓ' < ℓ) :
    PureMark (m := m) (n := k) (r := p) (B := B)
        (shiftedVariant d (updateDigit p d σ ℓ L0 i0 c) X) ℓ'
      ↔ PureMark (m := m) (n := k) (r := p) (B := B)
          (shiftedVariant d σ X) ℓ' := by
  classical
  by_cases hℓ'd : ℓ' ≤ d
  · rw [pureMark_variant_of_le hd _ (hinj _) hℓ'd,
      pureMark_variant_of_le hd σ (hinj σ) hℓ'd]
  · have hrange : L0 < p ^ d ∧ i0 < p := by
      by_contra h
      exact hA (bucketCoeff_eq_zero_of_not_mem_range h)
    obtain ⟨hL0, hi0⟩ := hrange
    have hdiff := variant_moment_update_sub hd σ hinj
      (by omega : d ≤ ℓ') hℓ'B hL0 hi0
      (c := σ L0 i0 + c * p ^ (ℓ - 1 - d)) (ℓ := ℓ')
    have hphase : zeta (p ^ ℓ')
          ^ (L0 + (σ L0 i0 + c * p ^ (ℓ - 1 - d)) * p ^ d)
        = zeta (p ^ ℓ') ^ (L0 + σ L0 i0 * p ^ d) := by
      have hinc : c * p ^ (ℓ - 1 - d) * p ^ d = c * p ^ (ℓ - 1) := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
      have hexp : L0 + (σ L0 i0 + c * p ^ (ℓ - 1 - d)) * p ^ d
          = (L0 + σ L0 i0 * p ^ d) + c * p ^ (ℓ - 1) := by
        rw [add_mul, ← hinc]; ring
      rw [hexp, pow_add]
      have hone : zeta (p ^ ℓ') ^ (c * p ^ (ℓ - 1)) = 1 := by
        rw [(zeta_primitive (pow_ne_zero ℓ' hp.ne_zero)).pow_eq_one_iff_dvd]
        exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) c
      rw [hone, mul_one]
    rw [hphase, sub_self, zero_mul, sub_eq_zero] at hdiff
    show PureMark (m := m) (n := k) (r := p) (B := B)
          (shiftedVariant d (updateShift σ L0 i0
            (σ L0 i0 + c * p ^ (ℓ - 1 - d))) X) ℓ'
        ↔ PureMark (m := m) (n := k) (r := p) (B := B)
          (shiftedVariant d σ X) ℓ'
    rw [pureMark_iff_sum_zeta, pureMark_iff_sum_zeta]
    exact ⟨fun h => by rw [← hdiff]; exact h,
      fun h => by rw [hdiff]; exact h⟩

/-- **交集版本**（按 `k` 递增避开偶然零点后的真实版本）：
存在平移 `σ₀`，其纯零点表恰为所有版本的交集——
层级 `ℓ ≤ B` 在 `σ₀` 处标记 ⟺ 在每个版本处标记。
（`ℓ ≤ d` 处全版本相同；`ℓ > d` 处交集 = 桶系数全零
的 forced 层级，`exists_noAccidental_variant` 造出。） -/
theorem exists_variant_pureMark_iff_forall (hp : p.Prime) (hd : d ≤ B)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1))))) :
    ∃ σ₀ : ℕ → ℕ → ℕ, ∀ ℓ ≤ B,
      PureMark (m := m) (n := k) (r := p) (B := B)
          (shiftedVariant d σ₀ X) ℓ
        ↔ ∀ σ : ℕ → ℕ → ℕ,
            PureMark (m := m) (n := k) (r := p) (B := B)
              (shiftedVariant d σ X) ℓ := by
  obtain ⟨σ₀, hσ₀⟩ := exists_noAccidental_variant hp hd hinj
  refine ⟨σ₀, fun ℓ hℓ => ?_⟩
  constructor
  · intro hmark σ
    rw [hσ₀ ℓ hℓ] at hmark
    rcases hmark with ⟨hℓd, hmark⟩ | ⟨hdℓ, hbucket⟩
    · exact (pureMark_variant_of_le hd σ (hinj σ) hℓd).mpr hmark
    · exact pureMark_variant_of_bucket_eq_zero hd σ (hinj σ)
        (le_of_lt hdℓ) hℓ hbucket
  · intro h
    exact h σ₀

/-! ## 4. CM T1：等势真铺砌固定每轴标记数 -/

/-- CRT 坐标 0 即第一轴。 -/
theorem equiv_zero {q r a b : ℕ} [NeZero q] [NeZero r]
    (z : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B)) :
    CRTBox.equiv q r p a b B z 0 = z.1 := rfl

/-- CRT 坐标 1 即第二轴。 -/
theorem equiv_one {q r a b : ℕ} [NeZero q] [NeZero r]
    (z : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B)) :
    CRTBox.equiv q r p a b B z 1 = z.2.1 := rfl

/-- CRT 坐标 2 即第三轴。 -/
theorem equiv_two {q r a b : ℕ} [NeZero q] [NeZero r]
    (z : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B)) :
    CRTBox.equiv q r p a b B z 2 = z.2.2 := rfl

/-- 横向第一轴纯层级表不随平移改变（CRT 形式：
`m = q^a`，轴序 `(q, r, p)`，`p` 轴第三）。 -/
theorem pureLevels_variant_fst {q r a b : ℕ} [NeZero q] [NeZero r]
    {X : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))}
    (σ σ' : ℕ → ℕ → ℕ)
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1))))) :
    pureLevels (p := q) (q := r) (r := p) (a := a) (b := b) (c := B)
        (shiftedVariant d σ X) 0
      = pureLevels (p := q) (q := r) (r := p) (a := a) (b := b) (c := B)
          (shiftedVariant d σ' X) 0 := by
  ext ℓ
  rw [ReverseT1.mem_pureLevels, ReverseT1.mem_pureLevels]
  have hsum : ∀ τ : ℕ → ℕ → ℕ,
      (∑ z ∈ shiftedVariant d τ X,
          ZMod.stdAddChar (((CRTBox.equiv q r p a b B z 0).val : ℕ) :
            ZMod ((CRTBox.axes q r p 0) ^ ℓ)))
        = ∑ x ∈ X, ZMod.stdAddChar ((x.1.val : ℕ) :
            ZMod (q ^ ℓ)) := by
    intro τ
    have e := horizPure1_variant (s := q ^ ℓ) (m := q ^ a) (k := r ^ b)
      τ (hinj τ)
    rw [← e]
    apply Finset.sum_congr rfl
    intro z _
    simp only [equiv_zero, CRTBox.axes]
    rfl
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩
  · rw [CRTBox.pureZero_iff] at h3 ⊢
    rw [hsum σ'] 
    rw [hsum σ] at h3
    exact h3
  · rw [CRTBox.pureZero_iff] at h3 ⊢
    rw [hsum σ]
    rw [hsum σ'] at h3
    exact h3

/-- 横向第二轴纯层级表不随平移改变。 -/
theorem pureLevels_variant_snd {q r a b : ℕ} [NeZero q] [NeZero r]
    {X : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))}
    (σ σ' : ℕ → ℕ → ℕ)
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1))))) :
    pureLevels (p := q) (q := r) (r := p) (a := a) (b := b) (c := B)
        (shiftedVariant d σ X) 1
      = pureLevels (p := q) (q := r) (r := p) (a := a) (b := b) (c := B)
          (shiftedVariant d σ' X) 1 := by
  ext ℓ
  rw [ReverseT1.mem_pureLevels, ReverseT1.mem_pureLevels]
  have hsum : ∀ τ : ℕ → ℕ → ℕ,
      (∑ z ∈ shiftedVariant d τ X,
          ZMod.stdAddChar (((CRTBox.equiv q r p a b B z 1).val : ℕ) :
            ZMod ((CRTBox.axes q r p 1) ^ ℓ)))
        = ∑ x ∈ X, ZMod.stdAddChar ((x.2.1.val : ℕ) :
            ZMod (r ^ ℓ)) := by
    intro τ
    have e := horizPure2_variant (s := r ^ ℓ) (m := q ^ a) (k := r ^ b)
      τ (hinj τ)
    rw [← e]
    apply Finset.sum_congr rfl
    intro z _
    simp only [equiv_one, CRTBox.axes]
    rfl
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩
  · rw [CRTBox.pureZero_iff] at h3 ⊢
    rw [hsum σ'] 
    rw [hsum σ] at h3
    exact h3
  · rw [CRTBox.pureZero_iff] at h3 ⊢
    rw [hsum σ]
    rw [hsum σ'] at h3
    exact h3

/-- `p` 轴纯层级数即 `pureMarks · B` 的基数。 -/
theorem pureLevels_variant_thd_card {q r a b : ℕ} [NeZero q] [NeZero r]
    (Z : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B))) :
    (pureLevels (p := q) (q := r) (r := p) (a := a) (b := b) (c := B)
        Z 2).card
      = (pureMarks Z B).card := by
  congr 1
  ext ℓ
  rw [ReverseT1.mem_pureLevels, mem_pureMarks]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, by simpa [CRTBox.axes] using h2⟩, ?_⟩
    rw [CRTBox.pureZero_iff] at h3
    unfold PureMark
    rw [← h3]
    apply Finset.sum_congr rfl
    intro z _
    simp only [equiv_two, CRTBox.axes]
    rfl
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, by simpa [CRTBox.axes] using h2, ?_⟩
    rw [CRTBox.pureZero_iff]
    unfold PureMark at h3
    rw [← h3]
    apply Finset.sum_congr rfl
    intro z _
    simp only [equiv_two, CRTBox.axes]
    rfl

/-- **CM T1 固定 `p` 轴标记数**：横向素数幂轴
`q^a × r^b`（`q r p` 两两不同素数），每版本等势
（单射性）且真铺砌，则每版本的 `p` 轴纯标记数相同。
用已证的 `ReverseT1.finiteT1_of_tiles`（CM (T1) 本体），
横向标记数由 §1 不变，消去后 `p^f` 相同 ⇒ `f` 相同。 -/
theorem pureMarks_card_variant_eq_of_tiles {q r a b : ℕ}
    [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hp : p.Prime)
    (hqr : q ≠ r) (hqp : q ≠ p) (hrp : r ≠ p)
    {X : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))))
    (htiles : ∀ σ : ℕ → ℕ → ℕ,
      CRTBox.Tiles (p := q) (q := r) (r := p) (A := a) (B := b) (C := B)
        (shiftedVariant d σ X))
    (σ σ' : ℕ → ℕ → ℕ) :
    (pureMarks (shiftedVariant d σ X) B).card
      = (pureMarks (shiftedVariant d σ' X) B).card := by
  have hT1 : ∀ τ : ℕ → ℕ → ℕ,
      (shiftedVariant d τ X).card
        = q ^ (pureLevels (p := q) (q := r) (r := p)
              (a := a) (b := b) (c := B) (shiftedVariant d τ X) 0).card
          * r ^ (pureLevels (p := q) (q := r) (r := p)
              (a := a) (b := b) (c := B) (shiftedVariant d τ X) 1).card
          * p ^ (pureMarks (shiftedVariant d τ X) B).card := by
    intro τ
    have h := ReverseT1.finiteT1_of_tiles (p := q) (q := r) (r := p)
      (a := a) (b := b) (c := B) hq hr hp hqr hqp hrp (htiles τ)
    unfold FiniteT1 at h
    rw [Fin.prod_univ_three] at h
    simp only [CRTBox.axes, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h
    rwa [pureLevels_variant_thd_card] at h
  have hcard : (shiftedVariant d σ X).card
      = (shiftedVariant d σ' X).card := by
    rw [card_shiftedVariant σ (hinj σ), card_shiftedVariant σ' (hinj σ')]
  rw [hT1 σ, hT1 σ',
    pureLevels_variant_fst σ σ' hinj,
    pureLevels_variant_snd σ σ' hinj] at hcard
  have hpos : 0 < q ^ (pureLevels (p := q) (q := r) (r := p)
        (a := a) (b := b) (c := B) (shiftedVariant d σ' X) 0).card
      * r ^ (pureLevels (p := q) (q := r) (r := p)
        (a := a) (b := b) (c := B) (shiftedVariant d σ' X) 1).card :=
    Nat.mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _)
  have hpow : p ^ (pureMarks (shiftedVariant d σ X) B).card
      = p ^ (pureMarks (shiftedVariant d σ' X) B).card :=
    Nat.mul_left_cancel hpos hcard
  exact Nat.pow_right_injective hp.two_le hpow

/-- **全族 `p` 轴纯零点表相同**：T1 预算（上条）+
交集版本 ⇒ 每版本表都等于 forced 表。 -/
theorem pureMarks_variant_eq_forced_of_tiles {q r a b : ℕ}
    [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hp : p.Prime)
    (hqr : q ≠ r) (hqp : q ≠ p) (hrp : r ≠ p) (hd : d ≤ B)
    {X : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))))
    (htiles : ∀ σ : ℕ → ℕ → ℕ,
      CRTBox.Tiles (p := q) (q := r) (r := p) (A := a) (B := b) (C := B)
        (shiftedVariant d σ X))
    (σ : ℕ → ℕ → ℕ) :
    pureMarks (shiftedVariant d σ X) B = forcedMarks d X B :=
  pureMarks_variant_eq_forced hp hd hinj
    (fun τ => pureMarks_card_variant_eq_of_tiles hq hr hp hqr hqp hrp
      hinj htiles τ σ) σ

/-! ## 5. 实际 T2 + 数字补集 ⇒ 全族同一补集（显式输入） -/

/-- **未证输入（Li 等反向，arXiv:2609.14026）**：低阶
三轴群中铺砌 ⇒ 修正版 (T2)。精确形状：对本被动族的
每个版本，真铺砌推出 `ReverseT2.FiniteT2'`。低阶范围
现有真证明（`ReverseT2` 的门槛/`SplittingCore` 路线）
只覆盖部分参数范围；一般情形以此 Prop 为输入，
由调用方按其实际参数范围实例化（Li 等的结论范围或
库内已证子范围），**本文件不证明它**。 -/
def LiT2Input {q r a b : ℕ} [NeZero q] [NeZero r]
    (d : ℕ) (X : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))) :
    Prop :=
  ∀ σ : ℕ → ℕ → ℕ,
    CRTBox.Tiles (p := q) (q := r) (r := p) (A := a) (B := b) (C := B)
        (shiftedVariant d σ X)
      → ReverseT2.FiniteT2' (p := q) (q := r) (r := p)
          (a := a) (b := b) (c := B) (shiftedVariant d σ X)

/-- **未证输入（CM T1+T2 ⇒ 数字补集桥）**：给定数字
补集函数 `F`（只依赖 `p` 轴纯标记表；横向表全族相同
已由 §1/§4 保证，吸收进 `F`），每个满足 (T2) 的版本
都以 `F (pureMarks · B)` 为补集真铺砌。库内尚无此桥
（batch13C §2：`Support` 形引擎需要额外 Support 证据，
谱对 + 同谱本身不给）；**本文件不证明它**，只作显式
Prop 输入。 -/
def T2DigitalComplementInput {q r a b : ℕ} [NeZero q] [NeZero r]
    (d : ℕ) (X : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1))))
    (F : Finset ℕ → Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B))) :
    Prop :=
  ∀ σ : ℕ → ℕ → ℕ,
    ReverseT2.FiniteT2' (p := q) (q := r) (r := p)
        (a := a) (b := b) (c := B) (shiftedVariant d σ X)
      → ∀ z : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B),
          ∃! w : shiftedVariant d σ X × F (pureMarks (shiftedVariant d σ X) B),
            w.1.val + w.2.val = z

/-- **共同补集组装**（条件真证）：每版本真铺砌
（给 T1 预算）+ `LiT2Input`（实际 T2）+
`T2DigitalComplementInput`（数字补集）⇒ 全族共用同一
补集 `F (forcedMarks d X B)`。T1 固定标记数使各版本
标记表相同（§4），故数字补集自动共同；不假设补集
平移不变。 -/
theorem common_complement_of_t2_digital {q r a b : ℕ}
    [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hp : p.Prime)
    (hqr : q ≠ r) (hqp : q ≠ p) (hrp : r ≠ p) (hd : d ≤ B)
    {X : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))))
    (htiles : ∀ σ : ℕ → ℕ → ℕ,
      CRTBox.Tiles (p := q) (q := r) (r := p) (A := a) (B := b) (C := B)
        (shiftedVariant d σ X))
    (F : Finset ℕ → Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B)))
    (hLi : LiT2Input (p := p) (B := B) d X)
    (hDig : T2DigitalComplementInput (p := p) (B := B) d X F) :
    ∀ σ : ℕ → ℕ → ℕ,
      ∀ z : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B),
        ∃! w : shiftedVariant d σ X × F (forcedMarks d X B),
          w.1.val + w.2.val = z :=
  exists_common_complement hp hd hinj
    (fun τ => pureMarks_card_variant_eq_of_tiles hq hr hp hqr hqp hrp
      hinj htiles τ (fun _ _ => 0))
    F (fun σ => hDig σ (hLi σ (htiles σ)))

/-! ## 6. 第 1 / 3 步：已接部分与精确残余 Prop -/

/-- **第 1 步（本几何已接）**：真谱对 + 两条零族
（raw-per-bin 消去的输出）⇒ 每种平移给真实小谱对
`(X'_σ, Y')`，固定同一实际 `Y' = Y.image (deleteAxis (B-d))`，
两岸等势保留。不是加权 Gram。 -/
theorem step1_family_of_zero_families (hd : d ≤ B)
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hs : IsSpectralPair X Y)
    (hA : RowZeroFamily d X Y) (hB : ColZeroFamily d X Y)
    (σ : ℕ → ℕ → ℕ) :
    IsSpectralPair (shiftedVariant d σ X)
        (Y.image (ReflectDigit.deleteAxis (B - d)))
      ∧ (shiftedVariant d σ X).card = X.card
      ∧ (Y.image (ReflectDigit.deleteAxis (B - d))).card = Y.card :=
  let h := shifted_spectral_pair_of_zero_families hd hs hA hB σ
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **未证输入（第 1 步残余，其它被动几何）**：证据
谓词 `E`（该几何的真实被动切口证据，由调用方给出
具体定义，如 missing 的缺失低标签、period 的层结构）
加上真谱对，推出本模块消费的两条零族。无证据版本
（任意同谱族 / 主动折叠）不在声明内。**本文件不
证明它**；本几何的 `E := fun X Y => RowZeroFamily d X Y
∧ ColZeroFamily d X Y` 实例平凡成立。 -/
def Step1RawPerBinInput
    (E : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))
      → Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))) → Prop)
    (d : ℕ) : Prop :=
  ∀ X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))),
    IsSpectralPair X Y → E X Y
      → RowZeroFamily d X Y ∧ ColZeroFamily d X Y

/-- 第 1 步残余输入齐备时，平移族是真实小谱对族。 -/
theorem step1_family_of_input (hd : d ≤ B)
    {E : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))
      → Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))) → Prop}
    (hE : Step1RawPerBinInput (p := p) (m := m) (k := k) (B := B) E d)
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hs : IsSpectralPair X Y) (hEXY : E X Y) (σ : ℕ → ℕ → ℕ) :
    IsSpectralPair (shiftedVariant d σ X)
        (Y.image (ReflectDigit.deleteAxis (B - d)))
      ∧ (shiftedVariant d σ X).card = X.card
      ∧ (Y.image (ReflectDigit.deleteAxis (B - d))).card = Y.card :=
  step1_family_of_zero_families hd hs (hE X Y hs hEXY).1
    (hE X Y hs hEXY).2 σ

/-- **第 3 步（本几何已接）**：共同补集 `T'` 回提为
原岸补集（全纤维原像），目标相关 carry 选平移；
等势收尾在唯一表示里。镜像（对岸）由
`both_shores_tiles_of_canonical_recursion` 同理，
经原真 Fourier 酉矩阵共轭即零族镜像
`rowZeroFamily_mirror`。 -/
theorem step3_lift_of_common_complement (hd : d ≤ B)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    {T' : Finset (ZMod m × ZMod k × ZMod (p ^ B))}
    (hinj : ∀ σ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d σ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    (hcommon : ∀ σ : ℕ → ℕ → ℕ,
      ∀ z' : ZMod m × ZMod k × ZMod (p ^ B),
        ∃! w : shiftedVariant d σ X × T', w.1.val + w.2.val = z') :
    ∀ z : ZMod m × ZMod k × ZMod (p ^ (B + 1)),
      ∃! w : X × {t : ZMod m × ZMod k × ZMod (p ^ (B + 1)) //
          ReflectDigit.deleteAxis d t ∈ T'},
        w.1.val + w.2.val = z :=
  existsUnique_lift_of_common_complement hd hinj hcommon

/-- **第 3 步输入形状（无 carry 机器的几何）**：删位
映射 `del` 与平移点映射 `pt` 给定，共同补集对全族
成立 ⇒ 回提补集（`del` 全纤维原像）铺砌原岸。
09:10 的差集首次分叉 + 差集阶不交论证正是要证这种
几何的此 Prop；**一般情形本文件不证明**，但本几何
实例由 carry 机器满足（下条）。 -/
def Step3DifferenceLiftInput {G G' : Type*} [AddCommGroup G]
    [AddCommGroup G'] [DecidableEq G'] (del : G → G') (pt : (ℕ → ℕ → ℕ) → G → G') :
    Prop :=
  ∀ (X : Finset G) (T' : Finset G'),
    (∀ σ : ℕ → ℕ → ℕ, Set.InjOn (pt σ) (↑X : Set G))
      → (∀ σ : ℕ → ℕ → ℕ, ∀ z' : G',
          ∃! w : X.image (pt σ) × T', w.1.val + w.2.val = z')
      → ∀ z : G, ∃! w : X × {t : G // del t ∈ T'},
          w.1.val + w.2.val = z

/-- 本几何满足第 3 步输入形状（carry 回提）。 -/
theorem step3_input_inactive (hd : d ≤ B) :
    Step3DifferenceLiftInput
      (ReflectDigit.deleteAxis (p := p) (m := m) (k := k) (B := B) d)
      (shiftedPoint (p := p) (m := m) (k := k) (B := B) d) :=
  fun _X _T' hinj hcommon =>
    existsUnique_lift_of_common_complement hd hinj hcommon

/-! ## 7. 第 2 步打包入口 -/

/-- **第 2 步打包**（真被动切口输入：单射性全族；
由第 1 步 `step1_family_of_zero_families` 供给）：
等势、横向纯和不变、低层级不变、按 `L` 分圆分离、
交集版本，一次交付。T1/共同补集见 §4/§5（需横向
素数幂轴与铺砌/T2 输入）。 -/
theorem step2_package (hp : p.Prime) (hd : d ≤ B)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1))))) :
    (∀ σ : ℕ → ℕ → ℕ, (shiftedVariant d σ X).card = X.card)
      ∧ (∀ (σ : ℕ → ℕ → ℕ) (a : ZMod m),
          horizSum1 (shiftedVariant d σ X) a
            = ∑ x ∈ X, ZMod.stdAddChar (x.1 * a))
      ∧ (∀ (σ : ℕ → ℕ → ℕ) (a : ZMod k),
          horizSum2 (shiftedVariant d σ X) a
            = ∑ x ∈ X, ZMod.stdAddChar (x.2.1 * a))
      ∧ (∀ (σ : ℕ → ℕ → ℕ) (ℓ : ℕ), ℓ ≤ d →
          (PureMark (m := m) (n := k) (r := p) (B := B)
              (shiftedVariant d σ X) ℓ
            ↔ PureMark (m := m) (n := k) (r := p) (B := B + 1) X ℓ))
      ∧ (∀ (σ : ℕ → ℕ → ℕ) (ℓ : ℕ), d < ℓ → ℓ ≤ B →
          PureMark (m := m) (n := k) (r := p) (B := B)
              (shiftedVariant d σ X) ℓ
            → ∀ L : ℕ,
              ∑ i ∈ Finset.range p,
                  zeta (p ^ (ℓ - d)) ^ (σ L i)
                    * Polynomial.eval₂ (Int.castRingHom ℂ)
                        (zeta (p ^ (ℓ - d))) (tailMask d X L i)
                = 0)
      ∧ ∃ σ₀ : ℕ → ℕ → ℕ, ∀ ℓ ≤ B,
          PureMark (m := m) (n := k) (r := p) (B := B)
              (shiftedVariant d σ₀ X) ℓ
            ↔ ∀ σ : ℕ → ℕ → ℕ,
                PureMark (m := m) (n := k) (r := p) (B := B)
                  (shiftedVariant d σ X) ℓ :=
by
  have h4 : ∀ (σ : ℕ → ℕ → ℕ) (ℓ : ℕ), ℓ ≤ d →
      (PureMark (m := m) (n := k) (r := p) (B := B)
          (shiftedVariant d σ X) ℓ
        ↔ PureMark (m := m) (n := k) (r := p) (B := B + 1) X ℓ) := by
    intro σ ℓ
    exact fun hℓ => pureMark_variant_of_le hd σ (hinj σ) hℓ
  have h5 : ∀ (σ : ℕ → ℕ → ℕ) (ℓ : ℕ), d < ℓ → ℓ ≤ B →
      PureMark (m := m) (n := k) (r := p) (B := B)
          (shiftedVariant d σ X) ℓ
        → ∀ L : ℕ,
          ∑ i ∈ Finset.range p,
              zeta (p ^ (ℓ - d)) ^ (σ L i)
                * Polynomial.eval₂ (Int.castRingHom ℂ)
                    (zeta (p ^ (ℓ - d))) (tailMask d X L i)
            = 0 := by
    intro σ ℓ
    exact fun hdℓ hℓ hmark L =>
      perL_sum_eq_zero_of_pureMark hp hd σ (hinj σ) hdℓ hℓ hmark L
  exact ⟨fun σ => card_shiftedVariant σ (hinj σ),
    fun σ a => horizSum1_variant σ (hinj σ) a,
    fun σ a => horizSum2_variant σ (hinj σ) a, h4, h5,
    exists_variant_pureMark_iff_forall hp hd hinj⟩

/-! ## 8. 真非空测试（真经新入口，含 2 优先） -/

/-- 全群版本以单点 `{0}` 为补集唯一铺砌（测试辅助）。 -/
theorem existsUnique_univ_singleton_zero {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype G]
    {Z : Finset G} (hZ : Z = Finset.univ) (z : G) :
    ∃! w : Z × ({0} : Finset G), w.1.val + w.2.val = z := by
  refine ⟨(⟨z, by rw [hZ]; exact Finset.mem_univ z⟩,
    ⟨0, Finset.mem_singleton_self 0⟩), by simp, ?_⟩
  rintro ⟨⟨x, hx⟩, ⟨t, ht⟩⟩ hw
  rw [Finset.mem_singleton] at ht
  subst ht
  simp only [add_zero] at hw
  subst hw
  rfl

theorem zeta_two : zeta 2 = -1 := by
  unfold zeta
  have h : (2 * Real.pi * Complex.I / (2 : ℕ)) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

theorem stdAddChar_one_zmod_two :
    ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have h : (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) := by norm_num
  rw [h, stdChar_natCast, pow_one, zeta_two]

/-- 测试一（`p = 2`）：`X = {(0,0,0), (0,0,1)}`，
横向 `3^0 × 5^0`，`p` 轴 `2^(1+1)`，删位 `d = 1 = B`。
版本恒为小群全集。 -/
def testX2 : Finset (ZMod (3 ^ 0) × ZMod (5 ^ 0) × ZMod (2 ^ (1 + 1))) :=
  {(0, 0, 0), (0, 0, 1)}

theorem testX2_card : testX2.card = 2 := by decide

theorem testX2_nonempty : testX2.Nonempty := by
  exact ⟨(0, 0, 0), by decide⟩

theorem testX2_shifted_third_zero (σ : ℕ → ℕ → ℕ) :
    (shiftedPoint (p := 2) (m := 3 ^ 0) (k := 5 ^ 0) (B := 1) 1 σ
      (0, 0, 0)).2.2 = 0 := by
  have hcast : ∀ n : ℕ, ((n * 2 ^ 1 : ℕ) : ZMod (2 ^ 1)) = 0 := by
    intro n
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left _ _)
  show ReflectDigit.deleteDigit 1 (0 : ZMod (2 ^ (1 + 1)))
      + ((σ (low 1 (0, 0, 0)) (dig 1 (0, 0, 0)) * 2 ^ 1 : ℕ) :
          ZMod (2 ^ 1)) = 0
  have hlow : low (p := 2) (m := 3 ^ 0) (k := 5 ^ 0) (B := 1) 1
      (0, 0, 0) = 0 := by decide
  have hdig : dig (p := 2) (m := 3 ^ 0) (k := 5 ^ 0) (B := 1) 1
      (0, 0, 0) = 0 := by decide
  rw [hlow, hdig, hcast]
  decide

theorem testX2_shifted_third_one (σ : ℕ → ℕ → ℕ) :
    (shiftedPoint (p := 2) (m := 3 ^ 0) (k := 5 ^ 0) (B := 1) 1 σ
      (0, 0, 1)).2.2 = 1 := by
  have hcast : ∀ n : ℕ, ((n * 2 ^ 1 : ℕ) : ZMod (2 ^ 1)) = 0 := by
    intro n
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left _ _)
  show ReflectDigit.deleteDigit 1 (1 : ZMod (2 ^ (1 + 1)))
      + ((σ (low 1 (0, 0, 1)) (dig 1 (0, 0, 1)) * 2 ^ 1 : ℕ) :
          ZMod (2 ^ 1)) = 1
  have hlow : low (p := 2) (m := 3 ^ 0) (k := 5 ^ 0) (B := 1) 1
      (0, 0, 1) = 1 := by decide
  have hdig : dig (p := 2) (m := 3 ^ 0) (k := 5 ^ 0) (B := 1) 1
      (0, 0, 1) = 0 := by decide
  rw [hlow, hdig, hcast]
  decide

theorem testX2_inj : ∀ σ : ℕ → ℕ → ℕ,
    Set.InjOn (shiftedPoint (p := 2) (m := 3 ^ 0) (k := 5 ^ 0) (B := 1) 1 σ)
      (↑testX2 : Set (ZMod (3 ^ 0) × ZMod (5 ^ 0) × ZMod (2 ^ (1 + 1)))) := by
  intro σ x hx y hy heq
  simp only [testX2, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exfalso
    have h3 := congrArg (fun z : ZMod (3 ^ 0) × ZMod (5 ^ 0) × ZMod (2 ^ 1) =>
      z.2.2) heq
    rw [testX2_shifted_third_zero, testX2_shifted_third_one] at h3
    exact absurd h3 (by decide)
  · exfalso
    have h3 := congrArg (fun z : ZMod (3 ^ 0) × ZMod (5 ^ 0) × ZMod (2 ^ 1) =>
      z.2.2) heq
    rw [testX2_shifted_third_one, testX2_shifted_third_zero] at h3
    exact absurd h3 (by decide)
  · rfl

theorem testX2_variant_univ (σ : ℕ → ℕ → ℕ) :
    shiftedVariant (p := 2) (m := 3 ^ 0) (k := 5 ^ 0) (B := 1) 1 σ testX2
      = Finset.univ := by
  apply Finset.eq_univ_of_card
  have hcard := (step2_package (p := 2) (m := 3 ^ 0) (k := 5 ^ 0)
    (B := 1) (d := 1) Nat.prime_two le_rfl testX2_inj).1 σ
  rw [testX2_card] at hcard
  rw [hcard]
  decide

theorem testX2_tiles (σ : ℕ → ℕ → ℕ) :
    CRTBox.Tiles (p := 3) (q := 5) (r := 2) (A := 0) (B := 0) (C := 1)
      (shiftedVariant (p := 2) (m := 3 ^ 0) (k := 5 ^ 0) (B := 1) 1 σ
        testX2) :=
  ⟨↑({0} : Finset (ZMod (3 ^ 0) × ZMod (5 ^ 0) × ZMod (2 ^ 1))),
    fun z => existsUnique_univ_singleton_zero (testX2_variant_univ σ) z⟩

/-- 测试一的 Li T2 输入在本实例真证：版本是全集，
(T2) 只需层级 `γ = 1` 处混合频率消失。 -/
theorem testX2_liT2 :
    LiT2Input (p := 2) (B := 1) (q := 3) (r := 5) (a := 0) (b := 0) 1
      testX2 := by
  intro σ _ α β γ hα hβ hγ _ _ _ hpos y _ _ hy3
  have hγ1 : γ = 1 := by omega
  subst hγ1
  have hy : y.2.2 = 1 := by
    have hmem : y.2.2 ∈ (Finset.univ : Finset (ZMod (2 ^ 1))) :=
      Finset.mem_univ _
    have huniv : (Finset.univ : Finset (ZMod (2 ^ 1))) = {0, 1} := by
      decide
    rw [huniv] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exfalso
      rw [h, addOrderOf_zero] at hy3
      norm_num at hy3
    · exact h
  unfold fourier
  rw [testX2_variant_univ σ]
  have huniv : (Finset.univ :
        Finset (ZMod (3 ^ 0) × ZMod (5 ^ 0) × ZMod (2 ^ 1)))
      = {(0, 0, 0), (0, 0, 1)} := by decide
  rw [huniv]
  simp only [Finset.sum_insert (by decide :
      ((0, 0, 0) : ZMod (3 ^ 0) × ZMod (5 ^ 0) × ZMod (2 ^ 1))
        ∉ ({(0, 0, 1)} : Finset (ZMod (3 ^ 0) × ZMod (5 ^ 0) × ZMod (2 ^ 1)))),
    Finset.sum_singleton]
  have hterm : ∀ c : ZMod (2 ^ 1),
      productChar ((0, 0, c) : ZMod (3 ^ 0) × ZMod (5 ^ 0) × ZMod (2 ^ 1)) y
        = ZMod.stdAddChar (c * y.2.2) := by
    intro c
    simp [productChar]
  rw [hterm 0, hterm 1, hy]
  simp only [zero_mul, one_mul, AddChar.map_zero_eq_one]
  have h1 : ZMod.stdAddChar (1 : ZMod (2 ^ 1)) = -1 := by
    simpa using stdAddChar_one_zmod_two
  rw [h1]
  norm_num

/-- 测试一（`p = 2`，真经新入口）：第 2 步打包 +
T1 标记数/表相同 + §5 共同补集组装（两输入在本
实例真证），结论非空：`|X| = 2`，全族共用补集 `{0}`。 -/
theorem test_p2 :
    testX2.Nonempty ∧ testX2.card = 2
      ∧ (∀ σ σ' : ℕ → ℕ → ℕ,
          (pureMarks (shiftedVariant (p := 2) (m := 3 ^ 0) (k := 5 ^ 0)
              (B := 1) 1 σ testX2) 1).card
            = (pureMarks (shiftedVariant (p := 2) (m := 3 ^ 0) (k := 5 ^ 0)
              (B := 1) 1 σ' testX2) 1).card)
      ∧ (∀ σ : ℕ → ℕ → ℕ,
          pureMarks (shiftedVariant (p := 2) (m := 3 ^ 0) (k := 5 ^ 0)
              (B := 1) 1 σ testX2) 1
            = forcedMarks (p := 2) (m := 3 ^ 0) (k := 5 ^ 0) 1 testX2 1)
      ∧ ∀ (σ : ℕ → ℕ → ℕ)
          (z : ZMod (3 ^ 0) × ZMod (5 ^ 0) × ZMod (2 ^ 1)),
          ∃! w : shiftedVariant (p := 2) (m := 3 ^ 0) (k := 5 ^ 0)
              (B := 1) 1 σ testX2 × ({0} :
                Finset (ZMod (3 ^ 0) × ZMod (5 ^ 0) × ZMod (2 ^ 1))),
            w.1.val + w.2.val = z := by
  refine ⟨testX2_nonempty, testX2_card, ?_, ?_, ?_⟩
  · intro σ σ'
    exact pureMarks_card_variant_eq_of_tiles (q := 3) (r := 5)
      (a := 0) (b := 0) (p := 2) (B := 1) (d := 1)
      (by norm_num) (by norm_num) Nat.prime_two
      (by norm_num) (by norm_num) (by norm_num)
      testX2_inj testX2_tiles σ σ'
  · intro σ
    exact pureMarks_variant_eq_forced_of_tiles (q := 3) (r := 5)
      (a := 0) (b := 0) (p := 2) (B := 1) (d := 1)
      (by norm_num) (by norm_num) Nat.prime_two
      (by norm_num) (by norm_num) (by norm_num) le_rfl
      testX2_inj testX2_tiles σ
  · have hcommon := common_complement_of_t2_digital (q := 3) (r := 5)
      (a := 0) (b := 0) (p := 2) (B := 1) (d := 1)
      (by norm_num) (by norm_num) Nat.prime_two
      (by norm_num) (by norm_num) (by norm_num) le_rfl
      testX2_inj testX2_tiles (fun _ => {0}) testX2_liT2
      (fun σ _ z => existsUnique_univ_singleton_zero
        (testX2_variant_univ σ) z)
    exact hcommon

/-- 测试二（`p = 3`）：`InactiveCarry.exampleX = {0,3,6}`，
删位 `d = 0`，真谱对 + 零族（第 1 步已接），横向
`5^0 × 7^0`。版本恒为小群全集，层级 `ℓ = 1 > d`
纯零点按 `L` 分离真调用。 -/
theorem test_p3 :
    exampleX.Nonempty
      ∧ (∀ σ : ℕ → ℕ → ℕ,
          IsSpectralPair
            (shiftedVariant (p := 3) (m := 1) (k := 1) (B := 1) 0 σ exampleX)
            (exampleY.image
              (ReflectDigit.deleteAxis (p := 3) (m := 1) (k := 1) (B := 1)
                (1 - 0))))
      ∧ (∀ σ : ℕ → ℕ → ℕ,
          pureMarks (shiftedVariant (p := 3) (m := 1) (k := 1) (B := 1)
              0 σ exampleX) 1
            = forcedMarks (p := 3) (m := 1) (k := 1) (B := 1) 0 exampleX 1)
      ∧ ∀ σ : ℕ → ℕ → ℕ,
          ∑ i ∈ Finset.range 3,
              zeta (3 ^ (1 - 0)) ^ (σ 0 i)
                * Polynomial.eval₂ (Int.castRingHom ℂ) (zeta (3 ^ (1 - 0)))
                    (tailMask (p := 3) (m := 1) (k := 1) (B := 1)
                      0 exampleX 0 i)
            = 0 := by
  have hinj : ∀ τ : ℕ → ℕ → ℕ,
      Set.InjOn (shiftedPoint (p := 3) (m := 1) (k := 1) (B := 1) 0 τ)
        (↑exampleX : Set (ZMod 1 × ZMod 1 × ZMod (3 ^ (1 + 1)))) :=
    fun τ => injOn_shiftedPoint (by norm_num) example_spectral_pair
      example_rowZeroFamily τ
  have huniv : ∀ σ : ℕ → ℕ → ℕ,
      shiftedVariant (p := 3) (m := 1) (k := 1) (B := 1) 0 σ exampleX
        = Finset.univ := by
    intro σ
    apply Finset.eq_univ_of_card
    have hcard := (step2_package (p := 3) (m := 1) (k := 1) (B := 1)
      (d := 0) (by norm_num) (by norm_num) hinj).1 σ
    rw [hcard]
    decide
  have htiles : ∀ σ : ℕ → ℕ → ℕ,
      CRTBox.Tiles (p := 5) (q := 7) (r := 3) (A := 0) (B := 0) (C := 1)
        (shiftedVariant (p := 3) (m := 1) (k := 1) (B := 1) 0 σ exampleX) :=
    fun σ => ⟨↑({0} : Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 1))),
      fun z => existsUnique_univ_singleton_zero (huniv σ) z⟩
  have hmark : ∀ σ : ℕ → ℕ → ℕ,
      PureMark (m := 1) (n := 1) (r := 3) (B := 1)
        (shiftedVariant (p := 3) (m := 1) (k := 1) (B := 1) 0 σ exampleX)
        1 := by
    intro σ
    unfold PureMark
    rw [huniv σ]
    have huniv3 : (Finset.univ : Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 1)))
        = {(0, 0, 0), (0, 0, 1), (0, 0, 2)} := by decide
    rw [huniv3]
    simp only [Finset.sum_insert (by decide :
        ((0, 0, 1) : ZMod 1 × ZMod 1 × ZMod (3 ^ 1))
          ∉ ({(0, 0, 2)} : Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 1)))),
      Finset.sum_insert (by decide :
        ((0, 0, 0) : ZMod 1 × ZMod 1 × ZMod (3 ^ 1))
          ∉ ({(0, 0, 1), (0, 0, 2)} :
            Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 1)))),
      Finset.sum_singleton]
    have e : ∀ c : ℕ, ZMod.stdAddChar ((c : ℕ) : ZMod (3 ^ 1))
        = zeta 3 ^ c := by
      intro c
      simp [stdChar_natCast]
    simp only [show ((0 : ZMod (3 ^ 1)).val) = 0 from by decide,
      show ((1 : ZMod (3 ^ 1)).val) = 1 from by decide,
      show ((2 : ZMod (3 ^ 1)).val) = 2 from by decide, e]
    have hω : zeta 3 ^ 3 = 1 := (zeta_primitive (by norm_num)).pow_eq_one
    have hne : zeta 3 ≠ 1 := (zeta_primitive (by norm_num)).ne_one (by norm_num)
    have hfac : (1 + zeta 3 + zeta 3 ^ 2) * (zeta 3 - 1) = 0 := by
      linear_combination hω
    rcases mul_eq_zero.mp hfac with h | h
    · linear_combination h
    · exact absurd (sub_eq_zero.mp h) hne
  refine ⟨⟨(0, 0, 0), by decide⟩, ?_, ?_, ?_⟩
  · intro σ
    exact (step1_family_of_zero_families (p := 3) (m := 1) (k := 1)
      (B := 1) (d := 0) (by norm_num) example_spectral_pair
      example_rowZeroFamily example_colZeroFamily σ).1
  · intro σ
    exact pureMarks_variant_eq_forced_of_tiles (q := 5) (r := 7)
      (a := 0) (b := 0) (p := 3) (B := 1) (d := 0)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hinj htiles σ
  · intro σ
    exact perL_sum_eq_zero_of_pureMark (p := 3) (m := 1) (k := 1)
      (B := 1) (d := 0) (by norm_num) (by norm_num) σ (hinj σ)
      (by norm_num) le_rfl (hmark σ) 0

#check @card_shiftedVariant
#check @horizSum1_variant
#check @horizSum2_variant
#check @horizPure1_variant
#check @tailMask_eval
#check @perL_sum_eq_zero_of_pureMark
#check @pureMark_update_digit_unique
#check @pureMark_update_digit_lower
#check @exists_variant_pureMark_iff_forall
#check @pureMarks_card_variant_eq_of_tiles
#check @pureMarks_variant_eq_forced_of_tiles
#check @LiT2Input
#check @T2DigitalComplementInput
#check @common_complement_of_t2_digital
#check @step1_family_of_zero_families
#check @Step1RawPerBinInput
#check @step3_lift_of_common_complement
#check @Step3DifferenceLiftInput
#check @step3_input_inactive
#check @step2_package
#check @test_p2
#check @test_p3
#print axioms card_shiftedVariant
#print axioms horizSum1_variant
#print axioms horizPure1_variant
#print axioms tailMask_eval
#print axioms variant_twist_moment_eq
#print axioms perL_sum_eq_zero_of_pureMark
#print axioms pureMark_update_digit_unique
#print axioms pureMark_update_digit_lower
#print axioms exists_variant_pureMark_iff_forall
#print axioms pureLevels_variant_fst
#print axioms pureLevels_variant_snd
#print axioms pureMarks_card_variant_eq_of_tiles
#print axioms pureMarks_variant_eq_forced_of_tiles
#print axioms common_complement_of_t2_digital
#print axioms step1_family_of_zero_families
#print axioms step1_family_of_input
#print axioms step3_lift_of_common_complement
#print axioms step3_input_inactive
#print axioms step2_package
#print axioms test_p2
#print axioms test_p3

end PaqBRC.SquareBatch13E
