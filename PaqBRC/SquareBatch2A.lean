module

public import PaqBRC.SquareBranches
public import PaqBRC.SquareMissing
public import PaqBRC.PureListReflection

@[expose] public section

/-!
# 三平方支线第二批 A 路：214 / 215 / 216 本体块

第四批 A 路模块化迁移（2026-12-19）：由项目根目录移入 `PaqBRC/`，
经 `PaqBRC.lean` 默认导入；证明内容未改。环境恒为
`Sq p q r = ZMod (p^2) × ZMod (q^2) × ZMod (r^2)`，`p q r` 两两不同素数
（允许 2）；不添大小门槛（排序只在明说处作重标假设）、点数假设或预设纯零点。

## 本文件真证（无 sorry / admit / 占位 / 改命题）

1. **共同纯顶 `p^2 ∣ N`**（note-215 §1 / 216 §1，batch1 只有 `p ∣ N`）：
   两岸都有同一轴纯顶比较 ⇒ 该素数平方整除点数，三轴齐全；两轴共同
   ⇒ `(pq)^2 ∣ N` 等共指标整除；交叉型（共同 p、X 有 q、Y 有 r）
   ⇒ `p^2 * q * r ∣ N`（215 §2 的 `n = BCd` 整数性输入）。
   证明：纯顶 ⇒ 对面低位均匀 ⇒ 旋转到第三轴后 `PureMark 1`，
   再用已证反射界 `pureCount X 1 + pureCount Y 1 ≤ padicValNat p N`。
2. **214 缩放矩**：满阶差 ⇒ 对面每个保留立方在一切本原缩放
   `(u,v,w)`（`p∤u` 等）下顶矩为零；字面顶线/线并在一切本原缩放下
   矩零；剥离残余继承一切本原缩放矩零。这是 214 §1 平面对比恒定
   的 Fourier 形式输入。
3. **214 §2 循环模型 ⇒ 纯顶**：残余若由循环区间模型给出
   （`CyclicModel`，k 组标签三轴满射、成员 ⟺ 循环区间），则
   `k < q ⇒ PureTopQ`、`k < r ⇒ PureTopR`、`k < p ⇒ PureTopP`
   （真点在残余内、故在原岸内）。特别 k ≤ 最小素数时两大轴纯顶。
4. **215 §1 剥离二分（条件组装）**：在显式登记的分类缺口
   `CyclicClassification214` 之下，满阶差对面每个立方或全剥离为
   顶线并、或原岸有两大轴纯顶；缺一大轴纯顶 ⇒ 每立方两方向线并；
   缺两大轴纯顶 ⇒ 整顶周期 `PeriodP`（`|J| ≤ 1` 的周期出口）。
5. **216 §2 二元开关的矩与计数**：开关形（两二元平面为互补矩形）
   无纯二元顶比较；合并二元平面后的矩（缩放 `(0,v,w)`，v,w 本原）
   非零——正是 216 §2 排除开关所用的非零加权矩的未加权核心；
   固定 C 顶标签的计数在 V / Vᶜ 两侧分别为 `|U|`、`q - |U|`，
   q 奇 ⇒ 两侧不等（`k/A ≠ (A-k)/A` 的计数版）。
6. **216 §3 / 222 §2 周期折叠公共补集提回**：`PeriodP X` 且商岸
   有补集 ⇒ 原 X 有补集（顶位 0 切片）；同一补集服务一切低位片
   的重置像 ⇒ 原 Y 有补集（低位 0 插入，目标低位唯一决定源片）。
   公共补集的供给（207 典范 / 二元小包）不在此，见缺口。

## 最小卡点（显式签名，未证，不冒充闭合）

* `CyclicClassification214`：非空、无顶线、一切本原缩放矩零的
  立方残余 ⇒ 循环区间模型且 `k ≤ min p q r`（214 §1 本体：
  平面差加性 + 嵌套集链）。本文件只证其输入（缩放矩）与输出
  （模型 ⇒ 纯顶）两侧。
* `CrossedWedge215`：交叉两方向线并 + 纯顶型 ⇒ 两岸铺砌
  （215 §§2–6 楔：cap、单位锚、n=BC、图册）。本文件只给其
  整除输入 `p^2 q r ∣ N` 与线并形状的导出（条件于分类缺口）。
* 216 §2 开关的最终排除（需 215 加权折叠的单位图与相位矩）、
  §3 公共补集供给（207 / 二元单点小包 + LL）、共指标铺砌
  （207 §A）、顶层组装与 CRT 桥、反向：均不在本文件。
-/

namespace PaqBRC.SquareBatch2A

open Finset PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 缩放顶矩（214 §1 的 Fourier 输入） -/

/-- 缩放顶矩 `∑ ζ_p^{u·topP} ζ_q^{v·topQ} ζ_r^{w·topR}`。 -/
noncomputable def scaledTopMoment (S : Finset (Sq p q r)) (u v w : ℕ) : ℂ :=
  ∑ y ∈ S, (ZMod.stdAddChar (1 : ZMod p) ^ u) ^ topP y *
    (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ topQ y *
    (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR y

theorem scaledTopMoment_one_one_one (S : Finset (Sq p q r)) :
    scaledTopMoment S 1 1 1 = topMoment S := by
  unfold scaledTopMoment topMoment
  simp

theorem scaledTopMoment_union_disjoint {S T : Finset (Sq p q r)}
    (h : Disjoint S T) (u v w : ℕ) :
    scaledTopMoment (S ∪ T) u v w =
      scaledTopMoment S u v w + scaledTopMoment T u v w := by
  unfold scaledTopMoment
  rw [sum_union h]

/-- 重缩放：`∑ ζ_p^{f y} g y = 0`（g 值在与 p 互素的域中）⇒
一切 `p ∤ u` 的缩放 `∑ (ζ_p^u)^{f y} g y = 0`。按 f 分组后系数全等
（`coeff_eq_of_prime_sum`，s=1），再用本原根几何和。 -/
theorem rescale_prime {ι : Type*} {p H : ℕ} [NeZero p] [NeZero H]
    (hp : p.Prime) (hcop : Nat.Coprime p H)
    (S : Finset ι) (f : ι → ℕ) (g : ι → ℂ)
    (hf : ∀ y ∈ S, f y < p)
    (hg : ∀ y ∈ S, g y ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
    (hz : ∑ y ∈ S, (ZMod.stdAddChar (1 : ZMod p)) ^ f y * g y = 0)
    (u : ℕ) (hu : ¬ p ∣ u) :
    ∑ y ∈ S, (ZMod.stdAddChar (1 : ZMod p) ^ u) ^ f y * g y = 0 := by
  classical
  set C : ℕ → ℂ := fun i => ∑ y ∈ S.filter (fun y => f y = i), g y with hCdef
  have hgroup : ∀ ω : ℂ, ∑ y ∈ S, ω ^ f y * g y =
      ∑ i ∈ range p, ω ^ i * C i := by
    intro ω
    rw [← sum_fiberwise_of_maps_to (s := S) (t := range p) (g := f)
      (f := fun y => ω ^ f y * g y)
      (fun y hy => mem_range.mpr (hf y hy))]
    apply sum_congr rfl
    intro i _
    rw [hCdef]
    simp only
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2]
  have hCmem : ∀ i < p, C i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
    intro i _
    rw [hCdef]
    simp only
    exact sum_mem fun y hy => hg y (mem_filter.mp hy).1
  have hCeq : ∀ a < p, ∀ b < p, C a = C b := by
    intro a ha b hb
    apply coeff_eq_of_prime_sum hp hcop C hCmem 1 hp.not_dvd_one _ ha hb
    rw [← hgroup]
    simpa using hz
  rw [hgroup]
  have hC0 : ∀ i ∈ range p, C i = C 0 :=
    fun i hi => hCeq i (mem_range.mp hi) 0 hp.pos
  rw [sum_congr rfl (fun i hi => by rw [hC0 i hi] :
    ∀ i ∈ range p, (ZMod.stdAddChar (1 : ZMod p) ^ u) ^ i * C i =
      (ZMod.stdAddChar (1 : ZMod p) ^ u) ^ i * C 0), ← Finset.sum_mul]
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) ^ u) p :=
    (CoarseChar.prim p).pow_of_coprime u ((hp.coprime_iff_not_dvd.mpr hu).symm)
  rw [hprim.geom_sum_eq_zero hp.one_lt, zero_mul]

/-- **满阶差 ⇒ 对面立方一切本原缩放矩零**（214 §1 输入）。 -/
theorem scaledTopMoment_cube_eq_zero_of_fullPrim {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r)
    {u v w : ℕ} (hu : ¬ p ∣ u) (hv : ¬ q ∣ v) (hw : ¬ r ∣ w) :
    scaledTopMoment (cube Y a b c) u v w = 0 := by
  have h0 : scaledTopMoment (cube Y a b c) 1 1 1 = 0 := by
    rw [scaledTopMoment_one_one_one]
    exact topMoment_cube_eq_zero_of_fullPrim hp hq hr hpq hpr hqr hs hX ha hb hc
  -- 逐轴重缩放
  have step1 : scaledTopMoment (cube Y a b c) u 1 1 = 0 := by
    unfold scaledTopMoment at h0 ⊢
    have h := rescale_prime (H := q * r) hp
      (Nat.Coprime.mul_right ((Nat.coprime_primes hp hq).mpr hpq)
        ((Nat.coprime_primes hp hr).mpr hpr))
      (cube Y a b c) topP
      (fun y => (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ topQ y *
        (ZMod.stdAddChar (1 : ZMod r) ^ 1) ^ topR y)
      (fun y _ => topP_lt hp.pos y)
      (fun y _ => mul_mem (pow_mem (zeta_pow_mem_adjoin (dvd_mul_right q r) 1) _)
        (pow_mem (zeta_pow_mem_adjoin (dvd_mul_left r q) 1) _))
      (by rw [← h0]; exact sum_congr rfl fun y _ => by ring) u hu
    rw [← h]
    exact sum_congr rfl fun y _ => by ring
  have step2 : scaledTopMoment (cube Y a b c) u v 1 = 0 := by
    unfold scaledTopMoment at step1 ⊢
    have h := rescale_prime (H := p * r) hq
      (Nat.Coprime.mul_right ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
        ((Nat.coprime_primes hq hr).mpr hqr))
      (cube Y a b c) topQ
      (fun y => (ZMod.stdAddChar (1 : ZMod p) ^ u) ^ topP y *
        (ZMod.stdAddChar (1 : ZMod r) ^ 1) ^ topR y)
      (fun y _ => topQ_lt hq.pos y)
      (fun y _ => mul_mem (pow_mem (zeta_pow_mem_adjoin (dvd_mul_right p r) u) _)
        (pow_mem (zeta_pow_mem_adjoin (dvd_mul_left r p) 1) _))
      (by rw [← step1]; exact sum_congr rfl fun y _ => by ring) v hv
    rw [← h]
    exact sum_congr rfl fun y _ => by ring
  unfold scaledTopMoment at step2 ⊢
  have h := rescale_prime (H := p * q) hr
    (Nat.Coprime.mul_right ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
      ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)))
    (cube Y a b c) topR
    (fun y => (ZMod.stdAddChar (1 : ZMod p) ^ u) ^ topP y *
      (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ topQ y)
    (fun y _ => topR_lt hr.pos y)
    (fun y _ => mul_mem (pow_mem (zeta_pow_mem_adjoin (dvd_mul_right p q) u) _)
      (pow_mem (zeta_pow_mem_adjoin (dvd_mul_left q p) v) _))
    (by rw [← step2]; exact sum_congr rfl fun y _ => by ring) w hw
  rw [← h]
  exact sum_congr rfl fun y _ => by ring

/-- 字面顶线在一切本原缩放下矩零。 -/
theorem scaledTopMoment_lineP (hp : p.Prime) (x : Sq p q r)
    {u v w : ℕ} (hu : ¬ p ∣ u) :
    scaledTopMoment (lineP x) u v w = 0 := by
  unfold scaledTopMoment lineP
  rw [sum_image (fun i hi j hj h => by
    simp only [Finset.mem_coe, mem_range] at hi hj
    have := congrArg topP h
    rwa [topP_shiftTopP hp.pos x hi, topP_shiftTopP hp.pos x hj] at this)]
  rw [sum_congr rfl (g := fun i =>
      ((ZMod.stdAddChar (1 : ZMod q) ^ v) ^ topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x) *
        (ZMod.stdAddChar (1 : ZMod p) ^ u) ^ i)
    (fun i hi => by
      simp only [Finset.mem_coe, mem_range] at hi
      rw [topP_shiftTopP hp.pos x hi]
      show (ZMod.stdAddChar (1 : ZMod p) ^ u) ^ i *
          (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ topQ x *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x = _
      ring),
    ← Finset.mul_sum]
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) ^ u) p :=
    (CoarseChar.prim p).pow_of_coprime u ((hp.coprime_iff_not_dvd.mpr hu).symm)
  rw [hprim.geom_sum_eq_zero hp.one_lt, mul_zero]

theorem scaledTopMoment_lineQ (hq : q.Prime) (x : Sq p q r)
    {u v w : ℕ} (hv : ¬ q ∣ v) :
    scaledTopMoment (lineQ x) u v w = 0 := by
  unfold scaledTopMoment lineQ
  rw [sum_image (fun i hi j hj h => by
    simp only [Finset.mem_coe, mem_range] at hi hj
    have := congrArg topQ h
    rwa [topQ_shiftTopQ hq.pos x hi, topQ_shiftTopQ hq.pos x hj] at this)]
  rw [sum_congr rfl (g := fun j =>
      ((ZMod.stdAddChar (1 : ZMod p) ^ u) ^ topP x *
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x) *
        (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j)
    (fun j hj => by
      simp only [Finset.mem_coe, mem_range] at hj
      rw [topQ_shiftTopQ hq.pos x hj]
      show (ZMod.stdAddChar (1 : ZMod p) ^ u) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x = _
      ring),
    ← Finset.mul_sum]
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod q) ^ v) q :=
    (CoarseChar.prim q).pow_of_coprime v ((hq.coprime_iff_not_dvd.mpr hv).symm)
  rw [hprim.geom_sum_eq_zero hq.one_lt, mul_zero]

theorem scaledTopMoment_lineR (hr : r.Prime) (x : Sq p q r)
    {u v w : ℕ} (hw : ¬ r ∣ w) :
    scaledTopMoment (lineR x) u v w = 0 := by
  unfold scaledTopMoment lineR
  rw [sum_image (fun i hi j hj h => by
    simp only [Finset.mem_coe, mem_range] at hi hj
    have := congrArg topR h
    rwa [topR_shiftTopR hr.pos x hi, topR_shiftTopR hr.pos x hj] at this)]
  rw [sum_congr rfl (g := fun k =>
      ((ZMod.stdAddChar (1 : ZMod p) ^ u) ^ topP x *
        (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ topQ x) *
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ k)
    (fun k hk => by
      simp only [Finset.mem_coe, mem_range] at hk
      rw [topR_shiftTopR hr.pos x hk]
      show (ZMod.stdAddChar (1 : ZMod p) ^ u) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ topQ x *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ k = _
      ring),
    ← Finset.mul_sum]
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod r) ^ w) r :=
    (CoarseChar.prim r).pow_of_coprime w ((hr.coprime_iff_not_dvd.mpr hw).symm)
  rw [hprim.geom_sum_eq_zero hr.one_lt, mul_zero]

theorem scaledTopMoment_isTopLine (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {ℓ : Finset (Sq p q r)} (h : IsTopLine ℓ)
    {u v w : ℕ} (hu : ¬ p ∣ u) (hv : ¬ q ∣ v) (hw : ¬ r ∣ w) :
    scaledTopMoment ℓ u v w = 0 := by
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact scaledTopMoment_lineP hp x hu
  · exact scaledTopMoment_lineQ hq x hv
  · exact scaledTopMoment_lineR hr x hw

theorem scaledTopMoment_lineUnion (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {S : Finset (Sq p q r)} (h : LineUnion S)
    {u v w : ℕ} (hu : ¬ p ∣ u) (hv : ¬ q ∣ v) (hw : ¬ r ∣ w) :
    scaledTopMoment S u v w = 0 := by
  obtain ⟨lines, hline, hdisj, rfl⟩ := h
  unfold scaledTopMoment
  rw [sum_biUnion hdisj]
  apply sum_eq_zero
  intro ℓ hℓ
  exact scaledTopMoment_isTopLine hp hq hr (hline ℓ hℓ) hu hv hw

/-- 无字面顶线。 -/
def NoTopLine (R : Finset (Sq p q r)) : Prop :=
  ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R

/-- **剥离残余继承一切本原缩放矩零**（214 §1 / 215 §1 入口）：
满阶差对面立方剥离为顶线并 `L` 与无线残余 `R`，残余一切本原
缩放矩零。 -/
theorem cube_peeling_scaled_of_fullPrim {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) :
    ∃ L R : Finset (Sq p q r), L ⊆ cube Y a b c ∧ R ⊆ cube Y a b c ∧
      Disjoint L R ∧ L ∪ R = cube Y a b c ∧ LineUnion L ∧ NoTopLine R ∧
      ∀ u v w : ℕ, ¬ p ∣ u → ¬ q ∣ v → ¬ r ∣ w →
        scaledTopMoment R u v w = 0 := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hLU, hfree, -⟩ :=
    cube_peeling_of_fullPrim hp hq hr hpq hpr hqr hs hX ha hb hc
  refine ⟨L, R, hL, hR, hdisj, hunion, hLU, hfree, ?_⟩
  intro u v w hu hv hw
  have hsum := scaledTopMoment_union_disjoint hdisj u v w
  rw [hunion, scaledTopMoment_cube_eq_zero_of_fullPrim hp hq hr hpq hpr hqr
    hs hX ha hb hc hu hv hw,
    scaledTopMoment_lineUnion hp hq hr hLU hu hv hw, zero_add] at hsum
  exact hsum.symm

/-! ## 2. 共同纯顶 ⇒ 平方整除（215 §1 / 216 §1） -/

/-- 纯顶比较的单调性（残余 ⇒ 原岸）。 -/
theorem pureTopP_mono {S T : Finset (Sq p q r)} (h : S ⊆ T)
    (hS : PureTopP S) : PureTopP T := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := hS
  exact ⟨x, h hx, x', h hx', h1, h2, h3⟩

theorem pureTopQ_mono {S T : Finset (Sq p q r)} (h : S ⊆ T)
    (hS : PureTopQ S) : PureTopQ T := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, h4⟩ := hS
  exact ⟨x, h hx, x', h hx', h1, h2, h3, h4⟩

theorem pureTopR_mono {S T : Finset (Sq p q r)} (h : S ⊆ T)
    (hS : PureTopR S) : PureTopR T := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, h4⟩ := hS
  exact ⟨x, h hx, x', h hx', h1, h2, h3, h4⟩

/-- 纯顶 p 比较 ⇒ 旋转后对面 `PureMark 1`（第三轴 = p）。 -/
theorem pureMark_rotate_of_pureTopP {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hs : IsSpectralPair X Y) (h : PureTopP X) :
    PrefixRankNorm.PureMark (Y.image rotate) 1 := by
  unfold PrefixRankNorm.PureMark
  rw [sum_image (fun x _ y _ hxy => rotate_injective hxy)]
  have hsum := sum_zeta_low_eq_zero_of_uniform Y lowP hp
    (fun y _ => lowP_lt hp.pos y)
    (fun a ha b hb => lowP_card_eq_of_pureTopP hp hs h ha hb)
  rw [← hsum]
  apply sum_congr rfl
  intro y _
  have key : ∀ n : ℕ, n = p → ∀ [NeZero n],
      ZMod.stdAddChar (((rotate y).2.2.val : ℕ) : ZMod n) =
        (ZMod.stdAddChar (1 : ZMod p)) ^ lowP y := by
    intro n hn _
    subst hn
    rw [stdAddChar_natCast_pow]
    exact zeta_pow_val_eq_lowP y
  exact key _ (by simp)

theorem one_le_pureCount_of_pureMark {m n : ℕ} [NeZero m] [NeZero n]
    {Z : Finset (PrefixRankNorm.G m n p 2)}
    (h : PrefixRankNorm.PureMark Z 1) :
    1 ≤ PrefixRankNorm.pureCount Z 1 := by
  unfold PrefixRankNorm.pureCount
  apply card_pos.mpr
  exact ⟨1, PrefixRankNorm.mem_pureMarks.mpr ⟨⟨le_rfl, le_rfl⟩, h⟩⟩

/-- **共同纯顶 p 轴 ⇒ `p^2 ∣ N`**（215 §1 / 216 §1 共指标整除，
batch1 只有 `p ∣ N`）。 -/
theorem sq_dvd_card_of_common_pureTopP {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r)
    (hs : IsSpectralPair X Y) (hX : PureTopP X) (hY : PureTopP Y) :
    p ^ 2 ∣ X.card := by
  have hXne : X.Nonempty := by
    obtain ⟨x, hx, -⟩ := hX
    exact ⟨x, hx⟩
  have hcop : Nat.Coprime p (q ^ 2 * r ^ 2) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hp hq).mpr hpq).pow_right 2)
      (((Nat.coprime_primes hp hr).mpr hpr).pow_right 2)
  have h := PureListReflection.pureCount_add_le_padicValNat (m := q ^ 2)
    (n := r ^ 2) (r := p) (B := 2) hp hcop (spectralPair_rotate hs)
    (hXne.image _) (d := 1) (by norm_num)
  have hm1 : 1 ≤ PrefixRankNorm.pureCount (X.image rotate) 1 :=
    one_le_pureCount_of_pureMark (pureMark_rotate_of_pureTopP hp hs.symm hY)
  have hm2 : 1 ≤ PrefixRankNorm.pureCount (Y.image rotate) (2 - 1) :=
    one_le_pureCount_of_pureMark (pureMark_rotate_of_pureTopP hp hs hX)
  rw [card_image_of_injective _ rotate_injective] at h
  have hval : 2 ≤ padicValNat p X.card := by omega
  exact dvd_trans (pow_dvd_pow p hval) pow_padicValNat_dvd

/-- 纯顶 q 比较经 rotate 搬运为纯顶 p（轴序 q,r,p）。 -/
theorem pureTopP_image_rotate_of_pureTopQ {S : Finset (Sq p q r)}
    (h : PureTopQ S) : PureTopP (S.image rotate) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, h4⟩ := h
  refine ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩, rotate x',
    mem_image.mpr ⟨x', hx', rfl⟩, ?_, ?_, ?_⟩
  · exact Prod.ext h2 h1
  · exact h3
  · exact h4

/-- 纯顶 r 比较经 rotate2 搬运为纯顶 p（轴序 r,p,q）。 -/
theorem pureTopP_image_rotate2_of_pureTopR {S : Finset (Sq p q r)}
    (h : PureTopR S) : PureTopP (S.image rotate2) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, h4⟩ := h
  refine ⟨rotate2 x, mem_image.mpr ⟨x, hx, rfl⟩, rotate2 x',
    mem_image.mpr ⟨x', hx', rfl⟩, ?_, ?_, ?_⟩
  · exact Prod.ext h1 h2
  · exact h3
  · exact h4

/-- **共同纯顶 q 轴 ⇒ `q^2 ∣ N`**。 -/
theorem sq_dvd_card_of_common_pureTopQ {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : PureTopQ X) (hY : PureTopQ Y) :
    q ^ 2 ∣ X.card := by
  have h := sq_dvd_card_of_common_pureTopP (p := q) (q := r) (r := p)
    hq hr hp hqr (Ne.symm hpq) (spectralPair_rotate hs)
    (pureTopP_image_rotate_of_pureTopQ hX)
    (pureTopP_image_rotate_of_pureTopQ hY)
  rwa [card_image_of_injective _ rotate_injective] at h

/-- **共同纯顶 r 轴 ⇒ `r^2 ∣ N`**。 -/
theorem sq_dvd_card_of_common_pureTopR {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : PureTopR X) (hY : PureTopR Y) :
    r ^ 2 ∣ X.card := by
  have h := sq_dvd_card_of_common_pureTopP (p := r) (q := p) (r := q)
    hr hp hq (Ne.symm hpr) (Ne.symm hqr) (spectralPair_rotate2 hs)
    (pureTopP_image_rotate2_of_pureTopR hX)
    (pureTopP_image_rotate2_of_pureTopR hY)
  rwa [card_image_of_injective _ rotate2_injective] at h

/-- 两轴共同纯顶 ⇒ 共指标整除 `(p*q)^2 ∣ N`（215 §1 / 216 §1；
铺砌结论需 207 §A，不在此）。 -/
theorem sq_mul_sq_dvd_card_of_common_pureTopPQ {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hQY : PureTopQ Y) :
    (p * q) ^ 2 ∣ X.card := by
  have h1 := sq_dvd_card_of_common_pureTopP hp hq hr hpq hpr hs hPX hPY
  have h2 := sq_dvd_card_of_common_pureTopQ hp hq hr hpq hqr hs hQX hQY
  have hcop : Nat.Coprime (p ^ 2) (q ^ 2) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow 2 2
  have h := hcop.mul_dvd_of_dvd_of_dvd h1 h2
  rw [mul_pow]
  exact h

theorem sq_mul_sq_dvd_card_of_common_pureTopPR {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hRX : PureTopR X) (hRY : PureTopR Y) :
    (p * r) ^ 2 ∣ X.card := by
  have h1 := sq_dvd_card_of_common_pureTopP hp hq hr hpq hpr hs hPX hPY
  have h2 := sq_dvd_card_of_common_pureTopR hp hq hr hpr hqr hs hRX hRY
  have hcop : Nat.Coprime (p ^ 2) (r ^ 2) :=
    ((Nat.coprime_primes hp hr).mpr hpr).pow 2 2
  have h := hcop.mul_dvd_of_dvd_of_dvd h1 h2
  rw [mul_pow]
  exact h

theorem sq_mul_sq_dvd_card_of_common_pureTopQR {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hQY : PureTopQ Y)
    (hRX : PureTopR X) (hRY : PureTopR Y) :
    (q * r) ^ 2 ∣ X.card := by
  have h1 := sq_dvd_card_of_common_pureTopQ hp hq hr hpq hqr hs hQX hQY
  have h2 := sq_dvd_card_of_common_pureTopR hp hq hr hpr hqr hs hRX hRY
  have hcop : Nat.Coprime (q ^ 2) (r ^ 2) :=
    ((Nat.coprime_primes hq hr).mpr hqr).pow 2 2
  have h := hcop.mul_dvd_of_dvd_of_dvd h1 h2
  rw [mul_pow]
  exact h

/-- **交叉型整除**（215 §2：`J(X) ∋ p,q`，`J(Y) ∋ p,r`）
⇒ `p^2 * q * r ∣ N`，即 `n = N / p^2` 被 `q * r` 整除。 -/
theorem dvd_card_of_crossed_pureTop {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y) :
    p ^ 2 * q * r ∣ X.card := by
  have h1 := sq_dvd_card_of_common_pureTopP hp hq hr hpq hpr hs hPX hPY
  have h2 : q ∣ X.card := dvd_card_of_pureTopQ hq hs hQX
  have h3 : r ∣ X.card := hs.card_eq ▸ dvd_card_of_pureTopR hr hs.symm hRY
  have hcop1 : Nat.Coprime (p ^ 2) q :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
  have h12 := hcop1.mul_dvd_of_dvd_of_dvd h1 h2
  have hcop2 : Nat.Coprime (p ^ 2 * q) r :=
    Nat.Coprime.mul_left
      (((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)).pow_right 2).symm
      ((Nat.coprime_primes hq hr).mpr hqr)
  exact hcop2.mul_dvd_of_dvd_of_dvd h12 h3


/-! ## 3. 214 §2：循环区间模型 ⇒ 纯顶 -/

/-- 立方内由低位 `(a,b,c)` 与顶位 `(i,j,t)` 决定的真点。 -/
def mkTop (a b c i j t : ℕ) : Sq p q r :=
  (((a + p * i : ℕ) : ZMod (p ^ 2)), ((b + q * j : ℕ) : ZMod (q ^ 2)),
    ((c + r * t : ℕ) : ZMod (r ^ 2)))

theorem lowP_mkTop {a i : ℕ} (ha : a < p) (hi : i < p) (b c j t : ℕ) :
    lowP (mkTop (p := p) (q := q) (r := r) a b c i j t) = a := by
  unfold lowP mkTop
  simp only
  rw [val_mkCoord ha hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem topP_mkTop {a i : ℕ} (ha : a < p) (hi : i < p) (b c j t : ℕ) :
    topP (mkTop (p := p) (q := q) (r := r) a b c i j t) = i := by
  unfold topP mkTop
  simp only
  rw [val_mkCoord ha hi, Nat.add_mul_div_left _ _ (lt_of_le_of_lt (Nat.zero_le a) ha),
    Nat.div_eq_of_lt ha, zero_add]

theorem lowQ_mkTop {b j : ℕ} (hb : b < q) (hj : j < q) (a c i t : ℕ) :
    lowQ (mkTop (p := p) (q := q) (r := r) a b c i j t) = b := by
  unfold lowQ mkTop
  simp only
  rw [val_mkCoord hb hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

theorem topQ_mkTop {b j : ℕ} (hb : b < q) (hj : j < q) (a c i t : ℕ) :
    topQ (mkTop (p := p) (q := q) (r := r) a b c i j t) = j := by
  unfold topQ mkTop
  simp only
  rw [val_mkCoord hb hj, Nat.add_mul_div_left _ _ (lt_of_le_of_lt (Nat.zero_le b) hb),
    Nat.div_eq_of_lt hb, zero_add]

theorem lowR_mkTop {c t : ℕ} (hc : c < r) (ht : t < r) (a b i j : ℕ) :
    lowR (mkTop (p := p) (q := q) (r := r) a b c i j t) = c := by
  unfold lowR mkTop
  simp only
  rw [val_mkCoord hc ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem topR_mkTop {c t : ℕ} (hc : c < r) (ht : t < r) (a b i j : ℕ) :
    topR (mkTop (p := p) (q := q) (r := r) a b c i j t) = t := by
  unfold topR mkTop
  simp only
  rw [val_mkCoord hc ht, Nat.add_mul_div_left _ _ (lt_of_le_of_lt (Nat.zero_le c) hc),
    Nat.div_eq_of_lt hc, zero_add]

/-- 循环半开区间 `[x, y)`（`x = y` 时为空）含 `z`。 -/
def InCyclicInterval {k : ℕ} (x y z : Fin k) : Prop :=
  (z.val + k - x.val) % k < (y.val + k - x.val) % k

theorem inCyclicInterval_self {k : ℕ} {x y : Fin k} (h : x ≠ y) :
    InCyclicInterval x y x := by
  unfold InCyclicInterval
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le x.val) x.isLt
  have h1 : (x.val + k - x.val) % k = 0 := by
    rw [show x.val + k - x.val = k by omega, Nat.mod_self]
  rw [h1]
  apply Nat.pos_of_ne_zero
  intro h0
  have hdvd : k ∣ y.val + k - x.val := Nat.dvd_of_mod_eq_zero h0
  have hlt : y.val + k - x.val < 2 * k := by
    have := y.isLt; have := x.isLt; omega
  have hpos : 0 < y.val + k - x.val := by
    have := y.isLt; have := x.isLt; omega
  obtain ⟨m, hm⟩ := hdvd
  have hxk := x.isLt
  have hyk := y.isLt
  have hm1 : m = 1 := by
    rcases m with _ | _ | m
    · simp at hm; omega
    · rfl
    · rw [Nat.mul_succ, Nat.mul_succ] at hm; omega
  rw [hm1, mul_one] at hm
  apply h
  apply Fin.ext
  omega

/-- **循环模型**（214 §1 的结论形）：残余 `R` 在低位立方 `(a,b,c)` 内
由 k 组标签决定，三轴标签满射，成员 ⟺ `γ t ∈ [α i, β j)` 循环区间。 -/
def CyclicModel (R : Finset (Sq p q r)) (a b c : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧
    ∃ α : Fin p → Fin k, ∃ β : Fin q → Fin k, ∃ γ : Fin r → Fin k,
      Function.Surjective α ∧ Function.Surjective β ∧
        Function.Surjective γ ∧
        ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
          mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R ↔
            InCyclicInterval (α i) (β j) (γ t)

theorem exists_fin_ne {k : ℕ} (hk : 2 ≤ k) (x : Fin k) :
    ∃ y : Fin k, y ≠ x := by
  by_cases hx : x = ⟨0, by omega⟩
  · exact ⟨⟨1, by omega⟩, fun h => by
      have h1 := congrArg Fin.val h
      rw [hx] at h1
      simp at h1⟩
  · exact ⟨⟨0, by omega⟩, fun h => hx h.symm⟩

/-- 标签函数在 `k < 轴长` 时不单射（某组重复两个真顶标签）。 -/
theorem exists_ne_map_eq_of_lt {n k : ℕ} (h : k < n) (f : Fin n → Fin k) :
    ∃ x y : Fin n, x ≠ y ∧ f x = f y := by
  by_contra hcon
  push_neg at hcon
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    exact hcon x y hne hxy
  have hle := Fintype.card_le_of_injective f hinj
  simp at hle
  omega

/-- **214 §2**：循环模型 + `k < q` ⇒ 残余内真纯顶 q 比较。 -/
theorem pureTopQ_of_cyclicModel {R : Finset (Sq p q r)} {a b c k : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r) (hk : 2 ≤ k) (hkq : k < q)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hα : Function.Surjective α) (hγ : Function.Surjective γ)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R ↔
        InCyclicInterval (α i) (β j) (γ t)) :
    PureTopQ R := by
  obtain ⟨j, j', hjj, hβ⟩ := exists_ne_map_eq_of_lt hkq β
  obtain ⟨a', ha'⟩ := exists_fin_ne hk (β j)
  obtain ⟨i, hi⟩ := hα a'
  obtain ⟨t, ht⟩ := hγ a'
  have hcell : ∀ j₀ : Fin q, β j₀ = β j →
      mkTop (p := p) (q := q) (r := r) a b c i.val j₀.val t.val ∈ R := by
    intro j₀ hj₀
    rw [hmem i j₀ t, hi, ht, hj₀]
    exact inCyclicInterval_self ha'
  refine ⟨mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val, hcell j rfl,
    mkTop (p := p) (q := q) (r := r) a b c i.val j'.val t.val, hcell j' hβ.symm, rfl, rfl, ?_, ?_⟩
  · rw [lowQ_mkTop hb j.isLt, lowQ_mkTop hb j'.isLt]
  · rw [topQ_mkTop hb j.isLt, topQ_mkTop hb j'.isLt]
    exact fun h => hjj (Fin.ext h)

/-- **214 §2**：循环模型 + `k < r` ⇒ 残余内真纯顶 r 比较。 -/
theorem pureTopR_of_cyclicModel {R : Finset (Sq p q r)} {a b c k : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r) (hk : 2 ≤ k) (hkr : k < r)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R ↔
        InCyclicInterval (α i) (β j) (γ t)) :
    PureTopR R := by
  obtain ⟨t, t', htt, hγ⟩ := exists_ne_map_eq_of_lt hkr γ
  obtain ⟨b', hb'⟩ := exists_fin_ne hk (γ t)
  obtain ⟨i, hi⟩ := hα (γ t)
  obtain ⟨j, hj⟩ := hβ b'
  have hcell : ∀ t₀ : Fin r, γ t₀ = γ t →
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t₀.val ∈ R := by
    intro t₀ ht₀
    rw [hmem i j t₀, hi, hj, ht₀]
    exact inCyclicInterval_self (Ne.symm hb')
  refine ⟨mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val, hcell t rfl,
    mkTop (p := p) (q := q) (r := r) a b c i.val j.val t'.val, hcell t' hγ.symm, rfl, rfl, ?_, ?_⟩
  · rw [lowR_mkTop hc t.isLt, lowR_mkTop hc t'.isLt]
  · rw [topR_mkTop hc t.isLt, topR_mkTop hc t'.isLt]
    exact fun h => htt (Fin.ext h)

/-- **214 §2**：循环模型 + `k < p` ⇒ 残余内真纯顶 p 比较
（k ≥ 3 时三轴皆然的 p 版；k = 2 时只有大于 2 的轴）。 -/
theorem pureTopP_of_cyclicModel {R : Finset (Sq p q r)} {a b c k : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r) (hk : 2 ≤ k) (hkp : k < p)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hβ : Function.Surjective β) (hγ : Function.Surjective γ)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R ↔
        InCyclicInterval (α i) (β j) (γ t)) :
    PureTopP R := by
  obtain ⟨i, i', hii, hα⟩ := exists_ne_map_eq_of_lt hkp α
  obtain ⟨b', hb'⟩ := exists_fin_ne hk (α i)
  obtain ⟨j, hj⟩ := hβ b'
  obtain ⟨t, ht⟩ := hγ (α i)
  have hcell : ∀ i₀ : Fin p, α i₀ = α i →
      mkTop (p := p) (q := q) (r := r) a b c i₀.val j.val t.val ∈ R := by
    intro i₀ hi₀
    rw [hmem i₀ j t, hi₀, hj, ht]
    exact inCyclicInterval_self (Ne.symm hb')
  refine ⟨mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val, hcell i rfl,
    mkTop (p := p) (q := q) (r := r) a b c i'.val j.val t.val, hcell i' hα.symm, rfl, ?_, ?_⟩
  · rw [lowP_mkTop ha i.isLt, lowP_mkTop ha i'.isLt]
  · rw [topP_mkTop ha i.isLt, topP_mkTop ha i'.isLt]
    exact fun h => hii (Fin.ext h)

/-! ## 4. 分类缺口登记与 215 §1 条件组装 -/

/-- **最小卡点（214 §1 本体，未证）**：非空、无顶线、一切本原缩放
矩零的立方残余 ⇒ 循环模型且组数 `k ≤ min p q r`。
纸面证明：平面差加性（相对基）+ 嵌套集链 + 端点满射。
本文件证其输入侧（缩放矩，§1）与输出侧（模型 ⇒ 纯顶，§3）。 -/
def CyclicClassification214 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {Y R : Finset (Sq p q r)} {a b c : ℕ},
      a < p → b < q → c < r → R ⊆ cube Y a b c → R.Nonempty →
      NoTopLine R →
      (∀ u v w : ℕ, ¬ p ∣ u → ¬ q ∣ v → ¬ r ∣ w →
        scaledTopMoment R u v w = 0) →
      ∃ k : ℕ, k ≤ p ∧ k ≤ q ∧ k ≤ r ∧ 2 ≤ k ∧
        ∃ α : Fin p → Fin k, ∃ β : Fin q → Fin k, ∃ γ : Fin r → Fin k,
          Function.Surjective α ∧ Function.Surjective β ∧
            Function.Surjective γ ∧
            ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
              mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R ↔
                InCyclicInterval (α i) (β j) (γ t)

/-- 条件于分类缺口：非空无线残余 ⇒ 两大轴纯顶（p 为最小素数时，
214 §§1–2 合成）。 -/
theorem pureTopQR_of_residual_of_gap (hgap : CyclicClassification214)
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpq' : p < q) (hpr' : p < r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r)
    {R : Finset (Sq p q r)} (hR : R ⊆ cube Y a b c) (hRne : R.Nonempty)
    (hfree : NoTopLine R)
    (hmom : ∀ u v w : ℕ, ¬ p ∣ u → ¬ q ∣ v → ¬ r ∣ w →
      scaledTopMoment R u v w = 0) :
    PureTopQ Y ∧ PureTopR Y := by
  obtain ⟨k, hkp, -, -, hk2, α, β, γ, hα, hβ, hγ, hmem⟩ :=
    hgap hp hq hr hpq hpr hqr ha hb hc hR hRne hfree hmom
  have hRY : R ⊆ Y := fun y hy => (mem_filter.mp (hR hy)).1
  exact ⟨pureTopQ_mono hRY
      (pureTopQ_of_cyclicModel ha hb hc hk2 (lt_of_le_of_lt hkp hpq') hα hγ hmem),
    pureTopR_mono hRY
      (pureTopR_of_cyclicModel ha hb hc hk2 (lt_of_le_of_lt hkp hpr') hα hβ hmem)⟩

/-- **215 §1 剥离二分（条件于分类缺口）**：满阶差对面每个立方
或全剥离为顶线并，或原岸有两大轴纯顶。 -/
theorem cube_lineUnion_or_pureTopQR_of_gap (hgap : CyclicClassification214)
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpq' : p < q) (hpr' : p < r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) :
    LineUnion (cube Y a b c) ∨ (PureTopQ Y ∧ PureTopR Y) := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hLU, hfree, hmom⟩ :=
    cube_peeling_scaled_of_fullPrim hp hq hr hpq hpr hqr hs hX ha hb hc
  by_cases hRne : R.Nonempty
  · exact Or.inr (pureTopQR_of_residual_of_gap hgap hp hq hr hpq hpr hqr
      hpq' hpr' hs hX ha hb hc hR hRne hfree hmom)
  · left
    have hR0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
    have : L = cube Y a b c := by
      rw [hR0, union_empty] at hunion
      exact hunion
    rwa [this] at hLU

/-- 只用 p/q 两方向顶线的线并。 -/
def LineUnionPQ (S : Finset (Sq p q r)) : Prop :=
  ∃ lines : Finset (Finset (Sq p q r)),
    (∀ ℓ ∈ lines, (∃ x, ℓ = lineP x) ∨ (∃ x, ℓ = lineQ x)) ∧
    ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
    S = lines.biUnion id

/-- 只用 p/r 两方向顶线的线并。 -/
def LineUnionPR (S : Finset (Sq p q r)) : Prop :=
  ∃ lines : Finset (Finset (Sq p q r)),
    (∀ ℓ ∈ lines, (∃ x, ℓ = lineP x) ∨ (∃ x, ℓ = lineR x)) ∧
    ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
    S = lines.biUnion id

/-- 只用 p 方向顶线的线并。 -/
def LineUnionP (S : Finset (Sq p q r)) : Prop :=
  ∃ lines : Finset (Finset (Sq p q r)),
    (∀ ℓ ∈ lines, ∃ x, ℓ = lineP x) ∧
    ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
    S = lines.biUnion id

theorem lineUnionPQ_of_lineUnion_not_pureTopR
    {S Y : Finset (Sq p q r)} (hr : r.Prime) (hSY : S ⊆ Y)
    (h : LineUnion S) (hnot : ¬ PureTopR Y) : LineUnionPQ S := by
  obtain ⟨lines, hline, hdisj, hSeq⟩ := h
  refine ⟨lines, fun ℓ hℓ => ?_, hdisj, hSeq⟩
  rcases hline ℓ hℓ with hℓP | hℓQ | ⟨x, rfl⟩
  · exact Or.inl hℓP
  · exact Or.inr hℓQ
  · exfalso
    apply hnot
    apply pureTopR_mono hSY
    apply pureTopR_mono (S := lineR x)
    · rw [hSeq]
      exact subset_biUnion_of_mem id hℓ
    · exact ⟨shiftTopR x 0,
        mem_image.mpr ⟨0, mem_range.mpr hr.pos, rfl⟩,
        shiftTopR x 1, mem_image.mpr ⟨1, mem_range.mpr hr.one_lt, rfl⟩,
        rfl, rfl, by rw [lowR_shiftTopR hr.pos x hr.pos,
          lowR_shiftTopR hr.pos x hr.one_lt],
        by rw [topR_shiftTopR hr.pos x hr.pos,
          topR_shiftTopR hr.pos x hr.one_lt]; norm_num⟩

theorem lineUnionPR_of_lineUnion_not_pureTopQ
    {S Y : Finset (Sq p q r)} (hq : q.Prime) (hSY : S ⊆ Y)
    (h : LineUnion S) (hnot : ¬ PureTopQ Y) : LineUnionPR S := by
  obtain ⟨lines, hline, hdisj, hSeq⟩ := h
  refine ⟨lines, fun ℓ hℓ => ?_, hdisj, hSeq⟩
  rcases hline ℓ hℓ with hℓP | ⟨x, rfl⟩ | hℓR
  · exact Or.inl hℓP
  · exfalso
    apply hnot
    apply pureTopQ_mono hSY
    apply pureTopQ_mono (S := lineQ x)
    · rw [hSeq]
      exact subset_biUnion_of_mem id hℓ
    · exact ⟨shiftTopQ x 0,
        mem_image.mpr ⟨0, mem_range.mpr hq.pos, rfl⟩,
        shiftTopQ x 1, mem_image.mpr ⟨1, mem_range.mpr hq.one_lt, rfl⟩,
        rfl, rfl, by rw [lowQ_shiftTopQ hq.pos x hq.pos,
          lowQ_shiftTopQ hq.pos x hq.one_lt],
        by rw [topQ_shiftTopQ hq.pos x hq.pos,
          topQ_shiftTopQ hq.pos x hq.one_lt]; norm_num⟩
  · exact Or.inr hℓR

theorem lineUnionP_of_lineUnion_not_pureTopQR
    {S Y : Finset (Sq p q r)} (hq : q.Prime) (hr : r.Prime) (hSY : S ⊆ Y)
    (h : LineUnion S) (hnotQ : ¬ PureTopQ Y) (hnotR : ¬ PureTopR Y) :
    LineUnionP S := by
  obtain ⟨lines, hline, hdisj, hSeq⟩ := h
  refine ⟨lines, fun ℓ hℓ => ?_, hdisj, hSeq⟩
  rcases hline ℓ hℓ with hℓP | hℓQ | hℓR
  · exact hℓP
  · exfalso
    obtain ⟨x, rfl⟩ := hℓQ
    apply hnotQ
    apply pureTopQ_mono hSY
    apply pureTopQ_mono (S := lineQ x)
    · rw [hSeq]
      exact subset_biUnion_of_mem id hℓ
    · exact ⟨shiftTopQ x 0,
        mem_image.mpr ⟨0, mem_range.mpr hq.pos, rfl⟩,
        shiftTopQ x 1, mem_image.mpr ⟨1, mem_range.mpr hq.one_lt, rfl⟩,
        rfl, rfl, by rw [lowQ_shiftTopQ hq.pos x hq.pos,
          lowQ_shiftTopQ hq.pos x hq.one_lt],
        by rw [topQ_shiftTopQ hq.pos x hq.pos,
          topQ_shiftTopQ hq.pos x hq.one_lt]; norm_num⟩
  · exfalso
    obtain ⟨x, rfl⟩ := hℓR
    apply hnotR
    apply pureTopR_mono hSY
    apply pureTopR_mono (S := lineR x)
    · rw [hSeq]
      exact subset_biUnion_of_mem id hℓ
    · exact ⟨shiftTopR x 0,
        mem_image.mpr ⟨0, mem_range.mpr hr.pos, rfl⟩,
        shiftTopR x 1, mem_image.mpr ⟨1, mem_range.mpr hr.one_lt, rfl⟩,
        rfl, rfl, by rw [lowR_shiftTopR hr.pos x hr.pos,
          lowR_shiftTopR hr.pos x hr.one_lt],
        by rw [topR_shiftTopR hr.pos x hr.pos,
          topR_shiftTopR hr.pos x hr.one_lt]; norm_num⟩

/-- 每立方只用 p 线 ⇒ 整顶 p 周期（215 §1 `|J| ≤ 1` 出口）。 -/
theorem periodP_of_cube_lineUnionP (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {Y : Finset (Sq p q r)}
    (h : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionP (cube Y a b c)) :
    PeriodP Y := by
  intro x hx i hi
  obtain ⟨lines, hline, -, hSeq⟩ :=
    h (lowP x) (lowP_lt hp.pos x) (lowQ x) (lowQ_lt hq.pos x)
      (lowR x) (lowR_lt hr.pos x)
  have hxCube : x ∈ cube Y (lowP x) (lowQ x) (lowR x) :=
    mem_filter.mpr ⟨hx, rfl, rfl, rfl⟩
  rw [hSeq] at hxCube
  obtain ⟨ℓ, hℓ, hxℓ⟩ := mem_biUnion.mp hxCube
  obtain ⟨z, rfl⟩ := hline ℓ hℓ
  obtain ⟨j, hj, hjx⟩ := mem_image.mp hxℓ
  rw [mem_range] at hj
  have hlow : lowP x = lowP z := by
    rw [← hjx]
    exact lowP_shiftTopP hp.pos z hj
  have hother : x.2 = z.2 := by
    rw [← hjx]
    rfl
  have hmem : shiftTopP x i ∈ lineP z := by
    refine mem_image.mpr ⟨i, mem_range.mpr hi, ?_⟩
    unfold shiftTopP
    rw [hlow, hother]
  have : shiftTopP x i ∈ cube Y (lowP x) (lowQ x) (lowR x) := by
    rw [hSeq]
    exact mem_biUnion.mpr ⟨lineP z, hℓ, hmem⟩
  exact (mem_filter.mp this).1

/-- **215 §1（条件于分类缺口）**：缺两大轴纯顶 ⇒ 整顶周期。
p 为最小素数、X 有满阶差时，Y 无纯顶 q/r ⇒ `PeriodP Y`。 -/
theorem periodP_of_not_pureTopQR_of_gap (hgap : CyclicClassification214)
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpq' : p < q) (hpr' : p < r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hnotQ : ¬ PureTopQ Y) (hnotR : ¬ PureTopR Y) :
    PeriodP Y := by
  apply periodP_of_cube_lineUnionP hp hq hr
  intro a ha b hb c hc
  rcases cube_lineUnion_or_pureTopQR_of_gap hgap hp hq hr hpq hpr hqr
    hpq' hpr' hs hX ha hb hc with hLU | ⟨hQ, -⟩
  · exact lineUnionP_of_lineUnion_not_pureTopQR hq hr
      (fun y hy => (mem_filter.mp hy).1) hLU hnotQ hnotR
  · exact absurd hQ hnotQ

/-- **215 §2 交叉线并形状（条件于分类缺口）**：p 最小、双方满阶差、
X 缺纯顶 r、Y 缺纯顶 q ⇒ X 每立方 p/q 线并、Y 每立方 p/r 线并。
（楔本体 215 §§3–6 见 `CrossedWedge215` 缺口。） -/
theorem crossed_lineUnion_of_gap (hgap : CyclicClassification214)
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpq' : p < q) (hpr' : p < r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X) (hY : FullPrimPair Y)
    (hnotRX : ¬ PureTopR X) (hnotQY : ¬ PureTopQ Y) :
    (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c)) ∧
    (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c)) := by
  constructor
  · intro a ha b hb c hc
    rcases cube_lineUnion_or_pureTopQR_of_gap hgap hp hq hr hpq hpr hqr
      hpq' hpr' hs.symm hY ha hb hc with hLU | ⟨-, hR⟩
    · exact lineUnionPQ_of_lineUnion_not_pureTopR hr
        (fun y hy => (mem_filter.mp hy).1) hLU hnotRX
    · exact absurd hR hnotRX
  · intro a ha b hb c hc
    rcases cube_lineUnion_or_pureTopQR_of_gap hgap hp hq hr hpq hpr hqr
      hpq' hpr' hs hX ha hb hc with hLU | ⟨hQ, -⟩
    · exact lineUnionPR_of_lineUnion_not_pureTopQ hq
        (fun y hy => (mem_filter.mp hy).1) hLU hnotQY
    · exact absurd hQ hnotQY

/-- **最小卡点（215 §§2–6 楔本体，未证）**：交叉两方向线并 +
交叉纯顶型 ⇒ 两岸都铺砌。纸面证明：加权折叠 cap、单位锚周期、
n = BC、错误一元排除、图册与公共补集。本文件给其整除输入
（`dvd_card_of_crossed_pureTop`）与线并形状导出
（`crossed_lineUnion_of_gap`，条件于分类缺口）。 -/
def CrossedWedge215 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c)) →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c)) →
      PureTopP X → PureTopP Y → PureTopQ X → PureTopR Y →
      ¬ PureTopR X → ¬ PureTopQ Y →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y


/-! ## 5. 216 §2：二元开关形 -/

/-- 立方内真点由低位与顶位恢复。 -/
theorem eq_mkTop_of_mem_cube {Y : Finset (Sq p q r)} {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r)
    {y : Sq p q r} (hy : y ∈ cube Y a b c) :
    y = mkTop (p := p) (q := q) (r := r) a b c (topP y) (topQ y) (topR y) := by
  obtain ⟨-, hya, hyb, hyc⟩ := mem_filter.mp hy
  apply eq_of_low_top
  · rw [hya, lowP_mkTop ha (topP_lt (lt_of_le_of_lt (Nat.zero_le a) ha) y)]
  · rw [topP_mkTop ha (topP_lt (lt_of_le_of_lt (Nat.zero_le a) ha) y)]
  · rw [hyb, lowQ_mkTop hb (topQ_lt (lt_of_le_of_lt (Nat.zero_le b) hb) y)]
  · rw [topQ_mkTop hb (topQ_lt (lt_of_le_of_lt (Nat.zero_le b) hb) y)]
  · rw [hyc, lowR_mkTop hc (topR_lt (lt_of_le_of_lt (Nat.zero_le c) hc) y)]
  · rw [topR_mkTop hc (topR_lt (lt_of_le_of_lt (Nat.zero_le c) hc) y)]

/-- 开关集（216 §2）：二元顶平面 0 为矩形 `U × V`，平面 1 为
互补矩形 `Uᶜ × Vᶜ`（q 轴 = A，r 轴 = C，p = 2 为二元轴）。 -/
def SwitchSet (p q r a b c : ℕ) (U : Finset (Fin q)) (V : Finset (Fin r)) :
    Finset (Sq p q r) :=
  ((U ×ˢ V).image fun ij =>
      mkTop (p := p) (q := q) (r := r) a b c 0 ij.1.val ij.2.val) ∪
    ((Uᶜ ×ˢ Vᶜ).image fun ij =>
      mkTop (p := p) (q := q) (r := r) a b c 1 ij.1.val ij.2.val)

theorem switchSet_subset_cube {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r) (hp2 : p = 2)
    (U : Finset (Fin q)) (V : Finset (Fin r)) (Y : Finset (Sq p q r))
    (hY : SwitchSet p q r a b c U V ⊆ Y) :
    SwitchSet p q r a b c U V ⊆ cube Y a b c := by
  intro y hy
  apply mem_filter.mpr
  refine ⟨hY hy, ?_, ?_, ?_⟩
  · rcases mem_union.mp hy with hy | hy
    · obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_image.mp hy
      exact lowP_mkTop (p := p) (q := q) (r := r) ha (by omega : (0:ℕ) < p) b c i.val j.val
    · obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_image.mp hy
      exact lowP_mkTop (p := p) (q := q) (r := r) ha (by omega : (1:ℕ) < p) b c i.val j.val
  · rcases mem_union.mp hy with hy | hy <;>
      · obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hy
        exact lowQ_mkTop hb i.isLt a c _ _
  · rcases mem_union.mp hy with hy | hy <;>
      · obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hy
        exact lowR_mkTop hc j.isLt a b _ _

/-- 开关集成员的顶位刻画。 -/
theorem mem_switchSet_cases {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r) (hp2 : p = 2)
    {U : Finset (Fin q)} {V : Finset (Fin r)} {y : Sq p q r}
    (hy : y ∈ SwitchSet p q r a b c U V) :
    (topP y = 0 ∧ (⟨topQ y, topQ_lt (lt_of_le_of_lt (Nat.zero_le b) hb) y⟩ :
        Fin q) ∈ U ∧
      (⟨topR y, topR_lt (lt_of_le_of_lt (Nat.zero_le c) hc) y⟩ : Fin r) ∈ V) ∨
    (topP y = 1 ∧ (⟨topQ y, topQ_lt (lt_of_le_of_lt (Nat.zero_le b) hb) y⟩ :
        Fin q) ∉ U ∧
      (⟨topR y, topR_lt (lt_of_le_of_lt (Nat.zero_le c) hc) y⟩ : Fin r) ∉ V) := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.zero_le a) ha
  rcases mem_union.mp hy with hy | hy
  · obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hy
    obtain ⟨hiU, hjV⟩ := mem_product.mp hij
    left
    refine ⟨topP_mkTop ha (by omega) b c i.val j.val, ?_, ?_⟩
    · have htop : topQ (mkTop (p := p) (q := q) (r := r) a b c 0 i.val j.val) =
          i.val := topQ_mkTop hb i.isLt a c 0 j.val
      have heq : (⟨topQ (mkTop (p := p) (q := q) (r := r) a b c 0 i.val j.val),
          topQ_lt (lt_of_le_of_lt (Nat.zero_le b) hb) _⟩ : Fin q) = i :=
        Fin.ext htop
      rw [heq]
      exact hiU
    · have htop : topR (mkTop (p := p) (q := q) (r := r) a b c 0 i.val j.val) =
          j.val := topR_mkTop hc j.isLt a b 0 i.val
      have heq : (⟨topR (mkTop (p := p) (q := q) (r := r) a b c 0 i.val j.val),
          topR_lt (lt_of_le_of_lt (Nat.zero_le c) hc) _⟩ : Fin r) = j :=
        Fin.ext htop
      rw [heq]
      exact hjV
  · obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hy
    obtain ⟨hiU, hjV⟩ := mem_product.mp hij
    right
    refine ⟨topP_mkTop ha (by omega) b c i.val j.val, ?_, ?_⟩
    · have htop : topQ (mkTop (p := p) (q := q) (r := r) a b c 1 i.val j.val) =
          i.val := topQ_mkTop hb i.isLt a c 1 j.val
      intro hmem
      apply (mem_compl.mp hiU)
      have heq : (⟨topQ (mkTop (p := p) (q := q) (r := r) a b c 1 i.val j.val),
          topQ_lt (lt_of_le_of_lt (Nat.zero_le b) hb) _⟩ : Fin q) = i :=
        Fin.ext htop
      rwa [heq] at hmem
    · have htop : topR (mkTop (p := p) (q := q) (r := r) a b c 1 i.val j.val) =
          j.val := topR_mkTop hc j.isLt a b 1 i.val
      intro hmem
      apply (mem_compl.mp hjV)
      have heq : (⟨topR (mkTop (p := p) (q := q) (r := r) a b c 1 i.val j.val),
          topR_lt (lt_of_le_of_lt (Nat.zero_le c) hc) _⟩ : Fin r) = j :=
        Fin.ext htop
      rwa [heq] at hmem

/-- 开关形无纯二元顶比较（216 §2：`J(Y)` 缺二元轴的形状侧）。 -/
theorem not_pureTopP_switchSet {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r) (hp2 : p = 2)
    (U : Finset (Fin q)) (V : Finset (Fin r)) :
    ¬ PureTopP (SwitchSet p q r a b c U V) := by
  rintro ⟨x, hx, x', hx', hother, -, htop⟩
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le b) hb
  have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le c) hc
  have hQ : topQ x = topQ x' := by
    unfold topQ
    rw [show x.2.1 = x'.2.1 from congrArg Prod.fst hother]
  have hR : topR x = topR x' := by
    unfold topR
    rw [show x.2.2 = x'.2.2 from congrArg Prod.snd hother]
  rcases mem_switchSet_cases ha hb hc hp2 hx with ⟨hx0, hxU, -⟩ | ⟨hx1, hxU, -⟩ <;>
    rcases mem_switchSet_cases ha hb hc hp2 hx' with ⟨hx'0, hx'U, -⟩ | ⟨hx'1, hx'U, -⟩
  · exact htop (by rw [hx0, hx'0])
  · apply hx'U
    have heq : (⟨topQ x', topQ_lt (lt_of_le_of_lt (Nat.zero_le b) hb) x'⟩ :
        Fin q) = ⟨topQ x, topQ_lt (lt_of_le_of_lt (Nat.zero_le b) hb) x⟩ :=
      Fin.ext hQ.symm
    rwa [heq]
  · apply hxU
    have heq : (⟨topQ x, topQ_lt (lt_of_le_of_lt (Nat.zero_le b) hb) x⟩ :
        Fin q) = ⟨topQ x', topQ_lt (lt_of_le_of_lt (Nat.zero_le b) hb) x'⟩ :=
      Fin.ext hQ
    rwa [heq]
  · exact htop (by rw [hx1, hx'1])

/-- 真子集的本原根和非零（系数相等）。 -/
theorem sum_zeta_subset_ne_zero {q : ℕ} [NeZero q] (hq : q.Prime)
    {U : Finset (Fin q)} (hU : U.Nonempty) (hU' : U ≠ Finset.univ)
    {v : ℕ} (hv : ¬ q ∣ v) :
    ∑ i ∈ U, (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ i.val ≠ 0 := by
  classical
  intro hsum
  set C : ℕ → ℂ := fun i => if (⟨i % q, Nat.mod_lt i hq.pos⟩ : Fin q) ∈ U
    then 1 else 0 with hCdef
  have hC1 : ∀ i : Fin q, i ∈ U → C i.val = 1 := by
    intro i hiU
    have hmem : (⟨i.val % q, Nat.mod_lt i.val hq.pos⟩ : Fin q) ∈ U := by
      have heq : (⟨i.val % q, Nat.mod_lt i.val hq.pos⟩ : Fin q) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rwa [heq]
    show (if (⟨i.val % q, Nat.mod_lt i.val hq.pos⟩ : Fin q) ∈ U
      then (1 : ℂ) else 0) = 1
    rw [if_pos hmem]
  have hC0 : ∀ i : Fin q, i ∉ U → C i.val = 0 := by
    intro i hiU
    have hmem : (⟨i.val % q, Nat.mod_lt i.val hq.pos⟩ : Fin q) ∉ U := by
      have heq : (⟨i.val % q, Nat.mod_lt i.val hq.pos⟩ : Fin q) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rwa [heq]
    show (if (⟨i.val % q, Nat.mod_lt i.val hq.pos⟩ : Fin q) ∈ U
      then (1 : ℂ) else 0) = 0
    rw [if_neg hmem]
  have hCmem : ∀ i < q, C i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod 1)} : Set ℂ) := by
    intro i _
    rw [hCdef]
    simp only
    split
    · simpa using natCast_mem_adjoin (H := 1) 1
    · simpa using natCast_mem_adjoin (H := 1) 0
  have hgroup : ∑ i ∈ range q, (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ i * C i =
      ∑ i ∈ U, (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ i.val := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ i * C i) q]
    rw [← Finset.sum_subset (Finset.subset_univ U)
      (fun i _ hiU => by
        rw [hC0 i hiU, mul_zero])]
    apply sum_congr rfl
    intro i hiU
    rw [hC1 i hiU, mul_one]
  have hCeq : ∀ a < q, ∀ b < q, C a = C b := by
    intro a ha b hb
    apply coeff_eq_of_prime_sum hq (Nat.coprime_one_right q) C hCmem v hv _ ha hb
    rw [hgroup, hsum]
  obtain ⟨i, hiU⟩ := hU
  obtain ⟨j, hjU⟩ : ∃ j : Fin q, j ∉ U := by
    by_contra hcon
    push Not at hcon
    exact hU' (Finset.eq_univ_of_forall hcon)
  have h1 : C i.val = 1 := hC1 i hiU
  have h0 : C j.val = 0 := hC0 j hjU
  have := hCeq i.val i.isLt j.val j.isLt
  rw [h1, h0] at this
  exact one_ne_zero this

theorem sum_zeta_fin_eq_zero {q : ℕ} [NeZero q] (hq : q.Prime)
    {v : ℕ} (hv : ¬ q ∣ v) :
    ∑ i : Fin q, (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ i.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ i) q]
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod q) ^ v) q :=
    (CoarseChar.prim q).pow_of_coprime v ((hq.coprime_iff_not_dvd.mpr hv).symm)
  exact hprim.geom_sum_eq_zero hq.one_lt

/-- **开关合并矩非零**（216 §2）：合并二元平面（缩放 `u = 0`）后
矩为 `2 · (∑_U ζ_q^{v·}) · (∑_V ζ_r^{w·}) ≠ 0`。 -/
theorem scaledTopMoment_switchSet_zero_ne_zero {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r) (hp2 : p = 2)
    (hq : q.Prime) (hr : r.Prime)
    {U : Finset (Fin q)} {V : Finset (Fin r)}
    (hU : U.Nonempty) (hU' : U ≠ Finset.univ)
    (hV : V.Nonempty) (hV' : V ≠ Finset.univ)
    {v w : ℕ} (hv : ¬ q ∣ v) (hw : ¬ r ∣ w) :
    scaledTopMoment (SwitchSet p q r a b c U V) 0 v w ≠ 0 := by
  classical
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.zero_le a) ha
  have hdisj : Disjoint
      ((U ×ˢ V).image fun ij =>
        mkTop (p := p) (q := q) (r := r) a b c 0 ij.1.val ij.2.val)
      ((Uᶜ ×ˢ Vᶜ).image fun ij =>
        mkTop (p := p) (q := q) (r := r) a b c 1 ij.1.val ij.2.val) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_image.mp hy
    obtain ⟨⟨i', j'⟩, -, hy'⟩ := mem_image.mp hy'
    have htop := congrArg topP hy'
    rw [topP_mkTop ha (by omega) b c i.val j.val,
      topP_mkTop ha (by omega) b c i'.val j'.val] at htop
    omega
  have hinj : ∀ (t : ℕ) (ht : t < p) (S : Finset (Fin q)) (T : Finset (Fin r)),
      Set.InjOn (fun ij : Fin q × Fin r =>
        mkTop (p := p) (q := q) (r := r) a b c t ij.1.val ij.2.val)
        (((S ×ˢ T) : Finset (Fin q × Fin r)) : Set (Fin q × Fin r)) := by
    intro t ht S T ij _ ij' _ h
    have hQ := congrArg topQ h
    have hR := congrArg topR h
    rw [topQ_mkTop hb ij.1.isLt a c t ij.2.val,
      topQ_mkTop hb ij'.1.isLt a c t ij'.2.val] at hQ
    rw [topR_mkTop hc ij.2.isLt a b t ij.1.val,
      topR_mkTop hc ij'.2.isLt a b t ij'.1.val] at hR
    exact Prod.ext (Fin.ext hQ) (Fin.ext hR)
  have hterm : ∀ (t : ℕ) (ht : t < p) (i : Fin q) (j : Fin r),
      (ZMod.stdAddChar (1 : ZMod p) ^ 0) ^
          topP (mkTop (p := p) (q := q) (r := r) a b c t i.val j.val) *
        (ZMod.stdAddChar (1 : ZMod q) ^ v) ^
          topQ (mkTop (p := p) (q := q) (r := r) a b c t i.val j.val) *
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^
          topR (mkTop (p := p) (q := q) (r := r) a b c t i.val j.val) =
      (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ i.val *
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ j.val := by
    intro t ht i j
    rw [topQ_mkTop hb i.isLt a c t j.val, topR_mkTop hc j.isLt a b t i.val]
    simp
  have hsum_img : ∀ (t : ℕ) (ht : t < p) (S : Finset (Fin q))
      (T : Finset (Fin r)),
      (∑ y ∈ (S ×ˢ T).image (fun ij =>
          mkTop (p := p) (q := q) (r := r) a b c t ij.1.val ij.2.val),
        (ZMod.stdAddChar (1 : ZMod p) ^ 0) ^ topP y *
          (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ topQ y *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR y) =
      (∑ i ∈ S, (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ i.val) *
        (∑ j ∈ T, (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ j.val) := by
    intro t ht S T
    rw [sum_image (hinj t ht S T), Finset.sum_product]
    rw [Finset.sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact hterm t ht i j
  unfold scaledTopMoment SwitchSet
  rw [sum_union hdisj, hsum_img 0 (by omega) U V, hsum_img 1 (by omega) Uᶜ Vᶜ]
  have hUc : ∑ i ∈ Uᶜ, (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ i.val =
      -∑ i ∈ U, (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ i.val := by
    have h := sum_zeta_fin_eq_zero hq hv
    rw [← Finset.sum_add_sum_compl U
      (fun i : Fin q => (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ i.val)] at h
    linear_combination h
  have hVc : ∑ j ∈ Vᶜ, (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ j.val =
      -∑ j ∈ V, (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ j.val := by
    have h := sum_zeta_fin_eq_zero hr hw
    rw [← Finset.sum_add_sum_compl V
      (fun j : Fin r => (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ j.val)] at h
    linear_combination h
  rw [hUc, hVc]
  have hUne := sum_zeta_subset_ne_zero hq hU hU' hv
  have hVne := sum_zeta_subset_ne_zero hr hV hV' hw
  intro hzero
  apply hUne
  have : (2 : ℂ) * (∑ i ∈ U, (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ i.val) *
      (∑ j ∈ V, (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ j.val) = 0 := by
    linear_combination hzero
  rcases mul_eq_zero.mp this with h | h
  · rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact h
  · exact absurd h hVne

/-- 开关固定 C 顶标签计数：`j ∈ V` 时 `|U|`，`j ∉ V` 时 `q - |U|`
（216 §2 的 `k/A` 与 `(A-k)/A` 计数版）。 -/
theorem card_filter_topR_switchSet {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r) (hp2 : p = 2)
    (U : Finset (Fin q)) (V : Finset (Fin r)) (j : Fin r) :
    ((SwitchSet p q r a b c U V).filter fun y => topR y = j.val).card =
      if j ∈ V then U.card else q - U.card := by
  classical
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le b) hb
  have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le c) hc
  by_cases hjV : j ∈ V
  · rw [if_pos hjV]
    apply Finset.card_bij (fun y _ =>
      (⟨topQ y, topQ_lt hq0 y⟩ : Fin q))
    · intro y hy
      obtain ⟨hyS, hyR⟩ := mem_filter.mp hy
      rcases mem_switchSet_cases ha hb hc hp2 hyS with ⟨-, hyU, -⟩ | ⟨-, -, hyV⟩
      · exact hyU
      · exfalso
        apply hyV
        have : (⟨topR y, topR_lt hr0 y⟩ : Fin r) = j := Fin.ext hyR
        rw [this]
        exact hjV
    · intro y hy z hz hQ
      obtain ⟨hyS, hyR⟩ := mem_filter.mp hy
      obtain ⟨hzS, hzR⟩ := mem_filter.mp hz
      have htopQ : topQ y = topQ z := congrArg Fin.val hQ
      have hy0 : topP y = 0 := by
        rcases mem_switchSet_cases ha hb hc hp2 hyS with ⟨h, -, -⟩ | ⟨-, -, hV⟩
        · exact h
        · exfalso
          apply hV
          have : (⟨topR y, topR_lt hr0 y⟩ : Fin r) = j := Fin.ext hyR
          rw [this]
          exact hjV
      have hz0 : topP z = 0 := by
        rcases mem_switchSet_cases ha hb hc hp2 hzS with ⟨h, -, -⟩ | ⟨-, -, hV⟩
        · exact h
        · exfalso
          apply hV
          have : (⟨topR z, topR_lt hr0 z⟩ : Fin r) = j := Fin.ext hzR
          rw [this]
          exact hjV
      have hyCube : y ∈ cube (SwitchSet p q r a b c U V) a b c :=
        switchSet_subset_cube ha hb hc hp2 U V _ (subset_rfl) hyS
      have hzCube : z ∈ cube (SwitchSet p q r a b c U V) a b c :=
        switchSet_subset_cube ha hb hc hp2 U V _ (subset_rfl) hzS
      obtain ⟨-, hya, hyb, hyc⟩ := mem_filter.mp hyCube
      obtain ⟨-, hza, hzb, hzc⟩ := mem_filter.mp hzCube
      exact eq_of_low_top (by rw [hya, hza]) (by rw [hy0, hz0])
        (by rw [hyb, hzb]) htopQ (by rw [hyc, hzc]) (by rw [hyR, hzR])
    · intro i hiU
      refine ⟨mkTop (p := p) (q := q) (r := r) a b c 0 i.val j.val, ?_, ?_⟩
      · apply mem_filter.mpr
        constructor
        · apply mem_union_left
          exact mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hiU, hjV⟩, rfl⟩
        · exact topR_mkTop hc j.isLt a b 0 i.val
      · apply Fin.ext
        exact topQ_mkTop hb i.isLt a c 0 j.val
  · rw [if_neg hjV]
    have hcard : (Uᶜ).card = q - U.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    rw [← hcard]
    apply Finset.card_bij (fun y _ =>
      (⟨topQ y, topQ_lt hq0 y⟩ : Fin q))
    · intro y hy
      obtain ⟨hyS, hyR⟩ := mem_filter.mp hy
      rcases mem_switchSet_cases ha hb hc hp2 hyS with ⟨-, -, hyV⟩ | ⟨-, hyU, -⟩
      · exfalso
        apply hjV
        have : (⟨topR y, topR_lt hr0 y⟩ : Fin r) = j := Fin.ext hyR
        rw [← this]
        exact hyV
      · exact mem_compl.mpr hyU
    · intro y hy z hz hQ
      obtain ⟨hyS, hyR⟩ := mem_filter.mp hy
      obtain ⟨hzS, hzR⟩ := mem_filter.mp hz
      have htopQ : topQ y = topQ z := congrArg Fin.val hQ
      have hy1 : topP y = 1 := by
        rcases mem_switchSet_cases ha hb hc hp2 hyS with ⟨-, -, hV⟩ | ⟨h, -, -⟩
        · exfalso
          apply hjV
          have : (⟨topR y, topR_lt hr0 y⟩ : Fin r) = j := Fin.ext hyR
          rw [← this]
          exact hV
        · exact h
      have hz1 : topP z = 1 := by
        rcases mem_switchSet_cases ha hb hc hp2 hzS with ⟨-, -, hV⟩ | ⟨h, -, -⟩
        · exfalso
          apply hjV
          have : (⟨topR z, topR_lt hr0 z⟩ : Fin r) = j := Fin.ext hzR
          rw [← this]
          exact hV
        · exact h
      have hyCube : y ∈ cube (SwitchSet p q r a b c U V) a b c :=
        switchSet_subset_cube ha hb hc hp2 U V _ (subset_rfl) hyS
      have hzCube : z ∈ cube (SwitchSet p q r a b c U V) a b c :=
        switchSet_subset_cube ha hb hc hp2 U V _ (subset_rfl) hzS
      obtain ⟨-, hya, hyb, hyc⟩ := mem_filter.mp hyCube
      obtain ⟨-, hza, hzb, hzc⟩ := mem_filter.mp hzCube
      exact eq_of_low_top (by rw [hya, hza]) (by rw [hy1, hz1])
        (by rw [hyb, hzb]) htopQ (by rw [hyc, hzc]) (by rw [hyR, hzR])
    · intro i hiU
      refine ⟨mkTop (p := p) (q := q) (r := r) a b c 1 i.val j.val, ?_, ?_⟩
      · apply mem_filter.mpr
        constructor
        · apply mem_union_right
          exact mem_image.mpr ⟨(i, j),
            mem_product.mpr ⟨hiU, mem_compl.mpr hjV⟩, rfl⟩
        · exact topR_mkTop hc j.isLt a b 1 i.val
      · apply Fin.ext
        exact topQ_mkTop hb i.isLt a c 1 j.val

/-- q 奇 ⇒ 开关两侧计数不等：`|U| ≠ q - |U|`。 -/
theorem card_ne_card_compl_of_odd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (U : Finset (Fin q)) : U.card ≠ q - U.card := by
  intro h
  have hle : U.card ≤ q := by
    have hle := Finset.card_le_univ U
    rwa [Fintype.card_fin] at hle
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
  omega


/-! ## 6. 216 §3 / 222 §2：周期折叠公共补集提回 -/

theorem quotP_add (x y : Sq p q r) : quotP (x + y) = quotP x + quotP y := by
  unfold quotP lowP
  simp [Prod.ext_iff, ZMod.val_add]

/-- 商补集的顶位 0 切片。 -/
def quotComp (C' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2))) :
    Set (Sq p q r) :=
  {z | quotP z ∈ C' ∧ topP z = 0}

/-- **周期岸提回**：`PeriodP X` 且商岸 `X.image quotP` 有补集 `C'`
⇒ 原 `X` 有补集 `quotComp C'`（整顶纤维吸收进位）。 -/
theorem tilesWith_quotComp_of_periodP (hp : p.Prime)
    {X : Finset (Sq p q r)} (hper : PeriodP X)
    {C' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hC : SquareMissing.TilesWith (X.image quotP) C') :
    SquareMissing.TilesWith X (quotComp C') := by
  intro t
  obtain ⟨⟨⟨x', hx'⟩, ⟨c', hc'⟩⟩, ha, hua⟩ := hC (quotP t)
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
  -- 补集元：c' 的顶位 0 提升
  set c : Sq p q r := (((c'.1.val : ℕ) : ZMod (p ^ 2)), c'.2.1, c'.2.2) with hcdef
  have hcquot : quotP c = c' := by
    have hc1 : c.1 = ((c'.1.val : ℕ) : ZMod (p ^ 2)) := rfl
    unfold quotP lowP
    rw [hc1, ZMod.val_natCast_of_lt (by
      have h1 : c'.1.val < p := ZMod.val_lt c'.1
      nlinarith [hp.pos]), Nat.mod_eq_of_lt (ZMod.val_lt c'.1),
      ZMod.natCast_zmod_val]
  have hctop : topP c = 0 := by
    unfold topP
    simp only [hcdef]
    rw [ZMod.val_natCast_of_lt (by
      have h1 : c'.1.val < p := ZMod.val_lt c'.1
      nlinarith [hp.pos])]
    exact Nat.div_eq_of_lt (ZMod.val_lt c'.1)
  have hc_mem : c ∈ quotComp C' := ⟨hcquot.symm ▸ hc', hctop⟩
  -- 进位 κ：lowP x + c'.1.val = lowP t + p * κ
  have hfirst : ((lowP x : ℕ) : ZMod p) + c'.1 = ((lowP t : ℕ) : ZMod p) :=
    congrArg Prod.fst ha
  have hmod : lowP x + c'.1.val ≡ lowP t [MOD p] := by
    have h := hfirst
    rw [← ZMod.natCast_zmod_val c'.1, ← Nat.cast_add] at h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  have hκ : ∃ κ ≤ 1, lowP x + c'.1.val = lowP t + p * κ := by
    have h1 := lowP_lt hp.pos x
    have h2 := ZMod.val_lt c'.1
    have h3 := lowP_lt hp.pos t
    unfold Nat.ModEq at hmod
    rw [Nat.mod_eq_of_lt h3] at hmod
    by_cases hle : lowP x + c'.1.val < p
    · exact ⟨0, by norm_num, by rw [Nat.mod_eq_of_lt hle] at hmod; omega⟩
    · refine ⟨1, le_rfl, ?_⟩
      have hmod' : (lowP x + c'.1.val) % p = lowP x + c'.1.val - p := by
        rw [Nat.mod_eq_sub_mod (le_of_not_gt hle), Nat.mod_eq_of_lt (by omega)]
      rw [hmod'] at hmod
      omega
  obtain ⟨κ, hκle, hκeq⟩ := hκ
  set i := (topP t + p - κ) % p with hidef
  have hi : i < p := Nat.mod_lt _ hp.pos
  have hκi : κ + i = topP t ∨ κ + i = topP t + p := by
    have h4 := topP_lt hp.pos t
    rcases κ with _ | _ | κ
    · left
      rw [hidef]
      simp only [Nat.zero_add, Nat.sub_zero]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h4]
    · by_cases ht0 : topP t = 0
      · right
        rw [hidef, ht0]
        have : (0 + p - 1) % p = p - 1 := by
          simp only [Nat.zero_add]
          exact Nat.mod_eq_of_lt (by have := hp.two_le; omega)
        rw [this]
        omega
      · left
        rw [hidef]
        have heq : topP t + p - 1 = (topP t - 1) + p := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    · omega
  refine ⟨⟨⟨shiftTopP x i, hper x hx i hi⟩, ⟨c, hc_mem⟩⟩, ?_, ?_⟩
  · -- 存在性：shiftTopP x i + c = t
    apply Prod.ext _ _
    · show (shiftTopP x i).1 + c.1 = t.1
      have hsum : (shiftTopP x i).1 + c.1 =
          ((lowP t + p * (κ + i) : ℕ) : ZMod (p ^ 2)) := by
        unfold shiftTopP
        simp only [hcdef]
        rw [← Nat.cast_add]
        congr 1
        rw [mul_add]
        omega
      rw [hsum, coordP_eq_cast t]
      rcases hκi with hκi | hκi
      · rw [hκi]
      · rw [hκi]
        have : lowP t + p * (topP t + p) =
            (lowP t + p * topP t) + p ^ 2 := by ring
        rw [this, Nat.cast_add, ZMod.natCast_self, add_zero]
    · have hsnd : x.2 + c'.2 = t.2 := congrArg Prod.snd ha
      exact hsnd
  · -- 唯一性
    rintro ⟨⟨y, hy⟩, ⟨d, hd⟩⟩ hyd
    obtain ⟨hdquot, hdtop⟩ := hd
    have hquot : quotP y + quotP d = quotP t := by
      rw [← quotP_add, hyd]
    have hred := hua (⟨quotP y, mem_image.mpr ⟨y, hy, rfl⟩⟩,
      ⟨quotP d, hdquot⟩) hquot
    have hqy : quotP y = quotP x := congrArg (fun a => a.1.val) hred
    have hqd : quotP d = c' := congrArg (fun a => a.2.val) hred
    have hdc : d = c := by
      apply Prod.ext _ _
      · show d.1 = c.1
        rw [coordP_eq_cast d, hdtop, mul_zero, add_zero]
        have hlow : lowP d = c'.1.val := by
          have h1 := congrArg Prod.fst hqd
          simp only [quotP] at h1
          have h2 := congrArg ZMod.val h1
          rwa [ZMod.val_natCast_of_lt (lowP_lt hp.pos d)] at h2
        rw [hlow]
      · show d.2 = c.2
        have h2 : d.2 = c'.2 := congrArg Prod.snd hqd
        exact h2
    have hyx : y = shiftTopP x i := by
      apply add_left_cancel (a := c)
      rw [add_comm c y, add_comm c (shiftTopP x i)]
      -- y + c = t = shiftTopP x i + c 由存在性部分重算
      have hex : shiftTopP x i + c = t := by
        apply Prod.ext _ _
        · show (shiftTopP x i).1 + c.1 = t.1
          have hsum : (shiftTopP x i).1 + c.1 =
              ((lowP t + p * (κ + i) : ℕ) : ZMod (p ^ 2)) := by
            unfold shiftTopP
            simp only [hcdef]
            rw [← Nat.cast_add]
            congr 1
            rw [mul_add]
            omega
          rw [hsum, coordP_eq_cast t]
          rcases hκi with hκi | hκi
          · rw [hκi]
          · rw [hκi]
            have : lowP t + p * (topP t + p) =
                (lowP t + p * topP t) + p ^ 2 := by ring
            rw [this, Nat.cast_add, ZMod.natCast_self, add_zero]
        · have hsnd : x.2 + c'.2 = t.2 := congrArg Prod.snd ha
          exact hsnd
      change y + d = t at hyd
      rw [hdc] at hyd
      rw [hyd, hex]
    exact Prod.ext (Subtype.ext hyx) (Subtype.ext hdc)

/-- 单点集以全集为补集。 -/
theorem tilesWith_singleton_univ {G : Type*} [AddCommGroup G] (a : G) :
    SquareMissing.TilesWith ({a} : Finset G) Set.univ := by
  intro z
  refine ⟨⟨⟨a, mem_singleton_self a⟩, ⟨z - a, trivial⟩⟩, add_sub_cancel a z, ?_⟩
  intro u ha
  have h1 : u.1.val = a := by
    have hprop := u.1.property
    rwa [mem_singleton] at hprop
  refine Prod.ext_iff.mpr ⟨Subtype.ext h1, Subtype.ext ?_⟩
  show u.2.val = z - a
  have hsum : u.1.val + u.2.val = z := ha
  rw [h1] at hsum
  rw [← hsum]
  exact (add_sub_cancel_left a u.2.val).symm


/-- 重置像：低位片 `Y_s` 的点保留顶位与其余坐标（= `resetP`）。 -/
def shiftedReset (κ : ℕ) (y : Sq p q r) :
    ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2) :=
  (((topP y + κ : ℕ) : ZMod p), y.2.1, y.2.2)

/-- 补集元插入自由低位 `w`（顶位取补集元的第一坐标）。 -/
def insertComp (c' : ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)) (w : ℕ) :
    Sq p q r :=
  (((w + p * c'.1.val : ℕ) : ZMod (p ^ 2)), c'.2.1, c'.2.2)

/-- 源岸补集：同一 `C'` 以低位 0 插入（222 §2「scale its shift by t」；
自由低位会破坏唯一性，目标低位须唯一决定源片）。 -/
def resetComp (C' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2))) :
    Set (Sq p q r) :=
  {z | ∃ c' ∈ C', z = insertComp c' 0}

/-- **公共补集供给形**（216 §3 / 222 §2）：同一 `C'` 服务一切低位片
的重置像。供给本身（207 典范 / 二元小包）不在本文件。 -/
def CommonResetComplement (Y : Finset (Sq p q r))
    (C' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2))) : Prop :=
  ∀ s < p, SquareMissing.TilesWith ((lowSliceP Y s).image (shiftedReset 0)) C'

/-- **源岸提回**（216 §3 / 222 §2）：公共补集服务一切低位片重置像
⇒ 原 `Y` 有补集 `resetComp C'`。目标低位唯一决定源片 `s = lowP t`，
片内唯一性由公共补集给出。 -/
theorem tilesWith_resetComp_of_common (hp : p.Prime)
    {Y : Finset (Sq p q r)}
    {C' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hC : CommonResetComplement Y C') :
    SquareMissing.TilesWith Y (resetComp C') := by
  intro t
  set s := lowP t with hsdef
  have hs : s < p := lowP_lt hp.pos t
  obtain ⟨pair, ha, hua⟩ :=
    hC s hs (((topP t : ℕ) : ZMod p), t.2.1, t.2.2)
  obtain ⟨⟨y', hy'⟩, ⟨c'₀, hc'₀⟩⟩ := pair
  obtain ⟨y₀, hy₀Slice, rfl⟩ := mem_image.mp hy'
  obtain ⟨hy₀Y, hy₀low⟩ := mem_filter.mp hy₀Slice
  -- 存在性：y₀ + insertComp c'₀ 0 = t
  have hex : y₀ + insertComp c'₀ 0 = t := by
    apply Prod.ext _ _
    · show (y₀ + insertComp c'₀ 0).1 = t.1
      have hy1 : y₀.1 = ((s + p * topP y₀ : ℕ) : ZMod (p ^ 2)) :=
        congrArg Prod.fst (eq_of_mem_lowSliceP hy₀Slice)
      have hsum : (y₀ + insertComp c'₀ 0).1 =
          ((s + p * (topP y₀ + c'₀.1.val) : ℕ) : ZMod (p ^ 2)) := by
        show y₀.1 + (insertComp c'₀ 0).1 = _
        rw [hy1]
        unfold insertComp
        simp only
        rw [← Nat.cast_add]
        congr 1
        ring
      rw [hsum, coordP_eq_cast t, ← hsdef]
      have hfirst : ((topP y₀ + 0 : ℕ) : ZMod p) + c'₀.1 =
          ((topP t : ℕ) : ZMod p) := congrArg Prod.fst ha
      have hmod : topP y₀ + c'₀.1.val ≡ topP t [MOD p] := by
        have h := hfirst
        rw [← ZMod.natCast_zmod_val c'₀.1, ← Nat.cast_add] at h
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mp h
      have hcases : topP y₀ + c'₀.1.val = topP t ∨
          topP y₀ + c'₀.1.val = topP t + p := by
        have h1 := topP_lt hp.pos y₀
        have h2 := ZMod.val_lt c'₀.1
        have h3 := topP_lt hp.pos t
        unfold Nat.ModEq at hmod
        rw [Nat.mod_eq_of_lt h3] at hmod
        by_cases hle : topP y₀ + c'₀.1.val < p
        · left
          rw [Nat.mod_eq_of_lt hle] at hmod
          omega
        · right
          have hmod' : (topP y₀ + c'₀.1.val) % p =
              topP y₀ + c'₀.1.val - p := by
            rw [Nat.mod_eq_sub_mod (le_of_not_gt hle),
              Nat.mod_eq_of_lt (by omega)]
          rw [hmod'] at hmod
          omega
      rcases hcases with hcase | hcase
      · rw [hcase]
      · rw [hcase]
        have heq : s + p * (topP t + p) = (s + p * topP t) + p ^ 2 := by ring
        rw [heq, Nat.cast_add, ZMod.natCast_self, add_zero]
    · have hsnd : y₀.2 + c'₀.2 = t.2 := congrArg Prod.snd ha
      exact hsnd
  refine ⟨⟨⟨y₀, hy₀Y⟩, ⟨insertComp c'₀ 0, c'₀, hc'₀, rfl⟩⟩, hex, ?_⟩
  intro u hau
  set y := u.1.val with hydef
  set z := u.2.val with hzdef
  have hyY : y ∈ Y := u.1.property
  have hz : z ∈ resetComp C' := u.2.property
  have hsum : y + z = t := hau
  obtain ⟨c', hc', hz_eq⟩ := hz
  -- 目标低位决定源片：lowP y = s
  have hylow : lowP y = s := by
    have hfirst : y.1 + z.1 = t.1 := congrArg Prod.fst hsum
    have hmod : lowP y ≡ lowP t [MOD p] := by
      have hcast : ((lowP y + p * (topP y + c'.1.val) : ℕ) : ZMod (p ^ 2)) =
          ((lowP t + p * topP t : ℕ) : ZMod (p ^ 2)) := by
        have hL : ((lowP y + p * (topP y + c'.1.val) : ℕ) : ZMod (p ^ 2)) =
            y.1 + z.1 := by
          rw [coordP_eq_cast y, hz_eq]
          unfold insertComp
          simp only
          rw [← Nat.cast_add]
          congr 1
          ring
        rw [hL, hfirst, coordP_eq_cast t]
      have hmod2 := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      unfold Nat.ModEq at hmod2 ⊢
      have h1 : (lowP y + p * (topP y + c'.1.val)) % p = lowP y % p := by
        rw [Nat.add_mul_mod_self_left]
      have h2 : (lowP t + p * topP t) % p = lowP t % p := by
        rw [Nat.add_mul_mod_self_left]
      have h3 := congrArg (· % p) hmod2
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)),
        Nat.mod_mod_of_dvd _ (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0))] at h3
      rw [h1, h2] at h3
      exact h3
    have h1 := lowP_lt hp.pos y
    have h2 := lowP_lt hp.pos t
    unfold Nat.ModEq at hmod
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    exact hmod
  -- shiftedReset 0 y + c' = 目标重置形
  have hshift : shiftedReset 0 y + c' =
      (((topP t : ℕ) : ZMod p), t.2.1, t.2.2) := by
    apply Prod.ext _ _
    · show ((topP y + 0 : ℕ) : ZMod p) + c'.1 = ((topP t : ℕ) : ZMod p)
      rw [← ZMod.natCast_zmod_val c'.1, ← Nat.cast_add]
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      have hfirst : y.1 + z.1 = t.1 := congrArg Prod.fst hsum
      have hcast : ((lowP y + p * (topP y + c'.1.val) : ℕ) : ZMod (p ^ 2)) =
          ((lowP t + p * topP t : ℕ) : ZMod (p ^ 2)) := by
        have hL : ((lowP y + p * (topP y + c'.1.val) : ℕ) : ZMod (p ^ 2)) =
            y.1 + z.1 := by
          rw [coordP_eq_cast y, hz_eq]
          unfold insertComp
          simp only
          rw [← Nat.cast_add]
          congr 1
          ring
        rw [hL, hfirst, coordP_eq_cast t]
      have hmod2 := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      rw [hylow, ← hsdef] at hmod2
      have hB : p * (topP y + c'.1.val) ≡ p * topP t [MOD p ^ 2] :=
        Nat.ModEq.add_left_cancel' s hmod2
      have hC : topP y + c'.1.val ≡ topP t [MOD p] := by
        unfold Nat.ModEq at hB ⊢
        have h6 : p ^ 2 = p * p := by ring
        rw [h6, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hB
        exact Nat.mul_left_cancel hp.pos hB
      simpa using hC
    · have hsnd : y.2 + c'.2 = t.2 := by
        have h := congrArg Prod.snd hsum
        rw [hz_eq] at h
        exact h
      exact hsnd
  -- 片内唯一性
  have hySlice : y ∈ lowSliceP Y s := mem_filter.mpr ⟨hyY, hylow⟩
  have hpair : (⟨⟨shiftedReset 0 y,
        mem_image.mpr ⟨y, hySlice, rfl⟩⟩,
      ⟨c', hc'⟩⟩ :
      (lowSliceP Y s).image (shiftedReset 0) × C') =
      ⟨⟨shiftedReset 0 y₀, hy'⟩, ⟨c'₀, hc'₀⟩⟩ := by
    rw [hua ⟨⟨shiftedReset 0 y, mem_image.mpr ⟨y, hySlice, rfl⟩⟩,
        ⟨c', hc'⟩⟩ hshift,
      hua ⟨⟨shiftedReset 0 y₀, hy'⟩, ⟨c'₀, hc'₀⟩⟩ ha]
  have hc'eq : c' = c'₀ := congrArg (fun a => a.2.val) hpair
  have hshifteq : shiftedReset 0 y = shiftedReset 0 y₀ :=
    congrArg (fun a => a.1.val) hpair
  have htop : topP y = topP y₀ := by
    have h1 := congrArg Prod.fst hshifteq
    simp only [shiftedReset, Nat.add_zero] at h1
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    have hy1 := topP_lt hp.pos y
    have hy2 := topP_lt hp.pos y₀
    unfold Nat.ModEq at hmod
    rwa [Nat.mod_eq_of_lt hy1, Nat.mod_eq_of_lt hy2] at hmod
  have hother : (y.2.1, y.2.2) = (y₀.2.1, y₀.2.2) :=
    congrArg (Prod.snd : ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2) →
      ZMod (q ^ 2) × ZMod (r ^ 2)) hshifteq
  have hyy : y = y₀ := by
    apply eq_of_low_top _ htop _ _ _ _
    · rw [hylow, hy₀low]
    · unfold lowQ; rw [show y.2.1 = y₀.2.1 from congrArg Prod.fst hother]
    · unfold topQ; rw [show y.2.1 = y₀.2.1 from congrArg Prod.fst hother]
    · unfold lowR; rw [show y.2.2 = y₀.2.2 from congrArg Prod.snd hother]
    · unfold topR; rw [show y.2.2 = y₀.2.2 from congrArg Prod.snd hother]
  have hzz : z = insertComp c'₀ 0 := by rw [hz_eq, hc'eq]
  exact Prod.ext (Subtype.ext hyy) (Subtype.ext hzz)

/-- **周期折叠双岸提回**（216 §3 / 222 §2）：周期岸商补集 +
源岸公共补集 ⇒ 原两岸都有补集。 -/
theorem period_fold_tiles (hp : p.Prime)
    {X Y : Finset (Sq p q r)} (hper : PeriodP X)
    {C' D' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hD : SquareMissing.TilesWith (X.image quotP) D')
    (hC : CommonResetComplement Y C') :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  ⟨⟨quotComp D', tilesWith_quotComp_of_periodP hp hper hD⟩,
    ⟨resetComp C', tilesWith_resetComp_of_common hp hC⟩⟩


/-! ## 7. 含 2 真调用例 -/

/-- 一维全集谱表。 -/
theorem spectralTable_univ {n : ℕ} [NeZero n] :
    IsSpectralTable (fun x y : ZMod n => ZMod.stdAddChar (x * y))
      Finset.univ Finset.univ := by
  refine ⟨rfl, ?_⟩
  intro y _ z _ hne
  have hd : z - y ≠ 0 := sub_ne_zero.mpr hne.symm
  unfold Selector.gram
  rw [sum_congr rfl (g := fun x : ZMod n => ZMod.stdAddChar (x * (z - y)))
    (fun x _ => by
      rw [star_stdAddChar_mul]
      congr 1
      ring)]
  -- ∑ x, ψ (x * (z-y)) = 0，ψ 为非平凡加性特征
  set ψ : AddChar (ZMod n) ℂ :=
    ZMod.stdAddChar.compAddMonoidHom
      { toFun := fun x => x * (z - y)
        map_zero' := by simp
        map_add' := fun a b => by ring } with hψdef
  have hψ : ψ ≠ 1 := by
    intro h1
    apply hd
    have h2 : ZMod.stdAddChar (z - y) = 1 := by
      have h3 := AddChar.ext_iff.mp h1 1
      simpa [ψ] using h3
    have h4 : (ZMod.stdAddChar (1 : ZMod n)) ^ (z - y).val = 1 := by
      rw [← stdAddChar_natCast_pow, ZMod.natCast_zmod_val]
      exact h2
    have hdvd : n ∣ (z - y).val :=
      ((CoarseChar.prim n).pow_eq_one_iff_dvd _).mp h4
    have hlt : (z - y).val < n := ZMod.val_lt _
    have hval : (z - y).val = 0 := by
      rcases Nat.eq_zero_or_pos (z - y).val with h | h
      · exact h
      · exact absurd (Nat.le_of_dvd h hdvd) (not_le.mpr hlt)
    have h5 : ((z - y).val : ZMod n) = 0 := by rw [hval]; simp
    rwa [ZMod.natCast_zmod_val] at h5
  have hsum := AddChar.sum_eq_zero_of_ne_one hψ
  rw [← hsum]
  apply sum_congr rfl
  intro x _
  rfl

/-- 例一（含 2）：全集对全集在 `Sq 2 3 5`，三轴共同纯顶，
真经共指标平方整除与交叉整除入口。 -/
theorem example_common_pureTop_sq_dvd :
    (2 * 3) ^ 2 ∣ (Finset.univ : Finset (Sq 2 3 5)).card ∧
    2 ^ 2 * 3 * 5 ∣ (Finset.univ : Finset (Sq 2 3 5)).card ∧
    (Finset.univ : Finset (Sq 2 3 5)).card = 900 := by
  have hs : IsSpectralPair (Finset.univ : Finset (Sq 2 3 5))
      (Finset.univ : Finset (Sq 2 3 5)) := by
    have h := spectralPair_product (spectralTable_univ (n := 2 ^ 2))
      (spectralTable_univ (n := 3 ^ 2)) (spectralTable_univ (n := 5 ^ 2))
    simpa using h
  have hP : PureTopP (Finset.univ : Finset (Sq 2 3 5)) :=
    ⟨(0, 0, 0), mem_univ _, (2, 0, 0), mem_univ _, rfl, by decide, by decide⟩
  have hQ : PureTopQ (Finset.univ : Finset (Sq 2 3 5)) :=
    ⟨(0, 0, 0), mem_univ _, (0, 3, 0), mem_univ _, rfl, rfl, by decide,
      by decide⟩
  have hR : PureTopR (Finset.univ : Finset (Sq 2 3 5)) :=
    ⟨(0, 0, 0), mem_univ _, (0, 0, 5), mem_univ _, rfl, rfl, by decide,
      by decide⟩
  refine ⟨sq_mul_sq_dvd_card_of_common_pureTopPQ (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hs hP hP hQ hQ,
    dvd_card_of_crossed_pureTop (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hs hP hP hQ hR, ?_⟩
  simp [Finset.card_univ, Fintype.card_prod, ZMod.card]

theorem exPerX_mem {y : Sq 2 3 5} (hy : y ∈ exPerX) :
    y.2 = (0, 0) ∧ lowP y = 0 := by
  obtain ⟨hy1, hy23⟩ := mem_product.mp hy
  obtain ⟨j, hj, hjy⟩ := mem_image.mp hy1
  rw [mem_range] at hj
  obtain ⟨hy2, hy3⟩ := mem_product.mp hy23
  rw [mem_singleton] at hy2 hy3
  constructor
  · exact Prod.ext hy2 hy3
  · unfold lowP
    rw [← hjy, ZMod.val_natCast_of_lt (by omega)]
    omega

theorem exPerY_mem {y : Sq 2 3 5} (hy : y ∈ exPerY) :
    y.2 = (0, 0) ∧ topP y = 0 := by
  obtain ⟨hy1, hy23⟩ := mem_product.mp hy
  obtain ⟨j, hj, hjy⟩ := mem_image.mp hy1
  rw [mem_range] at hj
  obtain ⟨hy2, hy3⟩ := mem_product.mp hy23
  rw [mem_singleton] at hy2 hy3
  constructor
  · exact Prod.ext hy2 hy3
  · unfold topP
    rw [← hjy, ZMod.val_natCast_of_lt (by omega)]
    omega

/-- 例二（含 2）：batch1 周期例真经公共补集提回入口，
原两岸都铺砌。 -/
theorem example_period_carry_tiles :
    SquareMissing.TilesG exPerX ∧ SquareMissing.TilesG exPerY := by
  apply period_fold_tiles (p := 2) (by decide) exPer_period
  · -- 商岸单点，全集为补集
    have himg : exPerX.image quotP = {(0 : ZMod 2 × ZMod (3 ^ 2) × ZMod (5 ^ 2))} := by
      apply Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      constructor
      · exact ⟨quotP ((0, 0, 0) : Sq 2 3 5),
          mem_image.mpr ⟨(0, 0, 0), by
            unfold exPerX
            exact mem_product.mpr ⟨mem_image.mpr ⟨0, by decide, by simp⟩,
              mem_product.mpr ⟨mem_singleton_self 0, mem_singleton_self 0⟩⟩,
            rfl⟩⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        obtain ⟨hy2, hylow⟩ := exPerX_mem hy
        unfold quotP
        rw [hylow]
        simp [hy2]
    rw [himg]
    exact tilesWith_singleton_univ 0
  · -- 每低位片重置像单点，同一全集补集服务一切片
    intro s hs
    have himg : (lowSliceP exPerY s).image (shiftedReset 0) =
        {(0 : ZMod 2 × ZMod (3 ^ 2) × ZMod (5 ^ 2))} := by
      apply Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      constructor
      · refine ⟨shiftedReset 0 (((s : ℕ) : ZMod (2 ^ 2)), 0, 0),
          mem_image.mpr ⟨(((s : ℕ) : ZMod (2 ^ 2)), 0, 0), ?_, rfl⟩⟩
        apply mem_filter.mpr
        constructor
        · unfold exPerY
          exact mem_product.mpr ⟨mem_image.mpr ⟨s, mem_range.mpr hs, rfl⟩,
            mem_product.mpr ⟨mem_singleton_self 0, mem_singleton_self 0⟩⟩
        · unfold lowP
          simp only
          rw [ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt hs]
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        obtain ⟨hyY, -⟩ := mem_filter.mp hy
        obtain ⟨hy2, hytop⟩ := exPerY_mem hyY
        unfold shiftedReset
        rw [hytop]
        simp [hy2]
    rw [himg]
    exact tilesWith_singleton_univ 0

/-! ## 验收：签名与公理 -/

#check @scaledTopMoment_cube_eq_zero_of_fullPrim
#check @cube_peeling_scaled_of_fullPrim
#check @sq_dvd_card_of_common_pureTopP
#check @sq_dvd_card_of_common_pureTopQ
#check @sq_dvd_card_of_common_pureTopR
#check @sq_mul_sq_dvd_card_of_common_pureTopPQ
#check @dvd_card_of_crossed_pureTop
#check @pureTopQ_of_cyclicModel
#check @pureTopR_of_cyclicModel
#check @pureTopP_of_cyclicModel
#check @CyclicClassification214
#check @cube_lineUnion_or_pureTopQR_of_gap
#check @periodP_of_not_pureTopQR_of_gap
#check @crossed_lineUnion_of_gap
#check @CrossedWedge215
#check @not_pureTopP_switchSet
#check @scaledTopMoment_switchSet_zero_ne_zero
#check @card_filter_topR_switchSet
#check @tilesWith_quotComp_of_periodP
#check @tilesWith_resetComp_of_common
#check @period_fold_tiles
#check @example_common_pureTop_sq_dvd
#check @example_period_carry_tiles

#print axioms scaledTopMoment_cube_eq_zero_of_fullPrim
#print axioms cube_peeling_scaled_of_fullPrim
#print axioms sq_dvd_card_of_common_pureTopP
#print axioms sq_mul_sq_dvd_card_of_common_pureTopPQ
#print axioms dvd_card_of_crossed_pureTop
#print axioms pureTopQ_of_cyclicModel
#print axioms cube_lineUnion_or_pureTopQR_of_gap
#print axioms periodP_of_not_pureTopQR_of_gap
#print axioms crossed_lineUnion_of_gap
#print axioms not_pureTopP_switchSet
#print axioms scaledTopMoment_switchSet_zero_ne_zero
#print axioms card_filter_topR_switchSet
#print axioms tilesWith_quotComp_of_periodP
#print axioms tilesWith_resetComp_of_common
#print axioms period_fold_tiles
#print axioms example_common_pureTop_sq_dvd
#print axioms example_period_carry_tiles

end PaqBRC.SquareBatch2A
