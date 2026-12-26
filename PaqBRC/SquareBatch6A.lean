module

public import PaqBRC.SquareBatch5A
public import PaqBRC.SquareBatch4C

@[expose] public section

/-!
# 三平方支线第六批 A 路：215/216 卡点本体推进

纸稿：`~/workspace/fuglede_square/纸稿/note-215.md`（§3 单位锚、
§5 错误一元排除与正确一元图册、§6 图册打包及 dependency-removal
替换段）、`note-216.md`（§2 二元开关、§3 二元整周期小包）。
分支图 `BRANCH_MAP_SQUARE.md` 第五批节只读。输入：
`PaqBRC.SquareBatch5A`（`AtlasSupply215` /
`UnitAdditiveSupply215` / `PeriodWedgeExit215` /
`SwitchDichotomy216` / `SwitchBinSeparation216` 精确签名、
cap 饱和、图册打包、单位加性⇒周期）、`PaqBRC.SquareBatch4C`
（`CommonComplement122` 公共补集核心与奇/二元分流）。
环境恒为 `Sq p q r = ZMod (p^2) × ZMod (q^2) × ZMod (r^2)`，
`p q r` 两两不同素数（允许 2）；不添大小门槛、点数假设。
门槛线不动；只新建本文件，不改已有文件。

## 旧签名审计（先于推进）

逐项对照纸稿与 5A 签名，未发现字面为假/误述，不需反例修正：
`AtlasSupply215` 的图册结论与 215 §5–§6（unit-bearing 片正确
一元图册 + unitless 片图册形，`b₀` 可依赖 `(i,δ)`）一致；
`UnitAdditiveSupply215` 与 §3（交叉锚⇒对岸单位指示 bin 加性）
一致；`PeriodWedgeExit215` 的周期轴可为 2，纸稿 §6 末段与
216 §3 均单独处理二元整周期，签名未漏此情形；
`SwitchDichotomy216` 中 `U` 不要求真非空，但 4B
`binMoment_switchCube_ne_zero` 对任意 `U`、真非空 `V` 均给
非零，故不构成误述；`SwitchBinSeparation216` 结论
`binMoment = 0` 与 216 §2 合并权重 `C` 顶周期一致。
审计只排除字面误述，不声称任一供给已证或可满足。

## 本文件真证（无 sorry / admit / 占位 / 改命题 / 结论塞回假设）

1. **215 §5–§6 正确一元片图册本体**：`B` 低一元片 + 质量
   `qr` + 无纯 `C` 顶 ⇒ 该片图册形（cap 饱和给立方基数
   `pq`，`(topP, topQ)` 投影单射由无纯 `C` 顶保证，基数
   逼满射）；镜像 `C` 低一元片。于是 `AtlasSupply215` 缩到
   片二分供给 `AtlasSliceSupply215`（每片或正确一元、或
   unitless 图册形），蕴含真证。剩余：错误一元
   dependency-removal 排除、正确一元全局化（每 unit-bearing
   片确为正确一元）、unitless 片图册形——三者恰是新供给内容。
2. **215 §3 分数循环消去 + Galois 分离**：线并立方内折叠
   权重 = 单位指示 + 只依赖一顶坐标的分数项（`P/R` 线并时
   分数项只依赖 `B` 顶，`P/Q` 线并时只依赖 `C` 顶），故混合
   bin 矩（两频率皆非平凡）恰等于单位指示混合矩；混合矩全零
   的有理表经两次相对 Galois 分离（`coeff_eq_of_prime_sum`）
   为加性表。于是 `UnitAdditiveSupply215` 缩到混合 bin 矩
   供给 `MixedBinMomentSupply215`。剩余：交叉锚矩零
   （4B `foldMoment_eq_zero_of_unit_anchor` 已证单频率）经
   Galois 共轭 + bin 分离推广到全部混合 bin 矩。
3. **215 §3/§6 整顶周期出口接 4C**：`PeriodWedgeExit215`
   由三轴公共补集族 `CommonComplement122` 真证（周期轴
   rotate 到首轴 + 4C 提回核心），并给出奇轴 207 / 二元
   216 §3 供给的合流版。剩余恰为 207 canonical 与二元
   公共补集本体（4C 已登记），本文件不再重复登记为新卡点。
4. **216 §2 开关平面二分本体（全证）**：平面差加性经
   swap23 搬到 3A `plane_diff_additive`（满阶差矩零输入），
   平面不交（无纯二元顶）+ 组合二分 ⇒ 或两平面皆加性
   （⇒ 立方为 `P/R` 线并，与非线并假设矛盾）、或字面
   开关形。`SwitchDichotomy216` 无条件成立
   （`switchDichotomy216_proved`）。
5. **216 §2 bin 分离缩减**：合并权重 `C` 顶周期 ⇒ bin 矩
   为零（几何和消去）；`SwitchBinSeparation216` 缩到合并
   周期供给 `SwitchMergedPeriodic216`。剩余：对岸单位图
   比较⇒合并权重周期（216 §2 本体）。

## 最小缺失式（显式 Prop，未证，不冒充闭合）

* `AtlasSliceSupply215`：片二分（错误一元排除 + 正确一元
  全局化 + unitless 图册）。
* `MixedBinMomentSupply215`：锚矩零的 Galois/bin 分离推广。
* 周期出口剩余：`CommonComplement122` 族（207 / 216 §3，
  见 4C 登记）。
* `SwitchMergedPeriodic216`：单位图比较⇒合并权重周期。
-/

namespace PaqBRC.SquareBatch6A

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch3A PaqBRC.SquareBatch4B PaqBRC.SquareBatch5A
  PaqBRC.SquareBatch4C

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 坐标刻画工具 -/

theorem coordQ_eq_iff {x : Sq p q r} {b j : ℕ} (hb : b < q)
    (hj : j < q) :
    x.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2)) ↔
      lowQ x = b ∧ topQ x = j := by
  constructor
  · intro h
    constructor
    · unfold lowQ
      rw [h, val_mkCoord hb hj, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hb]
    · unfold topQ
      rw [h, val_mkCoord hb hj,
        Nat.add_mul_div_left _ _ (lt_of_le_of_lt (Nat.zero_le b) hb),
        Nat.div_eq_of_lt hb, zero_add]
  · rintro ⟨h1, h2⟩
    rw [coordQ_eq_cast x, h1, h2]

theorem coordR_eq_iff {x : Sq p q r} {c t : ℕ} (hc : c < r)
    (ht : t < r) :
    x.2.2 = ((c + r * t : ℕ) : ZMod (r ^ 2)) ↔
      lowR x = c ∧ topR x = t := by
  constructor
  · intro h
    constructor
    · unfold lowR
      rw [h, val_mkCoord hc ht, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hc]
    · unfold topR
      rw [h, val_mkCoord hc ht,
        Nat.add_mul_div_left _ _ (lt_of_le_of_lt (Nat.zero_le c) hc),
        Nat.div_eq_of_lt hc, zero_add]
  · rintro ⟨h1, h2⟩
    rw [coordR_eq_cast x, h1, h2]

theorem coordP_eq_iff {x : Sq p q r} {a i : ℕ} (ha : a < p)
    (hi : i < p) :
    x.1 = ((a + p * i : ℕ) : ZMod (p ^ 2)) ↔
      lowP x = a ∧ topP x = i := by
  constructor
  · intro h
    constructor
    · unfold lowP
      rw [h, val_mkCoord ha hi, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha]
    · unfold topP
      rw [h, val_mkCoord ha hi,
        Nat.add_mul_div_left _ _ (lt_of_le_of_lt (Nat.zero_le a) ha),
        Nat.div_eq_of_lt ha, zero_add]
  · rintro ⟨h1, h2⟩
    rw [coordP_eq_cast x, h1, h2]

/-- 点由低/顶六数字重构为 `mkTop`。 -/
theorem eq_mkTop_of_digits {x : Sq p q r} {a b c i j t : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r)
    (hi : i < p) (hj : j < q) (ht : t < r)
    (h1 : lowP x = a) (h2 : topP x = i) (h3 : lowQ x = b)
    (h4 : topQ x = j) (h5 : lowR x = c) (h6 : topR x = t) :
    x = mkTop (p := p) (q := q) (r := r) a b c i j t := by
  apply eq_of_low_top
  · rw [h1, lowP_mkTop ha hi]
  · rw [h2, topP_mkTop ha hi]
  · rw [h3, lowQ_mkTop hb hj]
  · rw [h4, topQ_mkTop hb hj]
  · rw [h5, lowR_mkTop hc ht]
  · rw [h6, topR_mkTop hc ht]

/-! ## 1. 215 §5–§6：正确一元片图册本体 -/

/-- `X` 侧单片图册形（固定 `A` 低位 `u` 的 `AtlasX215` 分量）。 -/
def AtlasSliceX (S : Finset (Sq p q r)) (u : ℕ) : Prop :=
  ∀ i < p, ∀ δ < r, ∃ b₀ < q,
    (∀ x ∈ S, lowP x = u → topP x = i → lowR x = δ → lowQ x = b₀) ∧
    ∀ j < q,
      ∃! x : Sq p q r, x ∈ S ∧ lowP x = u ∧ topP x = i ∧
        lowR x = δ ∧ topQ x = j ∧ lowQ x = b₀

/-- `Y` 侧单片图册形（固定 `A` 低位 `s` 的 `AtlasY215` 分量）。 -/
def AtlasSliceY (S : Finset (Sq p q r)) (s : ℕ) : Prop :=
  ∀ i < p, ∀ b < q, ∃ c₀ < r,
    (∀ y ∈ S, lowP y = s → topP y = i → lowQ y = b → lowR y = c₀) ∧
    ∀ t < r,
      ∃! y : Sq p q r, y ∈ S ∧ lowP y = s ∧ topP y = i ∧
        lowQ y = b ∧ topR y = t ∧ lowR y = c₀

/-- 立方基数（`X` 侧）：`B` 低一元片质量 `qr`、无纯 `C` 顶
⇒ 每 `(u, b₀, δ)` 立方恰 `pq` 点（cap 饱和逐 `B` 顶求和）。 -/
theorem card_cube_eq_of_lowQ_unary (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} (hnot : ¬ PureTopR S)
    {u b₀ : ℕ} (hb₀ : b₀ < q) (hunary : SliceLowQUnary S u b₀)
    (hmass : ∑ h : Haddr q r, foldWeight S u h = (q : ℚ) * r)
    {δ : ℕ} (hδ : δ < r) :
    (cube S u b₀ δ).card = p * q := by
  classical
  have hfiber : ∀ j < q, ∀ t < r,
      ((cube S u b₀ δ).filter
        (fun x => (topQ x, topR x) = (j, t))).card =
        foldCount S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((δ + r * t : ℕ) : ZMod (r ^ 2))) := by
    intro j hj t ht
    unfold foldCount cube
    congr 1
    ext x
    simp only [mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hxS, hxu, -, hxδ⟩, hxj, hxt⟩
      refine ⟨hxS, hxu, Prod.ext ?_ ?_⟩
      · exact (coordQ_eq_iff hb₀ hj).mpr
          ⟨hunary x hxS hxu, hxj⟩
      · exact (coordR_eq_iff hδ ht).mpr ⟨hxδ, hxt⟩
    · rintro ⟨hxS, hxu, hx2⟩
      have hβ := (coordQ_eq_iff hb₀ hj).mp (congrArg Prod.fst hx2)
      have hγ := (coordR_eq_iff hδ ht).mp (congrArg Prod.snd hx2)
      exact ⟨⟨hxS, hxu, hβ.1, hγ.1⟩, hβ.2, hγ.2⟩
  have hcard : (cube S u b₀ δ).card =
      ∑ j ∈ range q, ∑ t ∈ range r,
        foldCount S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((δ + r * t : ℕ) : ZMod (r ^ 2))) := by
    rw [card_eq_sum_card_fiberwise
      (s := cube S u b₀ δ) (t := range q ×ˢ range r)
      (f := fun x => (topQ x, topR x))
      (fun x _ => mem_product.mpr
        ⟨mem_range.mpr (topQ_lt hq x), mem_range.mpr (topR_lt hr x)⟩),
      Finset.sum_product]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro t ht
    exact hfiber j (mem_range.mp hj) t (mem_range.mp ht)
  have hsumj : ∀ j < q,
      ∑ t ∈ range r,
        foldCount S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((δ + r * t : ℕ) : ZMod (r ^ 2))) = p := by
    intro j hj
    have hcap := capR_eq_one_of_lowQ_unary hp hq hr hnot hb₀ hunary
      hmass hj hδ
    have hsum : ((∑ t ∈ range r,
        foldCount S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((δ + r * t : ℕ) : ZMod (r ^ 2))) : ℕ) : ℚ) = p := by
      rw [Nat.cast_sum]
      have heq : ∀ t ∈ range r,
          (foldCount S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
            ((δ + r * t : ℕ) : ZMod (r ^ 2))) : ℚ) =
            p * foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
              ((δ + r * t : ℕ) : ZMod (r ^ 2))) := by
        intro t _
        unfold foldWeight
        field_simp
      rw [sum_congr rfl heq, ← Finset.mul_sum, hcap, mul_one]
    exact_mod_cast hsum
  rw [hcard, sum_congr rfl (fun j hj => hsumj j (mem_range.mp hj)),
    sum_const, card_range, smul_eq_mul, mul_comm]

/-- 立方基数（`Y` 侧镜像）：`C` 低一元片质量 `qr`、无纯
`B` 顶 ⇒ 每 `(s, b, c₀)` 立方恰 `pr` 点。 -/
theorem card_cube_eq_of_lowR_unary (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} (hnot : ¬ PureTopQ S)
    {s c₀ : ℕ} (hc₀ : c₀ < r) (hunary : SliceLowRUnary S s c₀)
    (hmass : ∑ h : Haddr q r, foldWeight S s h = (q : ℚ) * r)
    {b : ℕ} (hb : b < q) :
    (cube S s b c₀).card = p * r := by
  classical
  have hfiber : ∀ j < q, ∀ t < r,
      ((cube S s b c₀).filter
        (fun y => (topQ y, topR y) = (j, t))).card =
        foldCount S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
    intro j hj t ht
    unfold foldCount cube
    congr 1
    ext y
    simp only [mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hyS, hys, hyb, -⟩, hyj, hyt⟩
      refine ⟨hyS, hys, Prod.ext ?_ ?_⟩
      · exact (coordQ_eq_iff hb hj).mpr ⟨hyb, hyj⟩
      · exact (coordR_eq_iff hc₀ ht).mpr
          ⟨hunary y hyS hys, hyt⟩
    · rintro ⟨hyS, hys, hy2⟩
      have hβ := (coordQ_eq_iff hb hj).mp (congrArg Prod.fst hy2)
      have hγ := (coordR_eq_iff hc₀ ht).mp (congrArg Prod.snd hy2)
      exact ⟨⟨hyS, hys, hβ.1, hγ.1⟩, hβ.2, hγ.2⟩
  have hcard : (cube S s b c₀).card =
      ∑ t ∈ range r, ∑ j ∈ range q,
        foldCount S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
    rw [card_eq_sum_card_fiberwise
      (s := cube S s b c₀) (t := range q ×ˢ range r)
      (f := fun y => (topQ y, topR y))
      (fun y _ => mem_product.mpr
        ⟨mem_range.mpr (topQ_lt hq y), mem_range.mpr (topR_lt hr y)⟩),
      Finset.sum_product_right]
    apply sum_congr rfl
    intro t ht
    apply sum_congr rfl
    intro j hj
    exact hfiber j (mem_range.mp hj) t (mem_range.mp ht)
  have hsumt : ∀ t < r,
      ∑ j ∈ range q,
        foldCount S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = p := by
    intro t ht
    have hcap := capQ_eq_one_of_lowR_unary hp hq hr hnot hc₀ hunary
      hmass hb ht
    have hsum : ((∑ j ∈ range q,
        foldCount S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) : ℕ) : ℚ) = p := by
      rw [Nat.cast_sum]
      have heq : ∀ j ∈ range q,
          (foldCount S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) : ℚ) =
            p * foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
        intro j _
        unfold foldWeight
        field_simp
      rw [sum_congr rfl heq, ← Finset.mul_sum, hcap, mul_one]
    exact_mod_cast hsum
  rw [hcard, sum_congr rfl (fun t ht => hsumt t (mem_range.mp ht)),
    sum_const, card_range, smul_eq_mul, mul_comm]

/-- **215 §5–§6 正确一元片图册（X 侧）**：`B` 低一元片 +
质量 `qr` + 无纯 `C` 顶 ⇒ 单片图册形。纸稿：「in every
fixed C-low, the old μ_u points describe a graph of C-top over
every A-top and B-top」。 -/
theorem atlasSliceX_of_lowQ_unary (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} (hnot : ¬ PureTopR S)
    {u b₀ : ℕ} (hu : u < p) (hb₀ : b₀ < q)
    (hunary : SliceLowQUnary S u b₀)
    (hmass : ∑ h : Haddr q r, foldWeight S u h = (q : ℚ) * r) :
    AtlasSliceX S u := by
  classical
  intro i hi δ hδ
  refine ⟨b₀, hb₀, fun x hxS hxu _ _ => hunary x hxS hxu, ?_⟩
  intro j hj
  -- 立方 (topP, topQ) 投影单射（无纯 C 顶）且基数 pq ⇒ 满射
  have hcard := card_cube_eq_of_lowQ_unary hp hq hr hnot hb₀ hunary
    hmass hδ
  have hinj : Set.InjOn (fun x : Sq p q r => (topP x, topQ x))
      ((cube S u b₀ δ : Finset (Sq p q r)) : Set (Sq p q r)) := by
    intro x hx x' hx' hEq
    simp only [mem_coe, cube, mem_filter] at hx hx'
    obtain ⟨hxS, hxu, hxb, hxδ⟩ := hx
    obtain ⟨hx'S, hx'u, hx'b, hx'δ⟩ := hx'
    have htopP : topP x = topP x' := congrArg Prod.fst hEq
    have htopQ : topQ x = topQ x' := congrArg Prod.snd hEq
    by_contra hne
    apply hnot
    refine ⟨x, hxS, x', hx'S, ?_, ?_, by rw [hxδ, hx'δ], ?_⟩
    · rw [coordP_eq_cast x, coordP_eq_cast x', hxu, hx'u, htopP]
    · rw [coordQ_eq_cast x, coordQ_eq_cast x', hxb, hx'b, htopQ]
    · intro htopR
      exact hne (eq_of_low_top (by rw [hxu, hx'u]) htopP
        (by rw [hxb, hx'b]) htopQ (by rw [hxδ, hx'δ]) htopR)
  have himage : (cube S u b₀ δ).image (fun x => (topP x, topQ x)) =
      range p ×ˢ range q := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, -, rfl⟩ := mem_image.mp hy
      exact mem_product.mpr
        ⟨mem_range.mpr (topP_lt hp x), mem_range.mpr (topQ_lt hq x)⟩
    · rw [card_product, card_range, card_range,
        card_image_of_injOn hinj, hcard]
  have hmem : (i, j) ∈ (cube S u b₀ δ).image
      (fun x => (topP x, topQ x)) := by
    rw [himage]
    exact mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩
  obtain ⟨x, hxcube, hxij⟩ := mem_image.mp hmem
  obtain ⟨hxS, hxu, hxb, hxδ⟩ := mem_filter.mp hxcube
  have htopP : topP x = i := congrArg Prod.fst hxij
  have htopQ : topQ x = j := congrArg Prod.snd hxij
  refine ⟨x, ⟨hxS, hxu, htopP, hxδ, htopQ, hxb⟩, ?_⟩
  intro x' hx'
  obtain ⟨hx'S, hx'u, hx'i, hx'δ, hx'j, hx'b⟩ := hx'
  by_contra hne
  apply hnot
  refine ⟨x', hx'S, x, hxS, ?_, ?_, by rw [hx'δ, hxδ], ?_⟩
  · rw [coordP_eq_cast x', coordP_eq_cast x, hx'u, hxu, hx'i, htopP]
  · rw [coordQ_eq_cast x', coordQ_eq_cast x, hx'b, hxb, hx'j, htopQ]
  · intro htopR
    exact hne (eq_of_low_top (by rw [hx'u, hxu]) (by rw [hx'i, htopP])
      (by rw [hx'b, hxb]) (by rw [hx'j, htopQ])
      (by rw [hx'δ, hxδ]) htopR)

/-- **215 §5–§6 正确一元片图册（Y 侧镜像）**：`C` 低一元片 +
质量 `qr` + 无纯 `B` 顶 ⇒ 单片图册形。 -/
theorem atlasSliceY_of_lowR_unary (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} (hnot : ¬ PureTopQ S)
    {s c₀ : ℕ} (hs : s < p) (hc₀ : c₀ < r)
    (hunary : SliceLowRUnary S s c₀)
    (hmass : ∑ h : Haddr q r, foldWeight S s h = (q : ℚ) * r) :
    AtlasSliceY S s := by
  classical
  intro i hi b hb
  refine ⟨c₀, hc₀, fun y hyS hys _ _ => hunary y hyS hys, ?_⟩
  intro t ht
  have hcard := card_cube_eq_of_lowR_unary hp hq hr hnot hc₀ hunary
    hmass hb
  have hinj : Set.InjOn (fun y : Sq p q r => (topP y, topR y))
      ((cube S s b c₀ : Finset (Sq p q r)) : Set (Sq p q r)) := by
    intro y hy y' hy' hEq
    simp only [mem_coe, cube, mem_filter] at hy hy'
    obtain ⟨hyS, hys, hyb, hyc⟩ := hy
    obtain ⟨hy'S, hy's, hy'b, hy'c⟩ := hy'
    have htopP : topP y = topP y' := congrArg Prod.fst hEq
    have htopR : topR y = topR y' := congrArg Prod.snd hEq
    by_contra hne
    apply hnot
    refine ⟨y, hyS, y', hy'S, ?_, ?_, by rw [hyb, hy'b], ?_⟩
    · rw [coordP_eq_cast y, coordP_eq_cast y', hys, hy's, htopP]
    · rw [coordR_eq_cast y, coordR_eq_cast y', hyc, hy'c, htopR]
    · intro htopQ
      exact hne (eq_of_low_top (by rw [hys, hy's]) htopP
        (by rw [hyb, hy'b]) htopQ (by rw [hyc, hy'c]) htopR)
  have himage : (cube S s b c₀).image (fun y => (topP y, topR y)) =
      range p ×ˢ range r := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z, -, rfl⟩ := mem_image.mp hy
      exact mem_product.mpr
        ⟨mem_range.mpr (topP_lt hp z), mem_range.mpr (topR_lt hr z)⟩
    · rw [card_product, card_range, card_range,
        card_image_of_injOn hinj, hcard]
  have hmem : (i, t) ∈ (cube S s b c₀).image
      (fun y => (topP y, topR y)) := by
    rw [himage]
    exact mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr ht⟩
  obtain ⟨y, hycube, hyit⟩ := mem_image.mp hmem
  obtain ⟨hyS, hys, hyb, hyc⟩ := mem_filter.mp hycube
  have htopP : topP y = i := congrArg Prod.fst hyit
  have htopR : topR y = t := congrArg Prod.snd hyit
  refine ⟨y, ⟨hyS, hys, htopP, hyb, htopR, hyc⟩, ?_⟩
  intro y' hy'
  obtain ⟨hy'S, hy's, hy'i, hy'b, hy't, hy'c⟩ := hy'
  by_contra hne
  apply hnot
  refine ⟨y', hy'S, y, hyS, ?_, ?_, by rw [hy'b, hyb], ?_⟩
  · rw [coordP_eq_cast y', coordP_eq_cast y, hy's, hys, hy'i, htopP]
  · rw [coordR_eq_cast y', coordR_eq_cast y, hy'c, hyc, hy't, htopR]
  · intro htopQ
    exact hne (eq_of_low_top (by rw [hy's, hys]) (by rw [hy'i, htopP])
      (by rw [hy'b, hyb]) htopQ (by rw [hy'c, hyc])
      (by rw [hy't, htopR]))

/-- **最小卡点（215 §5 后半 + §6 前半，缩减版，未证）**：
交叉型 + `N = p²qr` + 两岸 no-cross 单位锚 ⇒ 每片或正确
一元（`X` 片 `B` 低一元 / `Y` 片 `C` 低一元）、或 unitless
图册形。缺失式：错误一元 dependency-removal 排除、正确
一元全局化、unitless 片图册形。正确一元片图册本体已在本
文件真证，cap 支错误一元排除已在 5A 真证。 -/
def AtlasSliceSupply215 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c)) →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c)) →
      PureTopP X → PureTopP Y → PureTopQ X → PureTopR Y →
      ¬ PureTopR X → ¬ PureTopQ Y →
      X.card = p ^ 2 * q * r →
      NoCrossAnchor X → NoCrossAnchor Y →
      (∀ u < p, (∃ b₀ < q, SliceLowQUnary X u b₀) ∨
        AtlasSliceX X u) ∧
      (∀ s < p, (∃ c₀ < r, SliceLowRUnary Y s c₀) ∨
        AtlasSliceY Y s)

/-- **缩减蕴含（215 图册）**：`AtlasSliceSupply215 ⇒
AtlasSupply215`，经正确一元片图册本体 + 片质量真证。 -/
theorem atlasSupply215_of_sliceSupply (hsup : AtlasSliceSupply215) :
    AtlasSupply215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY
  obtain ⟨hX, hY⟩ := hsup hp hq hr hpq hpr hqr hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY
  constructor
  · intro u hu i hi δ hδ
    rcases hX u hu with ⟨b₀, hb₀, hunary⟩ | hatlas
    · exact atlasSliceX_of_lowQ_unary hp.pos hq.pos hr.pos hnRX
        hu hb₀ hunary
        (slice_mass_eq_of_card hp hs hPY hcard hu) i hi δ hδ
    · exact hatlas i hi δ hδ
  · intro s hslt i hi b hb
    rcases hY s hslt with ⟨c₀, hc₀, hunary⟩ | hatlas
    · have hcardY : Y.card = p ^ 2 * q * r := by
        rw [← hs.card_eq, hcard]
      exact atlasSliceY_of_lowR_unary hp.pos hq.pos hr.pos hnQY
        hslt hc₀ hunary
        (slice_mass_eq_of_card hp hs.symm hPX hcardY hslt) i hi b hb
    · exact hatlas i hi b hb

/-! ## 2. 215 §3：分数循环消去 + Galois 分离 -/

theorem shiftTopP_mkTop' {a b c i j t i' : ℕ} (ha : a < p)
    (hi : i < p) (hi' : i' < p) :
    shiftTopP (mkTop (p := p) (q := q) (r := r) a b c i j t) i' =
      mkTop (p := p) (q := q) (r := r) a b c i' j t := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.zero_le a) ha
  apply eq_of_low_top
  · rw [lowP_shiftTopP hp0 _ hi', lowP_mkTop ha hi, lowP_mkTop ha hi']
  · rw [topP_shiftTopP hp0 _ hi', topP_mkTop ha hi']
  · rfl
  · rfl
  · rfl
  · rfl

theorem shiftTopQ_mkTop' {a b c i j t j' : ℕ} (hb : b < q)
    (hj : j < q) (hj' : j' < q) :
    shiftTopQ (mkTop (p := p) (q := q) (r := r) a b c i j t) j' =
      mkTop (p := p) (q := q) (r := r) a b c i j' t := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le b) hb
  apply eq_of_low_top
  · rfl
  · rfl
  · rw [lowQ_shiftTopQ hq0 _ hj', lowQ_mkTop hb hj, lowQ_mkTop hb hj']
  · rw [topQ_shiftTopQ hq0 _ hj', topQ_mkTop hb hj']
  · rfl
  · rfl

theorem shiftTopR_mkTop' {a b c i j t t' : ℕ} (hc : c < r)
    (ht : t < r) (ht' : t' < r) :
    shiftTopR (mkTop (p := p) (q := q) (r := r) a b c i j t) t' =
      mkTop (p := p) (q := q) (r := r) a b c i j t' := by
  have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le c) hc
  apply eq_of_low_top
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [lowR_shiftTopR hr0 _ ht', lowR_mkTop hc ht, lowR_mkTop hc ht']
  · rw [topR_shiftTopR hr0 _ ht', topR_mkTop hc ht']

theorem shiftTopP_eq_of_mem_lineP {x z : Sq p q r} (hx : x ∈ lineP z)
    {i : ℕ} (hi : i < p) : shiftTopP x i = shiftTopP z i := by
  obtain ⟨i₀, hi₀, hxi₀⟩ := mem_image.mp hx
  rw [mem_range] at hi₀
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.zero_le i) hi
  apply eq_of_low_top
  · rw [lowP_shiftTopP hp0 x hi, lowP_shiftTopP hp0 z hi, ← hxi₀,
      lowP_shiftTopP hp0 z hi₀]
  · rw [topP_shiftTopP hp0 x hi, topP_shiftTopP hp0 z hi]
  · show lowQ x = lowQ z
    rw [← hxi₀]
    rfl
  · show topQ x = topQ z
    rw [← hxi₀]
    rfl
  · show lowR x = lowR z
    rw [← hxi₀]
    rfl
  · show topR x = topR z
    rw [← hxi₀]
    rfl

theorem shiftTopR_eq_of_mem_lineR {x z : Sq p q r} (hx : x ∈ lineR z)
    {t : ℕ} (ht : t < r) : shiftTopR x t = shiftTopR z t := by
  obtain ⟨t₀, ht₀, hxt₀⟩ := mem_image.mp hx
  rw [mem_range] at ht₀
  have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le t) ht
  apply eq_of_low_top
  · show lowP x = lowP z
    rw [← hxt₀]
    rfl
  · show topP x = topP z
    rw [← hxt₀]
    rfl
  · show lowQ x = lowQ z
    rw [← hxt₀]
    rfl
  · show topQ x = topQ z
    rw [← hxt₀]
    rfl
  · rw [lowR_shiftTopR hr0 x ht, lowR_shiftTopR hr0 z ht, ← hxt₀,
      lowR_shiftTopR hr0 z ht₀]
  · rw [topR_shiftTopR hr0 x ht, topR_shiftTopR hr0 z ht]

/-- 线并立方内过真点的分划线形：`P` 线或 `R` 线（过该点）。 -/
theorem exists_linePR_of_mem_cube {S : Finset (Sq p q r)} {a b c : ℕ}
    {lines : Finset (Finset (Sq p q r))}
    (hline : ∀ ℓ ∈ lines, (∃ z, ℓ = lineP z) ∨ (∃ z, ℓ = lineR z))
    (hSeq : cube S a b c = lines.biUnion id)
    {x : Sq p q r} (hx : x ∈ cube S a b c) :
    ∃ ℓ ∈ lines, ℓ ⊆ S ∧ x ∈ ℓ ∧ (ℓ = lineP x ∨ ℓ = lineR x) := by
  rw [hSeq] at hx
  obtain ⟨ℓ, hℓ, hxℓ⟩ := mem_biUnion.mp hx
  have hℓsub : ℓ ⊆ S := by
    intro z hz
    have : z ∈ cube S a b c := by
      rw [hSeq]
      exact mem_biUnion.mpr ⟨ℓ, hℓ, hz⟩
    exact (mem_filter.mp this).1
  refine ⟨ℓ, hℓ, hℓsub, hxℓ, ?_⟩
  rcases hline ℓ hℓ with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · left
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      rw [mem_range] at hi
      exact mem_image.mpr ⟨i, mem_range.mpr hi,
        shiftTopP_eq_of_mem_lineP hxℓ hi⟩
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      rw [mem_range] at hi
      exact mem_image.mpr ⟨i, mem_range.mpr hi,
        (shiftTopP_eq_of_mem_lineP hxℓ hi).symm⟩
  · right
    ext y
    constructor
    · intro hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      rw [mem_range] at ht
      exact mem_image.mpr ⟨t, mem_range.mpr ht,
        shiftTopR_eq_of_mem_lineR hxℓ ht⟩
    · intro hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      rw [mem_range] at ht
      exact mem_image.mpr ⟨t, mem_range.mpr ht,
        (shiftTopR_eq_of_mem_lineR hxℓ ht).symm⟩

/-- 折叠计数 = 立方内固定 `(j,t)` 的 `A` 顶标签数。 -/
theorem foldCount_eq_card_filter_mkTop (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} {a b c j t : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r) (hj : j < q) (ht : t < r) :
    foldCount S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) =
      ((range p).filter (fun i =>
        mkTop (p := p) (q := q) (r := r) a b c i j t ∈ S)).card := by
  classical
  unfold foldCount
  apply Finset.card_bij (fun x _ => topP x)
  · intro x hx
    obtain ⟨hxS, hxa, hx2⟩ := mem_filter.mp hx
    have hβ := (coordQ_eq_iff hb hj).mp (congrArg Prod.fst hx2)
    have hγ := (coordR_eq_iff hc ht).mp (congrArg Prod.snd hx2)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (topP_lt hp x), ?_⟩
    have heq : mkTop (p := p) (q := q) (r := r) a b c (topP x) j t = x :=
      (eq_mkTop_of_digits ha hb hc (topP_lt hp x) hj ht
        hxa rfl hβ.1 hβ.2 hγ.1 hγ.2).symm
    rw [heq]
    exact hxS
  · intro x hx x' hx' hEq
    obtain ⟨-, hxa, hx2⟩ := mem_filter.mp hx
    obtain ⟨-, hx'a, hx'2⟩ := mem_filter.mp hx'
    have hβ := (coordQ_eq_iff hb hj).mp (congrArg Prod.fst hx2)
    have hγ := (coordR_eq_iff hc ht).mp (congrArg Prod.snd hx2)
    have hβ' := (coordQ_eq_iff hb hj).mp (congrArg Prod.fst hx'2)
    have hγ' := (coordR_eq_iff hc ht).mp (congrArg Prod.snd hx'2)
    exact eq_of_low_top (by rw [hxa, hx'a]) hEq
      (by rw [hβ.1, hβ'.1]) (by rw [hβ.2, hβ'.2])
      (by rw [hγ.1, hγ'.1]) (by rw [hγ.2, hγ'.2])
  · intro i hi
    obtain ⟨hi, hiS⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    refine ⟨mkTop (p := p) (q := q) (r := r) a b c i j t,
      mem_filter.mpr ⟨hiS, lowP_mkTop ha hi _ _ _ _, rfl⟩,
      topP_mkTop ha hi _ _ _ _⟩

/-- **215 §3 分数循环分解（P/R 线并）**：折叠权重 = 单位指示
+ 只依赖 `B` 顶 `j` 的分数项。纸稿：「All fractions of ν_s
are actual C-top cycles」——分数项在 `C` 顶方向恒定。 -/
theorem exists_fracPR (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {S : Finset (Sq p q r)} {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r)
    (hLU : LineUnionPR (cube S a b c)) :
    ∃ F : ℕ → ℚ, ∀ j < q, ∀ t < r,
      foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + F j := by
  classical
  obtain ⟨lines, hline, hdisj, hSeq⟩ := hLU
  -- 固定 j：或某 t 单位（其余 t 权重为分数常数 0 或亦单位），
  -- 或无单位（计数与 t 无关）。
  have key : ∀ j < q, ∃ Fj : ℚ, ∀ t < r,
      foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + Fj := by
    intro j hj
    by_cases hunit : ∃ t < r,
        foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1
    · -- 有单位：Fj = 0，非单位 t 处权重为 0
      refine ⟨0, fun t ht => ?_⟩
      by_cases htunit :
          foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1
      · rw [unitInd_eq_one_of_foldWeight_eq_one htunit, htunit]
        norm_num
      · rw [show unitInd S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) = 0 from by
            unfold unitInd
            rw [if_neg htunit], zero_add]
        -- 权重为 0：否则真点 x 的分划线或 P（⇒单位）或 R
        -- （与单位片某 P 线分划线相交，矛盾于分划不交）
        obtain ⟨t₀, ht₀, ht₀unit⟩ := hunit
        by_contra hwne
        have hcountpos : 0 < foldCount S a
            (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
          by_contra hcon
          push Not at hcon
          have hzero : foldCount S a
              (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by omega
          unfold foldWeight at hwne
          rw [hzero] at hwne
          simp at hwne
        rw [foldCount_eq_card_filter_mkTop hp hq hr ha hb hc hj ht]
          at hcountpos
        obtain ⟨i, hi⟩ := card_pos.mp hcountpos
        obtain ⟨hi_lt, hxS⟩ := mem_filter.mp hi
        rw [mem_range] at hi_lt
        set x := mkTop (p := p) (q := q) (r := r) a b c i j t with hxdef
        have hxcube : x ∈ cube S a b c :=
          mem_filter.mpr ⟨hxS, lowP_mkTop ha hi_lt _ _ _ _,
            lowQ_mkTop hb hj _ _ _ _, lowR_mkTop hc ht _ _ _ _⟩
        obtain ⟨ℓx, hℓxlines, hℓxsub, hxℓx, hℓxform⟩ :=
          exists_linePR_of_mem_cube hline hSeq hxcube
        rcases hℓxform with hℓxP | hℓxR
        · -- P 线 ⇒ t 处单位，矛盾
          apply htunit
          have hline : ∀ i' < p, shiftTopP x i' ∈ S := by
            intro i' hi'
            apply hℓxsub
            rw [hℓxP]
            exact mem_image.mpr ⟨i', mem_range.mpr hi', rfl⟩
          have hw := (foldWeight_eq_one_iff_line hp hxS).mpr hline
          rw [lowP_mkTop ha hi_lt] at hw
          have hx2 : x.2 = (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) := rfl
          rwa [hx2] at hw
        · -- R 线：单位片 t₀ 处必有某点在 P 分划线上
          -- 否则每 i' 点都在 R 线上 ⇒ t 处亦单位
          have hcount₀ : foldCount S a
              (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t₀ : ℕ) : ZMod (r ^ 2))) = p := by
            unfold foldWeight at ht₀unit
            rw [div_eq_one_iff_eq
              (by exact_mod_cast hp.ne' : (p : ℚ) ≠ 0)] at ht₀unit
            exact_mod_cast ht₀unit
          rw [foldCount_eq_card_filter_mkTop hp hq hr ha hb hc hj ht₀]
            at hcount₀
          have hall : ∀ i' < p,
              mkTop (p := p) (q := q) (r := r) a b c i' j t₀ ∈ S := by
            intro i' hi'
            have hsub : (range p).filter (fun i =>
                mkTop (p := p) (q := q) (r := r) a b c i j t₀ ∈ S) =
                range p :=
              eq_of_subset_of_card_le (filter_subset _ _)
                (by rw [hcount₀, card_range])
            have : i' ∈ (range p).filter (fun i =>
                mkTop (p := p) (q := q) (r := r) a b c i j t₀ ∈ S) := by
              rw [hsub]
              exact mem_range.mpr hi'
            exact (mem_filter.mp this).2
          by_cases hPexists : ∃ i' < p, ∃ ℓ ∈ lines,
              ℓ ⊆ S ∧ mkTop (p := p) (q := q) (r := r) a b c i' j t₀ ∈ ℓ ∧
              ℓ = lineP (mkTop (p := p) (q := q) (r := r) a b c i' j t₀)
          · obtain ⟨i', hi', ℓ, hℓlines, hℓsub, hyℓ, hℓP⟩ := hPexists
            have hdisj : Disjoint ℓx ℓ := by
              by_cases heq : ℓx = ℓ
              · exfalso
                subst heq
                -- x ∈ lineP y ⇒ topR x = t₀，即 t = t₀，与单位/非单位矛盾
                have hxmem : x ∈ lineP
                    (mkTop (p := p) (q := q) (r := r) a b c i' j t₀) := by
                  rw [← hℓP]
                  exact hxℓx
                obtain ⟨i'', hi'', hxi''⟩ := mem_image.mp hxmem
                have htopR : topR x = t₀ := by
                  rw [← hxi'']
                  show topR (shiftTopP (mkTop (p := p) (q := q) (r := r)
                    a b c i' j t₀) i'') = t₀
                  exact topR_mkTop hc ht₀ _ _ _ _
                rw [hxdef, topR_mkTop hc ht] at htopR
                rw [htopR] at htunit
                exact htunit ht₀unit
              · exact hdisj (mem_coe.mpr hℓxlines)
                  (mem_coe.mpr hℓlines) heq
            -- 公共点 mkTop i j t₀：R 线上（shiftTopR x t₀）
            -- 与 P 线上（shiftTopP y i）同一点，矛盾于不交
            have hcommon1 : mkTop (p := p) (q := q) (r := r) a b c i j t₀ ∈
                ℓx := by
              rw [hℓxR]
              apply mem_image.mpr
              refine ⟨t₀, mem_range.mpr ht₀, ?_⟩
              rw [hxdef, shiftTopR_mkTop' hc ht ht₀]
            have hcommon2 : mkTop (p := p) (q := q) (r := r) a b c i j t₀ ∈
                ℓ := by
              rw [hℓP]
              apply mem_image.mpr
              refine ⟨i, mem_range.mpr hi_lt, ?_⟩
              rw [shiftTopP_mkTop' ha hi' hi_lt]
            exact Finset.disjoint_left.mp hdisj hcommon1 hcommon2
          · -- 无 P 线点：每 i' 点分划线为 R ⇒ t 处全点 ⇒ 单位
            push Not at hPexists
            apply htunit
            have hallt : ∀ i' < p,
                mkTop (p := p) (q := q) (r := r) a b c i' j t ∈ S := by
              intro i' hi'
              set y := mkTop (p := p) (q := q) (r := r) a b c i' j t₀
                with hydef
              have hyS : y ∈ S := hall i' hi'
              have hycube : y ∈ cube S a b c :=
                mem_filter.mpr ⟨hyS, lowP_mkTop ha hi' _ _ _ _,
                  lowQ_mkTop hb hj _ _ _ _, lowR_mkTop hc ht₀ _ _ _ _⟩
              obtain ⟨ℓy, hℓylines, hℓysub, hyℓy, hℓyform⟩ :=
                exists_linePR_of_mem_cube hline hSeq hycube
              rcases hℓyform with hℓyP | hℓyR
              · exfalso
                exact hPexists i' hi' ℓy hℓylines hℓysub hyℓy hℓyP
              · have : shiftTopR y t ∈ S := by
                  apply hℓysub
                  rw [hℓyR]
                  exact mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩
                rwa [hydef, shiftTopR_mkTop' hc ht₀ ht] at this
            have hcount : foldCount S a
                (((b + q * j : ℕ) : ZMod (q ^ 2)),
                  ((c + r * t : ℕ) : ZMod (r ^ 2))) = p := by
              rw [foldCount_eq_card_filter_mkTop hp hq hr ha hb hc hj ht]
              have hsub : (range p).filter (fun i =>
                  mkTop (p := p) (q := q) (r := r) a b c i j t ∈ S) =
                  range p := by
                apply eq_of_subset_of_card_le (filter_subset _ _)
                have hle := card_le_card (s := range p)
                  (t := (range p).filter (fun i =>
                    mkTop (p := p) (q := q) (r := r) a b c i j t ∈ S))
                  (by
                    intro i' hi'
                    rw [mem_range] at hi'
                    exact mem_filter.mpr
                      ⟨mem_range.mpr hi', hallt i' hi'⟩)
                exact hle
              rw [hsub, card_range]
            unfold foldWeight
            rw [hcount]
            field_simp
    · -- 无单位：计数与 t 无关，Fj = t=0 处权重
      push Not at hunit
      refine ⟨foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * 0 : ℕ) : ZMod (r ^ 2))), fun t ht => ?_⟩
      have hunitInd : unitInd S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
        unfold unitInd
        rw [if_neg (hunit t ht)]
      rw [hunitInd, zero_add]
      -- 计数相等：i 标签集相等（R 线搬运）
      have hset : (range p).filter (fun i =>
            mkTop (p := p) (q := q) (r := r) a b c i j t ∈ S) =
          (range p).filter (fun i =>
            mkTop (p := p) (q := q) (r := r) a b c i j 0 ∈ S) := by
        ext i
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨hi, hxS⟩
          refine ⟨hi, ?_⟩
          set x := mkTop (p := p) (q := q) (r := r) a b c i j t with hxdef
          have hxcube : x ∈ cube S a b c :=
            mem_filter.mpr ⟨hxS, lowP_mkTop ha hi _ _ _ _,
              lowQ_mkTop hb hj _ _ _ _, lowR_mkTop hc ht _ _ _ _⟩
          obtain ⟨ℓx, hℓxlines, hℓxsub, hxℓx, hℓxform⟩ :=
            exists_linePR_of_mem_cube hline hSeq hxcube
          rcases hℓxform with hℓxP | hℓxR
          · exfalso
            apply hunit t ht
            have hline : ∀ i' < p, shiftTopP x i' ∈ S := by
              intro i' hi'
              apply hℓxsub
              rw [hℓxP]
              exact mem_image.mpr ⟨i', mem_range.mpr hi', rfl⟩
            have hw := (foldWeight_eq_one_iff_line hp hxS).mpr hline
            rw [lowP_mkTop ha hi] at hw
            have hx2 : x.2 = (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) := rfl
            rwa [hx2] at hw
          · have : shiftTopR x 0 ∈ S := by
              apply hℓxsub
              rw [hℓxR]
              exact mem_image.mpr ⟨0, mem_range.mpr hr, rfl⟩
            rwa [hxdef, shiftTopR_mkTop' hc ht hr] at this
        · rintro ⟨hi, hxS⟩
          refine ⟨hi, ?_⟩
          set x := mkTop (p := p) (q := q) (r := r) a b c i j 0 with hxdef
          have hxcube : x ∈ cube S a b c :=
            mem_filter.mpr ⟨hxS, lowP_mkTop ha hi _ _ _ _,
              lowQ_mkTop hb hj _ _ _ _, lowR_mkTop hc hr _ _ _ _⟩
          obtain ⟨ℓx, hℓxlines, hℓxsub, hxℓx, hℓxform⟩ :=
            exists_linePR_of_mem_cube hline hSeq hxcube
          rcases hℓxform with hℓxP | hℓxR
          · exfalso
            apply hunit 0 hr
            have hline : ∀ i' < p, shiftTopP x i' ∈ S := by
              intro i' hi'
              apply hℓxsub
              rw [hℓxP]
              exact mem_image.mpr ⟨i', mem_range.mpr hi', rfl⟩
            have hw := (foldWeight_eq_one_iff_line hp hxS).mpr hline
            rw [lowP_mkTop ha hi] at hw
            have hx2 : x.2 = (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * 0 : ℕ) : ZMod (r ^ 2))) := rfl
            rwa [hx2] at hw
          · have : shiftTopR x t ∈ S := by
              apply hℓxsub
              rw [hℓxR]
              exact mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩
            rwa [hxdef, shiftTopR_mkTop' hc hr ht] at this
      unfold foldWeight
      rw [foldCount_eq_card_filter_mkTop hp hq hr ha hb hc hj ht,
        foldCount_eq_card_filter_mkTop hp hq hr ha hb hc hj hr, hset]
  have key' : ∀ j, ∃ Fj : ℚ, j < q → ∀ t < r,
      foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + Fj := by
    intro j
    by_cases hj : j < q
    · obtain ⟨Fj, hFj⟩ := key j hj
      exact ⟨Fj, fun _ => hFj⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose F hF using key'
  exact ⟨F, fun j hj t ht => hF j hj t ht⟩

/-- 单位指示 bin 矩（与 `binMoment` 同形，权重换单位指示）。 -/
noncomputable def unitBinMoment (S : Finset (Sq p q r))
    (a b c v w : ℕ) : ℂ :=
  ∑ j ∈ range q, ∑ t ∈ range r,
    (unitInd S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
      (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j *
      (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t

/-- **215 §3 分数消去（P/R 线并）**：混合 bin 矩 = 单位指示
混合矩（分数项只依赖 `j`，`r ∤ w` 时 `t` 几何和消去）。 -/
theorem binMoment_eq_unitBinMoment_of_lineUnionPR
    (hp : 0 < p) (hq : 0 < q) (hr : r.Prime)
    {S : Finset (Sq p q r)} {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r)
    (hLU : LineUnionPR (cube S a b c))
    {v w : ℕ} (hw : ¬ r ∣ w) :
    binMoment S a b c v w = unitBinMoment S a b c v w := by
  classical
  obtain ⟨F, hF⟩ := exists_fracPR hp hq hr.pos ha hb hc hLU
  unfold binMoment unitBinMoment
  have hdiff : (∑ j ∈ range q, ∑ t ∈ range r,
        (foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t) -
      (∑ j ∈ range q, ∑ t ∈ range r,
        (unitInd S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t) = 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ t ∈ range r,
        (foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j *
            (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t -
          (unitInd S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j *
            (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t =
          ((F j : ℚ) : ℂ) * (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j *
            (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t := by
      intro t ht
      rw [mem_range] at ht
      rw [hF j hj t ht]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hgeom : ∑ t ∈ range r,
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_zeta_fin_eq_zero hr hw
    rw [hgeom, mul_zero]
  exact sub_eq_zero.mp hdiff

-- PQ 版经 swap23 搬运：foldWeight/unitInd/binMoment 交换律
theorem foldWeight_image_swap23 (S : Finset (Sq p q r)) (a : ℕ)
    (β : ZMod (q ^ 2)) (γ : ZMod (r ^ 2)) :
    foldWeight (S.image swap23) a (γ, β) = foldWeight S a (β, γ) := by
  classical
  unfold foldWeight foldCount
  congr 2
  apply Finset.card_bij (fun x _ => swap23 x)
  · intro x hx
    obtain ⟨hxS, hxa, hx2⟩ := mem_filter.mp hx
    obtain ⟨y, hyS, rfl⟩ := mem_image.mp hxS
    apply mem_filter.mpr
    refine ⟨hyS, hxa, ?_⟩
    -- (swap23 y).2 = (γ,β) ⇒ y.2=(β,γ)
    exact Prod.ext (congrArg Prod.snd hx2) (congrArg Prod.fst hx2)
  · intro x _ x' _ hEq
    exact swap23_injective hEq
  · intro y hy
    obtain ⟨hyS, hya, hy2⟩ := mem_filter.mp hy
    refine ⟨swap23 y, mem_filter.mpr ⟨mem_image.mpr ⟨y, hyS, rfl⟩,
      hya, ?_⟩, ?_⟩
    · exact Prod.ext (congrArg Prod.snd hy2) (congrArg Prod.fst hy2)
    · -- swap23 (swap23 y) = y
      rfl

theorem unitInd_image_swap23 (S : Finset (Sq p q r)) (a : ℕ)
    (β : ZMod (q ^ 2)) (γ : ZMod (r ^ 2)) :
    unitInd (S.image swap23) a (γ, β) = unitInd S a (β, γ) := by
  unfold unitInd
  rw [foldWeight_image_swap23]

theorem binMoment_image_swap23 (S : Finset (Sq p q r))
    (a b c v w : ℕ) :
    binMoment (S.image swap23) a c b w v = binMoment S a b c v w := by
  classical
  unfold binMoment
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  rw [foldWeight_image_swap23]
  ring

theorem unitBinMoment_image_swap23 (S : Finset (Sq p q r))
    (a b c v w : ℕ) :
    unitBinMoment (S.image swap23) a c b w v =
      unitBinMoment S a b c v w := by
  classical
  unfold unitBinMoment
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  rw [unitInd_image_swap23]
  ring

/-- **215 §3 分数消去（P/Q 线并，镜像）**：混合 bin 矩 =
单位指示混合矩（分数项只依赖 `t`，`q ∤ v` 时消去）。 -/
theorem binMoment_eq_unitBinMoment_of_lineUnionPQ
    (hp : 0 < p) (hq : q.Prime) (hr : 0 < r)
    {S : Finset (Sq p q r)} {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r)
    (hLU : LineUnionPQ (cube S a b c))
    {v w : ℕ} (hv : ¬ q ∣ v) :
    binMoment S a b c v w = unitBinMoment S a b c v w := by
  have hLU' : LineUnionPR (cube (S.image swap23) a c b) := by
    rw [cube_image_swap23]
    exact lineUnionPR_image_swap23_of_lineUnionPQ hLU
  have h := binMoment_eq_unitBinMoment_of_lineUnionPR (p := p)
    (q := r) (r := q) (v := w) (w := v) hp hr hq ha hc hb hLU' hv
  rwa [binMoment_image_swap23, unitBinMoment_image_swap23] at h

/-- **215 §3 Galois 分离**：有理表单个混合矩 `(1,1)` 为零
⇒ 加性表。两次相对系数相等：先 `q` 方向分离行对比
（系数在 `ℚ(ζ_r)`），再 `r` 方向差函数恒定（系数有理）。 -/
theorem additive_of_mixed_moment_eq_zero (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) {W : ℕ → ℕ → ℚ}
    (hW : ∑ j ∈ range q, ∑ t ∈ range r, (W j t : ℂ) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ j *
        (ZMod.stdAddChar (1 : ZMod r)) ^ t = 0) :
    ∃ A : ℕ → ℚ, ∃ B : ℕ → ℚ,
      ∀ j < q, ∀ t < r, W j t = A j + B t := by
  classical
  -- C j = Σ_t W j t ζ_r^t，Σ_j ζ_q^j C j = 0 ⇒ C 恒定
  set C : ℕ → ℂ := fun j => ∑ t ∈ range r, (W j t : ℂ) *
    (ZMod.stdAddChar (1 : ZMod r)) ^ t with hCdef
  have hCmem : ∀ j < q, C j ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ) := by
    intro j _
    apply sum_mem
    intro t _
    apply mul_mem
    · have h := IntermediateField.algebraMap_mem
        (IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ)) (W j t)
      simpa using h
    · exact zeta_pow_mem_adjoin (dvd_refl r) t
  have hCsum : ∑ j ∈ range q,
      (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ j * C j = 0 := by
    rw [← hW]
    apply Finset.sum_congr rfl
    intro j _
    rw [hCdef]
    simp only [pow_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hCeq : ∀ j < q, C j = C 0 := by
    intro j hj
    exact coeff_eq_of_prime_sum hq
      ((Nat.coprime_primes hq hr).mpr hqr) C hCmem 1
      hq.not_dvd_one hCsum hj hq.pos
  -- D t = W j t - W 0 t，Σ_t ζ_r^t D t = 0 ⇒ D 恒定
  refine ⟨fun j => W j 0, fun t => W 0 t - W 0 0, fun j hj t ht => ?_⟩
  have hDsum : ∑ t' ∈ range r,
      (ZMod.stdAddChar (1 : ZMod r) ^ 1) ^ t' *
        ((W j t' - W 0 t' : ℚ) : ℂ) = 0 := by
    have h1 : C j = C 0 := hCeq j hj
    rw [hCdef] at h1
    simp only [] at h1
    have h2 : (∑ t' ∈ range r, (W j t' : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ t') -
        (∑ t' ∈ range r, (W 0 t' : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ t') = 0 :=
      sub_eq_zero.mpr h1
    rw [← Finset.sum_sub_distrib] at h2
    rw [← h2]
    apply Finset.sum_congr rfl
    intro t' _
    push_cast
    ring
  have hDmem : ∀ t' < r, ((W j t' - W 0 t' : ℚ) : ℂ) ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod 1)} : Set ℂ) := by
    intro t' _
    have h := IntermediateField.algebraMap_mem
      (IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod 1)} : Set ℂ)) (W j t' - W 0 t')
    simpa using h
  have hDeq := coeff_eq_of_prime_sum hr (Nat.coprime_one_right r)
    (fun t' => ((W j t' - W 0 t' : ℚ) : ℂ)) hDmem 1
    hr.not_dvd_one hDsum ht hr.pos
  have hDeqQ : W j t - W 0 t = W j 0 - W 0 0 := by
    exact_mod_cast hDeq
  linarith

/-- 单位指示加性判据（Y 侧）：每 bin 混合矩 `(1,1)` 为零 +
`P/R` 线并 ⇒ `UnitBinAdditive215`。 -/
theorem unitBinAdditive_of_binMoment_eq_zero_PR
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {S : Finset (Sq p q r)}
    (hLU : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube S a b c))
    (hmom : ∀ a < p, ∀ b < q, ∀ c < r, binMoment S a b c 1 1 = 0) :
    UnitBinAdditive215 S := by
  intro s hs b hb c hc
  have hunit : unitBinMoment S s b c 1 1 = 0 := by
    rw [← binMoment_eq_unitBinMoment_of_lineUnionPR hp.pos hq.pos hr
      hs hb hc (hLU s hs b hb c hc) hr.not_dvd_one]
    exact hmom s hs b hb c hc
  have hW : ∑ j ∈ range q, ∑ t ∈ range r,
      (unitInd S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ j *
        (ZMod.stdAddChar (1 : ZMod r)) ^ t = 0 := by
    unfold unitBinMoment at hunit
    simpa using hunit
  obtain ⟨A, B, hAB⟩ := additive_of_mixed_moment_eq_zero hq hr hqr hW
  exact ⟨A, B, hAB⟩

/-- 单位指示加性判据（X 侧镜像）。 -/
theorem unitBinAdditive_of_binMoment_eq_zero_PQ
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {S : Finset (Sq p q r)}
    (hLU : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube S a b c))
    (hmom : ∀ a < p, ∀ b < q, ∀ c < r, binMoment S a b c 1 1 = 0) :
    UnitBinAdditive215 S := by
  intro s hs b hb c hc
  have hunit : unitBinMoment S s b c 1 1 = 0 := by
    rw [← binMoment_eq_unitBinMoment_of_lineUnionPQ hp.pos hq hr.pos
      hs hb hc (hLU s hs b hb c hc) hq.not_dvd_one]
    exact hmom s hs b hb c hc
  have hW : ∑ j ∈ range q, ∑ t ∈ range r,
      (unitInd S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ j *
        (ZMod.stdAddChar (1 : ZMod r)) ^ t = 0 := by
    unfold unitBinMoment at hunit
    simpa using hunit
  obtain ⟨A, B, hAB⟩ := additive_of_mixed_moment_eq_zero hq hr hqr hW
  exact ⟨A, B, hAB⟩

/-- **最小卡点（215 §3 前半，缩减版，未证）**：交叉型 +
交叉锚比较 ⇒ 对岸每 bin 混合矩 `(1,1)` 为零。缺失式：
锚矩零（4B 已证单满阶频率）经 Galois 共轭 + 相对 bin
分离推广到每 bin。分数消去与 Galois 分离加性已在本文件
真证，故只需 `(1,1)` 单频率。 -/
def MixedBinMomentSupply215 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c)) →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c)) →
      PureTopP X → PureTopP Y → PureTopQ X → PureTopR Y →
      ¬ PureTopR X → ¬ PureTopQ Y →
      (CrossAnchor X →
        ∀ s < p, ∀ b < q, ∀ c < r, binMoment Y s b c 1 1 = 0) ∧
      (CrossAnchor Y →
        ∀ s < p, ∀ b < q, ∀ c < r, binMoment X s b c 1 1 = 0)

/-- **缩减蕴含（215 单位加性）**：`MixedBinMomentSupply215 ⇒
UnitAdditiveSupply215`，经分数消去 + Galois 分离真证。 -/
theorem unitAdditiveSupply215_of_mixedBinMoment
    (hsup : MixedBinMomentSupply215) : UnitAdditiveSupply215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY
  obtain ⟨hY, hX⟩ := hsup hp hq hr hpq hpr hqr hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY
  constructor
  · intro hcross
    exact unitBinAdditive_of_binMoment_eq_zero_PR hp hq hr hqr hLUy
      (hY hcross)
  · intro hcross
    exact unitBinAdditive_of_binMoment_eq_zero_PQ hp hq hr hqr hLUx
      (hX hcross)

/-- 交叉锚矩零打包（215 §3 输入形）：交叉锚 ⇒ 对岸每片
折叠矩在满阶频率处为零（4B 本体）。 -/
theorem foldMoment_eq_zero_of_crossAnchor {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r)
    (hs : IsSpectralPair X Y) (hcross : CrossAnchor X) :
    ∃ k : Haddr q r, k.1.val % q ≠ 0 ∧ k.2.val % r ≠ 0 ∧
      ∀ s < p, foldMoment Y s k = 0 := by
  obtain ⟨x₀, -, x', hx', hline, hlow, hQ, hR⟩ := hcross
  refine ⟨x'.2 - x₀.2, (unit_anchor_cross_freq hQ hR).1,
    (unit_anchor_cross_freq hQ hR).2, fun s hslt => ?_⟩
  exact foldMoment_eq_zero_of_unit_anchor hp hq hr hpq hpr hs hx'
    hlow hline (fun h => hQ (by
      have hβ : x'.2.1 = x₀.2.1 := congrArg Prod.fst h
      unfold lowQ
      rw [hβ])) hslt

/-! ## 3. 215 §3/§6：整顶周期出口接公共补集族 -/

theorem periodP_image_rotate2_iff {S : Finset (Sq p q r)} :
    PeriodP (S.image rotate2) ↔ PeriodR S := by
  constructor
  · intro h x hx t ht
    have hmem := h (rotate2 x) (mem_image.mpr ⟨x, hx, rfl⟩) t ht
    have heq : shiftTopP (rotate2 x) t = rotate2 (shiftTopR x t) := rfl
    rw [heq] at hmem
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hmem
    have : y = shiftTopR x t := by
      -- rotate2 单射：rotate 是其左逆
      have h2 := congrArg rotate hyx
      simpa [rotate, rotate2] using h2
    rwa [this] at hy
  · intro h u hu t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    have heq : shiftTopP (rotate2 x) t = rotate2 (shiftTopR x t) := rfl
    rw [heq]
    exact mem_image.mpr ⟨shiftTopR x t, h x hx t ht, rfl⟩

/-- **215 整顶周期出口缩减**：三轴公共补集族（4C
`CommonComplement122`）⇒ `PeriodWedgeExit215`。周期轴
rotate 到首轴后走 4C 提回核心；交叉型假设在此出口下实际
不需要，保留签名原样。 -/
theorem periodWedgeExit215_of_commonFamily
    (hcommon : ∀ {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c],
      a.Prime → b.Prime → c.Prime → a ≠ b → a ≠ c → b ≠ c →
      CommonComplement122 a b c) :
    PeriodWedgeExit215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hper
  rcases hper with hper | hper
  · obtain ⟨x, hx, -, -, -⟩ := hPX
    have h := tiles_both_of_periodP_common
      (hcommon hq hr hp hqr (Ne.symm hpq) (Ne.symm hpr)) hq
      (spectralPair_rotate hs)
      ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩⟩
      (periodP_image_rotate_iff.mpr hper)
    exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h.1,
      SquareBatch2D.tilesG_rotate_iff.mp h.2⟩
  · obtain ⟨y, hy, -, -, -⟩ := hRY
    have h := tiles_both_of_periodP_common
      (hcommon hr hp hq (Ne.symm hpr) (Ne.symm hqr) hpq) hr
      (spectralPair_rotate2 hs.symm)
      ⟨rotate2 y, mem_image.mpr ⟨y, hy, rfl⟩⟩
      (periodP_image_rotate2_iff.mpr hper)
    exact ⟨SquareBatch3B.tilesG_rotate2_iff.mp h.2,
      SquareBatch3B.tilesG_rotate2_iff.mp h.1⟩

/-- **周期出口合流版**：奇轴 207 canonical 供给族 + 二元
公共补集供给族（4C 登记本体）⇒ `PeriodWedgeExit215`。 -/
theorem periodWedgeExit215_of_odd_binary_supplies
    (hodd : ∀ {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c],
      a.Prime → b.Prime → c.Prime → a ≠ b → a ≠ c → b ≠ c → a ≠ 2 →
      SquareBatch3C.OddSingletonCanonicalSupply' b c a)
    (hbin : ∀ {b c : ℕ} [NeZero b] [NeZero c],
      BinaryCommonComplementSupply' b c) :
    PeriodWedgeExit215 := by
  apply periodWedgeExit215_of_commonFamily
  intro a b c _ _ _ ha hb hc hab hac hbc
  by_cases ha2 : a = 2
  · subst ha2
    exact common122_two_of_binaryCommon hb hc
      (fun e => hab e.symm) (fun e => hac e.symm) hbc hbin
  · exact common122_of_oddSupply ha hb hc ha2 hab hac hbc
      (hodd ha hb hc hab hac hbc ha2)


/-! ## 4. 216 §2：开关平面二分本体 -/

/-- 二元平面指示：固定 `B` 顶 `j`，`(A顶 i, C顶 t)` 处 0/1。 -/
def planeIndQ (S : Finset (Sq p q r)) (a b c j : ℕ)
    (i : Fin p) (t : Fin r) : ℤ :=
  if mkTop (p := p) (q := q) (r := r) a b c i.val j t.val ∈ S
    then 1 else 0

theorem planeIndQ_cases (S : Finset (Sq p q r)) (a b c j : ℕ)
    (i : Fin p) (t : Fin r) :
    planeIndQ S a b c j i t = 0 ∨ planeIndQ S a b c j i t = 1 := by
  unfold planeIndQ
  split_ifs <;> simp

theorem planeIndQ_eq_one_iff {S : Finset (Sq p q r)} {a b c j : ℕ}
    {i : Fin p} {t : Fin r} :
    planeIndQ S a b c j i t = 1 ↔
      mkTop (p := p) (q := q) (r := r) a b c i.val j t.val ∈ S := by
  unfold planeIndQ
  by_cases h : mkTop (p := p) (q := q) (r := r) a b c i.val j t.val ∈ S <;>
    simp [h]

/-- **216 §2 平面差加性**：满阶差对岸 ⇒ 立方二元两平面指示差
加性。经 swap23 搬到 3A `plane_diff_additive`（214 §1 相对矩
本体），矩零由满阶差 `scaledTopMoment_cube_eq_zero_of_fullPrim`。 -/
theorem planeIndQ_diff_additive {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hq2 : q = 2)
    (hs : IsSpectralPair X Y) (hfpY : FullPrimPair Y)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) :
    ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ, ∀ i t,
      planeIndQ X a b c 1 i t - planeIndQ X a b c 0 i t =
        α i + β t := by
  classical
  -- swap23 后环境 Sq p r q，立方 (a,c,b)，平面固定第三轴顶 j
  have hmom : scaledTopMoment (cube (X.image swap23) a c b) 1 1 1 = 0 := by
    apply scaledTopMoment_cube_eq_zero_of_fullPrim hp hr hq
      hpr hpq (fun h => hqr h.symm)
      (spectralPair_swap23 hs).symm
      (fullPrim_image_swap23_iff.mpr hfpY)
      ha hc hb hp.not_dvd_one hr.not_dvd_one hq.not_dvd_one
  have hdiff := plane_diff_additive hp hr hq hpr hpq
    (fun h => hqr h.symm) ha hc hb
    (R := cube (X.image swap23) a c b) (Y := X.image swap23)
    (Finset.Subset.refl _) hmom ⟨1, by omega⟩ ⟨0, by omega⟩
  obtain ⟨α, β, hαβ⟩ := hdiff
  refine ⟨α, β, fun i t => ?_⟩
  have hplane : ∀ j : Fin q,
      plane (cube (X.image swap23) a c b) a c b j i t =
        planeIndQ X a b c j.val i t := by
    intro j
    unfold plane ind planeIndQ
    by_cases h : mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ X
    · rw [if_pos h, if_pos]
      -- swap23 (mkTop a b c i j t) = mkTop a c b i t j ∈ cube image
      have hmem : swap23 (mkTop (p := p) (q := q) (r := r) a b c
          i.val j.val t.val) ∈ cube (X.image swap23) a c b := by
        apply mem_filter.mpr
        refine ⟨mem_image.mpr ⟨_, h, rfl⟩, ?_, ?_, ?_⟩
        · show lowP (swap23 (mkTop (p := p) (q := q) (r := r) a b c
              i.val j.val t.val)) = a
          exact lowP_mkTop ha i.isLt _ _ _ _
        · show lowR (mkTop (p := p) (q := q) (r := r) a b c
              i.val j.val t.val) = c
          exact lowR_mkTop hc t.isLt _ _ _ _
        · show lowQ (mkTop (p := p) (q := q) (r := r) a b c
              i.val j.val t.val) = b
          exact lowQ_mkTop hb j.isLt _ _ _ _
      have heq : mkTop (p := p) (q := r) (r := q) a c b i.val t.val j.val =
          swap23 (mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val) :=
        rfl
      rwa [heq]
    · rw [if_neg h, if_neg]
      intro hmem
      apply h
      have heq : mkTop (p := p) (q := r) (r := q) a c b i.val t.val j.val =
          swap23 (mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val) :=
        rfl
      rw [heq] at hmem
      obtain ⟨hmemS, -, -, -⟩ := mem_filter.mp hmem
      obtain ⟨x, hxX, hxeq⟩ := mem_image.mp hmemS
      have : x = mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val :=
        swap23_injective hxeq
      rwa [this] at hxX
  have h1 := hαβ i t
  rw [hplane ⟨1, by omega⟩, hplane ⟨0, by omega⟩] at h1
  exact h1

/-- **216 §2 平面二分组合核心**：两 0/1 平面不交、差加性 ⇒
或两平面皆加性、或字面开关矩形对。 -/
theorem plane_dichotomy {A B : Fin p → Fin r → ℤ}
    (hA : ∀ i t, A i t = 0 ∨ A i t = 1)
    (hB : ∀ i t, B i t = 0 ∨ B i t = 1)
    (hdisj : ∀ i t, A i t + B i t ≤ 1)
    (hadd : ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ,
      ∀ i t, B i t - A i t = α i + β t) :
    ((∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ, ∀ i t, A i t = α i + β t) ∧
      (∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ, ∀ i t, B i t = α i + β t)) ∨
    ∃ U : Finset (Fin p), ∃ V : Finset (Fin r),
      U.Nonempty ∧ U ≠ Finset.univ ∧ V.Nonempty ∧ V ≠ Finset.univ ∧
      (∀ i t, A i t = if i ∈ Uᶜ ∧ t ∈ Vᶜ then 1 else 0) ∧
      (∀ i t, B i t = if i ∈ U ∧ t ∈ V then 1 else 0) := by
  classical
  obtain ⟨α, β, hαβ⟩ := hadd
  have hp0 : 0 < p := Nat.pos_of_neZero p
  have hr0 : 0 < r := Nat.pos_of_neZero r
  set i0 : Fin p := ⟨0, hp0⟩ with hi0
  set t0 : Fin r := ⟨0, hr0⟩ with ht0
  have hD : ∀ i t, B i t - A i t = -1 ∨ B i t - A i t = 0 ∨
      B i t - A i t = 1 := by
    intro i t
    rcases hA i t with h | h <;> rcases hB i t with h' | h' <;>
      simp [h, h']
  have hAeq : ∀ i t, A i t = if α i + β t = -1 then 1 else 0 := by
    intro i t
    rw [← hαβ i t]
    have hd := hdisj i t
    rcases hA i t with h | h <;> rcases hB i t with h' | h' <;>
      simp [h, h'] at hd ⊢
  have hBeq : ∀ i t, B i t = if α i + β t = 1 then 1 else 0 := by
    intro i t
    rw [← hαβ i t]
    have hd := hdisj i t
    rcases hA i t with h | h <;> rcases hB i t with h' | h' <;>
      simp [h, h'] at hd ⊢
  by_cases hαconst : ∀ i, α i = α i0
  · left
    constructor
    · refine ⟨fun _ => 0, fun t => if α i0 + β t = -1 then 1 else 0,
        fun i t => ?_⟩
      rw [hAeq i t, hαconst i]
      simp
    · refine ⟨fun _ => 0, fun t => if α i0 + β t = 1 then 1 else 0,
        fun i t => ?_⟩
      rw [hBeq i t, hαconst i]
      simp
  by_cases hβconst : ∀ t, β t = β t0
  · left
    constructor
    · refine ⟨fun i => if α i + β t0 = -1 then 1 else 0, fun _ => 0,
        fun i t => ?_⟩
      rw [hAeq i t, hβconst t]
      simp
    · refine ⟨fun i => if α i + β t0 = 1 then 1 else 0, fun _ => 0,
        fun i t => ?_⟩
      rw [hBeq i t, hβconst t]
      simp
  · -- 两坐标皆振荡：振荡各恰 1，开关形
    push Not at hαconst hβconst
    obtain ⟨i₁, hi₁⟩ := hαconst
    obtain ⟨t₁, ht₁⟩ := hβconst
    obtain ⟨imax, -, himax⟩ := Finset.exists_max_image Finset.univ α
      ⟨i0, Finset.mem_univ i0⟩
    obtain ⟨imin, -, himin⟩ := Finset.exists_min_image Finset.univ α
      ⟨i0, Finset.mem_univ i0⟩
    obtain ⟨tmax, -, htmax⟩ := Finset.exists_max_image Finset.univ β
      ⟨t0, Finset.mem_univ t0⟩
    obtain ⟨tmin, -, htmin⟩ := Finset.exists_min_image Finset.univ β
      ⟨t0, Finset.mem_univ t0⟩
    have hαosc : 1 ≤ α imax - α imin := by
      have h1 := himin i₁ (Finset.mem_univ i₁)
      have h2 := himax i₁ (Finset.mem_univ i₁)
      have h3 := himin i0 (Finset.mem_univ i0)
      have h4 := himax i0 (Finset.mem_univ i0)
      omega
    have hβosc : 1 ≤ β tmax - β tmin := by
      have h1 := htmin t₁ (Finset.mem_univ t₁)
      have h2 := htmax t₁ (Finset.mem_univ t₁)
      have h3 := htmin t0 (Finset.mem_univ t0)
      have h4 := htmax t0 (Finset.mem_univ t0)
      omega
    have hDmax := hD imax tmax
    have hDmin := hD imin tmin
    rw [hαβ imax tmax] at hDmax
    rw [hαβ imin tmin] at hDmin
    have hosc : α imax - α imin = 1 ∧ β tmax - β tmin = 1 ∧
        α imax + β tmax = 1 ∧ α imin + β tmin = -1 := by omega
    right
    refine ⟨Finset.univ.filter (fun i => α i = α imax),
      Finset.univ.filter (fun t => β t = β tmax),
      ⟨imax, Finset.mem_filter.mpr ⟨Finset.mem_univ imax, rfl⟩⟩, ?_,
      ⟨tmax, Finset.mem_filter.mpr ⟨Finset.mem_univ tmax, rfl⟩⟩, ?_,
      ?_, ?_⟩
    · intro hU
      have : imin ∈ Finset.univ.filter (fun i => α i = α imax) := by
        rw [hU]; exact Finset.mem_univ imin
      rw [Finset.mem_filter] at this
      omega
    · intro hV
      have : tmin ∈ Finset.univ.filter (fun t => β t = β tmax) := by
        rw [hV]; exact Finset.mem_univ tmin
      rw [Finset.mem_filter] at this
      omega
    · intro i t
      have hi1 := himin i (Finset.mem_univ i)
      have hi2 := himax i (Finset.mem_univ i)
      have ht1 := htmin t (Finset.mem_univ t)
      have ht2 := htmax t (Finset.mem_univ t)
      rw [hAeq i t]
      by_cases hiU : i ∈ (Finset.univ.filter
          (fun i => α i = α imax))ᶜ <;>
        by_cases htV : t ∈ (Finset.univ.filter
          (fun t => β t = β tmax))ᶜ <;>
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and] at hiU htV <;>
        simp [hiU, htV] <;> omega
    · intro i t
      have hi1 := himin i (Finset.mem_univ i)
      have hi2 := himax i (Finset.mem_univ i)
      have ht1 := htmin t (Finset.mem_univ t)
      have ht2 := htmax t (Finset.mem_univ t)
      rw [hBeq i t]
      by_cases hiU : i ∈ Finset.univ.filter (fun i => α i = α imax) <;>
        by_cases htV : t ∈ Finset.univ.filter (fun t => β t = β tmax) <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiU htV <;>
        simp [hiU, htV] <;> omega

/-- 加性 0/1 平面 ⇒ 行型或列型。 -/
theorem plane_type_of_additive {A : Fin p → Fin r → ℤ}
    (hA : ∀ i t, A i t = 0 ∨ A i t = 1)
    (hadd : ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ,
      ∀ i t, A i t = α i + β t) :
    (∃ U : Finset (Fin p), ∀ i t, A i t = if i ∈ U then 1 else 0) ∨
    (∃ V : Finset (Fin r), ∀ i t, A i t = if t ∈ V then 1 else 0) := by
  classical
  obtain ⟨α, β, hαβ⟩ := hadd
  have hp0 : 0 < p := Nat.pos_of_neZero p
  have hr0 : 0 < r := Nat.pos_of_neZero r
  set i0 : Fin p := ⟨0, hp0⟩
  set t0 : Fin r := ⟨0, hr0⟩
  by_cases hαconst : ∀ i, α i = α i0
  · right
    refine ⟨Finset.univ.filter (fun t => A i0 t = 1), fun i t => ?_⟩
    by_cases ht : t ∈ Finset.univ.filter (fun t => A i0 t = 1)
    · have ht1 : A i0 t = 1 := (Finset.mem_filter.mp ht).2
      rw [if_pos ht]
      have h1 : A i t = A i0 t := by
        rw [hαβ i t, hαβ i0 t, hαconst i]
      rw [h1, ht1]
    · rw [if_neg ht]
      have ht' : A i0 t ≠ 1 := by
        intro h
        exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
      have h1 : A i t = A i0 t := by
        rw [hαβ i t, hαβ i0 t, hαconst i]
      rcases hA i0 t with h | h
      · rw [h1, h]
      · exact absurd h ht'
  by_cases hβconst : ∀ t, β t = β t0
  · left
    refine ⟨Finset.univ.filter (fun i => A i t0 = 1), fun i t => ?_⟩
    by_cases hi : i ∈ Finset.univ.filter (fun i => A i t0 = 1)
    · have hi1 : A i t0 = 1 := (Finset.mem_filter.mp hi).2
      rw [if_pos hi]
      have h1 : A i t = A i t0 := by
        rw [hαβ i t, hαβ i t0, hβconst t]
      rw [h1, hi1]
    · rw [if_neg hi]
      have hi' : A i t0 ≠ 1 := by
        intro h
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have h1 : A i t = A i t0 := by
        rw [hαβ i t, hαβ i t0, hβconst t]
      rcases hA i t0 with h | h
      · rw [h1, h]
      · exact absurd h hi'
  · exfalso
    push Not at hαconst hβconst
    obtain ⟨i₁, hi₁⟩ := hαconst
    obtain ⟨t₁, ht₁⟩ := hβconst
    obtain ⟨imax, -, himax⟩ := Finset.exists_max_image Finset.univ α
      ⟨i0, Finset.mem_univ i0⟩
    obtain ⟨imin, -, himin⟩ := Finset.exists_min_image Finset.univ α
      ⟨i0, Finset.mem_univ i0⟩
    obtain ⟨tmax, -, htmax⟩ := Finset.exists_max_image Finset.univ β
      ⟨t0, Finset.mem_univ t0⟩
    obtain ⟨tmin, -, htmin⟩ := Finset.exists_min_image Finset.univ β
      ⟨t0, Finset.mem_univ t0⟩
    have hαosc : 1 ≤ α imax - α imin := by
      have h1 := himin i₁ (Finset.mem_univ i₁)
      have h2 := himax i₁ (Finset.mem_univ i₁)
      have h3 := himin i0 (Finset.mem_univ i0)
      have h4 := himax i0 (Finset.mem_univ i0)
      omega
    have hβosc : 1 ≤ β tmax - β tmin := by
      have h1 := htmin t₁ (Finset.mem_univ t₁)
      have h2 := htmax t₁ (Finset.mem_univ t₁)
      have h3 := htmin t0 (Finset.mem_univ t0)
      have h4 := htmax t0 (Finset.mem_univ t0)
      omega
    have hmax := hA imax tmax
    have hmin := hA imin tmin
    rw [hαβ imax tmax] at hmax
    rw [hαβ imin tmin] at hmin
    omega

/-- 两平面皆加性 ⇒ 立方 `P/R` 线并（216 §2 二分的一侧）。 -/
theorem lineUnionPR_cube_of_plane_additive
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hq2 : q = 2)
    {S : Finset (Sq p q r)} {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r)
    (hadd0 : ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ,
      ∀ i t, planeIndQ S a b c 0 i t = α i + β t)
    (hadd1 : ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ,
      ∀ i t, planeIndQ S a b c 1 i t = α i + β t) :
    LineUnionPR (cube S a b c) := by
  classical
  have htype : ∀ j : ℕ, j = 0 ∨ j = 1 →
      (∃ U : Finset (Fin p), ∀ i t,
        planeIndQ S a b c j i t = if i ∈ U then 1 else 0) ∨
      (∃ V : Finset (Fin r), ∀ i t,
        planeIndQ S a b c j i t = if t ∈ V then 1 else 0) := by
    intro j hj
    rcases hj with rfl | rfl
    · exact plane_type_of_additive (planeIndQ_cases S a b c 0) hadd0
    · exact plane_type_of_additive (planeIndQ_cases S a b c 1) hadd1
  -- dir j = true 表示行型（R 线），false 表示列型（P 线）
  set dir : ℕ → Bool := fun j =>
    decide (∃ U : Finset (Fin p), ∀ i t,
      planeIndQ S a b c j i t = if i ∈ U then 1 else 0) with hdir
  have hrow : ∀ j, dir j = true →
      ∃ U : Finset (Fin p), ∀ i t,
        planeIndQ S a b c j i t = if i ∈ U then 1 else 0 := by
    intro j hj
    simp only [hdir, decide_eq_true_eq] at hj
    exact hj
  have hcol : ∀ j, (j = 0 ∨ j = 1) → dir j = false →
      ∃ V : Finset (Fin r), ∀ i t,
        planeIndQ S a b c j i t = if t ∈ V then 1 else 0 := by
    intro j hj01 hj
    rcases htype j hj01 with h | h
    · exfalso
      simp only [hdir, decide_eq_false_iff_not] at hj
      exact hj h
    · exact h
  -- 过 x 的典范线
  set lineOf : Sq p q r → Finset (Sq p q r) := fun x =>
    if dir (topQ x) then lineR x else lineP x with hlineOf
  have hlineOf_form : ∀ x, (∃ z, lineOf x = lineP z) ∨
      (∃ z, lineOf x = lineR z) := by
    intro x
    simp only [hlineOf]
    split_ifs
    · exact Or.inr ⟨x, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
  have hx_mem_lineOf : ∀ x, x ∈ lineOf x := by
    intro x
    simp only [hlineOf]
    split_ifs
    · exact mem_image.mpr ⟨topR x, mem_range.mpr (topR_lt hr x),
        shiftTopR_self x⟩
    · exact mem_image.mpr ⟨topP x, mem_range.mpr (topP_lt hp x),
        shiftTopP_self x⟩
  -- z ∈ lineOf x ⇒ topQ z = topQ x ∧ lineOf x = lineOf z
  have hlineOf_eq_of_mem : ∀ {x z : Sq p q r}, z ∈ lineOf x →
      topQ z = topQ x ∧ lineOf x = lineOf z := by
    intro x z hz
    have htopQ : topQ z = topQ x := by
      simp only [hlineOf] at hz
      split_ifs at hz
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
        rfl
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        rfl
    refine ⟨htopQ, ?_⟩
    simp only [hlineOf]
    rw [htopQ]
    by_cases hdirx : dir (topQ x) = true
    · rw [if_pos hdirx, if_pos hdirx]
      simp only [hlineOf, if_pos hdirx] at hz
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      rw [mem_range] at ht
      ext y
      constructor
      · intro hy
        obtain ⟨t', ht', rfl⟩ := mem_image.mp hy
        rw [mem_range] at ht'
        exact mem_image.mpr ⟨t', mem_range.mpr ht',
          shiftTopR_eq_of_mem_lineR
            (mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩) ht'⟩
      · intro hy
        obtain ⟨t', ht', rfl⟩ := mem_image.mp hy
        rw [mem_range] at ht'
        exact mem_image.mpr ⟨t', mem_range.mpr ht',
          (shiftTopR_eq_of_mem_lineR
            (mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩) ht').symm⟩
    · have hdirx' : ¬ (dir (topQ x) = true) := hdirx
      rw [if_neg hdirx', if_neg hdirx']
      simp only [hlineOf, if_neg hdirx'] at hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      rw [mem_range] at hi
      ext y
      constructor
      · intro hy
        obtain ⟨i', hi', rfl⟩ := mem_image.mp hy
        rw [mem_range] at hi'
        exact mem_image.mpr ⟨i', mem_range.mpr hi',
          shiftTopP_eq_of_mem_lineP
            (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩) hi'⟩
      · intro hy
        obtain ⟨i', hi', rfl⟩ := mem_image.mp hy
        rw [mem_range] at hi'
        exact mem_image.mpr ⟨i', mem_range.mpr hi',
          (shiftTopP_eq_of_mem_lineP
            (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩) hi').symm⟩
  -- lineOf x ⊆ cube（x ∈ cube 时，平面型保证整线在 S 内）
  have hlineOf_subset : ∀ x ∈ cube S a b c, lineOf x ⊆ cube S a b c := by
    intro x hx z hz
    obtain ⟨hxS, hxa, hxb, hxc⟩ := mem_filter.mp hx
    have hj01 : topQ x = 0 ∨ topQ x = 1 := by
      have h := topQ_lt hq x
      omega
    have hxeq : x = mkTop (p := p) (q := q) (r := r) a b c
        (topP x) (topQ x) (topR x) :=
      eq_mkTop_of_digits ha hb hc (topP_lt hp x) (topQ_lt hq x)
        (topR_lt hr x) hxa rfl hxb rfl hxc rfl
    simp only [hlineOf] at hz
    split_ifs at hz with hdirx
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      rw [mem_range] at ht
      obtain ⟨U, hU⟩ := hrow (topQ x) hdirx
      have hzeq : shiftTopR x t = mkTop (p := p) (q := q) (r := r)
          a b c (topP x) (topQ x) t := by
        conv_lhs => rw [hxeq]
        exact shiftTopR_mkTop' hc (topR_lt hr x) ht
      apply mem_filter.mpr
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hzeq]
        have h1 : planeIndQ S a b c (topQ x)
            ⟨topP x, topP_lt hp x⟩ ⟨t, ht⟩ =
            planeIndQ S a b c (topQ x)
              ⟨topP x, topP_lt hp x⟩ ⟨topR x, topR_lt hr x⟩ := by
          rw [hU, hU]
        have h2 : planeIndQ S a b c (topQ x)
            ⟨topP x, topP_lt hp x⟩ ⟨t, ht⟩ = 1 := by
          rw [h1]
          apply planeIndQ_eq_one_iff.mpr
          show mkTop (p := p) (q := q) (r := r) a b c (topP x)
              (topQ x) (topR x) ∈ S
          rw [← hxeq]
          exact hxS
        exact planeIndQ_eq_one_iff.mp h2
      · rw [hzeq, lowP_mkTop ha (topP_lt hp x)]
      · rw [hzeq, lowQ_mkTop hb (topQ_lt hq x)]
      · rw [hzeq, lowR_mkTop hc ht]
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      rw [mem_range] at hi
      have hdirx' : dir (topQ x) = false :=
        Bool.eq_false_iff.mpr hdirx
      obtain ⟨V, hV⟩ := hcol (topQ x) hj01 hdirx'
      have hzeq : shiftTopP x i = mkTop (p := p) (q := q) (r := r)
          a b c i (topQ x) (topR x) := by
        conv_lhs => rw [hxeq]
        exact shiftTopP_mkTop' ha (topP_lt hp x) hi
      apply mem_filter.mpr
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hzeq]
        have h1 : planeIndQ S a b c (topQ x)
            ⟨i, hi⟩ ⟨topR x, topR_lt hr x⟩ =
            planeIndQ S a b c (topQ x)
              ⟨topP x, topP_lt hp x⟩ ⟨topR x, topR_lt hr x⟩ := by
          rw [hV, hV]
        have h2 : planeIndQ S a b c (topQ x)
            ⟨i, hi⟩ ⟨topR x, topR_lt hr x⟩ = 1 := by
          rw [h1]
          apply planeIndQ_eq_one_iff.mpr
          show mkTop (p := p) (q := q) (r := r) a b c (topP x)
              (topQ x) (topR x) ∈ S
          rw [← hxeq]
          exact hxS
        exact planeIndQ_eq_one_iff.mp h2
      · rw [hzeq, lowP_mkTop ha hi]
      · rw [hzeq, lowQ_mkTop hb (topQ_lt hq x)]
      · rw [hzeq, lowR_mkTop hc (topR_lt hr x)]
  refine ⟨(cube S a b c).image lineOf, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨x, -, rfl⟩ := mem_image.mp hℓ
    exact hlineOf_form x
  · intro ℓ hℓ ℓ' hℓ' hne
    obtain ⟨x, -, rfl⟩ := mem_image.mp (mem_coe.mp hℓ)
    obtain ⟨x', -, rfl⟩ := mem_image.mp (mem_coe.mp hℓ')
    show Disjoint (lineOf x) (lineOf x')
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h1 := (hlineOf_eq_of_mem hz).2
    have h2 := (hlineOf_eq_of_mem hz').2
    exact hne (h1.trans h2.symm)
  · ext z
    constructor
    · intro hz
      exact mem_biUnion.mpr ⟨lineOf z,
        mem_image.mpr ⟨z, hz, rfl⟩, hx_mem_lineOf z⟩
    · intro hz
      obtain ⟨ℓ, hℓ, hzℓ⟩ := mem_biUnion.mp hz
      obtain ⟨x, hxcube, rfl⟩ := mem_image.mp hℓ
      exact hlineOf_subset x hxcube hzℓ

/-- **216 §2 开关二分本体**：`SwitchDichotomy216` 无条件成立。
平面差加性（满阶差矩 + 211 相对分离）+ 平面不交（无纯二元
顶）+ 组合二分；两平面皆加性支与非线并假设矛盾。 -/
theorem switchDichotomy216_proved : SwitchDichotomy216 := by
  classical
  intro p q r _ _ _ hp hq hr hpq hpr hqr hq2 X Y hs hfmX hfmY
    hfpX hfpY hPX hPY hRX hnQX hQY hnRY hex
  obtain ⟨a, ha, b, hb, c, hc, hnotLU⟩ := hex
  have hdiff := planeIndQ_diff_additive hp hq hr hpq hpr hqr hq2
    hs hfpY ha hb hc
  have hdisj : ∀ i t, planeIndQ X a b c 0 i t +
      planeIndQ X a b c 1 i t ≤ 1 := by
    intro i t
    rcases planeIndQ_cases X a b c 0 i t with h0 | h0 <;>
      rcases planeIndQ_cases X a b c 1 i t with h1 | h1 <;>
      simp [h0, h1]
    exfalso
    apply hnQX
    refine ⟨mkTop (p := p) (q := q) (r := r) a b c i.val 0 t.val,
      planeIndQ_eq_one_iff.mp h0,
      mkTop (p := p) (q := q) (r := r) a b c i.val 1 t.val,
      planeIndQ_eq_one_iff.mp h1, rfl, rfl,
      by rw [lowQ_mkTop hb (by omega : (0 : ℕ) < q),
        lowQ_mkTop hb (by omega : (1 : ℕ) < q)], ?_⟩
    rw [topQ_mkTop hb (by omega), topQ_mkTop hb (by omega)]
    norm_num
  rcases plane_dichotomy (planeIndQ_cases X a b c 0)
      (planeIndQ_cases X a b c 1) hdisj hdiff with
    ⟨hadd0, hadd1⟩ | ⟨U, V, hU, hU', hV, hV', hAform, hBform⟩
  · exfalso
    exact hnotLU (lineUnionPR_cube_of_plane_additive hp.pos hq.pos
      hr.pos hq2 ha hb hc hadd0 hadd1)
  · refine ⟨a, ha, b, hb, c, hc, U, V, hV, hV', Or.inr ?_⟩
    ext z
    constructor
    · intro hz
      obtain ⟨hzX, hza, hzb, hzc⟩ := mem_filter.mp hz
      have hj01 : topQ z = 0 ∨ topQ z = 1 := by
        have h := topQ_lt hq.pos z
        omega
      have hzeq : z = mkTop (p := p) (q := q) (r := r) a b c
          (topP z) (topQ z) (topR z) :=
        eq_mkTop_of_digits ha hb hc (topP_lt hp.pos z)
          (topQ_lt hq.pos z) (topR_lt hr.pos z) hza rfl hzb rfl hzc rfl
      rcases hj01 with hj | hj
      · -- 平面 0：A 形 ⇒ i ∈ Uᶜ, t ∈ Vᶜ
        have h1 : planeIndQ X a b c 0
            ⟨topP z, topP_lt hp.pos z⟩ ⟨topR z, topR_lt hr.pos z⟩ = 1 := by
          apply planeIndQ_eq_one_iff.mpr
          show mkTop (p := p) (q := q) (r := r) a b c (topP z) 0
              (topR z) ∈ X
          rw [← hj, ← hzeq]
          exact hzX
        rw [hAform] at h1
        by_cases hcond : (⟨topP z, topP_lt hp.pos z⟩ : Fin p) ∈ Uᶜ ∧
            (⟨topR z, topR_lt hr.pos z⟩ : Fin r) ∈ Vᶜ
        · rw [hzeq, hj]
          unfold switchSetQ
          apply mem_union_left
          apply mem_image.mpr
          exact ⟨(⟨topP z, topP_lt hp.pos z⟩,
            ⟨topR z, topR_lt hr.pos z⟩),
            mem_product.mpr hcond, rfl⟩
        · rw [if_neg hcond] at h1
          exact absurd h1 (by norm_num)
      · have h1 : planeIndQ X a b c 1
            ⟨topP z, topP_lt hp.pos z⟩ ⟨topR z, topR_lt hr.pos z⟩ = 1 := by
          apply planeIndQ_eq_one_iff.mpr
          show mkTop (p := p) (q := q) (r := r) a b c (topP z) 1
              (topR z) ∈ X
          rw [← hj, ← hzeq]
          exact hzX
        rw [hBform] at h1
        by_cases hcond : (⟨topP z, topP_lt hp.pos z⟩ : Fin p) ∈ U ∧
            (⟨topR z, topR_lt hr.pos z⟩ : Fin r) ∈ V
        · -- switchSetQ Uᶜ Vᶜ 的平面 1 是 (Uᶜ)ᶜ × (Vᶜ)ᶜ = U × V
          rw [hzeq, hj]
          unfold switchSetQ
          apply mem_union_right
          apply mem_image.mpr
          refine ⟨(⟨topP z, topP_lt hp.pos z⟩,
            ⟨topR z, topR_lt hr.pos z⟩), mem_product.mpr ⟨?_, ?_⟩, rfl⟩
          · exact Finset.mem_compl.mpr
              (fun h => (Finset.mem_compl.mp h) hcond.1)
          · exact Finset.mem_compl.mpr
              (fun h => (Finset.mem_compl.mp h) hcond.2)
        · rw [if_neg hcond] at h1
          exact absurd h1 (by norm_num)
    · intro hz
      -- switchSetQ Uᶜ Vᶜ ⊆ cube：平面形反推
      unfold switchSetQ at hz
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨⟨i, t⟩, hit, rfl⟩ := mem_image.mp hz
        obtain ⟨hiU, htV⟩ := mem_product.mp hit
        apply mem_filter.mpr
        refine ⟨?_, lowP_mkTop ha i.isLt _ _ _ _, lowQ_mkTop hb (by omega) _ _ _ _,
          lowR_mkTop hc t.isLt _ _ _ _⟩
        apply planeIndQ_eq_one_iff.mp
        rw [hAform i t, if_pos ⟨hiU, htV⟩]
      · obtain ⟨⟨i, t⟩, hit, rfl⟩ := mem_image.mp hz
        obtain ⟨hiU, htV⟩ := mem_product.mp hit
        apply mem_filter.mpr
        refine ⟨?_, lowP_mkTop ha i.isLt _ _ _ _, lowQ_mkTop hb (by omega) _ _ _ _,
          lowR_mkTop hc t.isLt _ _ _ _⟩
        apply planeIndQ_eq_one_iff.mp
        have hiU' : i ∈ U := by
          by_contra h
          exact (Finset.mem_compl.mp hiU) (Finset.mem_compl.mpr h)
        have htV' : t ∈ V := by
          by_contra h
          exact (Finset.mem_compl.mp htV) (Finset.mem_compl.mpr h)
        rw [hBform i t, if_pos ⟨hiU', htV'⟩]

/-! ## 5. 216 §2：bin 分离缩减 -/

/-- 合并权重 `C` 顶周期 ⇒ bin 矩为零（`r ∤ w` 几何和消去）。 -/
theorem binMoment_eq_zero_of_mergedPeriodicR (hr : r.Prime)
    {S : Finset (Sq p q r)} {a b c : ℕ} (hb : b < q) (hc : c < r)
    (hper : ∀ j < q, ∀ t < r, ∀ t' < r,
      foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
      foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t' : ℕ) : ZMod (r ^ 2))))
    {v w : ℕ} (hw : ¬ r ∣ w) :
    binMoment S a b c v w = 0 := by
  classical
  unfold binMoment
  apply Finset.sum_eq_zero
  intro j hj
  rw [mem_range] at hj
  have hterm : ∀ t ∈ range r,
      (foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t =
        (foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * 0 : ℕ) : ZMod (r ^ 2))) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t := by
    intro t ht
    rw [mem_range] at ht
    rw [hper j hj t ht 0 hr.pos]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hgeom : ∑ t ∈ range r,
      (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_zeta_fin_eq_zero hr hw
  rw [hgeom, mul_zero]

/-- **最小卡点（216 §2 bin 分离，缩减版，未证）**：开关型中
字面开关立方的合并权重 `C` 顶周期。缺失式：对岸单位图比较
（每 `B` 顶差与满 `C²`）+ 相对分离 bin ⇒ 合并周期。
合并周期⇒bin 矩零已在本文件真证；开关合并权重实际取
`k/p ≠ (p-k)/p` 两值（4B bin 矩非零），故此供给与开关形
合流即矛盾。 -/
def SwitchMergedPeriodic216 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → q = 2 →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      PureTopP X → PureTopP Y → PureTopR X → ¬ PureTopQ X →
      PureTopQ Y → ¬ PureTopR Y →
      ∀ a < p, ∀ b < q, ∀ c < r, ∀ U : Finset (Fin p),
        ∀ V : Finset (Fin r), V.Nonempty → V ≠ Finset.univ →
        (cube X a b c = switchSetQ a b c U V ∨
          cube X a b c = switchSetQ a b c Uᶜ Vᶜ) →
        ∀ j < q, ∀ t < r, ∀ t' < r,
          foldWeight X a (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) =
          foldWeight X a (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t' : ℕ) : ZMod (r ^ 2)))

/-- **缩减蕴含（216 bin 分离）**：`SwitchMergedPeriodic216 ⇒
SwitchBinSeparation216`，经合并周期几何和消去真证。 -/
theorem switchBinSeparation216_of_mergedPeriodic
    (hsup : SwitchMergedPeriodic216) : SwitchBinSeparation216 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr hq2 X Y hs hfmX hfmY
    hfpX hfpY hPX hPY hRX hnQX hQY hnRY a ha b hb c hc U V hV hV'
    hcube
  exact binMoment_eq_zero_of_mergedPeriodicR hr hb hc
    (hsup hp hq hr hpq hpr hqr hq2 hs hfmX hfmY hfpX hfpY
      hPX hPY hRX hnQX hQY hnRY a ha b hb c hc U V hV hV' hcube)
    hr.not_dvd_one

/-- **216 §2 开关排除合流（更新）**：二分本体已证，只剩
合并周期供给 ⇒ `SwitchCore216`。 -/
theorem switchCore216_of_mergedPeriodic
    (hsup : SwitchMergedPeriodic216) : SwitchCore216 :=
  switchCore216_of_dichotomy_separation switchDichotomy216_proved
    (switchBinSeparation216_of_mergedPeriodic hsup)

/-! ## 6. 真调用例（含 2）与验收 -/

/-- 全集每立方 `P/R` 线并（`P` 线分划；例一含 2 的
一般形，避免字面数 whnf）。 -/
theorem lineUnionPR_cube_univ (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (a : ℕ) (ha : a < p)
    (b : ℕ) (hb : b < q) (c : ℕ) (hc : c < r) :
    LineUnionPR (cube (Finset.univ : Finset (Sq p q r)) a b c) := by
  classical
  refine ⟨(range q ×ˢ range r).image
      (fun jt => lineP (mkTop (p := p) (q := q) (r := r)
        a b c 0 jt.1 jt.2)), ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨jt, -, rfl⟩ := mem_image.mp hℓ
    exact Or.inl ⟨_, rfl⟩
  · intro ℓ hℓ ℓ' hℓ' hne
    obtain ⟨jt, hjt, rfl⟩ := mem_image.mp (mem_coe.mp hℓ)
    obtain ⟨jt', hjt', rfl⟩ := mem_image.mp (mem_coe.mp hℓ')
    show Disjoint (lineP (mkTop (p := p) (q := q) (r := r)
        a b c 0 jt.1 jt.2))
      (lineP (mkTop (p := p) (q := q) (r := r) a b c 0 jt'.1 jt'.2))
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i, hi, hzi⟩ := mem_image.mp hz
    obtain ⟨i', hi', hzi'⟩ := mem_image.mp hz'
    rw [mem_range] at hi hi'
    have htopQ : jt.1 = jt'.1 := by
      have h1 : topQ z = jt.1 := by
        rw [← hzi]
        show topQ (shiftTopP (mkTop (p := p) (q := q) (r := r)
          a b c 0 jt.1 jt.2) i) = jt.1
        rw [mem_product] at hjt
        exact topQ_mkTop hb (mem_range.mp hjt.1) _ _ _ _
      have h2 : topQ z = jt'.1 := by
        rw [← hzi']
        show topQ (shiftTopP (mkTop (p := p) (q := q) (r := r)
          a b c 0 jt'.1 jt'.2) i') = jt'.1
        rw [mem_product] at hjt'
        exact topQ_mkTop hb (mem_range.mp hjt'.1) _ _ _ _
      rw [h1] at h2
      exact h2
    have htopR : jt.2 = jt'.2 := by
      have h1 : topR z = jt.2 := by
        rw [← hzi]
        show topR (shiftTopP (mkTop (p := p) (q := q) (r := r)
          a b c 0 jt.1 jt.2) i) = jt.2
        rw [mem_product] at hjt
        exact topR_mkTop hc (mem_range.mp hjt.2) _ _ _ _
      have h2 : topR z = jt'.2 := by
        rw [← hzi']
        show topR (shiftTopP (mkTop (p := p) (q := q) (r := r)
          a b c 0 jt'.1 jt'.2) i') = jt'.2
        rw [mem_product] at hjt'
        exact topR_mkTop hc (mem_range.mp hjt'.2) _ _ _ _
      rw [h1] at h2
      exact h2
    exact hne (by rw [Prod.ext htopQ htopR])
  · ext z
    constructor
    · intro hz
      have hza : lowP z = a := (mem_filter.mp hz).2.1
      have hzb : lowQ z = b := (mem_filter.mp hz).2.2.1
      have hzc : lowR z = c := (mem_filter.mp hz).2.2.2
      rw [mem_biUnion]
      refine ⟨lineP (mkTop (p := p) (q := q) (r := r)
          a b c 0 (topQ z) (topR z)),
        mem_image.mpr ⟨(topQ z, topR z),
          mem_product.mpr ⟨mem_range.mpr (topQ_lt hq z),
            mem_range.mpr (topR_lt hr z)⟩, rfl⟩, ?_⟩
      show z ∈ lineP (mkTop (p := p) (q := q) (r := r)
        a b c 0 (topQ z) (topR z))
      apply mem_image.mpr
      refine ⟨topP z, mem_range.mpr (topP_lt hp z), ?_⟩
      apply eq_of_low_top
      · rw [lowP_shiftTopP hp _ (topP_lt hp z),
          lowP_mkTop ha hp, hza]
      · rw [topP_shiftTopP hp _ (topP_lt hp z)]
      · show lowQ (mkTop (p := p) (q := q) (r := r)
            a b c 0 (topQ z) (topR z)) = lowQ z
        rw [lowQ_mkTop hb (topQ_lt hq z), hzb]
      · show topQ (mkTop (p := p) (q := q) (r := r)
            a b c 0 (topQ z) (topR z)) = topQ z
        rw [topQ_mkTop hb (topQ_lt hq z)]
      · show lowR (mkTop (p := p) (q := q) (r := r)
            a b c 0 (topQ z) (topR z)) = lowR z
        rw [lowR_mkTop hc (topR_lt hr z), hzc]
      · show topR (mkTop (p := p) (q := q) (r := r)
            a b c 0 (topQ z) (topR z)) = topR z
        rw [topR_mkTop hc (topR_lt hr z)]
    · intro hz
      obtain ⟨ℓ, hℓ, hzℓ⟩ := mem_biUnion.mp hz
      obtain ⟨jt, hjt, rfl⟩ := mem_image.mp hℓ
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hzℓ
      rw [mem_range] at hi
      rw [mem_product] at hjt
      rw [shiftTopP_mkTop' ha hp hi]
      apply mem_filter.mpr
      exact ⟨mem_univ _, lowP_mkTop ha hi _ _ _ _,
        lowQ_mkTop hb (mem_range.mp hjt.1) _ _ _ _,
        lowR_mkTop hc (mem_range.mp hjt.2) _ _ _ _⟩

/-- 例一（含 2）：`Sq 2 3 5` 全集每立方 `P/R` 线并。 -/
theorem lineUnionPR_cube_univ_235 (a : ℕ) (ha : a < 2)
    (b : ℕ) (hb : b < 3) (c : ℕ) (hc : c < 5) :
    LineUnionPR (cube (Finset.univ : Finset (Sq 2 3 5)) a b c) :=
  lineUnionPR_cube_univ (by norm_num) (by norm_num) (by norm_num)
    a ha b hb c hc

/-- 例一真调用（含 2）：`Sq 2 3 5` 全集单位指示加性，经
新入口 `unitBinAdditive_of_binMoment_eq_zero_PR`
（bin 矩由折叠权重恒 1 + 几何和消去）。 -/
theorem example_unitBinAdditive_univ_235' :
    UnitBinAdditive215 (Finset.univ : Finset (Sq 2 3 5)) := by
  apply unitBinAdditive_of_binMoment_eq_zero_PR (p := 2) (q := 3)
    (r := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro a ha b hb c hc
    exact lineUnionPR_cube_univ_235 a ha b hb c hc
  · intro a ha b hb c hc
    -- foldWeight univ = 1，binMoment = 几何和乘积 = 0
    have hw : ∀ j < 3, ∀ t < 5,
        foldWeight (Finset.univ : Finset (Sq 2 3 5)) a
          (((b + 3 * j : ℕ) : ZMod (3 ^ 2)),
            ((c + 5 * t : ℕ) : ZMod (5 ^ 2))) = 1 := by
      intro j hj t ht
      have h := (foldWeight_eq_one_iff_line (p := 2) (q := 3) (r := 5)
        (by norm_num)
        (x₀ := mkTop (p := 2) (q := 3) (r := 5) a b c 0 j t)
        (mem_univ _)).mpr (fun i _ => mem_univ _)
      rw [lowP_mkTop ha (by norm_num)] at h
      exact h
    unfold binMoment
    have hterm : ∀ j ∈ range 3,
        (∑ t ∈ range 5,
          (foldWeight (Finset.univ : Finset (Sq 2 3 5)) a
              (((b + 3 * j : ℕ) : ZMod (3 ^ 2)),
                ((c + 5 * t : ℕ) : ZMod (5 ^ 2))) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod 3) ^ 1) ^ j *
            (ZMod.stdAddChar (1 : ZMod 5) ^ 1) ^ t) = 0 := by
      intro j hj
      rw [mem_range] at hj
      have heq : ∀ t ∈ range 5,
          (foldWeight (Finset.univ : Finset (Sq 2 3 5)) a
              (((b + 3 * j : ℕ) : ZMod (3 ^ 2)),
                ((c + 5 * t : ℕ) : ZMod (5 ^ 2))) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod 3) ^ 1) ^ j *
            (ZMod.stdAddChar (1 : ZMod 5) ^ 1) ^ t =
          (ZMod.stdAddChar (1 : ZMod 3) ^ 1) ^ j *
            (ZMod.stdAddChar (1 : ZMod 5) ^ 1) ^ t := by
        intro t ht
        rw [mem_range] at ht
        rw [hw j hj t ht]
        simp
      rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
      have hgeom : ∑ t ∈ range 5,
          (ZMod.stdAddChar (1 : ZMod 5) ^ 1) ^ t = 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact sum_zeta_fin_eq_zero (by norm_num) (by norm_num)
      rw [hgeom, mul_zero]
    exact Finset.sum_eq_zero hterm

/-- 开关集成员刻画（例二用）。 -/
theorem mem_switchSetQ_mkTop_iff {a b c : ℕ} (ha : a < p)
    (hb : b < q) (hc : c < r) (hq1 : 1 < q)
    {U : Finset (Fin p)} {V : Finset (Fin r)}
    {i : Fin p} {j : ℕ} {t : Fin r} (hj : j < q) :
    mkTop (p := p) (q := q) (r := r) a b c i.val j t.val ∈
        switchSetQ a b c U V ↔
      (j = 0 ∧ i ∈ U ∧ t ∈ V) ∨ (j = 1 ∧ i ∈ Uᶜ ∧ t ∈ Vᶜ) := by
  classical
  constructor
  · intro h
    unfold switchSetQ at h
    rcases mem_union.mp h with h | h
    · obtain ⟨⟨i', t'⟩, hit, heq⟩ := mem_image.mp h
      obtain ⟨hi', ht'⟩ := mem_product.mp hit
      have hi_eq : i' = i := by
        have h1 := congrArg topP heq
        rw [topP_mkTop ha i'.isLt, topP_mkTop ha i.isLt] at h1
        exact Fin.ext h1
      have ht_eq : t' = t := by
        have h1 := congrArg topR heq
        rw [topR_mkTop hc t'.isLt, topR_mkTop hc t.isLt] at h1
        exact Fin.ext h1
      have hj_eq : j = 0 := by
        have h1 := congrArg topQ heq
        rw [topQ_mkTop hb (by omega : (0 : ℕ) < q),
          topQ_mkTop hb hj _ _ _ _] at h1
        exact h1.symm
      exact Or.inl ⟨hj_eq, hi_eq ▸ hi', ht_eq ▸ ht'⟩
    · obtain ⟨⟨i', t'⟩, hit, heq⟩ := mem_image.mp h
      obtain ⟨hi', ht'⟩ := mem_product.mp hit
      have hi_eq : i' = i := by
        have h1 := congrArg topP heq
        rw [topP_mkTop ha i'.isLt, topP_mkTop ha i.isLt] at h1
        exact Fin.ext h1
      have ht_eq : t' = t := by
        have h1 := congrArg topR heq
        rw [topR_mkTop hc t'.isLt, topR_mkTop hc t.isLt] at h1
        exact Fin.ext h1
      have hj_eq : j = 1 := by
        have h1 := congrArg topQ heq
        rw [topQ_mkTop hb hq1, topQ_mkTop hb hj] at h1
        exact h1.symm
      exact Or.inr ⟨hj_eq, hi_eq ▸ hi', ht_eq ▸ ht'⟩
  · rintro (⟨rfl, hiU, htV⟩ | ⟨rfl, hiU, htV⟩)
    · unfold switchSetQ
      exact mem_union_left _ (mem_image.mpr
        ⟨(i, t), mem_product.mpr ⟨hiU, htV⟩, rfl⟩)
    · unfold switchSetQ
      exact mem_union_right _ (mem_image.mpr
        ⟨(i, t), mem_product.mpr ⟨hiU, htV⟩, rfl⟩)

/-- 例二（二元轴居中）：`Sq 3 2 5` 字面开关立方平面二分
真调用（平面指示由开关形刻画，差加性逐案验算，经组合
核心 `plane_dichotomy`）。 -/
theorem example_plane_dichotomy_325 :
    ((∃ α : Fin 3 → ℤ, ∃ β : Fin 5 → ℤ, ∀ i t,
        planeIndQ (switchSetQ (p := 3) (q := 2) (r := 5) 0 0 0
          {0} {0, 1}) 0 0 0 0 i t = α i + β t) ∧
      (∃ α : Fin 3 → ℤ, ∃ β : Fin 5 → ℤ, ∀ i t,
        planeIndQ (switchSetQ (p := 3) (q := 2) (r := 5) 0 0 0
          {0} {0, 1}) 0 0 0 1 i t = α i + β t)) ∨
    ∃ U : Finset (Fin 3), ∃ V : Finset (Fin 5),
      U.Nonempty ∧ U ≠ Finset.univ ∧ V.Nonempty ∧
      V ≠ Finset.univ ∧
      (∀ i t, planeIndQ (switchSetQ (p := 3) (q := 2) (r := 5)
          0 0 0 {0} {0, 1}) 0 0 0 0 i t =
        if i ∈ Uᶜ ∧ t ∈ Vᶜ then 1 else 0) ∧
      (∀ i t, planeIndQ (switchSetQ (p := 3) (q := 2) (r := 5)
          0 0 0 {0} {0, 1}) 0 0 0 1 i t =
        if i ∈ U ∧ t ∈ V then 1 else 0) := by
  classical
  have hform0 : ∀ i t, planeIndQ
      (switchSetQ (p := 3) (q := 2) (r := 5) 0 0 0 {0} {0, 1})
      0 0 0 0 i t =
      if i ∈ ({0} : Finset (Fin 3)) ∧
          t ∈ ({0, 1} : Finset (Fin 5)) then 1 else 0 := by
    intro i t
    unfold planeIndQ
    by_cases hcond : i ∈ ({0} : Finset (Fin 3)) ∧
        t ∈ ({0, 1} : Finset (Fin 5))
    · rw [if_pos hcond, if_pos]
      exact (mem_switchSetQ_mkTop_iff (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).mpr
        (Or.inl ⟨rfl, hcond.1, hcond.2⟩)
    · rw [if_neg hcond, if_neg]
      intro hmem
      have h := (mem_switchSetQ_mkTop_iff (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).mp hmem
      rcases h with ⟨-, hiU, htV⟩ | ⟨hj, -, -⟩
      · exact hcond ⟨hiU, htV⟩
      · norm_num at hj
  have hform1 : ∀ i t, planeIndQ
      (switchSetQ (p := 3) (q := 2) (r := 5) 0 0 0 {0} {0, 1})
      0 0 0 1 i t =
      if i ∈ ({0} : Finset (Fin 3))ᶜ ∧
          t ∈ ({0, 1} : Finset (Fin 5))ᶜ then 1 else 0 := by
    intro i t
    unfold planeIndQ
    by_cases hcond : i ∈ ({0} : Finset (Fin 3))ᶜ ∧
        t ∈ ({0, 1} : Finset (Fin 5))ᶜ
    · rw [if_pos hcond, if_pos]
      exact (mem_switchSetQ_mkTop_iff (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).mpr
        (Or.inr ⟨rfl, hcond.1, hcond.2⟩)
    · rw [if_neg hcond, if_neg]
      intro hmem
      have h := (mem_switchSetQ_mkTop_iff (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).mp hmem
      rcases h with ⟨hj, -, -⟩ | ⟨-, hiU, htV⟩
      · norm_num at hj
      · exact hcond ⟨hiU, htV⟩
  apply plane_dichotomy (p := 3) (r := 5)
  · exact planeIndQ_cases _ _ _ _ _
  · exact planeIndQ_cases _ _ _ _ _
  · intro i t
    rw [hform0 i t, hform1 i t]
    fin_cases i <;> fin_cases t <;> norm_num
  · refine ⟨fun i => if i ∈ ({0} : Finset (Fin 3)) then 0 else 1,
      fun t => if t ∈ ({0, 1} : Finset (Fin 5)) then -1 else 0,
      fun i t => ?_⟩
    rw [hform0 i t, hform1 i t]
    fin_cases i <;> fin_cases t <;> norm_num

/-- 例三（二元轴居中）：`Sq 3 2 5` 全集合并权重周期
⇒ bin 矩为零，经新入口
`binMoment_eq_zero_of_mergedPeriodicR`。 -/
theorem example_binMoment_univ_325 :
    binMoment (Finset.univ : Finset (Sq 3 2 5)) 0 0 0 1 1 = 0 := by
  apply binMoment_eq_zero_of_mergedPeriodicR (p := 3) (q := 2)
    (r := 5) (by norm_num) (by norm_num) (by norm_num)
  · intro j hj t ht t' ht'
    have hw : ∀ j' < 2, ∀ t'' < 5,
        foldWeight (Finset.univ : Finset (Sq 3 2 5)) 0
          (((0 + 2 * j' : ℕ) : ZMod (2 ^ 2)),
            ((0 + 5 * t'' : ℕ) : ZMod (5 ^ 2))) = 1 := by
      intro j' hj' t'' ht''
      have h := (foldWeight_eq_one_iff_line (p := 3) (q := 2)
        (r := 5) (by norm_num)
        (x₀ := mkTop (p := 3) (q := 2) (r := 5) 0 0 0 0 j' t'')
        (mem_univ _)).mpr (fun i _ => mem_univ _)
      rw [lowP_mkTop (by norm_num) (by norm_num)] at h
      exact h
    rw [hw j hj t ht, hw j hj t' ht']
  · norm_num

#check @atlasSliceX_of_lowQ_unary
#check @atlasSliceY_of_lowR_unary
#check @atlasSupply215_of_sliceSupply
#check @exists_fracPR
#check @binMoment_eq_unitBinMoment_of_lineUnionPR
#check @binMoment_eq_unitBinMoment_of_lineUnionPQ
#check @additive_of_mixed_moment_eq_zero
#check @unitAdditiveSupply215_of_mixedBinMoment
#check @periodWedgeExit215_of_commonFamily
#check @periodWedgeExit215_of_odd_binary_supplies
#check @planeIndQ_diff_additive
#check @plane_dichotomy
#check @switchDichotomy216_proved
#check @switchBinSeparation216_of_mergedPeriodic
#check @switchCore216_of_mergedPeriodic
#check @example_unitBinAdditive_univ_235'
#check @example_plane_dichotomy_325
#check @example_binMoment_univ_325
#print axioms atlasSliceX_of_lowQ_unary
#print axioms atlasSliceY_of_lowR_unary
#print axioms atlasSupply215_of_sliceSupply
#print axioms exists_fracPR
#print axioms binMoment_eq_unitBinMoment_of_lineUnionPR
#print axioms binMoment_eq_unitBinMoment_of_lineUnionPQ
#print axioms additive_of_mixed_moment_eq_zero
#print axioms unitAdditiveSupply215_of_mixedBinMoment
#print axioms periodWedgeExit215_of_commonFamily
#print axioms periodWedgeExit215_of_odd_binary_supplies
#print axioms planeIndQ_diff_additive
#print axioms plane_dichotomy
#print axioms switchDichotomy216_proved
#print axioms switchBinSeparation216_of_mergedPeriodic
#print axioms switchCore216_of_mergedPeriodic
#print axioms example_unitBinAdditive_univ_235'
#print axioms example_plane_dichotomy_325
#print axioms example_binMoment_univ_325

end PaqBRC.SquareBatch6A
