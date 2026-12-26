module

public import PaqBRC.SquareBatch3A

@[expose] public section

/-!
# 三平方支线第四批 B 路：215 加权折叠基础设施（note-215 §§2–6 / note-216 §2）

纸稿：`~/workspace/fuglede_square/纸稿/note-215.md`（§2 低轴加权折叠、
§3 单位锚、§5 cap 与 `n = BC`、§6 图册补集）、`note-216.md`
（§2 二元开关归到交叉线楔）、`note-214.md`、`note-213.md`、
`note-212.md`。分支图 `BRANCH_MAP_SQUARE.md` 只读。
输入：`PaqBRC.SquareBatch3A`（含迁移后的 `PaqBRC.SquareBatch2A`：
`CrossedWedge215`、`SwitchSet`、开关合并矩、共同纯顶整除；
`SquareBatch3A.SwitchReduction216`、214 分类、共指标出口、轴置换搬运）。
环境恒为 `Sq p q r = ZMod (p^2) × ZMod (q^2) × ZMod (r^2)`，
`p q r` 两两不同素数（允许 2）；不添大小门槛、点数假设。
门槛线不动；只新建本文件。

记号对应纸稿 §2：共同轴 `A = p`，`B = q`，`C = r`，
`H = ZMod (q^2) × ZMod (r^2)`。固定 `A` 低位 `u` 后把相同
`H` 地址合并，权重 `μ_u(h) = #{x ∈ X : lowP x = u, x.2 = h} / p`
（`foldWeight`）；`ν_s` 同理。单位权重 ⟺ 字面整条 `A` 顶线。

## 本文件真证（无 sorry / admit / 占位 / 改命题 / 结论塞回假设）

1. **215 §2 折叠权重本体**：`0 ≤ μ ≤ 1`；`μ = 1` ⟺ 整条 `A` 线
   （`foldWeight_eq_one_iff_line`）；总质量 `∑_h μ_u(h) = |X_u| / p`；
   两岸 cap（`¬PureTopR X` ⇒ 固定精确 `B` 坐标与 `C` 低位时
   `∑_{C 顶} μ ≤ 1`，镜像 `¬PureTopQ Y` ⇒ `∑_{B 顶} ν ≤ 1`）；
   交叉型下 `N = p^2 q r d`、`1 ≤ d ≤ min q r`、每片质量
   `= q r d`（`crossed_fold_bounds`，即纸稿 `n = BCd`）。
2. **215 §3 单位锚加权矩零**：`X` 有整条 `A` 线（单位权重）且同
   `A` 低位另一真点 `x'` 的 `H` 地址不同 ⇒ 对每个源低位 `s`，
   `ν_s` 在频率 `x'.2 - x₀.2` 的加权矩为零
   （`foldMoment_eq_zero_of_unit_anchor`；交叉型锚比较时频率在
   `B²、C²` 两轴皆满阶）。证明：整条线逐点与 `x'` 作 Gram，
   相对 `A` 系数相等分离源低位片。
3. **215 §5 no-cross cap ⇒ `d = 1`**：两岸各有单位锚且其
   `A` 低位片支撑落在锚的 `B/C` 低位十字内 ⇒ 片大小
   `≤ p(q^2+qr)`（镜像 `p(r^2+qr)`；弱于纸稿 `n ≤ B(B+C-1)`
   但足够），故 `d = 1`
   （`card_eq_of_noCross_anchors`，纸稿 §5 首段 cap 论证）。
4. **216 §2 开关 bin 矩非零**：二元轴居中（`q = 2`）的字面开关
   立方（两二元平面为互补矩形 `U×V` / `Uᶜ×Vᶜ`）的折叠 bin 矩
   `= ∑_{t∈V} ζ_r^{w t} ≠ 0`（`binMoment_switchCube_ne_zero`，
   `V` 真非空、`r ∤ w`）；bin 矩一般式
   `= (1/p) ∑_{x∈cube} ζ_q^{v·topQ x} ζ_r^{w·topR x}`。
5. **卡点缩减（蕴含真证）**：
   `crossedWedge215_of_core_anchor : WedgeCore215 → WedgeAnchor215
   → CrossedWedge215`，其中 `WedgeCore215` = 交叉型 + `d = 1` +
   两岸单位锚 no-cross（215 §§5–6 图册支），`WedgeAnchor215` =
   交叉型 +（整顶周期 ∨ 交叉锚比较）（215 §3 单位锚周期支 +
   单向周期出口）。无 `A` 线 ⇒ 整顶周期、无交叉锚 + §5 cap
   ⇒ `d = 1` 两步在本文件真证，故缩减是真分工不是改名。
   `switchReduction216_of_wedge_core : CrossedWedge215 →
   SwitchCore216 → SwitchReduction216`，其中 `SwitchCore216` =
   开关型 + 某 `X` 立方非 `P/R` 线并（216 §2 开关存在支）；
   无开关支经 swap23 真归到 215 楔（`Y` 立方线并由缺奇轴
   `r` 纯顶导出）。

## 最小缺失式（显式 Prop，未证，不冒充闭合）

* `WedgeCore215`（215 §5 后半 + §6）：`n = qr`、两岸单位锚
  no-cross 时，错误一元排除（§5 `B<C` 时 `ν` 非 `B` 低一元等）、
  两岸正确一元、单位图册与公共规范补集（§6
  `X` 补集 = 自由 `B` 低移 × 自由 `C` 顶移；`Y` 图册/打包二分）
  ⇒ 两岸铺砌。基础设施已备：权重/cap/质量/`d=1`/锚矩零。
* `WedgeAnchor215`（215 §3 + §6 周期出口）：交叉锚比较 ⇒ 对岸
  整顶周期（§3：分数 `C` 循环矩零 + 单位指示加性 ⇒ 字面周期；
  本文件只证其加权矩零输入），及整顶周期（奇轴 207 canonical
  公共补集 / 二元轴 216 §3 小包）⇒ 两岸铺砌。
* `SwitchCore216`（216 §2 开关排除）：`q = 2`、某 `X` 立方非
  `P/R` 线并（纸稿平面二分下即含开关残余）⇒ 两岸铺砌；纸稿路线
  是 `Y` 侧 `B` 单位图比较分离 bin + 开关 bin 矩非零（本文件
  已证字面开关 bin 矩非零）排除开关后归 215 楔。

下一站：`WedgeCore215` 的 §5 错误一元排除先行（单位图存在性
由 cap 饱和 + 锚矩零），或 `WedgeAnchor215` 的 §3 单位指示
加性；两者都只吃本文件折叠件，不必再动门槛线。
-/

namespace PaqBRC.SquareBatch4B

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A PaqBRC.SquareBatch3A

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 215 §2：低轴加权折叠权重 -/

/-- `H = B² × C²` 地址（纸稿 §2 的合并地址）。 -/
abbrev Haddr (q r : ℕ) := ZMod (q ^ 2) × ZMod (r ^ 2)

/-- 折叠计数：固定 `A` 低位 `u`、`H` 地址 `h` 处的 `A` 顶重数。 -/
def foldCount (S : Finset (Sq p q r)) (u : ℕ) (h : Haddr q r) : ℕ :=
  (S.filter fun x => lowP x = u ∧ x.2 = h).card

/-- 折叠权重 `μ_u(h)`（纸稿 §2：`A` 顶重数除以 `A`）。 -/
def foldWeight (S : Finset (Sq p q r)) (u : ℕ) (h : Haddr q r) : ℚ :=
  (foldCount S u h : ℚ) / p

theorem foldCount_le (hp : 0 < p) (S : Finset (Sq p q r)) (u : ℕ)
    (h : Haddr q r) : foldCount S u h ≤ p := by
  unfold foldCount
  have hcard := card_le_card_of_injOn
    (s := S.filter fun x => lowP x = u ∧ x.2 = h) (t := range p)
    (f := topP)
    (fun x _ => mem_range.mpr (topP_lt hp x))
    (fun x hx x' hx' hEq => by
      obtain ⟨-, hxu, hxh⟩ := mem_filter.mp hx
      obtain ⟨-, hx'u, hx'h⟩ := mem_filter.mp hx'
      have h2 : x.2 = x'.2 := by rw [hxh, hx'h]
      exact eq_of_low_top (by rw [hxu, hx'u]) hEq
        (by simp [lowQ, h2]) (by simp [topQ, h2])
        (by simp [lowR, h2]) (by simp [topR, h2]))
  rwa [card_range] at hcard

theorem foldWeight_nonneg (S : Finset (Sq p q r)) (u : ℕ) (h : Haddr q r) :
    0 ≤ foldWeight S u h := by
  unfold foldWeight
  positivity

theorem foldWeight_le_one (hp : 0 < p) (S : Finset (Sq p q r)) (u : ℕ)
    (h : Haddr q r) : foldWeight S u h ≤ 1 := by
  unfold foldWeight
  rw [div_le_one (by exact_mod_cast hp : (0 : ℚ) < p)]
  exact_mod_cast foldCount_le hp S u h

/-- 单位权重 ⟺ 整条字面 `A` 顶线在集内（纸稿 §2：
"UNIT weight means an actual full A top line"）。 -/
theorem foldWeight_eq_one_iff_line (hp : 0 < p) {S : Finset (Sq p q r)}
    {x₀ : Sq p q r} (hx₀ : x₀ ∈ S) :
    foldWeight S (lowP x₀) x₀.2 = 1 ↔
      ∀ i < p, shiftTopP x₀ i ∈ S := by
  classical
  constructor
  · intro hw i hi
    have hcount : foldCount S (lowP x₀) x₀.2 = p := by
      unfold foldWeight at hw
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp at hw
      exact_mod_cast hw
    -- topP 在纤维上单射、像含于 range p、基数 p ⇒ i 在像中
    set F := S.filter (fun x => lowP x = lowP x₀ ∧ x.2 = x₀.2) with hF
    have hFcard : F.card = p := hcount
    have hinj : Set.InjOn topP (F : Set (Sq p q r)) := by
      intro x hx x' hx' hEq
      simp only [hF, mem_coe, mem_filter] at hx hx'
      have h2 : x.2 = x'.2 := by rw [hx.2.2, hx'.2.2]
      exact eq_of_low_top (by rw [hx.2.1, hx'.2.1]) hEq
        (by simp [lowQ, h2]) (by simp [topQ, h2])
        (by simp [lowR, h2]) (by simp [topR, h2])
    have himage : F.image topP = range p := by
      apply eq_of_subset_of_card_le
      · intro j hj
        obtain ⟨x, -, rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (topP_lt hp x)
      · rw [card_range, card_image_of_injOn hinj, hFcard]
    have hiF : i ∈ F.image topP := by rw [himage]; exact mem_range.mpr hi
    obtain ⟨x, hxF, hxi⟩ := mem_image.mp hiF
    obtain ⟨hxS, -, hxh⟩ := mem_filter.mp hxF
    have hxeq : x = shiftTopP x₀ i := by
      apply eq_of_low_top
      · rw [(mem_filter.mp hxF).2.1, lowP_shiftTopP hp x₀ hi]
      · rw [hxi, topP_shiftTopP hp x₀ hi]
      · show x.2.1.val % q = x₀.2.1.val % q
        rw [congrArg Prod.fst hxh]
      · show x.2.1.val / q = x₀.2.1.val / q
        rw [congrArg Prod.fst hxh]
      · show x.2.2.val % r = x₀.2.2.val % r
        rw [congrArg Prod.snd hxh]
      · show x.2.2.val / r = x₀.2.2.val / r
        rw [congrArg Prod.snd hxh]
    rwa [hxeq] at hxS
  · intro hline
    have hge : p ≤ foldCount S (lowP x₀) x₀.2 := by
      unfold foldCount
      have hsub : (range p).image (shiftTopP x₀) ⊆
          S.filter (fun x => lowP x = lowP x₀ ∧ x.2 = x₀.2) := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
        rw [mem_range] at hi
        exact mem_filter.mpr ⟨hline i hi, lowP_shiftTopP hp x₀ hi, rfl⟩
      calc p = ((range p).image (shiftTopP x₀)).card := by
            rw [card_image_of_injOn, card_range]
            intro i hi j hj hEq
            simp only [mem_coe, mem_range] at hi hj
            have := congrArg topP hEq
            rwa [topP_shiftTopP hp x₀ hi, topP_shiftTopP hp x₀ hj] at this
        _ ≤ _ := card_le_card hsub
    have hcount : foldCount S (lowP x₀) x₀.2 = p :=
      le_antisymm (foldCount_le hp S _ _) hge
    unfold foldWeight
    rw [hcount]
    field_simp

/-- 总质量：`∑_h μ_u(h) = |S_u| / p`（纸稿 §2 的真实总质量）。 -/
theorem sum_foldWeight (S : Finset (Sq p q r)) (u : ℕ) :
    ∑ h : Haddr q r, foldWeight S u h =
      ((S.filter fun x => lowP x = u).card : ℚ) / p := by
  classical
  have hcount : ∑ h : Haddr q r, foldCount S u h =
      (S.filter fun x => lowP x = u).card := by
    rw [card_eq_sum_card_fiberwise
      (s := S.filter fun x => lowP x = u) (t := univ)
      (f := fun x => x.2) (fun x _ => mem_univ x.2)]
    apply sum_congr rfl
    intro h _
    unfold foldCount
    congr 1
    ext x
    simp only [mem_filter]
    tauto
  unfold foldWeight
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum, hcount]

/-! ## 2. 215 §2：两岸 cap -/

/-- cap（`X` 侧）：无纯 `C` 顶比较 ⇒ 固定精确 `B` 坐标 `β` 与
`C` 低位 `c`，`∑_{C 顶 t} μ_u(β, ↑(c+rt)) ≤ 1`
（纸稿 §2：`A` 顶标签集在不同 `C` 地址间不交）。 -/
theorem foldWeight_capR (hp : 0 < p) (hr : 0 < r) {S : Finset (Sq p q r)}
    (hnot : ¬ PureTopR S) (u : ℕ) (β : ZMod (q ^ 2)) {c : ℕ} (hc : c < r) :
    ∑ t ∈ range r,
      foldWeight S u (β, ((c + r * t : ℕ) : ZMod (r ^ 2))) ≤ 1 := by
  classical
  -- 计数版：Σ_t count = 组基数 ≤ p（topP 单射，否则纯 C 顶）
  set G := S.filter (fun x => lowP x = u ∧ x.2.1 = β ∧ lowR x = c) with hG
  have hsum : ∑ t ∈ range r,
      foldCount S u (β, ((c + r * t : ℕ) : ZMod (r ^ 2))) = G.card := by
    rw [card_eq_sum_card_fiberwise (s := G) (t := range r) (f := topR)
      (fun x _ => mem_range.mpr (topR_lt hr x))]
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    unfold foldCount
    congr 1
    ext x
    simp only [hG, mem_filter]
    constructor
    · rintro ⟨hxS, hxu, hx2⟩
      refine ⟨⟨hxS, hxu, congrArg Prod.fst hx2, ?_⟩, ?_⟩
      · have hγ : x.2.2 = ((c + r * t : ℕ) : ZMod (r ^ 2)) :=
          congrArg Prod.snd hx2
        show lowR x = c
        unfold lowR
        rw [hγ, val_mkCoord hc ht, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hc]
      · have hγ : x.2.2 = ((c + r * t : ℕ) : ZMod (r ^ 2)) :=
          congrArg Prod.snd hx2
        show topR x = t
        unfold topR
        rw [hγ, val_mkCoord hc ht, Nat.add_mul_div_left _ _ hr,
          Nat.div_eq_of_lt hc, zero_add]
    · rintro ⟨⟨hxS, hxu, hxβ, hxc⟩, hxt⟩
      refine ⟨hxS, hxu, Prod.ext hxβ ?_⟩
      show x.2.2 = ((c + r * t : ℕ) : ZMod (r ^ 2))
      rw [coordR_eq_cast x, hxc, hxt]
  have hGle : G.card ≤ p := by
    have hcard := card_le_card_of_injOn (s := G) (t := range p) (f := topP)
      (fun x _ => mem_range.mpr (topP_lt hp x))
      (fun x hx x' hx' hEq => by
        simp only [hG, mem_coe, mem_filter] at hx hx'
        by_contra hne
        -- topR 不同则纯 C 顶；相同则 x = x'
        by_cases htopR : topR x = topR x'
        · exact hne (eq_of_low_top (by rw [hx.2.1, hx'.2.1]) hEq
            (by simp [lowQ, hx.2.2.1, hx'.2.2.1])
            (by simp [topQ, hx.2.2.1, hx'.2.2.1])
            (by rw [hx.2.2.2, hx'.2.2.2]) htopR)
        · exact hnot ⟨x, hx.1, x', hx'.1,
            by
              rw [coordP_eq_cast x, coordP_eq_cast x', hx.2.1, hx'.2.1, hEq],
            by rw [hx.2.2.1, hx'.2.2.1],
            by rw [hx.2.2.2, hx'.2.2.2], htopR⟩)
    rwa [card_range] at hcard
  have hcount_le : ∑ t ∈ range r,
      foldCount S u (β, ((c + r * t : ℕ) : ZMod (r ^ 2))) ≤ p := by
    rw [hsum]; exact hGle
  unfold foldWeight
  rw [← Finset.sum_div, div_le_one (by exact_mod_cast hp : (0 : ℚ) < p)]
  rw [← Nat.cast_sum]
  exact_mod_cast hcount_le

/-- cap（`Y` 侧镜像）：无纯 `B` 顶比较 ⇒ 固定精确 `C` 坐标 `γ`
与 `B` 低位 `b`，`∑_{B 顶 j} ν_s(↑(b+qj), γ) ≤ 1`。 -/
theorem foldWeight_capQ (hp : 0 < p) (hq : 0 < q) {S : Finset (Sq p q r)}
    (hnot : ¬ PureTopQ S) (u : ℕ) (γ : ZMod (r ^ 2)) {b : ℕ} (hb : b < q) :
    ∑ j ∈ range q,
      foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)), γ) ≤ 1 := by
  classical
  set G := S.filter (fun x => lowP x = u ∧ x.2.2 = γ ∧ lowQ x = b) with hG
  have hsum : ∑ j ∈ range q,
      foldCount S u (((b + q * j : ℕ) : ZMod (q ^ 2)), γ) = G.card := by
    rw [card_eq_sum_card_fiberwise (s := G) (t := range q) (f := topQ)
      (fun x _ => mem_range.mpr (topQ_lt hq x))]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    unfold foldCount
    congr 1
    ext x
    simp only [hG, mem_filter]
    constructor
    · rintro ⟨hxS, hxu, hx2⟩
      refine ⟨⟨hxS, hxu, congrArg Prod.snd hx2, ?_⟩, ?_⟩
      · have hβ : x.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2)) :=
          congrArg Prod.fst hx2
        show lowQ x = b
        unfold lowQ
        rw [hβ, val_mkCoord hb hj, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hb]
      · have hβ : x.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2)) :=
          congrArg Prod.fst hx2
        show topQ x = j
        unfold topQ
        rw [hβ, val_mkCoord hb hj, Nat.add_mul_div_left _ _ hq,
          Nat.div_eq_of_lt hb, zero_add]
    · rintro ⟨⟨hxS, hxu, hxγ, hxb⟩, hxj⟩
      refine ⟨hxS, hxu, Prod.ext ?_ hxγ⟩
      show x.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2))
      rw [coordQ_eq_cast x, hxb, hxj]
  have hGle : G.card ≤ p := by
    have hcard := card_le_card_of_injOn (s := G) (t := range p) (f := topP)
      (fun x _ => mem_range.mpr (topP_lt hp x))
      (fun x hx x' hx' hEq => by
        simp only [hG, mem_coe, mem_filter] at hx hx'
        by_contra hne
        by_cases htopQ : topQ x = topQ x'
        · exact hne (eq_of_low_top (by rw [hx.2.1, hx'.2.1]) hEq
            (by rw [hx.2.2.2, hx'.2.2.2]) htopQ
            (by simp [lowR, hx.2.2.1, hx'.2.2.1])
            (by simp [topR, hx.2.2.1, hx'.2.2.1]))
        · exact hnot ⟨x, hx.1, x', hx'.1,
            by
              rw [coordP_eq_cast x, coordP_eq_cast x', hx.2.1, hx'.2.1, hEq],
            by rw [hx.2.2.1, hx'.2.2.1],
            by rw [hx.2.2.2, hx'.2.2.2], htopQ⟩)
    rwa [card_range] at hcard
  have hcount_le : ∑ j ∈ range q,
      foldCount S u (((b + q * j : ℕ) : ZMod (q ^ 2)), γ) ≤ p := by
    rw [hsum]; exact hGle
  unfold foldWeight
  rw [← Finset.sum_div, div_le_one (by exact_mod_cast hp : (0 : ℚ) < p)]
  rw [← Nat.cast_sum]
  exact_mod_cast hcount_le

/-! ## 3. 215 §2：质量界与 `n = BCd` -/

/-- 平方轴重指标：`∑_{γ : ZMod (r^2)} g γ =
∑_{c<r} ∑_{t<r} g ↑(c + r t)`（低位 × 顶位）。 -/
theorem sum_zmod_sq {r : ℕ} [NeZero r] {M : Type*} [AddCommMonoid M]
    (g : ZMod (r ^ 2) → M) :
    ∑ γ : ZMod (r ^ 2), g γ =
      ∑ c ∈ range r, ∑ t ∈ range r, g (((c + r * t : ℕ)) : ZMod (r ^ 2)) := by
  classical
  have hr : 0 < r := NeZero.pos r
  let e : Fin r × Fin r ≃ ZMod (r ^ 2) := {
    toFun := fun ct => ((ct.1.val + r * ct.2.val : ℕ) : ZMod (r ^ 2))
    invFun := fun γ => (⟨γ.val % r, Nat.mod_lt _ hr⟩,
      ⟨γ.val / r, by
        rw [Nat.div_lt_iff_lt_mul hr]
        have h := ZMod.val_lt γ
        nlinarith [h]⟩)
    left_inv := by
      intro ⟨c, t⟩
      have hval : (((c.val + r * t.val : ℕ)) : ZMod (r ^ 2)).val =
          c.val + r * t.val := by
        apply ZMod.val_natCast_of_lt
        nlinarith [c.isLt, t.isLt, hr]
      apply Prod.ext <;> apply Fin.ext <;> simp only [hval]
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
      · rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt c.isLt, zero_add]
    right_inv := by
      intro γ
      show (((γ.val % r + r * (γ.val / r) : ℕ)) : ZMod (r ^ 2)) = γ
      rw [Nat.mod_add_div, ZMod.natCast_zmod_val] }
  calc ∑ γ : ZMod (r ^ 2), g γ
      = ∑ ct : Fin r × Fin r, g (e ct) :=
        (Fintype.sum_equiv e (fun ct => g (e ct)) g (fun ct => rfl)).symm
    _ = ∑ c : Fin r, ∑ t : Fin r,
          g (((c.val + r * t.val : ℕ)) : ZMod (r ^ 2)) :=
        Fintype.sum_prod_type _
    _ = ∑ c : Fin r, ∑ t ∈ range r,
          g (((c.val + r * t : ℕ)) : ZMod (r ^ 2)) :=
        sum_congr rfl fun c _ => Fin.sum_univ_eq_sum_range
          (fun t => g (((c.val + r * t : ℕ)) : ZMod (r ^ 2))) r
    _ = ∑ c ∈ range r, ∑ t ∈ range r,
          g (((c + r * t : ℕ)) : ZMod (r ^ 2)) :=
        Fin.sum_univ_eq_sum_range
          (fun c => ∑ t ∈ range r,
            g (((c + r * t : ℕ)) : ZMod (r ^ 2))) r

/-- 质量 cap 界（`X` 侧）：无纯 `C` 顶 ⇒ 每片质量 `≤ q^2 r`
（纸稿 §2：`n ≤ B²C`）。 -/
theorem sum_foldWeight_le_of_not_pureTopR (hp : 0 < p) (hr : 0 < r)
    {S : Finset (Sq p q r)} (hnot : ¬ PureTopR S) (u : ℕ) :
    ∑ h : Haddr q r, foldWeight S u h ≤ q ^ 2 * r := by
  classical
  calc ∑ h : Haddr q r, foldWeight S u h
      = ∑ β : ZMod (q ^ 2), ∑ c ∈ range r, ∑ t ∈ range r,
          foldWeight S u (β, ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro β _
        exact sum_zmod_sq _
    _ ≤ ∑ β : ZMod (q ^ 2), ∑ _c ∈ range r, (1 : ℚ) := by
        apply sum_le_sum
        intro β _
        apply sum_le_sum
        intro c hc
        exact foldWeight_capR hp hr hnot u β (mem_range.mp hc)
    _ = q ^ 2 * r := by
        simp [Finset.sum_const, card_univ, ZMod.card]

/-- 质量 cap 界（`Y` 侧镜像）：无纯 `B` 顶 ⇒ 每片质量 `≤ q r^2`
（纸稿 §2：`n ≤ BC²`）。 -/
theorem sum_foldWeight_le_of_not_pureTopQ (hp : 0 < p) (hq : 0 < q)
    {S : Finset (Sq p q r)} (hnot : ¬ PureTopQ S) (u : ℕ) :
    ∑ h : Haddr q r, foldWeight S u h ≤ q * r ^ 2 := by
  classical
  calc ∑ h : Haddr q r, foldWeight S u h
      = ∑ γ : ZMod (r ^ 2), ∑ b ∈ range q, ∑ j ∈ range q,
          foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)), γ) := by
        rw [Fintype.sum_prod_type_right]
        apply sum_congr rfl
        intro γ _
        exact sum_zmod_sq _
    _ ≤ ∑ γ : ZMod (r ^ 2), ∑ _b ∈ range q, (1 : ℚ) := by
        apply sum_le_sum
        intro γ _
        apply sum_le_sum
        intro b hb
        exact foldWeight_capQ hp hq hnot u γ (mem_range.mp hb)
    _ = q * r ^ 2 := by
        simp [Finset.sum_const, card_univ, ZMod.card]
        push_cast
        ring

/-- 对岸纯 `A` 顶 ⇒ `A` 低位片大小恒定：`p * |X_u| = N`。 -/
theorem slice_card_mul_eq {X Y : Finset (Sq p q r)} (hp : p.Prime)
    (hs : IsSpectralPair X Y) (hY : PureTopP Y) {u : ℕ} (hu : u < p) :
    p * (X.filter fun x => lowP x = u).card = X.card := by
  have huni : ∀ i < p, (X.filter fun x => lowP x = i).card =
      (X.filter fun x => lowP x = u).card :=
    fun i hi => lowP_card_eq_of_pureTopP hp hs.symm hY hi hu
  rw [card_eq_sum_lowP hp.pos X,
    sum_congr rfl (fun i hi => huni i (mem_range.mp hi)),
    sum_const, card_range, smul_eq_mul]

/-- **215 §2 交叉型折叠界**：`N = p^2 q r d`、`1 ≤ d ≤ min q r`，
两岸每片折叠质量都等于 `n = q r d`（纸稿 `n = BCd`）。 -/
theorem crossed_fold_bounds {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y) :
    ∃ d : ℕ, X.card = p ^ 2 * q * r * d ∧ 1 ≤ d ∧ d ≤ q ∧ d ≤ r ∧
      (∀ u < p, ∑ h : Haddr q r, foldWeight X u h = q * r * d) ∧
      (∀ s < p, ∑ h : Haddr q r, foldWeight Y s h = q * r * d) := by
  obtain ⟨d, hd⟩ := dvd_card_of_crossed_pureTop hp hq hr hpq hpr hqr hs
    hPX hPY hQX hRY
  have hXne : X.Nonempty := by
    obtain ⟨x, hx, -⟩ := hPX
    exact ⟨x, hx⟩
  have hd1 : 1 ≤ d := by
    by_contra h
    push Not at h
    interval_cases d
    simp at hd
    rw [hd] at hXne
    exact absurd (card_pos.mpr hXne) (by simp)
  have hmassX : ∀ u < p, ∑ h : Haddr q r, foldWeight X u h = q * r * d := by
    intro u hu
    have hslice : p * (X.filter fun x => lowP x = u).card = X.card :=
      slice_card_mul_eq hp hs hPY hu
    have hcard : (X.filter fun x => lowP x = u).card = p * (q * r * d) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [hslice, hd]
      ring
    rw [sum_foldWeight, hcard]
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
    push_cast
    ring
  have hmassY : ∀ s < p, ∑ h : Haddr q r, foldWeight Y s h = q * r * d := by
    intro s hslt
    have hslice : p * (Y.filter fun y => lowP y = s).card = Y.card :=
      slice_card_mul_eq hp hs.symm hPX hslt
    have hcard : (Y.filter fun y => lowP y = s).card = p * (q * r * d) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [hslice, ← hs.card_eq, hd]
      ring
    rw [sum_foldWeight, hcard]
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
    push_cast
    ring
  have hdq : d ≤ q := by
    have hle := sum_foldWeight_le_of_not_pureTopR hp.pos hr.pos hnRX 0
    rw [hmassX 0 hp.pos] at hle
    have hle' : (q * r * d : ℚ) ≤ q ^ 2 * r := hle
    have hqrpos : (0 : ℚ) < q * r :=
      mul_pos (by exact_mod_cast hq.pos) (by exact_mod_cast hr.pos)
    have hle2 : (d : ℚ) ≤ q := by
      apply le_of_mul_le_mul_left _ hqrpos
      calc ((q : ℚ) * r) * d = q * r * d := by ring
        _ ≤ q ^ 2 * r := hle'
        _ = ((q : ℚ) * r) * q := by ring
    exact_mod_cast hle2
  have hdr : d ≤ r := by
    have hle := sum_foldWeight_le_of_not_pureTopQ hp.pos hq.pos hnQY 0
    rw [hmassY 0 hp.pos] at hle
    have hle' : (q * r * d : ℚ) ≤ q * r ^ 2 := hle
    have hqrpos : (0 : ℚ) < q * r :=
      mul_pos (by exact_mod_cast hq.pos) (by exact_mod_cast hr.pos)
    have hle2 : (d : ℚ) ≤ r := by
      apply le_of_mul_le_mul_left _ hqrpos
      calc ((q : ℚ) * r) * d = q * r * d := by ring
        _ ≤ q * r ^ 2 := hle'
        _ = ((q : ℚ) * r) * r := by ring
    exact_mod_cast hle2
  exact ⟨d, hd, hd1, hdq, hdr, hmassX, hmassY⟩

/-! ## 4. 215 §2–3：加权矩与单位锚 -/

/-- `H` 上的真实字符 `χ_H(k, h)`。 -/
noncomputable def charH (k h : Haddr q r) : ℂ :=
  ZMod.stdAddChar (k.1 * h.1) * ZMod.stdAddChar (k.2 * h.2)

/-- 折叠加权矩 `∑_h μ_u(h) χ_H(k, h)`（纸稿 §2 的加权
Fourier 矩；单位锚饱和性在此形下使用）。 -/
noncomputable def foldMoment (S : Finset (Sq p q r)) (u : ℕ)
    (k : Haddr q r) : ℂ :=
  ∑ h : Haddr q r, (foldWeight S u h : ℂ) * charH k h

/-- 加权矩的片和式：`p * foldMoment = ∑_{x ∈ S_u} χ_H(k, x.2)`。 -/
theorem mul_foldMoment_eq_slice_sum (hp : 0 < p) (S : Finset (Sq p q r))
    (u : ℕ) (k : Haddr q r) :
    (p : ℂ) * foldMoment S u k =
      ∑ x ∈ S.filter (fun x => lowP x = u), charH k x.2 := by
  classical
  have hgroup : ∑ x ∈ S.filter (fun x => lowP x = u), charH k x.2 =
      ∑ h : Haddr q r, (foldCount S u h : ℂ) * charH k h := by
    rw [← sum_fiberwise_of_maps_to
      (s := S.filter (fun x => lowP x = u)) (t := univ)
      (g := fun x => x.2) (f := fun x => charH k x.2)
      (fun x _ => mem_univ x.2)]
    apply sum_congr rfl
    intro h _
    have hfilter : (S.filter (fun x => lowP x = u)).filter
        (fun x => x.2 = h) =
        S.filter (fun x => lowP x = u ∧ x.2 = h) := by
      ext x
      simp only [mem_filter]
      tauto
    rw [hfilter, sum_congr rfl (g := fun _ => charH k h)
      (fun x hx => by rw [(mem_filter.mp hx).2.2]),
      sum_const, nsmul_eq_mul]
    rfl
  rw [hgroup]
  unfold foldMoment foldWeight
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro h _
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

/-- 相位分离：同 `A` 低位两点之差的字符 =
`A` 低位相位（只依赖源 `lowP`）× `H` 字符（纸稿 §2：
"Ordinary A phases factor as row/column gauges"）。 -/
theorem productChar_sub_shiftTopP {x₀ x' y : Sq p q r}
    (hlow : lowP x' = lowP x₀) {i : ℕ} (hi : i < p) :
    productChar (x' - shiftTopP x₀ i) y =
      (ZMod.stdAddChar (1 : ZMod p) ^ (topP x' + p - i)) ^ lowP y *
        charH (x'.2 - x₀.2) y.2 := by
  have hdiff : (x' - shiftTopP x₀ i).1 =
      ((p * (topP x' + p - i) : ℕ) : ZMod (p ^ 2)) := by
    show x'.1 - ((lowP x₀ + p * i : ℕ) : ZMod (p ^ 2)) = _
    rw [coordP_eq_cast x', hlow]
    have hcast : ((p * (topP x' + p - i) : ℕ) : ZMod (p ^ 2)) =
        ((lowP x₀ + p * topP x' : ℕ) : ZMod (p ^ 2)) -
          ((lowP x₀ + p * i : ℕ) : ZMod (p ^ 2)) := by
      have hi' : i ≤ topP x' + p := by omega
      rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left p hi')]
      push_cast
      have hpp : ((p * p : ℕ) : ZMod (p ^ 2)) = 0 := by
        rw [← pow_two]
        exact ZMod.natCast_self _
      push_cast at hpp
      linear_combination hpp
    rw [hcast]
  unfold productChar charH
  rw [hdiff, stdAddChar_top_mul, mul_assoc, pow_mul]
  rfl

/-- **215 §3 单位锚矩零**：`X` 有整条 `A` 线（单位权重锚
`x₀`），同 `A` 低位另一真点 `x'` 的 `H` 地址不同 ⇒ 每个源
低位片 `s` 的折叠权重 `ν_s` 在频率 `x'.2 - x₀.2` 处加权矩
为零。交叉锚比较（`lowQ`、`lowR` 皆不同）时该频率在
`B²、C²` 两轴满阶（见 `unit_anchor_cross_freq`）。 -/
theorem foldMoment_eq_zero_of_unit_anchor {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r)
    (hs : IsSpectralPair X Y)
    {x₀ x' : Sq p q r} (hx' : x' ∈ X)
    (hlow : lowP x' = lowP x₀)
    (hline : ∀ i < p, shiftTopP x₀ i ∈ X)
    (hne2 : x'.2 ≠ x₀.2)
    {s : ℕ} (hslt : s < p) :
    foldMoment Y s (x'.2 - x₀.2) = 0 := by
  classical
  set C : ℕ → ℂ := fun s =>
    ∑ y ∈ Y.filter (fun y => lowP y = s), charH (x'.2 - x₀.2) y.2 with hC
  have hCeq : ∀ a < p, ∀ b < p, C a = C b := by
    have hCmem : ∀ i < p, C i ∈ IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (q ^ 2 * r ^ 2))} : Set ℂ) := by
      intro i _
      show (∑ y ∈ Y.filter (fun y => lowP y = i),
        charH (x'.2 - x₀.2) y.2) ∈ _
      apply sum_mem
      intro y _
      unfold charH
      apply mul_mem
      · exact CoarseChar.memField (dvd_mul_right _ _) _
      · exact CoarseChar.memField (dvd_mul_left _ _) _
    have hkey : ∀ d < p,
        ∑ s ∈ range p, (ZMod.stdAddChar (1 : ZMod p) ^ d) ^ s * C s = 0 := by
      intro d hd
      set i := if d ≤ topP x' then topP x' - d else topP x' + p - d
        with hidef
      have hi : i < p := by
        rw [hidef]
        split
        · have := topP_lt hp.pos x'
          omega
        · omega
      have hne : shiftTopP x₀ i ≠ x' := by
        intro heq
        apply hne2
        exact (congrArg Prod.snd heq).symm
      have hgram : Selector.gram productChar Y (shiftTopP x₀ i) x' = 0 :=
        hs.symm.orthogonal _ (hline i hi) x' hx' hne
      have hzeta : ZMod.stdAddChar (1 : ZMod p) ^ (topP x' + p - i) =
          ZMod.stdAddChar (1 : ZMod p) ^ d := by
        by_cases hdle : d ≤ topP x'
        · have hi_eq : i = topP x' - d := by rw [hidef, if_pos hdle]
          rw [hi_eq, show topP x' + p - (topP x' - d) = p + d by omega,
            pow_add, (CoarseChar.prim p).pow_eq_one, one_mul]
        · have hi_eq : i = topP x' + p - d := by rw [hidef, if_neg hdle]
          rw [hi_eq, show topP x' + p - (topP x' + p - d) = d by omega]
      calc ∑ s ∈ range p, (ZMod.stdAddChar (1 : ZMod p) ^ d) ^ s * C s
          = ∑ y ∈ Y, (ZMod.stdAddChar (1 : ZMod p) ^ d) ^ lowP y *
              charH (x'.2 - x₀.2) y.2 := by
            rw [← sum_fiberwise_of_maps_to (s := Y) (t := range p)
              (g := lowP)
              (f := fun y => (ZMod.stdAddChar (1 : ZMod p) ^ d) ^ lowP y *
                charH (x'.2 - x₀.2) y.2)
              (fun y _ => mem_range.mpr (lowP_lt hp.pos y))]
            apply sum_congr rfl
            intro s _
            show (ZMod.stdAddChar (1 : ZMod p) ^ d) ^ s *
                (∑ y ∈ Y.filter (fun y => lowP y = s),
                  charH (x'.2 - x₀.2) y.2) = _
            rw [Finset.mul_sum]
            apply sum_congr rfl
            intro y hy
            rw [(mem_filter.mp hy).2]
        _ = ∑ y ∈ Y, productChar (x' - shiftTopP x₀ i) y := by
            apply sum_congr rfl
            intro y _
            rw [productChar_sub_shiftTopP hlow hi, hzeta]
        _ = Selector.gram productChar Y (shiftTopP x₀ i) x' := by
            unfold Selector.gram
            apply sum_congr rfl
            intro y _
            have hsymm : ∀ u v : Sq p q r,
                productChar u v = productChar v u :=
              fun u v => by simp [productChar, mul_comm]
            rw [hsymm y (shiftTopP x₀ i), hsymm y x',
              star_productChar_mul]
        _ = 0 := hgram
    have hcop : Nat.Coprime p (q ^ 2 * r ^ 2) :=
      Nat.Coprime.mul_right
        (((Nat.coprime_primes hp hq).mpr hpq).pow_right 2)
        (((Nat.coprime_primes hp hr).mpr hpr).pow_right 2)
    intro a ha b hb
    exact coeff_eq_of_prime_sum hp hcop C hCmem 1 hp.not_dvd_one
      (hkey 1 hp.one_lt) ha hb
  have hsum0 : ∑ s ∈ range p, C s = 0 := by
    have hne : shiftTopP x₀ (topP x') ≠ x' := by
      intro heq
      apply hne2
      exact (congrArg Prod.snd heq).symm
    have hgram : Selector.gram productChar Y
        (shiftTopP x₀ (topP x')) x' = 0 :=
      hs.symm.orthogonal _ (hline _ (topP_lt hp.pos x')) x' hx' hne
    calc ∑ s ∈ range p, C s
        = ∑ y ∈ Y, charH (x'.2 - x₀.2) y.2 := by
          rw [← sum_fiberwise_of_maps_to (s := Y) (t := range p)
            (g := lowP) (f := fun y => charH (x'.2 - x₀.2) y.2)
            (fun y _ => mem_range.mpr (lowP_lt hp.pos y))]
      _ = ∑ y ∈ Y, productChar (x' - shiftTopP x₀ (topP x')) y := by
          apply sum_congr rfl
          intro y _
          rw [productChar_sub_shiftTopP hlow (topP_lt hp.pos x')]
          have hexp : topP x' + p - topP x' = p := by omega
          rw [hexp, (CoarseChar.prim p).pow_eq_one, one_pow, one_mul]
      _ = Selector.gram productChar Y (shiftTopP x₀ (topP x')) x' := by
          unfold Selector.gram
          apply sum_congr rfl
          intro y _
          have hsymm : ∀ u v : Sq p q r,
              productChar u v = productChar v u :=
            fun u v => by simp [productChar, mul_comm]
          rw [hsymm y (shiftTopP x₀ (topP x')), hsymm y x',
            star_productChar_mul]
      _ = 0 := hgram
  have hCs : C s = 0 := by
    have hconst : ∑ t ∈ range p, C t = p * C s := by
      rw [sum_congr rfl (fun t ht => hCeq t (mem_range.mp ht) s hslt),
        sum_const, card_range, nsmul_eq_mul]
    rw [hsum0] at hconst
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact (mul_eq_zero.mp hconst.symm).resolve_left hpC
  have hmul := mul_foldMoment_eq_slice_sum hp.pos Y s (x'.2 - x₀.2)
  have hCs' : ∑ y ∈ Y.filter (fun y => lowP y = s),
      charH (x'.2 - x₀.2) y.2 = 0 := hCs
  rw [hCs'] at hmul
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact (mul_eq_zero.mp hmul).resolve_left hpC

/-- 交叉锚比较的频率满阶性：`lowQ`、`lowR` 皆不同 ⇒
频率 `x'.2 - x₀.2` 在 `B`、`C` 两轴低位皆非零
（即满 `B²C²` 阶，纸稿 §3 的 mixed-full 频率）。 -/
theorem unit_anchor_cross_freq {x₀ x' : Sq p q r}
    (hQ : lowQ x' ≠ lowQ x₀) (hR : lowR x' ≠ lowR x₀) :
    (x'.2 - x₀.2).1.val % q ≠ 0 ∧ (x'.2 - x₀.2).2.val % r ≠ 0 := by
  constructor
  · show (x'.2.1 - x₀.2.1).val % q ≠ 0
    exact sub_val_mod_ne_zero (Ne.symm hQ)
  · show (x'.2.2 - x₀.2.2).val % r ≠ 0
    exact sub_val_mod_ne_zero (Ne.symm hR)

/-! ## 5. 215 §5：no-cross cap 与 `d = 1` -/

/-- cap 组基数（`C` 侧）：固定 `A` 低位、精确 `B` 坐标、`C`
低位的组至多 `p` 点（`topP` 单射，否则纯 `C` 顶）。 -/
theorem card_groupR_le (hp : 0 < p) {S : Finset (Sq p q r)}
    (hnot : ¬ PureTopR S) (u : ℕ) (β : ZMod (q ^ 2)) (c : ℕ) :
    (S.filter (fun x => lowP x = u ∧ x.2.1 = β ∧ lowR x = c)).card ≤ p := by
  classical
  have hcard := card_le_card_of_injOn
    (s := S.filter (fun x => lowP x = u ∧ x.2.1 = β ∧ lowR x = c))
    (t := range p) (f := topP)
    (fun x _ => mem_range.mpr (topP_lt hp x))
    (fun x hx x' hx' hEq => by
      simp only [mem_coe, mem_filter] at hx hx'
      by_contra hne
      by_cases htopR : topR x = topR x'
      · exact hne (eq_of_low_top (by rw [hx.2.1, hx'.2.1]) hEq
          (by simp [lowQ, hx.2.2.1, hx'.2.2.1])
          (by simp [topQ, hx.2.2.1, hx'.2.2.1])
          (by rw [hx.2.2.2, hx'.2.2.2]) htopR)
      · exact hnot ⟨x, hx.1, x', hx'.1,
          by rw [coordP_eq_cast x, coordP_eq_cast x', hx.2.1, hx'.2.1, hEq],
          by rw [hx.2.2.1, hx'.2.2.1],
          by rw [hx.2.2.2, hx'.2.2.2], htopR⟩)
  rwa [card_range] at hcard

/-- cap 组基数（`B` 侧镜像）。 -/
theorem card_groupQ_le (hp : 0 < p) {S : Finset (Sq p q r)}
    (hnot : ¬ PureTopQ S) (u : ℕ) (γ : ZMod (r ^ 2)) (b : ℕ) :
    (S.filter (fun x => lowP x = u ∧ x.2.2 = γ ∧ lowQ x = b)).card ≤ p := by
  classical
  have hcard := card_le_card_of_injOn
    (s := S.filter (fun x => lowP x = u ∧ x.2.2 = γ ∧ lowQ x = b))
    (t := range p) (f := topP)
    (fun x _ => mem_range.mpr (topP_lt hp x))
    (fun x hx x' hx' hEq => by
      simp only [mem_coe, mem_filter] at hx hx'
      by_contra hne
      by_cases htopQ : topQ x = topQ x'
      · exact hne (eq_of_low_top (by rw [hx.2.1, hx'.2.1]) hEq
          (by rw [hx.2.2.2, hx'.2.2.2]) htopQ
          (by simp [lowR, hx.2.2.1, hx'.2.2.1])
          (by simp [topR, hx.2.2.1, hx'.2.2.1]))
      · exact hnot ⟨x, hx.1, x', hx'.1,
          by rw [coordP_eq_cast x, coordP_eq_cast x', hx.2.1, hx'.2.1, hEq],
          by rw [hx.2.2.1, hx'.2.2.1],
          by rw [hx.2.2.2, hx'.2.2.2], htopQ⟩)
  rwa [card_range] at hcard

/-- 精确坐标低位恒定的坐标数：`#{β : ZMod (q^2) | β.val % q = b₀}
= q`（`b₀ < q`）。 -/
theorem card_filter_val_mod_eq {q : ℕ} [NeZero q] {b₀ : ℕ} (hb₀ : b₀ < q) :
    (univ.filter (fun β : ZMod (q ^ 2) => β.val % q = b₀)).card = q := by
  classical
  have hq : 0 < q := NeZero.pos q
  trans (univ : Finset (Fin q)).card
  · apply Finset.card_bij (fun β _ => (⟨β.val / q, by
    rw [Nat.div_lt_iff_lt_mul hq]
    have h := ZMod.val_lt β
    nlinarith [h]⟩ : Fin q))
    · intro β _
      exact mem_univ _
    · intro β hβ β' hβ' hEq
      simp only [mem_filter, mem_univ, true_and] at hβ hβ'
      have hdiv : β.val / q = β'.val / q := congrArg Fin.val hEq
      have hval : β.val = β'.val := by
        have h1 := Nat.mod_add_div β.val q
        have h2 := Nat.mod_add_div β'.val q
        rw [hdiv] at h1
        omega
      exact ZMod.val_injective _ hval
    · intro j _
      refine ⟨((b₀ + q * j.val : ℕ) : ZMod (q ^ 2)), ?_, ?_⟩
      · apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        rw [val_mkCoord hb₀ j.isLt, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hb₀]
      · apply Fin.ext
        show (((b₀ + q * j.val : ℕ) : ZMod (q ^ 2))).val / q = j.val
        rw [val_mkCoord hb₀ j.isLt, Nat.add_mul_div_left _ _ hq,
          Nat.div_eq_of_lt hb₀, zero_add]
  · rw [card_univ, Fintype.card_fin]

/-- **215 §5 no-cross slice 界（`X` 侧）**：锚 `x₀` 的 `A` 低位
片支撑落在 `lowQ = lowQ x₀ ∨ lowR = lowR x₀` 十字内、且无纯
`C` 顶 ⇒ 片大小 `≤ p (q^2 + q r)`（cap 组至多 `q^2 + qr` 个，
每组 `≤ p`；纸稿 §5 的 `n ≤ B(B+C-1)` 的弱化版，足够逼 `d=1`）。 -/
theorem slice_card_le_of_noCrossR (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {S : Finset (Sq p q r)} (hnot : ¬ PureTopR S) {x₀ : Sq p q r}
    (hcross : ∀ x ∈ S, lowP x = lowP x₀ →
      lowQ x = lowQ x₀ ∨ lowR x = lowR x₀) :
    (S.filter (fun x => lowP x = lowP x₀)).card ≤ p * (q ^ 2 + q * r) := by
  classical
  set A : Finset (ZMod (q ^ 2) × ℕ) :=
    (univ ×ˢ range r).filter
      (fun βc => βc.2 = lowR x₀ ∨ βc.1.val % q = lowQ x₀) with hA
  have hgroup : ∀ βc : ZMod (q ^ 2) × ℕ,
      (S.filter (fun x => lowP x = lowP x₀ ∧ x.2.1 = βc.1 ∧
        lowR x = βc.2)).card ≤ p :=
    fun βc => card_groupR_le hp hnot _ _ _
  have hzero : ∀ βc ∈ univ ×ˢ range r, βc ∉ A →
      (S.filter (fun x => lowP x = lowP x₀ ∧ x.2.1 = βc.1 ∧
        lowR x = βc.2)).card = 0 := by
    intro βc hβc hnotA
    rw [hA, mem_filter] at hnotA
    push Not at hnotA
    obtain ⟨hc, hβ⟩ := hnotA hβc
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hxS, hxu, hxβ, hxc⟩ := mem_filter.mp hx
    rcases hcross x hxS hxu with hQ | hR
    · apply hβ
      show βc.1.val % q = lowQ x₀
      rw [← hxβ]
      exact hQ
    · exact hc (by rw [← hxc, hR])
  have hcardA : A.card ≤ q ^ 2 + q * r := by
    have hsub : A ⊆ (univ ×ˢ {lowR x₀}) ∪
        ((univ.filter (fun β : ZMod (q ^ 2) => β.val % q = lowQ x₀)) ×ˢ
          range r) := by
      intro βc hβc
      rw [hA, mem_filter] at hβc
      rcases hβc.2 with hc | hβ
      · apply mem_union_left
        exact mem_product.mpr ⟨mem_univ _, by simp [hc]⟩
      · apply mem_union_right
        exact mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hβ⟩, (mem_product.mp hβc.1).2⟩
    calc A.card ≤ ((univ ×ˢ {lowR x₀}) ∪
            ((univ.filter (fun β : ZMod (q ^ 2) =>
              β.val % q = lowQ x₀)) ×ˢ range r)).card :=
          card_le_card hsub
      _ ≤ (univ ×ˢ {lowR x₀}).card +
            ((univ.filter (fun β : ZMod (q ^ 2) =>
              β.val % q = lowQ x₀)) ×ˢ range r).card :=
          card_union_le _ _
      _ = q ^ 2 + q * r := by
          rw [card_product, card_product, card_univ, ZMod.card,
            card_singleton, card_range,
            card_filter_val_mod_eq (lowQ_lt hq x₀)]
          ring
  calc (S.filter (fun x => lowP x = lowP x₀)).card
      = ∑ βc ∈ univ ×ˢ range r,
          (S.filter (fun x => lowP x = lowP x₀ ∧ x.2.1 = βc.1 ∧
            lowR x = βc.2)).card := by
        rw [card_eq_sum_card_fiberwise
          (s := S.filter (fun x => lowP x = lowP x₀))
          (t := univ ×ˢ range r) (f := fun x => (x.2.1, lowR x))
          (fun x _ => mem_product.mpr
            ⟨mem_univ _, mem_range.mpr (lowR_lt hr x)⟩)]
        apply sum_congr rfl
        intro βc _
        congr 1
        ext x
        simp only [mem_filter, Prod.ext_iff]
        tauto
    _ = ∑ βc ∈ A,
          (S.filter (fun x => lowP x = lowP x₀ ∧ x.2.1 = βc.1 ∧
            lowR x = βc.2)).card :=
        (sum_subset (filter_subset _ _)
          (fun βc hβc hnotA => hzero βc hβc hnotA)).symm
    _ ≤ ∑ _βc ∈ A, p := sum_le_sum fun βc _ => hgroup βc
    _ = A.card * p := by rw [sum_const, smul_eq_mul]
    _ ≤ p * (q ^ 2 + q * r) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left p hcardA

/-- **215 §5 no-cross slice 界（`Y` 侧镜像）**。 -/
theorem slice_card_le_of_noCrossQ (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {S : Finset (Sq p q r)} (hnot : ¬ PureTopQ S) {x₀ : Sq p q r}
    (hcross : ∀ x ∈ S, lowP x = lowP x₀ →
      lowQ x = lowQ x₀ ∨ lowR x = lowR x₀) :
    (S.filter (fun x => lowP x = lowP x₀)).card ≤ p * (r ^ 2 + q * r) := by
  classical
  set A : Finset (ℕ × ZMod (r ^ 2)) :=
    (range q ×ˢ univ).filter
      (fun bγ => bγ.1 = lowQ x₀ ∨ bγ.2.val % r = lowR x₀) with hA
  have hgroup : ∀ bγ : ℕ × ZMod (r ^ 2),
      (S.filter (fun x => lowP x = lowP x₀ ∧ x.2.2 = bγ.2 ∧
        lowQ x = bγ.1)).card ≤ p :=
    fun bγ => card_groupQ_le hp hnot _ _ _
  have hzero : ∀ bγ ∈ range q ×ˢ univ, bγ ∉ A →
      (S.filter (fun x => lowP x = lowP x₀ ∧ x.2.2 = bγ.2 ∧
        lowQ x = bγ.1)).card = 0 := by
    intro bγ hbγ hnotA
    rw [hA, mem_filter] at hnotA
    push Not at hnotA
    obtain ⟨hb, hγ⟩ := hnotA hbγ
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hxS, hxu, hxγ, hxb⟩ := mem_filter.mp hx
    rcases hcross x hxS hxu with hQ | hR
    · exact hb (by rw [← hxb, hQ])
    · apply hγ
      show bγ.2.val % r = lowR x₀
      rw [← hxγ]
      exact hR
  have hcardA : A.card ≤ r ^ 2 + q * r := by
    have hsub : A ⊆ ({lowQ x₀} ×ˢ univ) ∪
        (range q ×ˢ (univ.filter
          (fun γ : ZMod (r ^ 2) => γ.val % r = lowR x₀))) := by
      intro bγ hbγ
      rw [hA, mem_filter] at hbγ
      rcases hbγ.2 with hb | hγ
      · apply mem_union_left
        exact mem_product.mpr ⟨by simp [hb], mem_univ _⟩
      · apply mem_union_right
        exact mem_product.mpr
          ⟨(mem_product.mp hbγ.1).1, mem_filter.mpr ⟨mem_univ _, hγ⟩⟩
    calc A.card ≤ (({lowQ x₀} ×ˢ univ) ∪
            (range q ×ˢ (univ.filter
              (fun γ : ZMod (r ^ 2) => γ.val % r = lowR x₀)))).card :=
          card_le_card hsub
      _ ≤ ({lowQ x₀} ×ˢ univ).card +
            (range q ×ˢ (univ.filter
              (fun γ : ZMod (r ^ 2) => γ.val % r = lowR x₀))).card :=
          card_union_le _ _
      _ = r ^ 2 + q * r := by
          rw [card_product, card_product, card_univ, ZMod.card,
            card_singleton, card_range,
            card_filter_val_mod_eq (lowR_lt hr x₀)]
          ring
  calc (S.filter (fun x => lowP x = lowP x₀)).card
      = ∑ bγ ∈ range q ×ˢ univ,
          (S.filter (fun x => lowP x = lowP x₀ ∧ x.2.2 = bγ.2 ∧
            lowQ x = bγ.1)).card := by
        rw [card_eq_sum_card_fiberwise
          (s := S.filter (fun x => lowP x = lowP x₀))
          (t := range q ×ˢ univ) (f := fun x => (lowQ x, x.2.2))
          (fun x _ => mem_product.mpr
            ⟨mem_range.mpr (lowQ_lt hq x), mem_univ _⟩)]
        apply sum_congr rfl
        intro bγ _
        congr 1
        ext x
        simp only [mem_filter, Prod.ext_iff]
        tauto
    _ = ∑ bγ ∈ A,
          (S.filter (fun x => lowP x = lowP x₀ ∧ x.2.2 = bγ.2 ∧
            lowQ x = bγ.1)).card :=
        (sum_subset (filter_subset _ _)
          (fun bγ hbγ hnotA => hzero bγ hbγ hnotA)).symm
    _ ≤ ∑ _bγ ∈ A, p := sum_le_sum fun bγ _ => hgroup bγ
    _ = A.card * p := by rw [sum_const, smul_eq_mul]
    _ ≤ p * (r ^ 2 + q * r) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left p hcardA

/-- **215 §5：两岸 no-cross 锚 ⇒ `d = 1`**，即
`N = p^2 q r`（纸稿 §5 首段 cap 论证）。 -/
theorem card_eq_of_noCross_anchors {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    {x₀ y₀ : Sq p q r}
    (hcrossX : ∀ x ∈ X, lowP x = lowP x₀ →
      lowQ x = lowQ x₀ ∨ lowR x = lowR x₀)
    (hcrossY : ∀ y ∈ Y, lowP y = lowP y₀ →
      lowQ y = lowQ y₀ ∨ lowR y = lowR y₀) :
    X.card = p ^ 2 * q * r := by
  obtain ⟨d, hd, hd1, -, -, -, -⟩ := crossed_fold_bounds hp hq hr hpq hpr
    hqr hs hPX hPY hQX hRY hnRX hnQY
  have hsliceX := slice_card_le_of_noCrossR hp.pos hq.pos hr.pos hnRX
    hcrossX
  have hsliceY := slice_card_le_of_noCrossQ hp.pos hq.pos hr.pos hnQY
    hcrossY
  have hXcard : p * (X.filter (fun x => lowP x = lowP x₀)).card = X.card :=
    slice_card_mul_eq hp hs hPY (lowP_lt hp.pos x₀)
  have hYcard : p * (Y.filter (fun y => lowP y = lowP y₀)).card = Y.card :=
    slice_card_mul_eq hp hs.symm hPX (lowP_lt hp.pos y₀)
  have hrd : r * d ≤ q + r := by
    have hle : p ^ 2 * q * (r * d) ≤ p ^ 2 * q * (q + r) := by
      calc p ^ 2 * q * (r * d) = X.card := by rw [hd]; ring
        _ = p * (X.filter (fun x => lowP x = lowP x₀)).card := hXcard.symm
        _ ≤ p * (p * (q ^ 2 + q * r)) :=
            Nat.mul_le_mul_left p hsliceX
        _ = p ^ 2 * q * (q + r) := by ring
    exact Nat.le_of_mul_le_mul_left hle
      (Nat.mul_pos (pow_pos hp.pos 2) hq.pos)
  have hqd : q * d ≤ r + q := by
    have hle : p ^ 2 * r * (q * d) ≤ p ^ 2 * r * (r + q) := by
      calc p ^ 2 * r * (q * d) = X.card := by rw [hd]; ring
        _ = Y.card := hs.card_eq
        _ = p * (Y.filter (fun y => lowP y = lowP y₀)).card := hYcard.symm
        _ ≤ p * (p * (r ^ 2 + q * r)) :=
            Nat.mul_le_mul_left p hsliceY
        _ = p ^ 2 * r * (r + q) := by ring
    exact Nat.le_of_mul_le_mul_left hle
      (Nat.mul_pos (pow_pos hp.pos 2) hr.pos)
  have hd_eq : d = 1 := by
    by_contra hne
    have hd2 : 2 ≤ d := by omega
    have h1 : r * 2 ≤ r * d := Nat.mul_le_mul_left r hd2
    have h2 : q * 2 ≤ q * d := Nat.mul_le_mul_left q hd2
    omega
  rw [hd, hd_eq, mul_one]

/-! ## 6. 216 §2：bin 矩与二元开关 -/

/-- 折叠 bin 矩：固定低位 `(a,b,c)`，对 `B/C` 顶位加权相位和
`∑_{j,t} μ_a(↑(b+qj), ↑(c+rt)) ζ_q^{vj} ζ_r^{wt}`。 -/
noncomputable def binMoment (S : Finset (Sq p q r)) (a b c v w : ℕ) : ℂ :=
  ∑ j ∈ range q, ∑ t ∈ range r,
    (foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
      (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j *
      (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t

/-- bin 矩的立方和式：`= (1/p) ∑_{x ∈ cube} ζ_q^{v·topQ x}
ζ_r^{w·topR x}`（相对 `B,C` 分离 bin 的形式）。 -/
theorem binMoment_eq_cube_sum (hp : 0 < p) {S : Finset (Sq p q r)}
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) (v w : ℕ) :
    binMoment S a b c v w =
      (1 / p : ℂ) * ∑ x ∈ cube S a b c,
        (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ topQ x *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x := by
  classical
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le b) hb
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le c) hc
  have hmul : (p : ℂ) * binMoment S a b c v w =
      ∑ x ∈ cube S a b c,
        (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ topQ x *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x := by
    unfold binMoment
    rw [Finset.mul_sum]
    rw [← sum_fiberwise_of_maps_to (s := cube S a b c)
      (t := range q ×ˢ range r) (g := fun x => (topQ x, topR x))
      (f := fun x => (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x)
      (fun x _ => mem_product.mpr
        ⟨mem_range.mpr (topQ_lt hq x), mem_range.mpr (topR_lt hr x)⟩),
      Finset.sum_product]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    have hfilter : (cube S a b c).filter
        (fun x => (topQ x, topR x) = (j, t)) =
        S.filter (fun x => lowP x = a ∧
          x.2 = (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2)))) := by
      ext x
      simp only [cube, mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxS, hxa, hxb, hxc⟩, hxj, hxt⟩
        refine ⟨hxS, hxa, Prod.ext ?_ ?_⟩
        · show x.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2))
          rw [coordQ_eq_cast x, hxb, hxj]
        · show x.2.2 = ((c + r * t : ℕ) : ZMod (r ^ 2))
          rw [coordR_eq_cast x, hxc, hxt]
      · rintro ⟨hxS, hxa, hx2⟩
        have hβ : x.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2)) :=
          congrArg Prod.fst hx2
        have hγ : x.2.2 = ((c + r * t : ℕ) : ZMod (r ^ 2)) :=
          congrArg Prod.snd hx2
        refine ⟨⟨hxS, hxa, ?_, ?_⟩, ?_, ?_⟩
        · show lowQ x = b
          unfold lowQ
          rw [hβ, val_mkCoord hb hj, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hb]
        · show lowR x = c
          unfold lowR
          rw [hγ, val_mkCoord hc ht, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hc]
        · show topQ x = j
          unfold topQ
          rw [hβ, val_mkCoord hb hj, Nat.add_mul_div_left _ _ hq,
            Nat.div_eq_of_lt hb, zero_add]
        · show topR x = t
          unfold topR
          rw [hγ, val_mkCoord hc ht, Nat.add_mul_div_left _ _ hr,
            Nat.div_eq_of_lt hc, zero_add]
    rw [hfilter, sum_congr rfl (g := fun _ =>
      (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j *
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t)
      (fun x hx => by
        obtain ⟨-, -, hx2⟩ := mem_filter.mp hx
        have hβ : x.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2)) :=
          congrArg Prod.fst hx2
        have hγ : x.2.2 = ((c + r * t : ℕ) : ZMod (r ^ 2)) :=
          congrArg Prod.snd hx2
        have hxj : topQ x = j := by
          unfold topQ
          rw [hβ, val_mkCoord hb hj, Nat.add_mul_div_left _ _ hq,
            Nat.div_eq_of_lt hb, zero_add]
        have hxt : topR x = t := by
          unfold topR
          rw [hγ, val_mkCoord hc ht, Nat.add_mul_div_left _ _ hr,
            Nat.div_eq_of_lt hc, zero_add]
        rw [hxj, hxt]),
      sum_const, nsmul_eq_mul]
    unfold foldWeight foldCount
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    push_cast
    field_simp
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← hmul]
  field_simp

/-- 二元轴居中的字面开关集（216 §2）：`topQ = 0` 平面为矩形
`U × V`（`topP × topR`），`topQ = 1` 平面为互补矩形
`Uᶜ × Vᶜ`。 -/
def switchSetQ (a b c : ℕ) (U : Finset (Fin p)) (V : Finset (Fin r)) :
    Finset (Sq p q r) :=
  ((U ×ˢ V).image fun ij =>
      mkTop (p := p) (q := q) (r := r) a b c ij.1.val 0 ij.2.val) ∪
    ((Uᶜ ×ˢ Vᶜ).image fun ij =>
      mkTop (p := p) (q := q) (r := r) a b c ij.1.val 1 ij.2.val)

/-- 开关立方：立方恰为字面开关集（两平面赋值两种朝向）。 -/
def SwitchCube (S : Finset (Sq p q r)) (a b c : ℕ) : Prop :=
  ∃ U : Finset (Fin p), ∃ V : Finset (Fin r),
    cube S a b c = switchSetQ a b c U V ∨
      cube S a b c = switchSetQ a b c Uᶜ Vᶜ

/-- **216 §2 开关 bin 矩非零**：字面开关立方的 bin 矩
（`v = 1`，`r ∤ w`）等于 `±∑_{t∈V} ζ_r^{w t} ≠ 0`
（`V` 真非空）。这是纸稿排除开关所用的非零加权矩：
合并权重在 `V / Vᶜ` 两侧为 `k/p` 与 `(p-k)/p`，`p` 奇时不等，
bin 矩不消去。 -/
theorem binMoment_switchCube_ne_zero {S : Finset (Sq p q r)}
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) (hq2 : q = 2)
    (hr : r.Prime)
    {U : Finset (Fin p)} {V : Finset (Fin r)}
    (hV : V.Nonempty) (hV' : V ≠ Finset.univ)
    (hcube : cube S a b c = switchSetQ a b c U V ∨
      cube S a b c = switchSetQ a b c Uᶜ Vᶜ)
    {w : ℕ} (hw : ¬ r ∣ w) :
    binMoment S a b c 1 w ≠ 0 := by
  classical
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le a) ha
  have hzeta2 : ZMod.stdAddChar (1 : ZMod q) = -1 := by
    subst hq2
    have hprim := CoarseChar.prim 2
    have hsq : (ZMod.stdAddChar (1 : ZMod 2)) ^ 2 = 1 := hprim.pow_eq_one
    have hne : ZMod.stdAddChar (1 : ZMod 2) ≠ 1 :=
      hprim.ne_one (by norm_num)
    have hfact : (ZMod.stdAddChar (1 : ZMod 2) - 1) *
        (ZMod.stdAddChar (1 : ZMod 2) + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfact with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact eq_neg_of_add_eq_zero_left h
  have hsum : ∀ (U' : Finset (Fin p)) (V' : Finset (Fin r)),
      ∑ x ∈ switchSetQ (q := q) a b c U' V',
        (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ topQ x *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x =
        p * ∑ t ∈ V', (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val := by
    intro U' V'
    have hdisj : Disjoint
        ((U' ×ˢ V').image fun ij =>
          mkTop (p := p) (q := q) (r := r) a b c ij.1.val 0 ij.2.val)
        ((U'ᶜ ×ˢ V'ᶜ).image fun ij =>
          mkTop (p := p) (q := q) (r := r) a b c ij.1.val 1 ij.2.val) := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨⟨i, t⟩, -, rfl⟩ := mem_image.mp hy
      obtain ⟨⟨i', t'⟩, -, hy'⟩ := mem_image.mp hy'
      have htop := congrArg topQ hy'
      rw [topQ_mkTop hb (by omega) a c i.val t.val,
        topQ_mkTop hb (by omega) a c i'.val t'.val] at htop
      omega
    have hinj : ∀ (j : ℕ) (hj : j < q) (U'' : Finset (Fin p))
        (V'' : Finset (Fin r)),
        Set.InjOn (fun ij : Fin p × Fin r =>
          mkTop (p := p) (q := q) (r := r) a b c ij.1.val j ij.2.val)
          (((U'' ×ˢ V'') : Finset (Fin p × Fin r)) : Set (Fin p × Fin r)) := by
      intro j hj U'' V'' ij _ ij' _ h
      have hP := congrArg topP h
      have hR := congrArg topR h
      rw [topP_mkTop ha ij.1.isLt b c j ij.2.val,
        topP_mkTop ha ij'.1.isLt b c j ij'.2.val] at hP
      rw [topR_mkTop hc ij.2.isLt a b ij.1.val j,
        topR_mkTop hc ij'.2.isLt a b ij'.1.val j] at hR
      exact Prod.ext (Fin.ext hP) (Fin.ext hR)
    have hterm : ∀ (j : ℕ) (hj : j < q) (i : Fin p) (t : Fin r),
        (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^
            topQ (mkTop (p := p) (q := q) (r := r) a b c i.val j t.val) *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^
            topR (mkTop (p := p) (q := q) (r := r) a b c i.val j t.val) =
        (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ j *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val := by
      intro j hj i t
      rw [topQ_mkTop hb hj a c i.val t.val,
        topR_mkTop hc t.isLt a b i.val j]
    have hsum_img : ∀ (j : ℕ) (hj : j < q) (U'' : Finset (Fin p))
        (V'' : Finset (Fin r)),
        (∑ x ∈ (U'' ×ˢ V'').image (fun ij =>
            mkTop (p := p) (q := q) (r := r) a b c ij.1.val j ij.2.val),
          (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ topQ x *
            (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x) =
        (U''.card : ℂ) * ((ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ j *
          ∑ t ∈ V'', (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val) := by
      intro j hj U'' V''
      rw [sum_image (hinj j hj U'' V''), Finset.sum_product]
      have heq : (∑ i ∈ U'', ∑ t ∈ V'',
            (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ j *
              (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val) =
          (U''.card : ℂ) * ((ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ j *
            ∑ t ∈ V'', (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val) := by
        rw [sum_congr rfl (g := fun _ =>
          (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ j *
            ∑ t ∈ V'', (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val)
          (fun i _ => by rw [Finset.mul_sum]),
          sum_const, nsmul_eq_mul]
      rw [← heq]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro t _
      exact hterm j hj i t
    unfold switchSetQ
    rw [sum_union hdisj, hsum_img 0 (by omega) U' V',
      hsum_img 1 (by omega) U'ᶜ V'ᶜ]
    have hVc : ∑ t ∈ V'ᶜ, (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val =
        -∑ t ∈ V', (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val := by
      have h := sum_zeta_fin_eq_zero hr hw
      rw [← Finset.sum_add_sum_compl V'
        (fun t : Fin r => (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val)] at h
      linear_combination h
    have hcardU : (U'ᶜ.card : ℂ) = p - U'.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      have hle : U'.card ≤ p := by
        have h := Finset.card_le_univ U'
        rwa [Fintype.card_fin] at h
      rw [Nat.cast_sub hle]
    rw [hVc, hcardU, hzeta2]
    simp
    ring
  rw [binMoment_eq_cube_sum hp ha hb hc]
  rcases hcube with hcube | hcube
  · rw [hcube, hsum U V]
    have hne := sum_zeta_subset_ne_zero hr hV hV' hw
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp [hpC, hne]
  · rw [hcube, hsum Uᶜ Vᶜ]
    have hVc : ∑ t ∈ Vᶜ, (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val =
        -∑ t ∈ V, (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val := by
      have h := sum_zeta_fin_eq_zero hr hw
      rw [← Finset.sum_add_sum_compl V
        (fun t : Fin r => (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val)] at h
      linear_combination h
    rw [hVc]
    have hne := sum_zeta_subset_ne_zero hr hV hV' hw
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp [hpC, hne]

/-- 开关集自身立方自洽（例用）：低位皆为 `(a,b,c)`。 -/
theorem cube_switchSetQ_self {a b c : ℕ} (ha : a < p) (hb : b < q)
    (hc : c < r) (hq1 : 1 < q) (U : Finset (Fin p)) (V : Finset (Fin r)) :
    cube (switchSetQ (q := q) a b c U V) a b c =
      switchSetQ (q := q) a b c U V := by
  ext y
  simp only [cube, mem_filter]
  constructor
  · rintro ⟨hy, -, -, -⟩
    exact hy
  · intro hy
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨⟨i, t⟩, hij, rfl⟩ := mem_image.mp hy
      exact ⟨mem_union_left _ (mem_image.mpr ⟨(i, t), hij, rfl⟩),
        lowP_mkTop ha i.isLt b c 0 t.val,
        lowQ_mkTop hb (by omega) a c i.val t.val,
        lowR_mkTop hc t.isLt a b i.val 0⟩
    · obtain ⟨⟨i, t⟩, hij, rfl⟩ := mem_image.mp hy
      exact ⟨mem_union_right _ (mem_image.mpr ⟨(i, t), hij, rfl⟩),
        lowP_mkTop ha i.isLt b c 1 t.val,
        lowQ_mkTop hb hq1 a c i.val t.val,
        lowR_mkTop hc t.isLt a b i.val 1⟩


/-! ## 7. 周期出口形状：无 A 线 ⇒ 整顶周期 -/

/-- 只用 q 方向顶线的线并。 -/
def LineUnionQ (S : Finset (Sq p q r)) : Prop :=
  ∃ lines : Finset (Finset (Sq p q r)),
    (∀ ℓ ∈ lines, ∃ x, ℓ = lineQ x) ∧
    ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
    S = lines.biUnion id

/-- 只用 r 方向顶线的线并。 -/
def LineUnionR (S : Finset (Sq p q r)) : Prop :=
  ∃ lines : Finset (Finset (Sq p q r)),
    (∀ ℓ ∈ lines, ∃ x, ℓ = lineR x) ∧
    ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
    S = lines.biUnion id

theorem shiftTopP_shiftTopP (hp : 0 < p) (x : Sq p q r)
    {i j : ℕ} (hi : i < p) (hj : j < p) :
    shiftTopP (shiftTopP x j) i = shiftTopP x i := by
  show (↑(lowP (shiftTopP x j) + p * i), (shiftTopP x j).2.1,
      (shiftTopP x j).2.2) = shiftTopP x i
  rw [lowP_shiftTopP hp x hj]
  rfl

theorem periodQ_of_cube_lineUnionQ (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {S : Finset (Sq p q r)}
    (h : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionQ (cube S a b c)) :
    PeriodQ S := by
  intro x hx j hj
  obtain ⟨lines, hline, -, hSeq⟩ :=
    h (lowP x) (lowP_lt hp.pos x) (lowQ x) (lowQ_lt hq.pos x)
      (lowR x) (lowR_lt hr.pos x)
  have hxCube : x ∈ cube S (lowP x) (lowQ x) (lowR x) :=
    mem_filter.mpr ⟨hx, rfl, rfl, rfl⟩
  rw [hSeq] at hxCube
  obtain ⟨ℓ, hℓ, hxℓ⟩ := mem_biUnion.mp hxCube
  obtain ⟨z, rfl⟩ := hline ℓ hℓ
  obtain ⟨j₀, hj₀, hjx⟩ := mem_image.mp hxℓ
  rw [mem_range] at hj₀
  have hmem : shiftTopQ x j ∈ lineQ z := by
    refine mem_image.mpr ⟨j, mem_range.mpr hj, ?_⟩
    apply Eq.symm
    apply eq_of_low_top
    · show lowP (shiftTopQ x j) = lowP (shiftTopQ z j)
      rw [← hjx]
      rfl
    · show topP (shiftTopQ x j) = topP (shiftTopQ z j)
      rw [← hjx]
      rfl
    · show lowQ (shiftTopQ x j) = lowQ (shiftTopQ z j)
      rw [lowQ_shiftTopQ hq.pos x hj, lowQ_shiftTopQ hq.pos z hj,
        ← hjx, lowQ_shiftTopQ hq.pos z hj₀]
    · show topQ (shiftTopQ x j) = topQ (shiftTopQ z j)
      rw [topQ_shiftTopQ hq.pos x hj, topQ_shiftTopQ hq.pos z hj]
    · show lowR (shiftTopQ x j) = lowR (shiftTopQ z j)
      rw [← hjx]
      rfl
    · show topR (shiftTopQ x j) = topR (shiftTopQ z j)
      rw [← hjx]
      rfl
  have : shiftTopQ x j ∈ cube S (lowP x) (lowQ x) (lowR x) := by
    rw [hSeq]
    exact mem_biUnion.mpr ⟨lineQ z, hℓ, hmem⟩
  exact (mem_filter.mp this).1

theorem periodR_of_cube_lineUnionR (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {S : Finset (Sq p q r)}
    (h : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionR (cube S a b c)) :
    PeriodR S := by
  intro x hx t ht
  obtain ⟨lines, hline, -, hSeq⟩ :=
    h (lowP x) (lowP_lt hp.pos x) (lowQ x) (lowQ_lt hq.pos x)
      (lowR x) (lowR_lt hr.pos x)
  have hxCube : x ∈ cube S (lowP x) (lowQ x) (lowR x) :=
    mem_filter.mpr ⟨hx, rfl, rfl, rfl⟩
  rw [hSeq] at hxCube
  obtain ⟨ℓ, hℓ, hxℓ⟩ := mem_biUnion.mp hxCube
  obtain ⟨z, rfl⟩ := hline ℓ hℓ
  obtain ⟨t₀, ht₀, htx⟩ := mem_image.mp hxℓ
  rw [mem_range] at ht₀
  have hmem : shiftTopR x t ∈ lineR z := by
    refine mem_image.mpr ⟨t, mem_range.mpr ht, ?_⟩
    apply Eq.symm
    apply eq_of_low_top
    · show lowP (shiftTopR x t) = lowP (shiftTopR z t)
      rw [← htx]
      rfl
    · show topP (shiftTopR x t) = topP (shiftTopR z t)
      rw [← htx]
      rfl
    · show lowQ (shiftTopR x t) = lowQ (shiftTopR z t)
      rw [← htx]
      rfl
    · show topQ (shiftTopR x t) = topQ (shiftTopR z t)
      rw [← htx]
      rfl
    · show lowR (shiftTopR x t) = lowR (shiftTopR z t)
      rw [lowR_shiftTopR hr.pos x ht, lowR_shiftTopR hr.pos z ht,
        ← htx, lowR_shiftTopR hr.pos z ht₀]
    · show topR (shiftTopR x t) = topR (shiftTopR z t)
      rw [topR_shiftTopR hr.pos x ht, topR_shiftTopR hr.pos z ht]
  have : shiftTopR x t ∈ cube S (lowP x) (lowQ x) (lowR x) := by
    rw [hSeq]
    exact mem_biUnion.mpr ⟨lineR z, hℓ, hmem⟩
  exact (mem_filter.mp this).1

/-- 无字面 `A` 线 + 每立方 `P/Q` 线并 ⇒ 整顶 `Q` 周期
（215 §2 单向情形）。 -/
theorem periodQ_of_lineUnionPQ_no_lineP (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {S : Finset (Sq p q r)}
    (hLU : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube S a b c))
    (hno : ¬ ∃ x₀ ∈ S, ∀ i < p, shiftTopP x₀ i ∈ S) :
    PeriodQ S := by
  apply periodQ_of_cube_lineUnionQ hp hq hr
  intro a ha b hb c hc
  obtain ⟨lines, hline, hdisj, hSeq⟩ := hLU a ha b hb c hc
  refine ⟨lines, fun ℓ hℓ => ?_, hdisj, hSeq⟩
  rcases hline ℓ hℓ with ⟨z, rfl⟩ | hℓQ
  · exfalso
    apply hno
    have hsub : lineP z ⊆ S := by
      intro y hy
      have : y ∈ cube S a b c := by
        rw [hSeq]
        exact mem_biUnion.mpr ⟨lineP z, hℓ, hy⟩
      exact (mem_filter.mp this).1
    refine ⟨shiftTopP z 0, hsub (mem_image.mpr
      ⟨0, mem_range.mpr hp.pos, rfl⟩), fun i hi => ?_⟩
    rw [shiftTopP_shiftTopP hp.pos z hi hp.pos]
    exact hsub (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)
  · exact hℓQ

/-- 无字面 `A` 线 + 每立方 `P/R` 线并 ⇒ 整顶 `R` 周期。 -/
theorem periodR_of_lineUnionPR_no_lineP (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {S : Finset (Sq p q r)}
    (hLU : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube S a b c))
    (hno : ¬ ∃ x₀ ∈ S, ∀ i < p, shiftTopP x₀ i ∈ S) :
    PeriodR S := by
  apply periodR_of_cube_lineUnionR hp hq hr
  intro a ha b hb c hc
  obtain ⟨lines, hline, hdisj, hSeq⟩ := hLU a ha b hb c hc
  refine ⟨lines, fun ℓ hℓ => ?_, hdisj, hSeq⟩
  rcases hline ℓ hℓ with ⟨z, rfl⟩ | hℓR
  · exfalso
    apply hno
    have hsub : lineP z ⊆ S := by
      intro y hy
      have : y ∈ cube S a b c := by
        rw [hSeq]
        exact mem_biUnion.mpr ⟨lineP z, hℓ, hy⟩
      exact (mem_filter.mp this).1
    refine ⟨shiftTopP z 0, hsub (mem_image.mpr
      ⟨0, mem_range.mpr hp.pos, rfl⟩), fun i hi => ?_⟩
    rw [shiftTopP_shiftTopP hp.pos z hi hp.pos]
    exact hsub (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)
  · exact hℓR


/-! ## 8. 卡点缩减：215 楔 -/

/-- 交叉锚比较（215 §3）：整条 `A` 线锚 + 同 `A` 低位、
`B/C` 低位皆不同的真点。 -/
def CrossAnchor (S : Finset (Sq p q r)) : Prop :=
  ∃ x₀ ∈ S, ∃ x' ∈ S, (∀ i < p, shiftTopP x₀ i ∈ S) ∧
    lowP x' = lowP x₀ ∧ lowQ x' ≠ lowQ x₀ ∧ lowR x' ≠ lowR x₀

/-- no-cross 单位锚（215 §5）：整条 `A` 线锚且其 `A` 低位片
支撑落在锚的 `B/C` 低位十字内。 -/
def NoCrossAnchor (S : Finset (Sq p q r)) : Prop :=
  ∃ x₀ ∈ S, (∀ i < p, shiftTopP x₀ i ∈ S) ∧
    ∀ x' ∈ S, lowP x' = lowP x₀ →
      lowQ x' = lowQ x₀ ∨ lowR x' = lowR x₀

/-- **最小卡点（215 §§5–6 图册支，未证）**：交叉型 +
`N = p^2 q r`（`d = 1`，§5 cap 已在本文件由 no-cross 逼出）+
两岸 no-cross 单位锚 ⇒ 两岸铺砌。缺失式：§5 错误一元排除 +
两岸正确一元 + §6 单位图册与公共规范补集。 -/
def WedgeCore215 : Prop :=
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
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- **最小卡点（215 §3 锚周期支 + 单向周期出口，未证）**：
交叉型 +（整顶 `Q/R` 周期 ∨ 任一岸交叉锚比较）⇒ 两岸铺砌。
缺失式：§3 交叉锚 ⇒ 对岸整顶周期（加权矩零输入已在本文件
`foldMoment_eq_zero_of_unit_anchor` 真证；分数循环 + 单位指示
加性未证），及整顶周期出口（奇轴 207 canonical 公共补集 /
二元轴 216 §3 小包）。 -/
def WedgeAnchor215 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c)) →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c)) →
      PureTopP X → PureTopP Y → PureTopQ X → PureTopR Y →
      ¬ PureTopR X → ¬ PureTopQ Y →
      (PeriodQ X ∨ PeriodR Y ∨ CrossAnchor X ∨ CrossAnchor Y) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- **缩减蕴含（215 楔）**：`WedgeCore215 ∧ WedgeAnchor215`
⇒ `CrossedWedge215`。分工真证：交叉锚/无 `A` 线（⇒ 整顶
周期）走锚支；两岸有 `A` 线且无交叉锚 ⇒ no-cross 锚，
§5 cap 逼 `d = 1`，走图册支。 -/
theorem crossedWedge215_of_core_anchor (hcore : WedgeCore215)
    (hanchor : WedgeAnchor215) : CrossedWedge215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY
  by_cases hcross : CrossAnchor X ∨ CrossAnchor Y
  · exact hanchor hp hq hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY
      hnRX hnQY (Or.inr (Or.inr hcross))
  · push Not at hcross
    by_cases hlineX : ∃ x₀ ∈ X, ∀ i < p, shiftTopP x₀ i ∈ X
    · by_cases hlineY : ∃ y₀ ∈ Y, ∀ i < p, shiftTopP y₀ i ∈ Y
      · obtain ⟨x₀, hx₀, hlinex₀⟩ := hlineX
        obtain ⟨y₀, hy₀, hliney₀⟩ := hlineY
        have hcrossX : ∀ x' ∈ X, lowP x' = lowP x₀ →
            lowQ x' = lowQ x₀ ∨ lowR x' = lowR x₀ := by
          intro x' hx' hlow
          by_contra hcon
          push Not at hcon
          exact hcross.1 ⟨x₀, hx₀, x', hx', hlinex₀, hlow, hcon.1, hcon.2⟩
        have hcrossY : ∀ y' ∈ Y, lowP y' = lowP y₀ →
            lowQ y' = lowQ y₀ ∨ lowR y' = lowR y₀ := by
          intro y' hy' hlow
          by_contra hcon
          push Not at hcon
          exact hcross.2 ⟨y₀, hy₀, y', hy', hliney₀, hlow, hcon.1, hcon.2⟩
        have hncX : NoCrossAnchor X := ⟨x₀, hx₀, hlinex₀, hcrossX⟩
        have hncY : NoCrossAnchor Y := ⟨y₀, hy₀, hliney₀, hcrossY⟩
        have hcard : X.card = p ^ 2 * q * r :=
          card_eq_of_noCross_anchors hp hq hr hpq hpr hqr hs hPX hPY
            hQX hRY hnRX hnQY hcrossX hcrossY
        exact hcore hp hq hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY
          hnRX hnQY hcard hncX hncY
      · exact hanchor hp hq hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX
          hRY hnRX hnQY
          (Or.inr (Or.inl
            (periodR_of_lineUnionPR_no_lineP hp hq hr hLUy hlineY)))
    · exact hanchor hp hq hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY
        hnRX hnQY
        (Or.inl (periodQ_of_lineUnionPQ_no_lineP hp hq hr hLUx hlineX))

/-! ## 9. 卡点缩减：216 开关 -/

/-- **最小卡点（216 §2 开关存在支，未证）**：开关型
（`q = 2`）+ 某 `X` 立方非 `P/R` 线并 ⇒ 两岸铺砌。
纸稿平面二分下该立方含开关残余；缺失式：`Y` 侧单位图比较
分离 bin + 开关 bin 矩非零（字面开关 bin 矩已在本文件
`binMoment_switchCube_ne_zero` 真证）排除开关后归 215 楔。 -/
def SwitchCore216 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → q = 2 →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      PureTopP X → PureTopP Y → PureTopR X → ¬ PureTopQ X →
      PureTopQ Y → ¬ PureTopR Y →
      (∃ a < p, ∃ b < q, ∃ c < r, ¬ LineUnionPR (cube X a b c)) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- swap23 下立方搬运：`cube (S.image swap23) a c b =
(cube S a b c).image swap23`。 -/
theorem cube_image_swap23 (S : Finset (Sq p q r)) (a b c : ℕ) :
    cube (S.image swap23) a c b = (cube S a b c).image swap23 := by
  ext y
  simp only [cube, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨x, hxS, rfl⟩, h1, h2, h3⟩
    exact ⟨x, ⟨hxS, h1, h3, h2⟩, rfl⟩
  · rintro ⟨x, ⟨hxS, h1, h2, h3⟩, rfl⟩
    exact ⟨⟨x, hxS, rfl⟩, h1, h3, h2⟩

/-- 线并沿 swap23 搬运（`P/R → P/Q`）。 -/
theorem lineUnionPQ_image_swap23_of_lineUnionPR {S : Finset (Sq p q r)}
    (h : LineUnionPR S) : LineUnionPQ (S.image swap23) := by
  obtain ⟨lines, hline, hdisj, hSeq⟩ := h
  refine ⟨lines.image (Finset.image swap23), ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := mem_image.mp hℓ
    rcases hline ℓ₀ hℓ₀ with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · left
      refine ⟨swap23 z, ?_⟩
      unfold lineP
      rw [Finset.image_image]
      rfl
    · right
      refine ⟨swap23 z, ?_⟩
      unfold lineQ lineR
      rw [Finset.image_image]
      rfl
  · intro A hA B hB hAB
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨ℓ₁, hℓ₁, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    have hne : ℓ₀ ≠ ℓ₁ := fun heq => hAB (by rw [heq])
    have hdisj₀ := hdisj (mem_coe.mpr hℓ₀) (mem_coe.mpr hℓ₁) hne
    show Disjoint (ℓ₀.image swap23) (ℓ₁.image swap23)
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨x', hx', hxx'⟩ := mem_image.mp hy'
    have : x' = x := swap23_injective hxx'
    subst this
    exact Finset.disjoint_left.mp hdisj₀ hx hx'
  · rw [hSeq]
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨ℓ₀, hℓ₀, hxℓ⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨ℓ₀.image swap23,
        mem_image.mpr ⟨ℓ₀, hℓ₀, rfl⟩, mem_image.mpr ⟨x, hxℓ, rfl⟩⟩
    · intro hy
      obtain ⟨ℓ, hℓ, hyℓ⟩ := mem_biUnion.mp hy
      obtain ⟨ℓ₀, hℓ₀, rfl⟩ := mem_image.mp hℓ
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hyℓ
      exact mem_image.mpr ⟨x, mem_biUnion.mpr ⟨ℓ₀, hℓ₀, hx⟩, rfl⟩

/-- 线并沿 swap23 搬运（`P/Q → P/R`）。 -/
theorem lineUnionPR_image_swap23_of_lineUnionPQ {S : Finset (Sq p q r)}
    (h : LineUnionPQ S) : LineUnionPR (S.image swap23) := by
  obtain ⟨lines, hline, hdisj, hSeq⟩ := h
  refine ⟨lines.image (Finset.image swap23), ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := mem_image.mp hℓ
    rcases hline ℓ₀ hℓ₀ with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · left
      refine ⟨swap23 z, ?_⟩
      unfold lineP
      rw [Finset.image_image]
      rfl
    · right
      refine ⟨swap23 z, ?_⟩
      unfold lineR lineQ
      rw [Finset.image_image]
      rfl
  · intro A hA B hB hAB
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨ℓ₁, hℓ₁, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    have hne : ℓ₀ ≠ ℓ₁ := fun heq => hAB (by rw [heq])
    have hdisj₀ := hdisj (mem_coe.mpr hℓ₀) (mem_coe.mpr hℓ₁) hne
    show Disjoint (ℓ₀.image swap23) (ℓ₁.image swap23)
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨x', hx', hxx'⟩ := mem_image.mp hy'
    have : x' = x := swap23_injective hxx'
    subst this
    exact Finset.disjoint_left.mp hdisj₀ hx hx'
  · rw [hSeq]
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨ℓ₀, hℓ₀, hxℓ⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨ℓ₀.image swap23,
        mem_image.mpr ⟨ℓ₀, hℓ₀, rfl⟩, mem_image.mpr ⟨x, hxℓ, rfl⟩⟩
    · intro hy
      obtain ⟨ℓ, hℓ, hyℓ⟩ := mem_biUnion.mp hy
      obtain ⟨ℓ₀, hℓ₀, rfl⟩ := mem_image.mp hℓ
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hyℓ
      exact mem_image.mpr ⟨x, mem_biUnion.mpr ⟨ℓ₀, hℓ₀, hx⟩, rfl⟩

/-- **缩减蕴含（216 开关）**：`CrossedWedge215 ∧ SwitchCore216`
⇒ `SwitchReduction216`。无开关支（`X` 每立方 `P/R` 线并；
`Y` 每立方由缺奇轴 `r` 纯顶得 `P/Q` 线并）经 swap23 真归
215 楔；开关存在支为 `SwitchCore216`。 -/
theorem switchReduction216_of_wedge_core (hwedge : CrossedWedge215)
    (hcore : SwitchCore216) : SwitchReduction216 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr hq2 X Y hs hfmX hfmY
    hfpX hfpY hPX hPY hRX hnQX hQY hnRY
  by_cases hex : ∃ a < p, ∃ b < q, ∃ c < r,
      ¬ LineUnionPR (cube X a b c)
  · exact hcore hp hq hr hpq hpr hqr hq2 hs hfmX hfmY hfpX hfpY
      hPX hPY hRX hnQX hQY hnRY hex
  · push Not at hex
    have hr2 : r ≠ 2 := fun h => hqr (by rw [hq2, h])
    have hLUy : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube Y a b c) := by
      intro a ha b hb c hc
      exact lineUnionPQ_of_lineUnion_not_pureTopR hr (filter_subset _ _)
        (lineUnion_cube_of_not_pureTopR_odd hp hq hr hpq hpr hqr hr2
          hs hfpX hnRY ha hb hc) hnRY
    have h := hwedge (p := p) (q := r) (r := q) hp hr hq hpr hpq
      (fun hh => hqr hh.symm) (spectralPair_swap23 hs)
      (fun a ha c hc b hb => by
        rw [cube_image_swap23]
        exact lineUnionPQ_image_swap23_of_lineUnionPR (hex a ha b hb c hc))
      (fun a ha c hc b hb => by
        rw [cube_image_swap23]
        exact lineUnionPR_image_swap23_of_lineUnionPQ (hLUy a ha b hb c hc))
      (pureTopP_image_swap23_iff.mpr hPX)
      (pureTopP_image_swap23_iff.mpr hPY)
      (pureTopQ_image_swap23_iff.mpr hRX)
      (pureTopR_image_swap23_iff.mpr hQY)
      (fun hh => hnQX (pureTopR_image_swap23_iff.mp hh))
      (fun hh => hnRY (pureTopQ_image_swap23_iff.mp hh))
    exact ⟨SquareBatch2D.tilesG_swap23_iff.mp h.1,
      SquareBatch2D.tilesG_swap23_iff.mp h.2⟩


/-! ## 10. 真调用例（含 2）与验收 -/

/-- 例一（含 2）：`Sq 2 3 5` 全集折叠权重为单位权重
（整条 `A` 线）。 -/
theorem example_foldWeight_unit_235 :
    foldWeight (univ : Finset (Sq 2 3 5)) 0 (0, 0) = 1 := by
  have h := (foldWeight_eq_one_iff_line (p := 2) (q := 3) (r := 5)
    (by norm_num) (x₀ := (0, 0, 0)) (mem_univ _)).mpr
    (fun i _ => mem_univ _)
  exact h

/-- 例二（含 2）：`Sq 2 3 5` 全集对单位锚矩零真调用
（锚 `(0,0,0)` 整条线，交叉点 `(0,1,1)`）。 -/
theorem example_unit_anchor_moment_235 :
    foldMoment (univ : Finset (Sq 2 3 5)) 0
      (((0, 1, 1) : Sq 2 3 5).2 - ((0, 0, 0) : Sq 2 3 5).2) = 0 := by
  apply foldMoment_eq_zero_of_unit_anchor (p := 2) (q := 3) (r := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    PaqBRC.ReverseDirection.isSpectralPair_univ_univ
    (x₀ := (0, 0, 0)) (x' := (0, 1, 1)) (mem_univ _)
  · decide
  · intro i _
    exact mem_univ _
  · decide
  · norm_num

/-- 例三（二元轴居中）：`Sq 3 2 5` 字面开关立方 bin 矩非零
真调用（`U = {0}`，`V = {0,1}`）。 -/
theorem example_switch_binMoment_325 :
    binMoment (switchSetQ (p := 3) (q := 2) (r := 5) 0 0 0
      {0} {0, 1}) 0 0 0 1 1 ≠ 0 := by
  apply binMoment_switchCube_ne_zero (p := 3) (q := 2) (r := 5)
    (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (U := {0}) (V := {0, 1})
  · exact ⟨0, by decide⟩
  · intro h
    have h2 : (2 : Fin 5) ∈ ({0, 1} : Finset (Fin 5)) := by
      rw [h]
      exact mem_univ _
    revert h2
    decide
  · left
    exact cube_switchSetQ_self (p := 3) (q := 2) (r := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _
  · norm_num

#check @crossed_fold_bounds
#check @foldMoment_eq_zero_of_unit_anchor
#check @card_eq_of_noCross_anchors
#check @binMoment_switchCube_ne_zero
#check @crossedWedge215_of_core_anchor
#check @switchReduction216_of_wedge_core
#check @example_unit_anchor_moment_235
#check @example_switch_binMoment_325
#print axioms crossed_fold_bounds
#print axioms foldMoment_eq_zero_of_unit_anchor
#print axioms card_eq_of_noCross_anchors
#print axioms binMoment_switchCube_ne_zero
#print axioms crossedWedge215_of_core_anchor
#print axioms switchReduction216_of_wedge_core
#print axioms example_unit_anchor_moment_235
#print axioms example_switch_binMoment_325

end PaqBRC.SquareBatch4B
