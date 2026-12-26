module

public import PaqBRC.SquareBatch4B

@[expose] public section

/-!
# 三平方支线第五批 A 路：215/216 楔与开关本体推进

纸稿：`~/workspace/fuglede_square/纸稿/note-215.md`（§3 单位锚、
§5 错误一元排除与正确一元 cap 饱和、§6 图册打包）、
`note-216.md`（§2 二元开关排除）。分支图
`BRANCH_MAP_SQUARE.md` 第四批节只读。输入：
`PaqBRC.SquareBatch4B`（`WedgeCore215` / `WedgeAnchor215` /
`SwitchCore216` 精确签名与已证缩减蕴含、折叠权重/cap/锚矩零/
开关 bin 矩非零）。环境恒为
`Sq p q r = ZMod (p^2) × ZMod (q^2) × ZMod (r^2)`，`p q r`
两两不同素数（允许 2）；不添大小门槛、点数假设。门槛线不动；
只新建本文件，不改已有文件。

## 本文件真证（无 sorry / admit / 占位 / 改命题 / 结论塞回假设）

1. **215 §6 图册打包**：正确一元图册形
   `AtlasX215 X`（每 `(A低 u, A顶 i, C低 δ)` 有固定 `B低 b₀`，
   每 `B顶 j` 恰一点）+ `|X| = p²qr` ⇒ 规范补集
   （自由 `B` 低移 × 自由 `C` 顶移）真铺砌 `X`
   （`tilesG_of_atlasX`，单射 + 基数）；镜像 `AtlasY215`
   （自由 `C` 低移 × 自由 `B` 顶移，`tilesG_of_atlasY`）。
   于是 `WedgeCore215` 缩到图册供给 `AtlasSupply215`
   （§5 错误一元排除 + 两岸正确一元图册本体，
   `wedgeCore215_of_atlasSupply`）。
2. **215 §5 cap 饱和与错误一元（cap 支）**：片质量 `= qr` 时，
   `B` 低一元片的每个 `(精确 B, C低)` cap 必饱和 `= 1`
   （`capR_eq_one_of_lowQ_unary`，镜像
   `capQ_eq_one_of_lowR_unary`）；`C` 低一元片质量 `≤ q²`，
   故 `q < r` 时质量 `qr` 的片不可能 `C` 低一元
   （`not_lowR_unary_of_mass`，镜像 `not_lowQ_unary_of_mass`）。
   这是纸稿 §5「正确一元 cap 饱和」与「错误一元先由 cap 排除
   一侧」的字面形式；另一侧错误一元（`q < r` 时 `ν` 的
   `B` 低一元）仍在 `AtlasSupply215` 内。
3. **215 §3 单位指示加性 ⇒ 整顶周期**：单位指示 bin 加性
   `UnitBinAdditive215`（每低位 bin 内单位指示是顶位行函数加
   列函数）+ `Y` 每立方 `P/R` 线并 + 无纯 `Q` 顶 ⇒
   `PeriodR Y`（`periodR_of_unitBinAdditive`：加性 0/1 表中
   占位行必整列占位，否则整行单位给出纯 `Q` 顶比较）；
   镜像 `periodQ_of_unitBinAdditive`。于是 `WedgeAnchor215`
   缩到单位指示加性供给 `UnitAdditiveSupply215`（§3 分数循环
   消去 + Galois 分离 bin，本文件未证）与整顶周期出口
   `PeriodWedgeExit215`（奇轴 207 / 二元轴 216 §3，
   `wedgeAnchor215_of_supplies`）。
4. **216 §2 开关排除分解**：`SwitchCore216` 缩到平面二分
   `SwitchDichotomy216`（非 `P/R` 线并立方必为字面开关立方）
   与 bin 分离 `SwitchBinSeparation216`（对岸单位图比较迫使
   开关 bin 矩为零）；两者合流与 4B 已证开关 bin 矩非零矛盾
   （`switchCore216_of_dichotomy_separation`）。

## 最小缺失式（显式 Prop，未证，不冒充闭合）

* `AtlasSupply215`（215 §5 后半 + §6 前半）：交叉型 +
  `N = p²qr` + 两岸 no-cross 单位锚 ⇒ 两岸图册。缺：
  `q < r` 时 `ν` 非 `B` 低一元（dependency-removal 段）、
  两岸正确一元全局化、单位图册与 unitless 片图册形。
  本文件已备 cap 饱和/一侧错误一元排除与图册打包。
* `UnitAdditiveSupply215`（215 §3 前半）：交叉锚比较 ⇒
  对岸单位指示 bin 加性。缺：分数 `C`（镜像 `B`）循环矩零
  消去 + 相对 Galois 分离低位 bin（4B 已证锚矩零输入
  `foldMoment_eq_zero_of_unit_anchor`）。
* `PeriodWedgeExit215`：交叉型 + 整顶 `Q/R` 周期 ⇒ 两岸铺砌
  （207 canonical 公共补集 / 216 §3 二元小包；与 4C 的
  `CommonComplement122` 供给同源，未在本文件接）。
* `SwitchDichotomy216` / `SwitchBinSeparation216`
  （216 §2）：平面二分本体与对岸单位图 bin 分离本体。
-/

namespace PaqBRC.SquareBatch5A

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch3A PaqBRC.SquareBatch4B

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 低位加法工具 -/

/-- 加顶位子群元不改变低位：`(γ + ↑(n*k)).val % n = γ.val % n`。 -/
theorem val_add_topCast_mod {n : ℕ} [NeZero n] (γ : ZMod (n ^ 2))
    (k : ℕ) :
    (γ + ((n * k : ℕ) : ZMod (n ^ 2))).val % n = γ.val % n := by
  have hsum : γ + ((n * k : ℕ) : ZMod (n ^ 2)) =
      ((γ.val + n * k : ℕ) : ZMod (n ^ 2)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val γ]
    rw [← Nat.cast_add]
  rw [hsum, ZMod.val_natCast]
  rw [Nat.mod_mod_of_dvd _ (by exact ⟨n, by ring⟩ : n ∣ n ^ 2),
    Nat.add_mul_mod_self_left]

/-- 加低位元的低位：`(γ + ↑b).val % n = (γ.val + b) % n`。 -/
theorem val_add_natCast_mod {n : ℕ} [NeZero n] (γ : ZMod (n ^ 2))
    (b : ℕ) :
    (γ + ((b : ℕ) : ZMod (n ^ 2))).val % n = (γ.val + b) % n := by
  have hsum : γ + ((b : ℕ) : ZMod (n ^ 2)) =
      ((γ.val + b : ℕ) : ZMod (n ^ 2)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val γ]
    rw [← Nat.cast_add]
  rw [hsum, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ (by exact ⟨n, by ring⟩ : n ∣ n ^ 2)]

/-- 低位模相等 + 界 ⇒ 相等（`b₀ + b ≡ b₀ + b' [MOD q]`，
`b, b', b₀ < q` ⇒ `b = b'`）。 -/
theorem eq_of_add_mod_eq {q b₀ b b' : ℕ} (hb₀ : b₀ < q) (hb : b < q)
    (hb' : b' < q) (h : (b₀ + b) % q = (b₀ + b') % q) : b = b' := by
  have hmod : b ≡ b' [MOD q] := by
    have h' : b₀ + b ≡ b₀ + b' [MOD q] := h
    exact Nat.ModEq.add_left_cancel' b₀ h'
  exact Nat.ModEq.eq_of_lt_of_lt hmod hb hb'

/-! ## 1. 215 §6：图册打包 -/

/-- `X` 侧正确一元图册（215 §5–§6）：每 `(A低 u, A顶 i, C低 δ)`
有固定 `B低 b₀`（可依赖 `u,i,δ`；unit-bearing 片上只依赖 `u`，
unitless 片上依赖 `(i,δ)`，统一形足够打包），每 `B顶 j`
恰有一点。 -/
def AtlasX215 (X : Finset (Sq p q r)) : Prop :=
  ∀ u < p, ∀ i < p, ∀ δ < r, ∃ b₀ < q,
    (∀ x ∈ X, lowP x = u → topP x = i → lowR x = δ → lowQ x = b₀) ∧
    ∀ j < q,
      ∃! x : Sq p q r, x ∈ X ∧ lowP x = u ∧ topP x = i ∧
        lowR x = δ ∧ topQ x = j ∧ lowQ x = b₀

/-- `Y` 侧正确一元图册（镜像）：每 `(A低 s, A顶 i, B低 b)`
有固定 `C低 c₀`，每 `C顶 t` 恰有一点。 -/
def AtlasY215 (Y : Finset (Sq p q r)) : Prop :=
  ∀ s < p, ∀ i < p, ∀ b < q, ∃ c₀ < r,
    (∀ y ∈ Y, lowP y = s → topP y = i → lowQ y = b → lowR y = c₀) ∧
    ∀ t < r,
      ∃! y : Sq p q r, y ∈ Y ∧ lowP y = s ∧ topP y = i ∧
        lowQ y = b ∧ topR y = t ∧ lowR y = c₀

/-- `X` 规范补集：自由 `B` 低移 × 自由 `C` 顶移（215 §6）。 -/
def compX215 : Finset (Sq p q r) :=
  (range q ×ˢ range r).image fun bt =>
    (0, ((bt.1 : ℕ) : ZMod (q ^ 2)),
      ((r * bt.2 : ℕ) : ZMod (r ^ 2)))

/-- `Y` 规范补集：自由 `C` 低移 × 自由 `B` 顶移（215 §6）。 -/
def compY215 : Finset (Sq p q r) :=
  (range q ×ˢ range r).image fun jt =>
    (0, ((q * jt.1 : ℕ) : ZMod (q ^ 2)),
      ((jt.2 : ℕ) : ZMod (r ^ 2)))

theorem card_compX215 (hq : 0 < q) (hr : 0 < r) :
    (compX215 (p := p) (q := q) (r := r)).card = q * r := by
  classical
  unfold compX215
  rw [card_image_of_injOn, card_product, card_range, card_range]
  intro bt hbt bt' hbt' h
  simp only [mem_coe, mem_product, mem_range] at hbt hbt'
  have hB : ((bt.1 : ℕ) : ZMod (q ^ 2)) = ((bt'.1 : ℕ) : ZMod (q ^ 2)) :=
    congrArg (fun z : Sq p q r => z.2.1) h
  have hC : ((r * bt.2 : ℕ) : ZMod (r ^ 2)) =
      ((r * bt'.2 : ℕ) : ZMod (r ^ 2)) :=
    congrArg (fun z : Sq p q r => z.2.2) h
  have hb : bt.1 = bt'.1 := by
    have hval := congrArg ZMod.val hB
    rw [ZMod.val_natCast_of_lt (by nlinarith [hbt.1, hq]),
      ZMod.val_natCast_of_lt (by nlinarith [hbt'.1, hq])] at hval
    exact hval
  have ht : bt.2 = bt'.2 := by
    have hval := congrArg ZMod.val hC
    rw [ZMod.val_natCast_of_lt (by nlinarith [hbt.2, hr]),
      ZMod.val_natCast_of_lt (by nlinarith [hbt'.2, hr])] at hval
    exact Nat.eq_of_mul_eq_mul_left hr hval
  exact Prod.ext hb ht

theorem card_compY215 (hq : 0 < q) (hr : 0 < r) :
    (compY215 (p := p) (q := q) (r := r)).card = q * r := by
  classical
  unfold compY215
  rw [card_image_of_injOn, card_product, card_range, card_range]
  intro jt hjt jt' hjt' h
  simp only [mem_coe, mem_product, mem_range] at hjt hjt'
  have hB : ((q * jt.1 : ℕ) : ZMod (q ^ 2)) =
      ((q * jt'.1 : ℕ) : ZMod (q ^ 2)) :=
    congrArg (fun z : Sq p q r => z.2.1) h
  have hC : ((jt.2 : ℕ) : ZMod (r ^ 2)) = ((jt'.2 : ℕ) : ZMod (r ^ 2)) :=
    congrArg (fun z : Sq p q r => z.2.2) h
  have hj : jt.1 = jt'.1 := by
    have hval := congrArg ZMod.val hB
    rw [ZMod.val_natCast_of_lt (by nlinarith [hjt.1, hq]),
      ZMod.val_natCast_of_lt (by nlinarith [hjt'.1, hq])] at hval
    exact Nat.eq_of_mul_eq_mul_left hq hval
  have ht : jt.2 = jt'.2 := by
    have hval := congrArg ZMod.val hC
    rw [ZMod.val_natCast_of_lt (by nlinarith [hjt.2, hr]),
      ZMod.val_natCast_of_lt (by nlinarith [hjt'.2, hr])] at hval
    exact hval
  exact Prod.ext hj ht

/-- 由单射 + 基数得铺砌：`f : X × C → G` 单射且
`|X| * |C| = |G|` ⇒ 每元唯一分解。 -/
theorem tilesWith_of_injOn_card {X C : Finset (Sq p q r)}
    (hinj : Function.Injective
      (fun a : X × C => (a.1 : Sq p q r) + (a.2 : Sq p q r)))
    (hcard : X.card * C.card = p ^ 2 * q ^ 2 * r ^ 2) :
    SquareMissing.TilesWith X (C : Set (Sq p q r)) := by
  classical
  have hbij : Function.Bijective
      (fun a : X × C => (a.1 : Sq p q r) + (a.2 : Sq p q r)) := by
    apply hinj.bijective_of_nat_card_le
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
      ZMod.card, ZMod.card, ZMod.card,
      Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_coe, Fintype.card_coe,
      hcard]
    exact le_of_eq (by ring)
  intro z
  obtain ⟨a, ha⟩ := hbij.2 z
  refine ⟨(a.1, ⟨a.2.1, a.2.2⟩), ha, ?_⟩
  intro a' ha'
  apply hinj
  show (a'.1 : Sq p q r) + (a'.2 : Sq p q r) =
    (a.1 : Sq p q r) + (a.2 : Sq p q r)
  exact ha'.trans ha.symm

/-- **215 §6 图册打包（X 侧）**：图册 + `|X| = p²qr` ⇒
规范补集（自由 `B` 低移 × 自由 `C` 顶移）铺砌 `X`。
单射要点：`A` 坐标定 `(u,i)`、`C` 低定 `δ`、图册定共同
`B` 低 `b₀`，`B` 低方程定自由低移，`B` 坐标定 `B` 顶，
图册唯一性定 `x`。 -/
theorem tilesG_of_atlasX (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {X : Finset (Sq p q r)} (hcard : X.card = p ^ 2 * q * r)
    (hatlas : AtlasX215 X) : SquareMissing.TilesG X := by
  classical
  refine ⟨(compX215 (p := p) (q := q) (r := r) : Set (Sq p q r)), ?_⟩
  apply tilesWith_of_injOn_card
  · intro a a' h
    obtain ⟨⟨x, hx⟩, ⟨c, hc⟩⟩ := a
    obtain ⟨⟨x', hx'⟩, ⟨c', hc'⟩⟩ := a'
    simp only [] at h
    obtain ⟨⟨b, t⟩, hbt, rfl⟩ := mem_image.mp hc
    obtain ⟨⟨b', t'⟩, hbt', rfl⟩ := mem_image.mp hc'
    simp only [mem_product, mem_range] at hbt hbt'
    -- 坐标方程
    have hA : x.1 = x'.1 := by
      have := congrArg (fun z : Sq p q r => z.1) h
      simpa using this
    have hB : x.2.1 + ((b : ℕ) : ZMod (q ^ 2)) =
        x'.2.1 + ((b' : ℕ) : ZMod (q ^ 2)) :=
      congrArg (fun z : Sq p q r => z.2.1) h
    have hC : x.2.2 + ((r * t : ℕ) : ZMod (r ^ 2)) =
        x'.2.2 + ((r * t' : ℕ) : ZMod (r ^ 2)) :=
      congrArg (fun z : Sq p q r => z.2.2) h
    have hlowP : lowP x = lowP x' := by
      unfold lowP; rw [hA]
    have htopP : topP x = topP x' := by
      unfold topP; rw [hA]
    have hlowR : lowR x = lowR x' := by
      have := congrArg (fun γ : ZMod (r ^ 2) => γ.val % r) hC
      rwa [val_add_topCast_mod, val_add_topCast_mod] at this
    obtain ⟨b₀, hb₀, hfiber, huniq⟩ := hatlas (lowP x) (lowP_lt hp x)
      (topP x) (topP_lt hp x) (lowR x) (lowR_lt hr x)
    obtain ⟨x₀, hx₀, huniq₀⟩ := huniq (topQ x) (topQ_lt hq x)
    have hlowQx : lowQ x = b₀ := hfiber x hx rfl rfl rfl
    have hxx₀ : x = x₀ := huniq₀ x ⟨hx, rfl, rfl, rfl, rfl, hlowQx⟩
    have hlowQx' : lowQ x' = b₀ :=
      hfiber x' hx' hlowP.symm htopP.symm hlowR.symm
    have hb_eq : b = b' := by
      apply eq_of_add_mod_eq hb₀ hbt.1 hbt'.1
      have hmod := congrArg (fun γ : ZMod (q ^ 2) => γ.val % q) hB
      rw [val_add_natCast_mod, val_add_natCast_mod] at hmod
      have hm1 : x.2.1.val + b ≡ b₀ + b [MOD q] :=
        Nat.ModEq.add_right b (by
          show lowQ x = b₀ % q
          rw [hlowQx, Nat.mod_eq_of_lt hb₀])
      have hm2 : x'.2.1.val + b' ≡ b₀ + b' [MOD q] :=
        Nat.ModEq.add_right b' (by
          show lowQ x' = b₀ % q
          rw [hlowQx', Nat.mod_eq_of_lt hb₀])
      exact hm1.symm.trans (hmod.trans hm2)
    have hBcoord : x.2.1 = x'.2.1 := by
      rw [hb_eq] at hB
      exact add_right_cancel hB
    have htopQ : topQ x = topQ x' := by
      unfold topQ; rw [hBcoord]
    have hxx' : x = x' := by
      have h1 : x = x₀ := hxx₀
      have h2 : x' = x₀ := by
        apply huniq₀
        exact ⟨hx', hlowP.symm, htopP.symm, hlowR.symm,
          htopQ.symm, hlowQx'⟩
      rw [h1, h2]
    have hcc' : ((0, ((b : ℕ) : ZMod (q ^ 2)),
          ((r * t : ℕ) : ZMod (r ^ 2))) : Sq p q r) =
        (0, ((b' : ℕ) : ZMod (q ^ 2)),
          ((r * t' : ℕ) : ZMod (r ^ 2))) := by
      have hsum : x + (0, ((b : ℕ) : ZMod (q ^ 2)),
            ((r * t : ℕ) : ZMod (r ^ 2))) =
          x + (0, ((b' : ℕ) : ZMod (q ^ 2)),
            ((r * t' : ℕ) : ZMod (r ^ 2))) := by
        rw [← hxx'] at h
        exact h
      exact (add_left_cancel_iff (a := x)).mp hsum
    rw [Prod.ext_iff]
    exact ⟨Subtype.ext hxx', Subtype.ext (by simpa using hcc')⟩
  · rw [card_compX215 hq hr, hcard]
    ring

/-- **215 §6 图册打包（Y 侧镜像）**：图册 + `|Y| = p²qr` ⇒
规范补集（自由 `C` 低移 × 自由 `B` 顶移）铺砌 `Y`。 -/
theorem tilesG_of_atlasY (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {Y : Finset (Sq p q r)} (hcard : Y.card = p ^ 2 * q * r)
    (hatlas : AtlasY215 Y) : SquareMissing.TilesG Y := by
  classical
  refine ⟨(compY215 (p := p) (q := q) (r := r) : Set (Sq p q r)), ?_⟩
  apply tilesWith_of_injOn_card
  · intro a a' h
    obtain ⟨⟨y, hy⟩, ⟨c, hc⟩⟩ := a
    obtain ⟨⟨y', hy'⟩, ⟨c', hc'⟩⟩ := a'
    simp only [] at h
    obtain ⟨⟨j, d⟩, hjd, rfl⟩ := mem_image.mp hc
    obtain ⟨⟨j', d'⟩, hjd', rfl⟩ := mem_image.mp hc'
    simp only [mem_product, mem_range] at hjd hjd'
    have hA : y.1 = y'.1 := by
      have := congrArg (fun z : Sq p q r => z.1) h
      simpa using this
    have hB : y.2.1 + ((q * j : ℕ) : ZMod (q ^ 2)) =
        y'.2.1 + ((q * j' : ℕ) : ZMod (q ^ 2)) :=
      congrArg (fun z : Sq p q r => z.2.1) h
    have hC : y.2.2 + ((d : ℕ) : ZMod (r ^ 2)) =
        y'.2.2 + ((d' : ℕ) : ZMod (r ^ 2)) :=
      congrArg (fun z : Sq p q r => z.2.2) h
    have hlowP : lowP y = lowP y' := by
      unfold lowP; rw [hA]
    have htopP : topP y = topP y' := by
      unfold topP; rw [hA]
    have hlowQ : lowQ y = lowQ y' := by
      have := congrArg (fun γ : ZMod (q ^ 2) => γ.val % q) hB
      rwa [val_add_topCast_mod, val_add_topCast_mod] at this
    obtain ⟨c₀, hc₀, hfiber, huniq⟩ := hatlas (lowP y) (lowP_lt hp y)
      (topP y) (topP_lt hp y) (lowQ y) (lowQ_lt hq y)
    obtain ⟨y₀, hy₀, huniq₀⟩ := huniq (topR y) (topR_lt hr y)
    have hlowRy : lowR y = c₀ := hfiber y hy rfl rfl rfl
    have hyy₀ : y = y₀ := huniq₀ y ⟨hy, rfl, rfl, rfl, rfl, hlowRy⟩
    have hlowRy' : lowR y' = c₀ :=
      hfiber y' hy' hlowP.symm htopP.symm hlowQ.symm
    have hd_eq : d = d' := by
      apply eq_of_add_mod_eq hc₀ hjd.2 hjd'.2
      have hmod := congrArg (fun γ : ZMod (r ^ 2) => γ.val % r) hC
      rw [val_add_natCast_mod, val_add_natCast_mod] at hmod
      have hm1 : y.2.2.val + d ≡ c₀ + d [MOD r] :=
        Nat.ModEq.add_right d (by
          show lowR y = c₀ % r
          rw [hlowRy, Nat.mod_eq_of_lt hc₀])
      have hm2 : y'.2.2.val + d' ≡ c₀ + d' [MOD r] :=
        Nat.ModEq.add_right d' (by
          show lowR y' = c₀ % r
          rw [hlowRy', Nat.mod_eq_of_lt hc₀])
      exact hm1.symm.trans (hmod.trans hm2)
    have hCcoord : y.2.2 = y'.2.2 := by
      rw [hd_eq] at hC
      exact add_right_cancel hC
    have htopR : topR y = topR y' := by
      unfold topR; rw [hCcoord]
    have hyy' : y = y' := by
      have h2 : y' = y₀ := huniq₀ y'
        ⟨hy', hlowP.symm, htopP.symm, hlowQ.symm, htopR.symm, hlowRy'⟩
      rw [hyy₀, h2]
    have hcc' : ((0, ((q * j : ℕ) : ZMod (q ^ 2)),
          ((d : ℕ) : ZMod (r ^ 2))) : Sq p q r) =
        (0, ((q * j' : ℕ) : ZMod (q ^ 2)),
          ((d' : ℕ) : ZMod (r ^ 2))) := by
      have hsum : y + (0, ((q * j : ℕ) : ZMod (q ^ 2)),
            ((d : ℕ) : ZMod (r ^ 2))) =
          y + (0, ((q * j' : ℕ) : ZMod (q ^ 2)),
            ((d' : ℕ) : ZMod (r ^ 2))) := by
        rw [← hyy'] at h
        exact h
      exact (add_left_cancel_iff (a := y)).mp hsum
    rw [Prod.ext_iff]
    exact ⟨Subtype.ext hyy', Subtype.ext (by simpa using hcc')⟩
  · rw [card_compY215 hq hr, hcard]
    ring



/-! ## 2. 215 §5：cap 饱和与错误一元（cap 支） -/

/-- 片 `B` 低一元：`A` 低位 `u` 片上所有点 `lowQ = b₀`。 -/
def SliceLowQUnary (S : Finset (Sq p q r)) (u b₀ : ℕ) : Prop :=
  ∀ x ∈ S, lowP x = u → lowQ x = b₀

/-- 片 `C` 低一元：`A` 低位 `u` 片上所有点 `lowR = c₀`。 -/
def SliceLowRUnary (S : Finset (Sq p q r)) (u c₀ : ℕ) : Prop :=
  ∀ x ∈ S, lowP x = u → lowR x = c₀

theorem foldWeight_eq_zero_of_lowQ_ne {S : Finset (Sq p q r)} {u b₀ b j : ℕ}
    (hunary : SliceLowQUnary S u b₀) (hb : b < q) (hj : j < q)
    (hne : b ≠ b₀) (γ : ZMod (r ^ 2)) :
    foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)), γ) = 0 := by
  classical
  have hcount : foldCount S u (((b + q * j : ℕ) : ZMod (q ^ 2)), γ) = 0 := by
    unfold foldCount
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hxS, hxu, hx2⟩ := mem_filter.mp hx
    have hβ : x.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2)) :=
      congrArg Prod.fst hx2
    have hlow : lowQ x = b := by
      unfold lowQ
      rw [hβ, val_mkCoord hb hj, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hb]
    exact hne (by rw [← hlow]; exact hunary x hxS hxu)
  unfold foldWeight
  rw [hcount]
  simp

theorem foldWeight_eq_zero_of_lowR_ne {S : Finset (Sq p q r)} {u c₀ c t : ℕ}
    (hunary : SliceLowRUnary S u c₀) (hc : c < r) (ht : t < r)
    (hne : c ≠ c₀) (β : ZMod (q ^ 2)) :
    foldWeight S u (β, ((c + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
  classical
  have hcount : foldCount S u (β, ((c + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
    unfold foldCount
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hxS, hxu, hx2⟩ := mem_filter.mp hx
    have hγ : x.2.2 = ((c + r * t : ℕ) : ZMod (r ^ 2)) :=
      congrArg Prod.snd hx2
    have hlow : lowR x = c := by
      unfold lowR
      rw [hγ, val_mkCoord hc ht, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hc]
    exact hne (by rw [← hlow]; exact hunary x hxS hxu)
  unfold foldWeight
  rw [hcount]
  simp

/-- 质量分解（`B` 低一元片）：总质量 = 各 `(B顶 j, C低 c)`
cap 和之和。 -/
theorem mass_eq_sum_capR_of_lowQ_unary {S : Finset (Sq p q r)}
    {u b₀ : ℕ} (hb₀ : b₀ < q) (hunary : SliceLowQUnary S u b₀) :
    ∑ h : Haddr q r, foldWeight S u h =
      ∑ j ∈ range q, ∑ c ∈ range r, ∑ t ∈ range r,
        foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
  classical
  calc ∑ h : Haddr q r, foldWeight S u h
      = ∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r, ∑ t ∈ range r,
          foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
        rw [Fintype.sum_prod_type]
        rw [sum_zmod_sq]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro j _
        exact sum_zmod_sq _
    _ = ∑ j ∈ range q, ∑ c ∈ range r, ∑ t ∈ range r,
          foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
        apply sum_eq_single b₀
        · intro b hb hbne
          apply sum_eq_zero
          intro j hj
          apply sum_eq_zero
          intro c _
          apply sum_eq_zero
          intro t _
          exact foldWeight_eq_zero_of_lowQ_ne hunary (mem_range.mp hb)
            (mem_range.mp hj) hbne _
        · intro hcon
          exact absurd (mem_range.mpr hb₀) hcon

/-- 质量分解（`C` 低一元片）：总质量 = 各 `(B低 b, C顶 t)`
cap 和之和。 -/
theorem mass_eq_sum_capQ_of_lowR_unary {S : Finset (Sq p q r)}
    {u c₀ : ℕ} (hc₀ : c₀ < r) (hunary : SliceLowRUnary S u c₀) :
    ∑ h : Haddr q r, foldWeight S u h =
      ∑ b ∈ range q, ∑ t ∈ range r, ∑ j ∈ range q,
        foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
  classical
  calc ∑ h : Haddr q r, foldWeight S u h
      = ∑ c ∈ range r, ∑ t ∈ range r, ∑ b ∈ range q, ∑ j ∈ range q,
          foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
        rw [Fintype.sum_prod_type_right]
        rw [sum_zmod_sq]
        apply sum_congr rfl
        intro c _
        apply sum_congr rfl
        intro t _
        exact sum_zmod_sq _
    _ = ∑ t ∈ range r, ∑ b ∈ range q, ∑ j ∈ range q,
          foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
        apply sum_eq_single c₀
        · intro c hc hcne
          apply sum_eq_zero
          intro t ht
          apply sum_eq_zero
          intro b _
          apply sum_eq_zero
          intro j _
          exact foldWeight_eq_zero_of_lowR_ne hunary (mem_range.mp hc)
            (mem_range.mp ht) hcne _
        · intro hcon
          exact absurd (mem_range.mpr hc₀) hcon
    _ = ∑ b ∈ range q, ∑ t ∈ range r, ∑ j ∈ range q,
          foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) :=
        Finset.sum_comm

/-- **215 §5 正确一元 cap 饱和（X 侧）**：`B` 低一元片质量
`= qr`、无纯 `C` 顶 ⇒ 每 `(B顶 j, C低 c)` 的 cap 和恰为 `1`
（纸稿：「the cap for every (exact B, C-low) saturates」）。 -/
theorem capR_eq_one_of_lowQ_unary (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {S : Finset (Sq p q r)} (hnot : ¬ PureTopR S) {u b₀ : ℕ}
    (hb₀ : b₀ < q) (hunary : SliceLowQUnary S u b₀)
    (hmass : ∑ h : Haddr q r, foldWeight S u h = (q : ℚ) * r)
    {j c : ℕ} (hj : j < q) (hc : c < r) :
    ∑ t ∈ range r, foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  by_contra hne
  have hcap : ∀ j' < q, ∀ c' < r,
      ∑ t ∈ range r, foldWeight S u (((b₀ + q * j' : ℕ) : ZMod (q ^ 2)),
        ((c' + r * t : ℕ) : ZMod (r ^ 2))) ≤ 1 :=
    fun j' _ c' hc' => foldWeight_capR hp hr hnot u _ hc'
  have hlt : ∑ t ∈ range r,
        foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) < 1 :=
    lt_of_le_of_ne (hcap j hj c hc) hne
  have hsum_lt : (∑ j' ∈ range q, ∑ c' ∈ range r, ∑ t ∈ range r,
        foldWeight S u (((b₀ + q * j' : ℕ) : ZMod (q ^ 2)),
          ((c' + r * t : ℕ) : ZMod (r ^ 2)))) < (q : ℚ) * r := by
    have h1 : (∑ j' ∈ range q, ∑ c' ∈ range r, ∑ t ∈ range r,
          foldWeight S u (((b₀ + q * j' : ℕ) : ZMod (q ^ 2)),
            ((c' + r * t : ℕ) : ZMod (r ^ 2)))) <
        ∑ _j' ∈ range q, ∑ _c' ∈ range r, (1 : ℚ) := by
      apply Finset.sum_lt_sum
      · intro j' hj'
        apply Finset.sum_le_sum
        intro c' hc'
        exact hcap j' (mem_range.mp hj') c' (mem_range.mp hc')
      · refine ⟨j, mem_range.mpr hj, ?_⟩
        apply Finset.sum_lt_sum
        · intro c' hc'
          exact hcap j hj c' (mem_range.mp hc')
        · exact ⟨c, mem_range.mpr hc, hlt⟩
    have h2 : (∑ _j' ∈ range q, ∑ _c' ∈ range r, (1 : ℚ)) =
        (q : ℚ) * r := by
      simp [Finset.sum_const, card_range]
    rwa [h2] at h1
  rw [← mass_eq_sum_capR_of_lowQ_unary hb₀ hunary, hmass] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- **215 §5 正确一元 cap 饱和（Y 侧镜像）**：`C` 低一元片
质量 `= qr`、无纯 `B` 顶 ⇒ 每 `(B低 b, C顶 t)` cap 和为 `1`。 -/
theorem capQ_eq_one_of_lowR_unary (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {S : Finset (Sq p q r)} (hnot : ¬ PureTopQ S) {u c₀ : ℕ}
    (hc₀ : c₀ < r) (hunary : SliceLowRUnary S u c₀)
    (hmass : ∑ h : Haddr q r, foldWeight S u h = (q : ℚ) * r)
    {b t : ℕ} (hb : b < q) (ht : t < r) :
    ∑ j ∈ range q, foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  by_contra hne
  have hcap : ∀ b' < q, ∀ t' < r,
      ∑ j ∈ range q, foldWeight S u (((b' + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t' : ℕ) : ZMod (r ^ 2))) ≤ 1 :=
    fun b' hb' t' _ => foldWeight_capQ hp hq hnot u _ hb'
  have hlt : ∑ j ∈ range q,
        foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) < 1 :=
    lt_of_le_of_ne (hcap b hb t ht) hne
  have hsum_lt : (∑ b' ∈ range q, ∑ t' ∈ range r, ∑ j ∈ range q,
        foldWeight S u (((b' + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t' : ℕ) : ZMod (r ^ 2)))) < (q : ℚ) * r := by
    have h1 : (∑ b' ∈ range q, ∑ t' ∈ range r, ∑ j ∈ range q,
          foldWeight S u (((b' + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t' : ℕ) : ZMod (r ^ 2)))) <
        ∑ _b' ∈ range q, ∑ _t' ∈ range r, (1 : ℚ) := by
      apply Finset.sum_lt_sum
      · intro b' hb'
        apply Finset.sum_le_sum
        intro t' ht'
        exact hcap b' (mem_range.mp hb') t' (mem_range.mp ht')
      · refine ⟨b, mem_range.mpr hb, ?_⟩
        apply Finset.sum_lt_sum
        · intro t' ht'
          exact hcap b hb t' (mem_range.mp ht')
        · exact ⟨t, mem_range.mpr ht, hlt⟩
    have h2 : (∑ _b' ∈ range q, ∑ _t' ∈ range r, (1 : ℚ)) =
        (q : ℚ) * r := by
      simp [Finset.sum_const, card_range]
    rwa [h2] at h1
  rw [← mass_eq_sum_capQ_of_lowR_unary hc₀ hunary, hmass] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- **215 §5 错误一元 cap 排除（X 侧）**：`q < r` 时质量
`qr`、无纯 `C` 顶的片不可能 `C` 低一元（cap 给质量 `≤ q²`，
纸稿：「a unit-bearing μ cannot be C-low unary, since then
its cap gives n ≤ B² < BC」）。 -/
theorem not_lowR_unary_of_mass (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {S : Finset (Sq p q r)} (hnot : ¬ PureTopR S) {u c₀ : ℕ}
    (hc₀ : c₀ < r)
    (hmass : ∑ h : Haddr q r, foldWeight S u h = (q : ℚ) * r)
    (hqr : q < r) : ¬ SliceLowRUnary S u c₀ := by
  classical
  intro hunary
  have hle : ∑ h : Haddr q r, foldWeight S u h ≤ (q : ℚ) ^ 2 := by
    calc ∑ h : Haddr q r, foldWeight S u h
        = ∑ β : ZMod (q ^ 2), ∑ t ∈ range r,
            foldWeight S u (β, ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
          rw [Fintype.sum_prod_type]
          apply sum_congr rfl
          intro β _
          calc ∑ γ : ZMod (r ^ 2), foldWeight S u (β, γ)
              = ∑ c ∈ range r, ∑ t ∈ range r,
                  foldWeight S u (β, ((c + r * t : ℕ) : ZMod (r ^ 2))) :=
                sum_zmod_sq _
            _ = ∑ t ∈ range r,
                  foldWeight S u (β, ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
                apply sum_eq_single c₀
                · intro c hc hcne
                  apply sum_eq_zero
                  intro t ht
                  exact foldWeight_eq_zero_of_lowR_ne hunary
                    (mem_range.mp hc) (mem_range.mp ht) hcne β
                · intro hcon
                  exact absurd (mem_range.mpr hc₀) hcon
      _ ≤ ∑ _β : ZMod (q ^ 2), (1 : ℚ) := by
          apply Finset.sum_le_sum
          intro β _
          exact foldWeight_capR hp hr hnot u β hc₀
      _ = (q : ℚ) ^ 2 := by
          simp [Finset.sum_const, card_univ, ZMod.card]
  rw [hmass] at hle
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hr' : (q : ℚ) < r := by exact_mod_cast hqr
  nlinarith [hle, hq', hr']

/-- **215 §5 错误一元 cap 排除（Y 侧镜像）**：`r < q` 时质量
`qr`、无纯 `B` 顶的片不可能 `B` 低一元（cap 给质量 `≤ r²`）。 -/
theorem not_lowQ_unary_of_mass (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {S : Finset (Sq p q r)} (hnot : ¬ PureTopQ S) {u b₀ : ℕ}
    (hb₀ : b₀ < q)
    (hmass : ∑ h : Haddr q r, foldWeight S u h = (q : ℚ) * r)
    (hrq : r < q) : ¬ SliceLowQUnary S u b₀ := by
  classical
  intro hunary
  have hle : ∑ h : Haddr q r, foldWeight S u h ≤ (r : ℚ) ^ 2 := by
    calc ∑ h : Haddr q r, foldWeight S u h
        = ∑ γ : ZMod (r ^ 2), ∑ j ∈ range q,
            foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)), γ) := by
          rw [Fintype.sum_prod_type_right]
          apply sum_congr rfl
          intro γ _
          calc ∑ β : ZMod (q ^ 2), foldWeight S u (β, γ)
              = ∑ b ∈ range q, ∑ j ∈ range q,
                  foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)), γ) :=
                sum_zmod_sq _
            _ = ∑ j ∈ range q,
                  foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)), γ) := by
                apply sum_eq_single b₀
                · intro b hb hbne
                  apply sum_eq_zero
                  intro j hj
                  exact foldWeight_eq_zero_of_lowQ_ne hunary
                    (mem_range.mp hb) (mem_range.mp hj) hbne γ
                · intro hcon
                  exact absurd (mem_range.mpr hb₀) hcon
      _ ≤ ∑ _γ : ZMod (r ^ 2), (1 : ℚ) := by
          apply Finset.sum_le_sum
          intro γ _
          exact foldWeight_capQ hp hq hnot u γ hb₀
      _ = (r : ℚ) ^ 2 := by
          simp [Finset.sum_const, card_univ, ZMod.card]
  rw [hmass] at hle
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hq' : (r : ℚ) < q := by exact_mod_cast hrq
  nlinarith [hle, hr', hq']

/-- 片质量（`N = p²qr` 时每 `A` 低位片折叠质量 `= qr`，
215 §5 的 `n = BC`）。 -/
theorem slice_mass_eq_of_card {X Y : Finset (Sq p q r)} (hp : p.Prime)
    (hs : IsSpectralPair X Y) (hPY : PureTopP Y)
    (hcard : X.card = p ^ 2 * q * r) {u : ℕ} (hu : u < p) :
    ∑ h : Haddr q r, foldWeight X u h = (q : ℚ) * r := by
  have hslice : p * (X.filter fun x => lowP x = u).card = X.card :=
    slice_card_mul_eq hp hs hPY hu
  have hcount : (X.filter fun x => lowP x = u).card = p * (q * r) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [hslice, hcard]
    ring
  rw [sum_foldWeight, hcount]
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  push_cast
  ring


/-! ## 3. WedgeCore215 缩到图册供给 -/

/-- **最小卡点（215 §5 后半 + §6 前半，未证）**：交叉型 +
`N = p²qr` + 两岸 no-cross 单位锚 ⇒ 两岸正确一元图册。
缺失式：错误一元排除（`q < r` 时 `ν` 非 `B` 低一元的
dependency-removal 段；cap 支已在本文件
`not_lowR_unary_of_mass` / `not_lowQ_unary_of_mass` 真证）、
两岸正确一元全局化（cap 饱和已真证）、单位图册与
unitless 片图册形。图册打包已在本文件真证。 -/
def AtlasSupply215 : Prop :=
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
      AtlasX215 X ∧ AtlasY215 Y

/-- **缩减蕴含（215 楔图册支）**：`AtlasSupply215 ⇒
WedgeCore215`，经 §6 规范补集打包真证。 -/
theorem wedgeCore215_of_atlasSupply (hsup : AtlasSupply215) :
    WedgeCore215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY
  obtain ⟨hatlasX, hatlasY⟩ := hsup hp hq hr hpq hpr hqr hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY
  refine ⟨tilesG_of_atlasX hp.pos hq.pos hr.pos hcard hatlasX,
    tilesG_of_atlasY hp.pos hq.pos hr.pos ?_ hatlasY⟩
  rw [← hs.card_eq, hcard]

/-! ## 4. 215 §3：单位指示加性 ⇒ 整顶周期 -/

/-- 单位指示：折叠权重为 `1`（整条 `A` 线）处为 `1`，余为 `0`。 -/
def unitInd (S : Finset (Sq p q r)) (u : ℕ) (h : Haddr q r) : ℚ :=
  if foldWeight S u h = 1 then 1 else 0

theorem unitInd_eq_zero_or_one (S : Finset (Sq p q r)) (u : ℕ)
    (h : Haddr q r) : unitInd S u h = 0 ∨ unitInd S u h = 1 := by
  unfold unitInd
  split_ifs with hw
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem foldWeight_eq_one_of_unitInd_eq_one {S : Finset (Sq p q r)}
    {u : ℕ} {h : Haddr q r} (h1 : unitInd S u h = 1) :
    foldWeight S u h = 1 := by
  unfold unitInd at h1
  split_ifs at h1 with hw
  · exact hw
  · norm_num at h1

theorem unitInd_eq_one_of_foldWeight_eq_one {S : Finset (Sq p q r)}
    {u : ℕ} {h : Haddr q r} (hw : foldWeight S u h = 1) :
    unitInd S u h = 1 := by
  unfold unitInd
  rw [if_pos hw]

/-- 单位指示 bin 加性（215 §3）：每低位 bin `(s,b,c)` 内，
单位指示作为顶位 `(j,t)` 的函数是行函数加列函数。 -/
def UnitBinAdditive215 (S : Finset (Sq p q r)) : Prop :=
  ∀ s < p, ∀ b < q, ∀ c < r, ∃ A : ℕ → ℚ, ∃ B : ℕ → ℚ,
    ∀ j < q, ∀ t < r,
      unitInd S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = A j + B t

/-- 单位权重处取真点与整条 `A` 线。 -/
theorem exists_mem_of_foldWeight_eq_one (hp : 0 < p)
    {S : Finset (Sq p q r)} {u : ℕ} {h : Haddr q r}
    (hw : foldWeight S u h = 1) :
    ∃ x ∈ S, lowP x = u ∧ x.2 = h ∧ ∀ i < p, shiftTopP x i ∈ S := by
  classical
  have hcount : foldCount S u h = p := by
    unfold foldWeight at hw
    rw [div_eq_one_iff_eq (by exact_mod_cast hp.ne' : (p : ℚ) ≠ 0)] at hw
    exact_mod_cast hw
  have hne : (S.filter fun x => lowP x = u ∧ x.2 = h).Nonempty := by
    rw [← card_pos]
    unfold foldCount at hcount
    rw [hcount]
    exact hp
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxS, hxu, hx2⟩ := mem_filter.mp hx
  refine ⟨x, hxS, hxu, hx2, ?_⟩
  rw [← foldWeight_eq_one_iff_line hp hxS]
  rw [hxu, hx2]
  exact hw

/-- **215 §3 单位指示加性 ⇒ 整顶周期（Y 侧）**：`Y` 每立方
`P/R` 线并、无纯 `Q` 顶、单位指示 bin 加性 ⇒ `PeriodR Y`。
纸稿：「No B-line can occur in that unit indicator... Hence
every occupied unit profile is a literal full C-top line...
Thus OLD Y is entirely top-C-periodic.」 -/
theorem periodR_of_unitBinAdditive (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {Y : Finset (Sq p q r)}
    (hLU : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c))
    (hnot : ¬ PureTopQ Y) (hadd : UnitBinAdditive215 Y) :
    PeriodR Y := by
  classical
  intro y hy t ht
  obtain ⟨lines, hline, -, hSeq⟩ :=
    hLU (lowP y) (lowP_lt hp.pos y) (lowQ y) (lowQ_lt hq.pos y)
      (lowR y) (lowR_lt hr.pos y)
  have hycube : y ∈ cube Y (lowP y) (lowQ y) (lowR y) :=
    mem_filter.mpr ⟨hy, rfl, rfl, rfl⟩
  rw [hSeq] at hycube
  obtain ⟨ℓ, hℓ, hyℓ⟩ := mem_biUnion.mp hycube
  have hℓsub : ℓ ⊆ Y := by
    intro z hz
    have : z ∈ cube Y (lowP y) (lowQ y) (lowR y) := by
      rw [hSeq]
      exact mem_biUnion.mpr ⟨ℓ, hℓ, hz⟩
    exact (mem_filter.mp this).1
  rcases hline ℓ hℓ with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · -- P 线：y 在整条 A 线上，单位指示加性迫使整列单位
    obtain ⟨i₀, hi₀, hyi₀⟩ := mem_image.mp hyℓ
    rw [mem_range] at hi₀
    have hlineY : ∀ i < p, shiftTopP y i ∈ Y := by
      intro i hi
      have heq : shiftTopP y i = shiftTopP z i := by
        apply eq_of_low_top
        · show lowP (shiftTopP y i) = lowP (shiftTopP z i)
          rw [lowP_shiftTopP hp.pos y hi, lowP_shiftTopP hp.pos z hi,
            ← hyi₀, lowP_shiftTopP hp.pos z hi₀]
        · show topP (shiftTopP y i) = topP (shiftTopP z i)
          rw [topP_shiftTopP hp.pos y hi, topP_shiftTopP hp.pos z hi]
        · show lowQ y = lowQ z
          rw [← hyi₀]
          rfl
        · show topQ y = topQ z
          rw [← hyi₀]
          rfl
        · show lowR y = lowR z
          rw [← hyi₀]
          rfl
        · show topR y = topR z
          rw [← hyi₀]
          rfl
      rw [heq]
      exact hℓsub (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)
    have hunit_y : foldWeight Y (lowP y) y.2 = 1 :=
      (foldWeight_eq_one_iff_line hp.pos hy).mpr hlineY
    obtain ⟨A, B, hAB⟩ := hadd (lowP y) (lowP_lt hp.pos y)
      (lowQ y) (lowQ_lt hq.pos y) (lowR y) (lowR_lt hr.pos y)
    have hy2 : y.2 = (((lowQ y + q * topQ y : ℕ) : ZMod (q ^ 2)),
        ((lowR y + r * topR y : ℕ) : ZMod (r ^ 2))) :=
      Prod.ext (coordQ_eq_cast y) (coordR_eq_cast y)
    have hunit00 : unitInd Y (lowP y)
        (((lowQ y + q * topQ y : ℕ) : ZMod (q ^ 2)),
          ((lowR y + r * topR y : ℕ) : ZMod (r ^ 2))) = 1 := by
      rw [← hy2]
      exact unitInd_eq_one_of_foldWeight_eq_one hunit_y
    -- 整列单位：(topQ y, t) 处单位指示为 1
    have hcol : unitInd Y (lowP y)
        (((lowQ y + q * topQ y : ℕ) : ZMod (q ^ 2)),
          ((lowR y + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
      by_contra hne1
      have hzero : unitInd Y (lowP y)
          (((lowQ y + q * topQ y : ℕ) : ZMod (q ^ 2)),
            ((lowR y + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
        rcases unitInd_eq_zero_or_one Y (lowP y) _ with h0 | h1
        · exact h0
        · exact absurd h1 hne1
      -- 加性 ⇒ 每行 j 在 topR y 列单位
      have hrow : ∀ j < q, unitInd Y (lowP y)
          (((lowQ y + q * j : ℕ) : ZMod (q ^ 2)),
            ((lowR y + r * topR y : ℕ) : ZMod (r ^ 2))) = 1 := by
        intro j hj
        have e1 := hAB j hj (topR y) (topR_lt hr.pos y)
        have e2 := hAB j hj t ht
        have e3 := hAB (topQ y) (topQ_lt hq.pos y) (topR y)
          (topR_lt hr.pos y)
        have e4 := hAB (topQ y) (topQ_lt hq.pos y) t ht
        rw [hunit00] at e3
        rw [hzero] at e4
        rcases unitInd_eq_zero_or_one Y (lowP y)
            (((lowQ y + q * j : ℕ) : ZMod (q ^ 2)),
              ((lowR y + r * topR y : ℕ) : ZMod (r ^ 2))) with h0 | h1
        · rw [h0] at e1
          rcases unitInd_eq_zero_or_one Y (lowP y)
              (((lowQ y + q * j : ℕ) : ZMod (q ^ 2)),
                ((lowR y + r * t : ℕ) : ZMod (r ^ 2))) with h0' | h1'
          · rw [h0'] at e2; linarith
          · rw [h1'] at e2; linarith
        · exact h1
      -- 取 j₁ ≠ topQ y，单位点给出纯 Q 顶比较，矛盾
      obtain ⟨j₁, hj₁, hj₁ne⟩ : ∃ j₁ < q, j₁ ≠ topQ y := by
        by_cases h0 : topQ y = 0
        · exact ⟨1, hq.one_lt, by rw [h0]; norm_num⟩
        · exact ⟨0, hq.pos, fun h => h0 h.symm⟩
      have hunit_j₁ := foldWeight_eq_one_of_unitInd_eq_one
        (hrow j₁ hj₁)
      obtain ⟨y₀, hy₀, hlow₀, haddr₀, hline₀⟩ :=
        exists_mem_of_foldWeight_eq_one hp.pos hunit_j₁
      set y' := shiftTopP y₀ (topP y) with hy'def
      have hy' : y' ∈ Y := hline₀ (topP y) (topP_lt hp.pos y)
      apply hnot
      refine ⟨y, hy, y', hy', ?_, ?_, ?_, ?_⟩
      · show y.1 = y'.1
        rw [coordP_eq_cast y, coordP_eq_cast y',
          lowP_shiftTopP hp.pos y₀ (topP_lt hp.pos y), hlow₀,
          topP_shiftTopP hp.pos y₀ (topP_lt hp.pos y)]
      · show y.2.2 = y'.2.2
        have h2 : y'.2 = (((lowQ y + q * j₁ : ℕ) : ZMod (q ^ 2)),
            ((lowR y + r * topR y : ℕ) : ZMod (r ^ 2))) := haddr₀
        exact (coordR_eq_cast y).trans (congrArg Prod.snd h2).symm
      · show lowQ y = lowQ y'
        have h2 : y'.2 = (((lowQ y + q * j₁ : ℕ) : ZMod (q ^ 2)),
            ((lowR y + r * topR y : ℕ) : ZMod (r ^ 2))) := haddr₀
        unfold lowQ
        rw [congrArg Prod.fst h2, val_mkCoord (lowQ_lt hq.pos y) hj₁,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lowQ_lt hq.pos y)]
        rfl
      · show topQ y ≠ topQ y'
        have h2 : y'.2 = (((lowQ y + q * j₁ : ℕ) : ZMod (q ^ 2)),
            ((lowR y + r * topR y : ℕ) : ZMod (r ^ 2))) := haddr₀
        unfold topQ
        rw [congrArg Prod.fst h2, val_mkCoord (lowQ_lt hq.pos y) hj₁,
          Nat.add_mul_div_left _ _ hq.pos,
          Nat.div_eq_of_lt (lowQ_lt hq.pos y), zero_add]
        exact fun h => hj₁ne h.symm
    -- (topQ y, t) 单位 ⇒ shiftTopR y t 在整条 A 线上
    have hunit_t := foldWeight_eq_one_of_unitInd_eq_one hcol
    obtain ⟨y₀, hy₀, hlow₀, haddr₀, hline₀⟩ :=
      exists_mem_of_foldWeight_eq_one hp.pos hunit_t
    have hmem : shiftTopP y₀ (topP y) ∈ Y :=
      hline₀ (topP y) (topP_lt hp.pos y)
    have heq : shiftTopP y₀ (topP y) = shiftTopR y t := by
      apply eq_of_low_top
      · show lowP (shiftTopP y₀ (topP y)) = lowP (shiftTopR y t)
        rw [lowP_shiftTopP hp.pos y₀ (topP_lt hp.pos y), hlow₀]
        rfl
      · show topP (shiftTopP y₀ (topP y)) = topP (shiftTopR y t)
        rw [topP_shiftTopP hp.pos y₀ (topP_lt hp.pos y)]
        rfl
      · show lowQ (shiftTopP y₀ (topP y)) = lowQ (shiftTopR y t)
        have h2 : (shiftTopP y₀ (topP y)).2 =
            (((lowQ y + q * topQ y : ℕ) : ZMod (q ^ 2)),
              ((lowR y + r * t : ℕ) : ZMod (r ^ 2))) := haddr₀
        unfold lowQ
        rw [congrArg Prod.fst h2,
          val_mkCoord (lowQ_lt hq.pos y) (topQ_lt hq.pos y),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lowQ_lt hq.pos y)]
        rfl
      · show topQ (shiftTopP y₀ (topP y)) = topQ (shiftTopR y t)
        have h2 : (shiftTopP y₀ (topP y)).2 =
            (((lowQ y + q * topQ y : ℕ) : ZMod (q ^ 2)),
              ((lowR y + r * t : ℕ) : ZMod (r ^ 2))) := haddr₀
        unfold topQ
        rw [congrArg Prod.fst h2,
          val_mkCoord (lowQ_lt hq.pos y) (topQ_lt hq.pos y),
          Nat.add_mul_div_left _ _ hq.pos,
          Nat.div_eq_of_lt (lowQ_lt hq.pos y), zero_add]
        rfl
      · show lowR (shiftTopP y₀ (topP y)) = lowR (shiftTopR y t)
        have h2 : (shiftTopP y₀ (topP y)).2 =
            (((lowQ y + q * topQ y : ℕ) : ZMod (q ^ 2)),
              ((lowR y + r * t : ℕ) : ZMod (r ^ 2))) := haddr₀
        unfold lowR
        rw [congrArg Prod.snd h2, val_mkCoord (lowR_lt hr.pos y) ht,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lowR_lt hr.pos y)]
        exact (lowR_shiftTopR hr.pos y ht).symm
      · show topR (shiftTopP y₀ (topP y)) = topR (shiftTopR y t)
        have h2 : (shiftTopP y₀ (topP y)).2 =
            (((lowQ y + q * topQ y : ℕ) : ZMod (q ^ 2)),
              ((lowR y + r * t : ℕ) : ZMod (r ^ 2))) := haddr₀
        unfold topR
        rw [congrArg Prod.snd h2, val_mkCoord (lowR_lt hr.pos y) ht,
          Nat.add_mul_div_left _ _ hr.pos,
          Nat.div_eq_of_lt (lowR_lt hr.pos y), zero_add]
        exact (topR_shiftTopR hr.pos y ht).symm
    rwa [heq] at hmem
  · -- R 线：直接周期
    obtain ⟨t₀, ht₀, hyt₀⟩ := mem_image.mp hyℓ
    rw [mem_range] at ht₀
    have heq : shiftTopR y t = shiftTopR z t := by
      apply eq_of_low_top
      · show lowP y = lowP z
        rw [← hyt₀]
        rfl
      · show topP y = topP z
        rw [← hyt₀]
        rfl
      · show lowQ y = lowQ z
        rw [← hyt₀]
        rfl
      · show topQ y = topQ z
        rw [← hyt₀]
        rfl
      · show lowR (shiftTopR y t) = lowR (shiftTopR z t)
        rw [lowR_shiftTopR hr.pos y ht, lowR_shiftTopR hr.pos z ht,
          ← hyt₀, lowR_shiftTopR hr.pos z ht₀]
      · show topR (shiftTopR y t) = topR (shiftTopR z t)
        rw [topR_shiftTopR hr.pos y ht, topR_shiftTopR hr.pos z ht]
    rw [heq]
    exact hℓsub (mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩)

/-- **215 §3 单位指示加性 ⇒ 整顶周期（X 侧镜像）**：`X` 每
立方 `P/Q` 线并、无纯 `R` 顶、单位指示 bin 加性 ⇒
`PeriodQ X`。 -/
theorem periodQ_of_unitBinAdditive (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)}
    (hLU : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c))
    (hnot : ¬ PureTopR X) (hadd : UnitBinAdditive215 X) :
    PeriodQ X := by
  classical
  intro x hx j hj
  obtain ⟨lines, hline, -, hSeq⟩ :=
    hLU (lowP x) (lowP_lt hp.pos x) (lowQ x) (lowQ_lt hq.pos x)
      (lowR x) (lowR_lt hr.pos x)
  have hxcube : x ∈ cube X (lowP x) (lowQ x) (lowR x) :=
    mem_filter.mpr ⟨hx, rfl, rfl, rfl⟩
  rw [hSeq] at hxcube
  obtain ⟨ℓ, hℓ, hxℓ⟩ := mem_biUnion.mp hxcube
  have hℓsub : ℓ ⊆ X := by
    intro z hz
    have : z ∈ cube X (lowP x) (lowQ x) (lowR x) := by
      rw [hSeq]
      exact mem_biUnion.mpr ⟨ℓ, hℓ, hz⟩
    exact (mem_filter.mp this).1
  rcases hline ℓ hℓ with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · obtain ⟨i₀, hi₀, hxi₀⟩ := mem_image.mp hxℓ
    rw [mem_range] at hi₀
    have hlineX : ∀ i < p, shiftTopP x i ∈ X := by
      intro i hi
      have heq : shiftTopP x i = shiftTopP z i := by
        apply eq_of_low_top
        · show lowP (shiftTopP x i) = lowP (shiftTopP z i)
          rw [lowP_shiftTopP hp.pos x hi, lowP_shiftTopP hp.pos z hi,
            ← hxi₀, lowP_shiftTopP hp.pos z hi₀]
        · show topP (shiftTopP x i) = topP (shiftTopP z i)
          rw [topP_shiftTopP hp.pos x hi, topP_shiftTopP hp.pos z hi]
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
      rw [heq]
      exact hℓsub (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)
    have hunit_x : foldWeight X (lowP x) x.2 = 1 :=
      (foldWeight_eq_one_iff_line hp.pos hx).mpr hlineX
    obtain ⟨A, B, hAB⟩ := hadd (lowP x) (lowP_lt hp.pos x)
      (lowQ x) (lowQ_lt hq.pos x) (lowR x) (lowR_lt hr.pos x)
    have hx2 : x.2 = (((lowQ x + q * topQ x : ℕ) : ZMod (q ^ 2)),
        ((lowR x + r * topR x : ℕ) : ZMod (r ^ 2))) :=
      Prod.ext (coordQ_eq_cast x) (coordR_eq_cast x)
    have hunit00 : unitInd X (lowP x)
        (((lowQ x + q * topQ x : ℕ) : ZMod (q ^ 2)),
          ((lowR x + r * topR x : ℕ) : ZMod (r ^ 2))) = 1 := by
      rw [← hx2]
      exact unitInd_eq_one_of_foldWeight_eq_one hunit_x
    have hrow : unitInd X (lowP x)
        (((lowQ x + q * j : ℕ) : ZMod (q ^ 2)),
          ((lowR x + r * topR x : ℕ) : ZMod (r ^ 2))) = 1 := by
      by_contra hne1
      have hzero : unitInd X (lowP x)
          (((lowQ x + q * j : ℕ) : ZMod (q ^ 2)),
            ((lowR x + r * topR x : ℕ) : ZMod (r ^ 2))) = 0 := by
        rcases unitInd_eq_zero_or_one X (lowP x) _ with h0 | h1
        · exact h0
        · exact absurd h1 hne1
      have hcol : ∀ t < r, unitInd X (lowP x)
          (((lowQ x + q * topQ x : ℕ) : ZMod (q ^ 2)),
            ((lowR x + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
        intro t ht
        have e1 := hAB (topQ x) (topQ_lt hq.pos x) t ht
        have e2 := hAB j hj t ht
        have e3 := hAB (topQ x) (topQ_lt hq.pos x) (topR x)
          (topR_lt hr.pos x)
        have e4 := hAB j hj (topR x) (topR_lt hr.pos x)
        rw [hunit00] at e3
        rw [hzero] at e4
        rcases unitInd_eq_zero_or_one X (lowP x)
            (((lowQ x + q * topQ x : ℕ) : ZMod (q ^ 2)),
              ((lowR x + r * t : ℕ) : ZMod (r ^ 2))) with h0 | h1
        · rw [h0] at e1
          rcases unitInd_eq_zero_or_one X (lowP x)
              (((lowQ x + q * j : ℕ) : ZMod (q ^ 2)),
                ((lowR x + r * t : ℕ) : ZMod (r ^ 2))) with h0' | h1'
          · rw [h0'] at e2; linarith
          · rw [h1'] at e2; linarith
        · exact h1
      obtain ⟨t₁, ht₁, ht₁ne⟩ : ∃ t₁ < r, t₁ ≠ topR x := by
        by_cases h0 : topR x = 0
        · exact ⟨1, hr.one_lt, by rw [h0]; norm_num⟩
        · exact ⟨0, hr.pos, fun h => h0 h.symm⟩
      have hunit_t₁ := foldWeight_eq_one_of_unitInd_eq_one
        (hcol t₁ ht₁)
      obtain ⟨x₀, hx₀, hlow₀, haddr₀, hline₀⟩ :=
        exists_mem_of_foldWeight_eq_one hp.pos hunit_t₁
      set x' := shiftTopP x₀ (topP x) with hx'def
      have hx' : x' ∈ X := hline₀ (topP x) (topP_lt hp.pos x)
      apply hnot
      refine ⟨x, hx, x', hx', ?_, ?_, ?_, ?_⟩
      · show x.1 = x'.1
        rw [coordP_eq_cast x, coordP_eq_cast x',
          lowP_shiftTopP hp.pos x₀ (topP_lt hp.pos x), hlow₀,
          topP_shiftTopP hp.pos x₀ (topP_lt hp.pos x)]
      · show x.2.1 = x'.2.1
        have h2 : x'.2 = (((lowQ x + q * topQ x : ℕ) : ZMod (q ^ 2)),
            ((lowR x + r * t₁ : ℕ) : ZMod (r ^ 2))) := haddr₀
        exact (coordQ_eq_cast x).trans (congrArg Prod.fst h2).symm
      · show lowR x = lowR x'
        have h2 : x'.2 = (((lowQ x + q * topQ x : ℕ) : ZMod (q ^ 2)),
            ((lowR x + r * t₁ : ℕ) : ZMod (r ^ 2))) := haddr₀
        unfold lowR
        rw [congrArg Prod.snd h2, val_mkCoord (lowR_lt hr.pos x) ht₁,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lowR_lt hr.pos x)]
        rfl
      · show topR x ≠ topR x'
        have h2 : x'.2 = (((lowQ x + q * topQ x : ℕ) : ZMod (q ^ 2)),
            ((lowR x + r * t₁ : ℕ) : ZMod (r ^ 2))) := haddr₀
        unfold topR
        rw [congrArg Prod.snd h2, val_mkCoord (lowR_lt hr.pos x) ht₁,
          Nat.add_mul_div_left _ _ hr.pos,
          Nat.div_eq_of_lt (lowR_lt hr.pos x), zero_add]
        exact fun h => ht₁ne h.symm
    have hunit_j := foldWeight_eq_one_of_unitInd_eq_one hrow
    obtain ⟨x₀, hx₀, hlow₀, haddr₀, hline₀⟩ :=
      exists_mem_of_foldWeight_eq_one hp.pos hunit_j
    have hmem : shiftTopP x₀ (topP x) ∈ X :=
      hline₀ (topP x) (topP_lt hp.pos x)
    have heq : shiftTopP x₀ (topP x) = shiftTopQ x j := by
      apply eq_of_low_top
      · show lowP (shiftTopP x₀ (topP x)) = lowP (shiftTopQ x j)
        rw [lowP_shiftTopP hp.pos x₀ (topP_lt hp.pos x), hlow₀]
        rfl
      · show topP (shiftTopP x₀ (topP x)) = topP (shiftTopQ x j)
        rw [topP_shiftTopP hp.pos x₀ (topP_lt hp.pos x)]
        rfl
      · show lowQ (shiftTopP x₀ (topP x)) = lowQ (shiftTopQ x j)
        have h2 : (shiftTopP x₀ (topP x)).2 =
            (((lowQ x + q * j : ℕ) : ZMod (q ^ 2)),
              ((lowR x + r * topR x : ℕ) : ZMod (r ^ 2))) := haddr₀
        unfold lowQ
        rw [congrArg Prod.fst h2, val_mkCoord (lowQ_lt hq.pos x) hj,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lowQ_lt hq.pos x)]
        exact (lowQ_shiftTopQ hq.pos x hj).symm
      · show topQ (shiftTopP x₀ (topP x)) = topQ (shiftTopQ x j)
        have h2 : (shiftTopP x₀ (topP x)).2 =
            (((lowQ x + q * j : ℕ) : ZMod (q ^ 2)),
              ((lowR x + r * topR x : ℕ) : ZMod (r ^ 2))) := haddr₀
        unfold topQ
        rw [congrArg Prod.fst h2, val_mkCoord (lowQ_lt hq.pos x) hj,
          Nat.add_mul_div_left _ _ hq.pos,
          Nat.div_eq_of_lt (lowQ_lt hq.pos x), zero_add]
        exact (topQ_shiftTopQ hq.pos x hj).symm
      · show lowR (shiftTopP x₀ (topP x)) = lowR (shiftTopQ x j)
        have h2 : (shiftTopP x₀ (topP x)).2 =
            (((lowQ x + q * j : ℕ) : ZMod (q ^ 2)),
              ((lowR x + r * topR x : ℕ) : ZMod (r ^ 2))) := haddr₀
        unfold lowR
        rw [congrArg Prod.snd h2,
          val_mkCoord (lowR_lt hr.pos x) (topR_lt hr.pos x),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lowR_lt hr.pos x)]
        rfl
      · show topR (shiftTopP x₀ (topP x)) = topR (shiftTopQ x j)
        have h2 : (shiftTopP x₀ (topP x)).2 =
            (((lowQ x + q * j : ℕ) : ZMod (q ^ 2)),
              ((lowR x + r * topR x : ℕ) : ZMod (r ^ 2))) := haddr₀
        unfold topR
        rw [congrArg Prod.snd h2,
          val_mkCoord (lowR_lt hr.pos x) (topR_lt hr.pos x),
          Nat.add_mul_div_left _ _ hr.pos,
          Nat.div_eq_of_lt (lowR_lt hr.pos x), zero_add]
        rfl
    rwa [heq] at hmem
  · obtain ⟨j₀, hj₀, hxj₀⟩ := mem_image.mp hxℓ
    rw [mem_range] at hj₀
    have heq : shiftTopQ x j = shiftTopQ z j := by
      apply eq_of_low_top
      · show lowP x = lowP z
        rw [← hxj₀]
        rfl
      · show topP x = topP z
        rw [← hxj₀]
        rfl
      · show lowQ (shiftTopQ x j) = lowQ (shiftTopQ z j)
        rw [lowQ_shiftTopQ hq.pos x hj, lowQ_shiftTopQ hq.pos z hj,
          ← hxj₀, lowQ_shiftTopQ hq.pos z hj₀]
      · show topQ (shiftTopQ x j) = topQ (shiftTopQ z j)
        rw [topQ_shiftTopQ hq.pos x hj, topQ_shiftTopQ hq.pos z hj]
      · show lowR x = lowR z
        rw [← hxj₀]
        rfl
      · show topR x = topR z
        rw [← hxj₀]
        rfl
    rw [heq]
    exact hℓsub (mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩)

/-! ## 5. WedgeAnchor215 缩到加性供给 + 周期出口 -/

/-- **最小卡点（215 §3 前半，未证）**：交叉型 + 交叉锚比较
⇒ 对岸单位指示 bin 加性。缺失式：分数循环矩零消去 +
相对 Galois 分离低位 bin（4B 已证锚矩零
`foldMoment_eq_zero_of_unit_anchor` 为其输入）。 -/
def UnitAdditiveSupply215 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c)) →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c)) →
      PureTopP X → PureTopP Y → PureTopQ X → PureTopR Y →
      ¬ PureTopR X → ¬ PureTopQ Y →
      (CrossAnchor X → UnitBinAdditive215 Y) ∧
        (CrossAnchor Y → UnitBinAdditive215 X)

/-- **最小卡点（215 §3/§6 整顶周期出口，未证）**：交叉型 +
整顶 `Q/R` 周期 ⇒ 两岸铺砌（奇轴 207 canonical 公共补集 /
二元轴 216 §3 小包）。 -/
def PeriodWedgeExit215 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c)) →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c)) →
      PureTopP X → PureTopP Y → PureTopQ X → PureTopR Y →
      ¬ PureTopR X → ¬ PureTopQ Y →
      (PeriodQ X ∨ PeriodR Y) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- **缩减蕴含（215 楔锚支）**：`UnitAdditiveSupply215 ∧
PeriodWedgeExit215 ⇒ WedgeAnchor215`。交叉锚经单位指示
加性真证整顶周期（本文件 §4），再走周期出口。 -/
theorem wedgeAnchor215_of_supplies (hadd : UnitAdditiveSupply215)
    (hexit : PeriodWedgeExit215) : WedgeAnchor215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hdisj
  have hexit' := hexit hp hq hr hpq hpr hqr hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY
  rcases hdisj with hper | hper | hcross | hcross
  · exact hexit' (Or.inl hper)
  · exact hexit' (Or.inr hper)
  · obtain ⟨haddY, -⟩ := hadd hp hq hr hpq hpr hqr hs hLUx hLUy
      hPX hPY hQX hRY hnRX hnQY
    exact hexit' (Or.inr
      (periodR_of_unitBinAdditive hp hq hr hLUy hnQY (haddY hcross)))
  · obtain ⟨-, haddX⟩ := hadd hp hq hr hpq hpr hqr hs hLUx hLUy
      hPX hPY hQX hRY hnRX hnQY
    exact hexit' (Or.inl
      (periodQ_of_unitBinAdditive hp hq hr hLUx hnRX (haddX hcross)))

/-! ## 6. 216 §2：开关排除分解 -/

/-- **最小卡点（216 §2 平面二分，未证）**：开关型中非
`P/R` 线并的 `X` 立方必为字面开关立方（`V` 真非空）。 -/
def SwitchDichotomy216 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → q = 2 →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      PureTopP X → PureTopP Y → PureTopR X → ¬ PureTopQ X →
      PureTopQ Y → ¬ PureTopR Y →
      (∃ a < p, ∃ b < q, ∃ c < r, ¬ LineUnionPR (cube X a b c)) →
      ∃ a < p, ∃ b < q, ∃ c < r, ∃ U : Finset (Fin p),
        ∃ V : Finset (Fin r), V.Nonempty ∧ V ≠ Finset.univ ∧
          (cube X a b c = switchSetQ a b c U V ∨
            cube X a b c = switchSetQ a b c Uᶜ Vᶜ)

/-- **最小卡点（216 §2 bin 分离，未证）**：开关型中字面开关
立方的 bin 矩被对岸单位图比较迫使为零（纸稿：比较 `B` 单位
图实现每 `B` 顶差与满 `C²`，相对分离 bin 后合并权重
`C` 顶周期，与开关权重 `k/p ≠ (p-k)/p` 矛盾）。 -/
def SwitchBinSeparation216 : Prop :=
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
        binMoment X a b c 1 1 = 0

/-- **缩减蕴含（216 开关）**：`SwitchDichotomy216 ∧
SwitchBinSeparation216 ⇒ SwitchCore216`，与 4B 已证开关
bin 矩非零矛盾。 -/
theorem switchCore216_of_dichotomy_separation
    (hdich : SwitchDichotomy216) (hsep : SwitchBinSeparation216) :
    SwitchCore216 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr hq2 X Y hs hfmX hfmY
    hfpX hfpY hPX hPY hRX hnQX hQY hnRY hex
  obtain ⟨a, ha, b, hb, c, hc, U, V, hV, hV', hcube⟩ :=
    hdich hp hq hr hpq hpr hqr hq2 hs hfmX hfmY hfpX hfpY
      hPX hPY hRX hnQX hQY hnRY hex
  have hzero := hsep hp hq hr hpq hpr hqr hq2 hs hfmX hfmY
    hfpX hfpY hPX hPY hRX hnQX hQY hnRY a ha b hb c hc U V hV hV' hcube
  exact absurd hzero
    (binMoment_switchCube_ne_zero ha hb hc hq2 hr hV hV' hcube
      hr.not_dvd_one)


/-! ## 7. 真调用例（含 2）与验收 -/

/-- 例一（含 2）：`Sq 2 3 5` 图册形集合
`{(u,0,δ) 低位, (i,j,0) 顶位}`。 -/
def exAtlasX235 : Finset (Sq 2 3 5) :=
  (range 2 ×ˢ range 2 ×ˢ range 5 ×ˢ range 3).image fun w =>
    mkTop (p := 2) (q := 3) (r := 5) w.1 0 w.2.2.1 w.2.1 w.2.2.2 0

theorem exAtlasX235_atlas : AtlasX215 exAtlasX235 := by
  classical
  intro u hu i hi δ hδ
  refine ⟨0, by norm_num, ?_, ?_⟩
  · intro x hx _ _ _
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    simp only [mem_product, mem_range] at hw
    exact lowQ_mkTop (by norm_num) hw.2.2.2 _ _ _ _
  · intro j hj
    refine ⟨mkTop (p := 2) (q := 3) (r := 5) u 0 δ i j 0, ?_, ?_⟩
    · refine ⟨mem_image.mpr ⟨(u, i, δ, j), ?_, rfl⟩,
        lowP_mkTop hu hi _ _ _ _, topP_mkTop hu hi _ _ _ _,
        lowR_mkTop hδ (by norm_num) _ _ _ _,
        topQ_mkTop (by norm_num) hj _ _ _ _,
        lowQ_mkTop (by norm_num) hj _ _ _ _⟩
      simp only [mem_product, mem_range]
      exact ⟨hu, hi, hδ, hj⟩
    · intro x hx
      obtain ⟨hxmem, hlowP, htopP, hlowR, htopQ, hlowQ⟩ := hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hxmem
      simp only [mem_product, mem_range] at hw
      apply eq_of_low_top
      · rw [lowP_mkTop hw.1 hw.2.1 _ _ _ _, lowP_mkTop hu hi _ _ _ _]
        rwa [lowP_mkTop hw.1 hw.2.1 _ _ _ _] at hlowP
      · rw [topP_mkTop hw.1 hw.2.1 _ _ _ _, topP_mkTop hu hi _ _ _ _]
        rwa [topP_mkTop hw.1 hw.2.1 _ _ _ _] at htopP
      · rw [lowQ_mkTop (by norm_num) hw.2.2.2 _ _ _ _,
          lowQ_mkTop (by norm_num) hj _ _ _ _]
      · rw [topQ_mkTop (by norm_num) hw.2.2.2 _ _ _ _,
          topQ_mkTop (by norm_num) hj _ _ _ _]
        rwa [topQ_mkTop (by norm_num) hw.2.2.2 _ _ _ _] at htopQ
      · rw [lowR_mkTop hw.2.2.1 (by norm_num) _ _ _ _,
          lowR_mkTop hδ (by norm_num) _ _ _ _]
        rwa [lowR_mkTop hw.2.2.1 (by norm_num) _ _ _ _] at hlowR
      · rw [topR_mkTop hw.2.2.1 (by norm_num) _ _ _ _,
          topR_mkTop hδ (by norm_num) _ _ _ _]

theorem exAtlasX235_card : exAtlasX235.card = 2 ^ 2 * 3 * 5 := by
  classical
  unfold exAtlasX235
  rw [card_image_of_injOn]
  · simp [card_product, card_range]
  · intro w hw w' hw' h
    simp only [mem_coe, mem_product, mem_range] at hw hw'
    have h1 : w.1 = w'.1 := by
      have := congrArg lowP h
      rwa [lowP_mkTop hw.1 hw.2.1 _ _ _ _,
        lowP_mkTop hw'.1 hw'.2.1 _ _ _ _] at this
    have h2 : w.2.1 = w'.2.1 := by
      have := congrArg topP h
      rwa [topP_mkTop hw.1 hw.2.1 _ _ _ _,
        topP_mkTop hw'.1 hw'.2.1 _ _ _ _] at this
    have h3 : w.2.2.1 = w'.2.2.1 := by
      have := congrArg lowR h
      rwa [lowR_mkTop hw.2.2.1 (by norm_num) _ _ _ _,
        lowR_mkTop hw'.2.2.1 (by norm_num) _ _ _ _] at this
    have h4 : w.2.2.2 = w'.2.2.2 := by
      have := congrArg topQ h
      rwa [topQ_mkTop (by norm_num) hw.2.2.2 _ _ _ _,
        topQ_mkTop (by norm_num) hw'.2.2.2 _ _ _ _] at this
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-- 例一真调用（含 2）：图册打包给出 `exAtlasX235` 铺砌。 -/
theorem example_atlas_tiles_235 :
    SquareMissing.TilesG exAtlasX235 :=
  tilesG_of_atlasX (by norm_num) (by norm_num) (by norm_num)
    exAtlasX235_card exAtlasX235_atlas

/-- 例二（含 2）：`Sq 2 3 5` 全集单位指示 bin 加性
（每地址皆单位权重）。 -/
theorem example_unitBinAdditive_univ_235 :
    UnitBinAdditive215 (Finset.univ : Finset (Sq 2 3 5)) := by
  intro s hs b hb c hc
  refine ⟨fun _ => 1, fun _ => 0, ?_⟩
  intro j hj t ht
  have hw : foldWeight (Finset.univ : Finset (Sq 2 3 5)) s
      (((b + 3 * j : ℕ) : ZMod (3 ^ 2)),
        ((c + 5 * t : ℕ) : ZMod (5 ^ 2))) = 1 := by
    have h := (foldWeight_eq_one_iff_line (p := 2) (q := 3) (r := 5)
      (by norm_num)
      (x₀ := mkTop (p := 2) (q := 3) (r := 5) s b c 0 j t)
      (mem_univ _)).mpr (fun i _ => mem_univ _)
    rw [lowP_mkTop hs (by norm_num) _ _ _ _] at h
    exact h
  rw [unitInd_eq_one_of_foldWeight_eq_one hw]
  norm_num

#check @tilesG_of_atlasX
#check @tilesG_of_atlasY
#check @capR_eq_one_of_lowQ_unary
#check @capQ_eq_one_of_lowR_unary
#check @not_lowR_unary_of_mass
#check @not_lowQ_unary_of_mass
#check @wedgeCore215_of_atlasSupply
#check @periodR_of_unitBinAdditive
#check @periodQ_of_unitBinAdditive
#check @wedgeAnchor215_of_supplies
#check @switchCore216_of_dichotomy_separation
#check @example_atlas_tiles_235
#check @example_unitBinAdditive_univ_235
#print axioms tilesG_of_atlasX
#print axioms tilesG_of_atlasY
#print axioms capR_eq_one_of_lowQ_unary
#print axioms capQ_eq_one_of_lowR_unary
#print axioms not_lowR_unary_of_mass
#print axioms not_lowQ_unary_of_mass
#print axioms wedgeCore215_of_atlasSupply
#print axioms periodR_of_unitBinAdditive
#print axioms periodQ_of_unitBinAdditive
#print axioms wedgeAnchor215_of_supplies
#print axioms switchCore216_of_dichotomy_separation
#print axioms example_atlas_tiles_235
#print axioms example_unitBinAdditive_univ_235

end PaqBRC.SquareBatch5A
