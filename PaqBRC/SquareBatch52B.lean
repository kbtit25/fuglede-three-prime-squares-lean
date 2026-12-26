module

public import PaqBRC.SquareBatch16A
public import PaqBRC.SquareBatch13B
public import PaqBRC.SquareBatch4C

@[expose] public section

/-!
# 三平方 batch52M2：§0 缺位分支组装与唯一残支（note-222 §0）

派单：Dot batch52（对方 commit `f600354`，基线 batch51
`a415bd1`）52M2 项；工作表
`coordination/BATCH51_NOTE222_MAP.md` §0/§6(a)。
纸稿：note-222 §0（缺 LOW 标签）、note-207 canonical 共用补集
（拿名签名 `SquareBatch3C.OddSingletonCanonicalSupply'`）；
与 52M1 的对齐涉及 note-215/216 §3 二元公共补集
（`SquareBatch4C.BinaryCommonComplementSupply'`），本文件只给
消耗签名对齐，不复制 52M1 的证明、不碰 Terra A/B 独占块
（§2 S3 unitless / `AtlasCrossPeriodRow11` / S4 folded；
§3 218 本体、219/220/221 核心）。

## 依赖方向

本文件是**平方应用层**：import 已证的平方模块
`SquareBatch3C`（§0 奇分支组装 `tiles_of_odd_canonical'`）、
`SquareBatch4C`（商公共补集 `CommonComplement122` 与二元公共
供给名）、`SquareBatch13B`（Uyar Theorem C 桥接的共用补集
`exists_common_complement_uyar_all_odd` /
`exists_common_complement_uyar_square_two`）、
`SquareBatch16A`（`t = 2` 缺位双岸 `tiles_both_of_missing_two`）。
通用核心（`Selector`、Uyar vendored 闭包等）不 import 本文件；
本文件不新增通用核心，只做命名组装与残支签名登记。

## §0 覆盖分工（缺位轴 `t`，另两轴 `q r`，三素数两两不同）

| 情形 | 已证来源 | 状态 |
|---|---|---|
| `t = 2`（`q r` 奇） | 16A `tiles_both_of_missing_two` | ✅ 无条件（绕开二元端点供给） |
| `t` 奇、`q r` 全奇 | 13B Uyar `all_odd` | ✅ 无条件 |
| `t` 奇、`{q,r}` 含 `2`、另一 `> 4` | 13B Uyar `square_two` | ✅ 无条件 |
| `t` 奇、`{q,r} = {2,3}` | — | ❌ **唯一残支** `Odd23ResidualSupply52` |

注意：`BinarySingletonEndpointSupply'`（`Red q r 2` 逐对端点）
本身未证，16A 是在原群 `Amb q r 2` 层面绕开它；故本组装不经
`ForwardSupplies'` 的 missing 字段（其二元字段仍要求该端点
供给），而是单轴定理 + 轴置换搬运（`rotate` / `swap23`，
与 3C `tiles_of_missing_source'` 同搬运、不同供给来源）。
不使用任何旧门槛供给，也不使用已证伪普遍性的 `Coverage45`
（batch46C 反例）作前提。

## 与 52M1 两族的对齐（同一引理可合并消费，不复制）

52M1 供应周期出口共用补集两族：(i) 周期轴奇、另两轴
`{2,3}`；(ii) 周期轴 `2`、`max(q,r) ≤ 2·min(q,r)`。
本文件把两族与 §0 残支统一登记为同一实际共用补集形状
`SingletonCommonComplement52 u v t`（固定非空岸 `S` ⇒ ∃ 只
依赖 `S` 的 `C'` 铺砌一切真谱伙伴；补集共用、非逐对铺砌）：

* §0 唯一残支 `Odd23ResidualSupply52` 的两个实例
  `SingletonCommonComplement52 2 3 t` / `3 2 t`（`t` 奇素数
  `≠ 3`）**字面上就是** 52M1 第 (i) 族在周期轴 `t` 处的
  消费实例：经 `oddSingletonSupply'23_of_residual52` 给
  note-207 拿名供给（§0 消费），经
  `common122_23_of_residual52` 给商公共补集
  `CommonComplement122 t 2 3` / `t 3 2`（§2 周期出口 /
  §3 `periodCarry` 消费）。52M1 若证得该族，一条引理同时
  核销三处，不需要为 §0 另证一份。
* 52M1 第 (ii) 族登记为 `BinaryCloseResidualSupply52`
  （`SingletonCommonComplement52 q r 2`，`q r` 不同奇素数、
  `max ≤ 2·min`），经 `binaryCommonSupply'_of_closeResidual52`
  / `common122_two_of_closeResidual52` 消费为 216 §3 拿名
  `BinaryCommonComplementSupply'` 与商公共补集。该族**不**
  被 §0 需要：`t = 2` 缺位已由 16A 无条件闭合，且 §0 只需
  逐对结论、公共性是周期切片重置才需要的（216 §3 审计点）。
  两族单点轴不同（奇 `t` vs `2`），互不蕴含、不可互替。

顶层正向仍吃 §2/§3 其余供给与上述残支，**不标三平方正向/
双向过 Lean**。纸稿前提原样：三不同素数（允许 2）、非空、
普通真谱对、缺一低标签；不加新素数/大小限制（`> 4` 等只是
已证 Uyar 路由的覆盖边界登记，不是顶层前提）。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch52B

open Finset
open PaqBRC.SquareMissing

variable {p q r t : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero t]

/-! ## 1. 实际共用补集的统一消耗签名（note-207 拿名对齐） -/

/-- **单点轴实际共用补集（batch52 统一消耗签名）**：
`Red u v t = C_(u²) × C_(v²) × C_t` 中每个非空固定岸 `S`
有只依赖 `S` 的补集 `C'`，铺砌一切与 `S` 成普通真谱对的
伙伴 `Y'`。这是 note-207 canonical（`t` 奇）与 note-216 §3
二元公共补集（`t = 2`）共同的实质内容：同一补集服务一切
伙伴（不同切片/平移），不能用逐对各自铺砌代替。
素数/相异等前提不写进本签名，由消费端按原供给签名核对。 -/
def SingletonCommonComplement52 (u v t : ℕ) [NeZero u] [NeZero v]
    [NeZero t] : Prop :=
  ∀ S : Finset (Red u v t), S.Nonempty →
    ∃ C' : Set (Red u v t),
      ∀ Y' : Finset (Red u v t), IsSpectralPair S Y' →
        TilesWith Y' C'

/-- **§0 唯一残支（精确消耗签名，未证）**：缺位/周期轴 `t`
为异于 `2, 3` 的奇素数、另两轴恰为 `{2, 3}`（两种轴序都
登记，§0 与周期出口的轴序需求不同）时的实际共用补集。
与 52M1 第 (i) 族同一实例，见文件头对齐说明。 -/
def Odd23ResidualSupply52 : Prop :=
  ∀ {t : ℕ} [NeZero t], t.Prime → t ≠ 2 → t ≠ 3 →
    SingletonCommonComplement52 2 3 t ∧
      SingletonCommonComplement52 3 2 t

/-- **52M1 第 (ii) 族的消耗签名（对齐登记，未证、§0 不需）**：
单点轴 `2`、另两轴为不同奇素数且 `max(q,r) ≤ 2·min(q,r)`
时的实际共用补集。仅作与 `BinaryCommonComplementSupply'`
的范围对齐与消费转换，证明归 52M1，本文件不复制。 -/
def BinaryCloseResidualSupply52 : Prop :=
  ∀ {q r : ℕ} [NeZero q] [NeZero r],
    q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    max q r ≤ 2 * min q r →
    SingletonCommonComplement52 q r 2

/-- 统一签名 ⇒ note-207 拿名供给 `OddSingletonCanonicalSupply'`
（供给签名自带素数前提，统一签名直接填充其结论部分）。 -/
theorem oddSingletonSupply'_of_common52
    (h : SingletonCommonComplement52 q r t) :
    SquareBatch3C.OddSingletonCanonicalSupply' q r t :=
  fun _ _ _ _ _ _ _ S hS => h S hS

/-- note-207 拿名供给 + 原前提 ⇒ 统一签名（反向对齐：
两签名在原前提下等价，消费端可任选其一登记）。 -/
theorem common52_of_oddSingletonSupply'
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime) (ht2 : t ≠ 2)
    (hqr : q ≠ r) (htq : t ≠ q) (htr : t ≠ r)
    (h : SquareBatch3C.OddSingletonCanonicalSupply' q r t) :
    SingletonCommonComplement52 q r t :=
  fun S hS => h hq hr ht ht2 hqr htq htr S hS

/-- 统一签名（单点轴 `2`）⇒ 216 §3 拿名二元公共供给
`BinaryCommonComplementSupply'`。 -/
theorem binaryCommonSupply'_of_common52
    (h : SingletonCommonComplement52 q r 2) :
    SquareBatch4C.BinaryCommonComplementSupply' q r :=
  fun _ _ _ _ _ S hS => h S hS

/-- 216 §3 拿名二元公共供给 + 原前提 ⇒ 统一签名。 -/
theorem common52_of_binaryCommonSupply'
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    (h : SquareBatch4C.BinaryCommonComplementSupply' q r) :
    SingletonCommonComplement52 q r 2 :=
  fun S hS => h hq hr hq2 hr2 hqr S hS

/-- 残支 ⇒ note-207 拿名供给的 `{2,3}` 两轴序实例
（§0 奇分支的直接消费形）。 -/
theorem oddSingletonSupply'23_of_residual52
    (hres : Odd23ResidualSupply52)
    (ht : t.Prime) (ht2 : t ≠ 2) (ht3 : t ≠ 3) :
    SquareBatch3C.OddSingletonCanonicalSupply' 2 3 t ∧
      SquareBatch3C.OddSingletonCanonicalSupply' 3 2 t :=
  ⟨oddSingletonSupply'_of_common52 (hres ht ht2 ht3).1,
    oddSingletonSupply'_of_common52 (hres ht ht2 ht3).2⟩

/-- 残支 ⇒ 商公共补集 `{2,3}` 两轴序实例（§2 周期出口 /
§3 `periodCarry` 的直接消费形，经 4C 轴轮换 transport；
与上一条同一残支、同一引理可合并核销）。 -/
theorem common122_23_of_residual52
    (hres : Odd23ResidualSupply52)
    (ht : t.Prime) (ht2 : t ≠ 2) (ht3 : t ≠ 3) :
    SquareBatch4C.CommonComplement122 t 2 3 ∧
      SquareBatch4C.CommonComplement122 t 3 2 :=
  ⟨SquareBatch4C.common122_of_oddSupply ht Nat.prime_two
      (by decide) ht2 ht2 ht3 (by decide)
      (oddSingletonSupply'23_of_residual52 hres ht ht2 ht3).1,
    SquareBatch4C.common122_of_oddSupply ht (by decide)
      Nat.prime_two ht2 ht3 ht2 (by decide)
      (oddSingletonSupply'23_of_residual52 hres ht ht2 ht3).2⟩

/-- 52M1 第 (ii) 族签名 ⇒ 216 §3 拿名二元公共供给
（在该族范围内；范围外 `2·min < max` 已由 13B Uyar
`singleton_two` 路由覆盖，不在此登记）。 -/
theorem binaryCommonSupply'_of_closeResidual52
    (hclose : BinaryCloseResidualSupply52)
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r) (hmax : max q r ≤ 2 * min q r) :
    SquareBatch4C.BinaryCommonComplementSupply' q r :=
  binaryCommonSupply'_of_common52
    (hclose hq hr hq2 hr2 hqr hmax)

/-- 52M1 第 (ii) 族签名 ⇒ 商公共补集 `CommonComplement122 2 q r`
（周期轴 `2` 的 §2/§3 消费形，经 4C transport）。 -/
theorem common122_two_of_closeResidual52
    (hclose : BinaryCloseResidualSupply52)
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r) (hmax : max q r ≤ 2 * min q r) :
    SquareBatch4C.CommonComplement122 2 q r :=
  SquareBatch4C.common122_two_of_binaryCommon hq hr hq2 hr2 hqr
    (binaryCommonSupply'_of_closeResidual52 hclose hq hr hq2 hr2
      hqr hmax)

/-! ## 2. 已证覆盖：残支之外的奇单点轴共用补集（Uyar 路由） -/

/-- 奇素数 `≠ 2, 3` 必 `> 4`（Uyar `square_two` 路由条件
的算术核对；只是覆盖边界，不是新前提）。 -/
theorem four_lt_of_prime_ne_two_three {n : ℕ} (hn : n.Prime)
    (hn2 : n ≠ 2) (hn3 : n ≠ 3) : 4 < n := by
  by_contra h
  push_neg at h
  have hge := hn.two_le
  interval_cases n
  · exact hn2 rfl
  · exact hn3 rfl
  · exact (by decide : ¬ Nat.Prime 4) hn

/-- **残支之外的奇单点轴共用补集（无条件已证）**：
`t` 奇素数、`q r t` 两两不同、且 `¬ ({q,r} = {2,3})` 时
`SingletonCommonComplement52 q r t` 成立。全奇走 13B Uyar
`exists_common_complement_uyar_all_odd`；含 `2` 时另一平方
素数自动 `> 4`（否则即残支），走
`exists_common_complement_uyar_square_two`。 -/
theorem singletonCommon52_of_not_23
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hqr : q ≠ r) (htq : t ≠ q) (htr : t ≠ r) (ht2 : t ≠ 2)
    (hnot : ¬ ((q = 2 ∧ r = 3) ∨ (q = 3 ∧ r = 2))) :
    SingletonCommonComplement52 q r t := by
  intro S hS
  by_cases hq2 : q = 2
  · have hr2 : r ≠ 2 := fun e => hqr (hq2.trans e.symm)
    have hr3 : r ≠ 3 := fun e => hnot (Or.inl ⟨hq2, e⟩)
    exact SquareBatch13B.exists_common_complement_uyar_square_two
      hq hr ht hqr (Ne.symm htq) (Ne.symm htr)
      (Or.inl ⟨hq2, four_lt_of_prime_ne_two_three hr hr2 hr3⟩) hS
  · by_cases hr2 : r = 2
    · have hq3 : q ≠ 3 := fun e => hnot (Or.inr ⟨e, hr2⟩)
      exact SquareBatch13B.exists_common_complement_uyar_square_two
        hq hr ht hqr (Ne.symm htq) (Ne.symm htr)
        (Or.inr ⟨hr2, four_lt_of_prime_ne_two_three hq hq2 hq3⟩) hS
    · exact SquareBatch13B.exists_common_complement_uyar_all_odd
        hq hr ht hqr (Ne.symm htq) (Ne.symm htr) hq2 hr2 ht2 hS

/-- **残支之外的 note-207 拿名供给（无条件已证）**：
供给签名自带素数/相异/奇前提，故只剩残支排除条件。 -/
theorem oddSingletonSupply'52_of_not_23
    (hnot : ¬ ((q = 2 ∧ r = 3) ∨ (q = 3 ∧ r = 2))) :
    SquareBatch3C.OddSingletonCanonicalSupply' q r t := by
  intro hq hr ht ht2 hqr htq htr S hS
  exact singletonCommon52_of_not_23 hq hr ht hqr htq htr ht2
    hnot S hS

/-- **残支 ⇒ 全部奇单点轴 note-207 供给**：`{q,r} = {2,3}`
时取残支对应轴序（此时 `t ≠ 3` 由相异性自动），其余走
已证 Uyar 路由。残支是 §0 奇分支的唯一剩余输入。 -/
theorem oddSingletonSupply'52_of_residual
    (hres : Odd23ResidualSupply52) :
    SquareBatch3C.OddSingletonCanonicalSupply' q r t := by
  intro hq hr ht ht2 hqr htq htr S hS
  by_cases hcase : (q = 2 ∧ r = 3) ∨ (q = 3 ∧ r = 2)
  · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hres ht ht2 (fun e => htr e)).1 S hS
    · exact (hres ht ht2 (fun e => htq e)).2 S hS
  · exact singletonCommon52_of_not_23 hq hr ht hqr htq htr ht2
      hcase S hS

/-! ## 3. §0 单轴组装（原群 `Amb q r t`，含 `t = 2`） -/

/-- **§0 单轴组装（残支之外无条件）**：三不同素数、非空、
普通真谱对、源岸缺一最低标签、且另两轴不是 `{2,3}` 时
原双岸都铺砌。`t = 2` 走 16A（此时 `q r` 自动奇、残支
条件自动成立）；`t` 奇走 3C `tiles_of_odd_canonical'`
（降阶 + 共用补集 + 进位回提/商原像）喂已证供给。 -/
theorem tiles_both_of_missing52_of_not_23
    (ht : t.Prime) (hq : q.Prime) (hr : r.Prime)
    (htq : t ≠ q) (htr : t ≠ r) (hqr : q ≠ r)
    (hnot : ¬ ((q = 2 ∧ r = 3) ∨ (q = 3 ∧ r = 2)))
    {X Y : Finset (Amb q r t)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, low y ≠ b) :
    TilesG X ∧ TilesG Y := by
  by_cases ht2 : t = 2
  · subst ht2
    exact SquareBatch16A.tiles_both_of_missing_two hq hr hqr
      (fun e => htq e.symm) (fun e => htr e.symm) hX hs miss
  · exact SquareBatch3C.tiles_of_odd_canonical' ht hq hr htq htr
      ht2 hqr (oddSingletonSupply'52_of_not_23 hnot) hX hs miss

/-- **§0 单轴组装（只吃唯一残支）**：同上但去掉残支排除
条件，改为显式输入 `Odd23ResidualSupply52`。这是 §0 分支
的完整条件形：除该残支外无任何供给 Prop（无旧门槛、
无 `Coverage45`、无二元端点供给）。 -/
theorem tiles_both_of_missing52_of_residual
    (hres : Odd23ResidualSupply52)
    (ht : t.Prime) (hq : q.Prime) (hr : r.Prime)
    (htq : t ≠ q) (htr : t ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Amb q r t)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, low y ≠ b) :
    TilesG X ∧ TilesG Y := by
  by_cases ht2 : t = 2
  · subst ht2
    exact SquareBatch16A.tiles_both_of_missing_two hq hr hqr
      (fun e => htq e.symm) (fun e => htr e.symm) hX hs miss
  · exact SquareBatch3C.tiles_of_odd_canonical' ht hq hr htq htr
      ht2 hqr (oddSingletonSupply'52_of_residual hres) hX hs miss

/-! ## 4. §0 三轴组装（原群 `Sq p q r`，任一轴缺位） -/

/-- **§0 三轴组装（只吃唯一残支）**：源岸在任一轴缺一最低
标签 ⇒ 原双岸铺砌。缺 `p` 轴经 `rotate`、缺 `q` 轴经
`swap23` 搬运到单轴形（搬运同 3C），缺 `r` 轴直用单轴
定理；供给只剩 `Odd23ResidualSupply52` 一项。 -/
theorem tiles_both_of_missing_any52_of_residual
    (hres : Odd23ResidualSupply52)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (SquareBranches.Sq p q r)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss :
      (∃ a < p, ∀ y ∈ Y, SquareBranches.lowP y ≠ a) ∨
      (∃ b < q, ∀ y ∈ Y, SquareBranches.lowQ y ≠ b) ∨
      (∃ c < r, ∀ y ∈ Y, SquareBranches.lowR y ≠ c)) :
    TilesG X ∧ TilesG Y := by
  rcases miss with ⟨a, ha, hm⟩ | ⟨b, hb, hm⟩ | ⟨c, hc, hm⟩
  · have hs' := SquareBranches.spectralPair_rotate hs
    have miss' : ∃ a' < p,
        ∀ y ∈ Y.image SquareBranches.rotate, low y ≠ a' := by
      refine ⟨a, ha, fun y' hy' => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      exact hm y hy
    obtain ⟨x, hx⟩ := hX
    have hX' : (X.image SquareBranches.rotate).Nonempty :=
      ⟨SquareBranches.rotate x, mem_image.mpr ⟨x, hx, rfl⟩⟩
    have h := tiles_both_of_missing52_of_residual hres hp hq hr
      hpq hpr hqr hX' hs' miss'
    exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h.1,
      SquareBatch2D.tilesG_rotate_iff.mp h.2⟩
  · have hs' := SquareBranches.spectralPair_swap23 hs
    have miss' : ∃ b' < q,
        ∀ y ∈ Y.image SquareBranches.swap23, low y ≠ b' := by
      refine ⟨b, hb, fun y' hy' => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      exact hm y hy
    obtain ⟨x, hx⟩ := hX
    have hX' : (X.image SquareBranches.swap23).Nonempty :=
      ⟨SquareBranches.swap23 x, mem_image.mpr ⟨x, hx, rfl⟩⟩
    have h := tiles_both_of_missing52_of_residual hres hq hp hr
      (Ne.symm hpq) hqr hpr hX' hs' miss'
    exact ⟨SquareBatch2D.tilesG_swap23_iff.mp h.1,
      SquareBatch2D.tilesG_swap23_iff.mp h.2⟩
  · exact tiles_both_of_missing52_of_residual hres hr hp hq
      (Ne.symm hpr) (Ne.symm hqr) hpq hX hs ⟨c, hc, hm⟩

/-- **§0 三轴组装（无条件版）**：三素数不同时含 `2` 与 `3`
（即三元组不是 `{2,3,t}` 形）时，任一轴缺位 ⇒ 原双岸
铺砌，无任何供给输入。含 `{2,3}` 的三元组只剩残支版
上一条。 -/
theorem tiles_both_of_missing_any52_of_not23
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hnot : ¬ ((p = 2 ∨ q = 2 ∨ r = 2) ∧
      (p = 3 ∨ q = 3 ∨ r = 3)))
    {X Y : Finset (SquareBranches.Sq p q r)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss :
      (∃ a < p, ∀ y ∈ Y, SquareBranches.lowP y ≠ a) ∨
      (∃ b < q, ∀ y ∈ Y, SquareBranches.lowQ y ≠ b) ∨
      (∃ c < r, ∀ y ∈ Y, SquareBranches.lowR y ≠ c)) :
    TilesG X ∧ TilesG Y := by
  have hnotP : ¬ ((q = 2 ∧ r = 3) ∨ (q = 3 ∧ r = 2)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hnot ⟨Or.inr (Or.inl h1), Or.inr (Or.inr h2)⟩
    · exact hnot ⟨Or.inr (Or.inr h2), Or.inr (Or.inl h1)⟩
  have hnotQ : ¬ ((p = 2 ∧ r = 3) ∨ (p = 3 ∧ r = 2)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hnot ⟨Or.inl h1, Or.inr (Or.inr h2)⟩
    · exact hnot ⟨Or.inr (Or.inr h2), Or.inl h1⟩
  have hnotR : ¬ ((p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hnot ⟨Or.inl h1, Or.inr (Or.inl h2)⟩
    · exact hnot ⟨Or.inr (Or.inl h2), Or.inl h1⟩
  rcases miss with ⟨a, ha, hm⟩ | ⟨b, hb, hm⟩ | ⟨c, hc, hm⟩
  · have hs' := SquareBranches.spectralPair_rotate hs
    have miss' : ∃ a' < p,
        ∀ y ∈ Y.image SquareBranches.rotate, low y ≠ a' := by
      refine ⟨a, ha, fun y' hy' => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      exact hm y hy
    obtain ⟨x, hx⟩ := hX
    have hX' : (X.image SquareBranches.rotate).Nonempty :=
      ⟨SquareBranches.rotate x, mem_image.mpr ⟨x, hx, rfl⟩⟩
    have h := tiles_both_of_missing52_of_not_23 hp hq hr hpq hpr
      hqr hnotP hX' hs' miss'
    exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h.1,
      SquareBatch2D.tilesG_rotate_iff.mp h.2⟩
  · have hs' := SquareBranches.spectralPair_swap23 hs
    have miss' : ∃ b' < q,
        ∀ y ∈ Y.image SquareBranches.swap23, low y ≠ b' := by
      refine ⟨b, hb, fun y' hy' => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      exact hm y hy
    obtain ⟨x, hx⟩ := hX
    have hX' : (X.image SquareBranches.swap23).Nonempty :=
      ⟨SquareBranches.swap23 x, mem_image.mpr ⟨x, hx, rfl⟩⟩
    have h := tiles_both_of_missing52_of_not_23 hq hp hr
      (Ne.symm hpq) hqr hpr hnotQ hX' hs' miss'
    exact ⟨SquareBatch2D.tilesG_swap23_iff.mp h.1,
      SquareBatch2D.tilesG_swap23_iff.mp h.2⟩
  · exact tiles_both_of_missing52_of_not_23 hr hp hq
      (Ne.symm hpr) (Ne.symm hqr) hpq hnotR hX hs ⟨c, hc, hm⟩

/-! ## 5. 真含 2 正例（经原模型 `Amb`/`Sq` 真调用组装定理） -/

/-- **正例 1（含 2 的平方轴、奇缺位轴）**：原群
`Amb 2 5 3 = C₄ × C₂₅ × C₉` 中子群/商型真谱对
`exampleData` / `exampleSource`（`SquareMissing` 原模型
定义，源岸低标签恒 `0`、缺标签 `1`），经无条件单轴组装
`tiles_both_of_missing52_of_not_23`（内部走 Uyar
`square_two` 共用补集 + 降阶/进位回提）得双岸铺砌。
不是 `decide` 绕过：谱对与缺位由原模型定理
`example_spectral` / `example_miss` 给出，铺砌由组装
定理真调用导出。 -/
theorem example52_contains_two_odd_missing :
    IsSpectralPair (exampleData (q := 2) (r := 5) (t := 3))
        (exampleSource (q := 2) (r := 5) (t := 3)) ∧
      (∃ b < 3, ∀ y ∈ exampleSource (q := 2) (r := 5) (t := 3),
        low y ≠ b) ∧
      TilesG (exampleData (q := 2) (r := 5) (t := 3)) ∧
      TilesG (exampleSource (q := 2) (r := 5) (t := 3)) := by
  have hs := example_spectral (q := 2) (r := 5) (t := 3)
    Nat.prime_three
  have miss := example_miss (q := 2) (r := 5) (t := 3)
    Nat.prime_three
  have hX : (exampleData (q := 2) (r := 5) (t := 3)).Nonempty :=
    ⟨(0, 0, 0), by decide⟩
  have main := tiles_both_of_missing52_of_not_23 (t := 3)
    (q := 2) (r := 5) Nat.prime_three Nat.prime_two (by decide)
    (by decide) (by decide) (by decide) (by decide) hX hs miss
  exact ⟨hs, miss, main.1, main.2⟩

/-- **正例 2（含 2 的缺位轴）**：原群 `Amb 3 5 2` 同型真谱
对，经同一无条件单轴组装（内部 `t = 2` 分支走 16A
`tiles_both_of_missing_two`）得双岸铺砌；与正例 1 同一
组装定理覆盖两条已证分支。 -/
theorem example52_contains_two_binary_missing :
    IsSpectralPair (exampleData (q := 3) (r := 5) (t := 2))
        (exampleSource (q := 3) (r := 5) (t := 2)) ∧
      (∃ b < 2, ∀ y ∈ exampleSource (q := 3) (r := 5) (t := 2),
        low y ≠ b) ∧
      TilesG (exampleData (q := 3) (r := 5) (t := 2)) ∧
      TilesG (exampleSource (q := 3) (r := 5) (t := 2)) := by
  have hs := example_spectral (q := 3) (r := 5) (t := 2)
    Nat.prime_two
  have miss := example_miss (q := 3) (r := 5) (t := 2)
    Nat.prime_two
  have hX : (exampleData (q := 3) (r := 5) (t := 2)).Nonempty :=
    ⟨(0, 0, 0), by decide⟩
  have main := tiles_both_of_missing52_of_not_23 (t := 2)
    (q := 3) (r := 5) Nat.prime_two Nat.prime_three (by decide)
    (by decide) (by decide) (by decide) (by decide) hX hs miss
  exact ⟨hs, miss, main.1, main.2⟩

/-- **正例 3（三轴组装、含 2）**：`(2,5,7)` 原模型谱对看作
`Sq 2 5 7`（含 `2`、不含 `3`，在无条件版范围内），源岸在
`r = 7` 轴缺低标签 `1`（`lowR` 形），经无条件三轴组装
`tiles_both_of_missing_any52_of_not23` 真调用得双岸铺砌。 -/
theorem example52_three_axis_contains_two :
    TilesG (exampleData (q := 2) (r := 5) (t := 7)) ∧
      TilesG (exampleSource (q := 2) (r := 5) (t := 7)) := by
  have hs := example_spectral (q := 2) (r := 5) (t := 7)
    (by decide)
  have miss := example_miss (q := 2) (r := 5) (t := 7)
    (by decide)
  have hX : (exampleData (q := 2) (r := 5) (t := 7)).Nonempty :=
    ⟨(0, 0, 0), by decide⟩
  exact tiles_both_of_missing_any52_of_not23 (p := 2) (q := 5)
    (r := 7) Nat.prime_two (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hX hs
    (Or.inr (Or.inr miss))

/-! ## 6. 签名与公理核查 -/

#check @SingletonCommonComplement52
#check @Odd23ResidualSupply52
#check @BinaryCloseResidualSupply52
#check @oddSingletonSupply'_of_common52
#check @common52_of_oddSingletonSupply'
#check @binaryCommonSupply'_of_common52
#check @common52_of_binaryCommonSupply'
#check @oddSingletonSupply'23_of_residual52
#check @common122_23_of_residual52
#check @binaryCommonSupply'_of_closeResidual52
#check @common122_two_of_closeResidual52
#check @singletonCommon52_of_not_23
#check @oddSingletonSupply'52_of_not_23
#check @oddSingletonSupply'52_of_residual
#check @tiles_both_of_missing52_of_not_23
#check @tiles_both_of_missing52_of_residual
#check @tiles_both_of_missing_any52_of_residual
#check @tiles_both_of_missing_any52_of_not23
#check @example52_contains_two_odd_missing
#check @example52_contains_two_binary_missing
#check @example52_three_axis_contains_two

#print axioms oddSingletonSupply'_of_common52
#print axioms common52_of_oddSingletonSupply'
#print axioms binaryCommonSupply'_of_common52
#print axioms common52_of_binaryCommonSupply'
#print axioms oddSingletonSupply'23_of_residual52
#print axioms common122_23_of_residual52
#print axioms binaryCommonSupply'_of_closeResidual52
#print axioms common122_two_of_closeResidual52
#print axioms singletonCommon52_of_not_23
#print axioms oddSingletonSupply'52_of_not_23
#print axioms oddSingletonSupply'52_of_residual
#print axioms tiles_both_of_missing52_of_not_23
#print axioms tiles_both_of_missing52_of_residual
#print axioms tiles_both_of_missing_any52_of_residual
#print axioms tiles_both_of_missing_any52_of_not23
#print axioms example52_contains_two_odd_missing
#print axioms example52_contains_two_binary_missing
#print axioms example52_three_axis_contains_two

end PaqBRC.SquareBatch52B
