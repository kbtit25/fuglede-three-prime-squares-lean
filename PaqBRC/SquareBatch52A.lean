module

public import PaqBRC.SquareBatch13C

@[expose] public section

/-!
# 三平方 batch52 项 52M1：共用补集残余两族的精确归约与无条件子情形

派单：batch52（对方 commit `f600354`）52M1。基线 batch51
`a415bd1`，对照表 `coordination/BATCH51_NOTE222_MAP.md` §2/§3/§6：
周期出口共用补集三处共同消费（`PeriodExit216`、215 锚支
`PeriodWedgeExit215`、§3 `periodCarry`），Uyar Theorem C 路由
（`SquareBatch13B`）覆盖范围外恰剩两族：

* (i) 周期轴 `p` 奇、另两轴 `{q,r} = {2,3}`：商固定岸在
  `Red 2 3 p` / `Red 3 2 p`（`p` 异于 2,3 的奇素数），
  即 note-207 canonical 供给 `OddSingletonCanonicalSupply'`
  在该族的实例（note-207 本体：`C_(2²)×C_(3²)×C_p`，奇单点轴
  `p`、水平指数 ≤ 2，canonical 共用补集 + 互反纯表）。
* (ii) 周期轴 `2` 且 `max(q,r) ≤ 2*min(q,r)`（`q,r` 不同奇
  素数）：`SquareBatch4C.BinaryCommonComplementSupply' q r`
  在该族的实例，即 note-216 §3 二元整周期小包审计的公共性
  结论（逐对铺砌不够，同一补集须服务一切低位片重置像）。

## 结论先行（诚实登记）

**两族均未无条件闭合。** 本文件真证的是精确归约 + 无条件
子情形 + 路由失效式，不冒充本体已证：

1. **精确等价（主定理）**：在已证小包 v2 普通端点
   （`SquareBatch13A.smallPackV2Ordinary_proved`，Hexagon
   2612.00680v2 的 `Red a b c` 双岸普通铺砌）之下，
   两族供给分别**等价于** FKMS Lemma 3.6
   （`SquareBatch12B.CommonSpectrumComplement`，有限同谱族
   共同补集）在该族环境上的受限实例
   （`familyOdd23Supply_iff_fkmsOdd23`、
   `familyBinaryCloseSupply_iff_fkmsBinaryClose`）。
   即残余不多不少恰是受限 FKMS 本体：既不能用逐对普通
   铺砌（小包已给，见 §4 登记定理）代替共用，也不需要
   通用 FKMS 的全部强度。等价的两个方向都真证：供给 ⇒
   受限 FKMS 不用小包；受限 FKMS ⇒ 供给用小包给固定岸
   铺砌（固定岸无伙伴时真空）。
2. **Uyar 路由失效式（实际失败式）**：两族上
   `SquareBatch13B.exists_common_complement_uyar_routed`
   的路由条件无解（`no_uyar_route_odd23`：`P=3,Q=2` 需
   `4 < 3`；`P=2` 非奇。`no_uyar_route_binaryClose`：
   需 `2*min(q,r) < max(q,r)`，与族条件恰相反）。故已有
   Uyar C 签名在本两族无可复用实例，不是接口没接上。
3. **无条件子情形**（固定岸层面，真共用补集）：基数 1
   （补集 `univ`）、满基数（补集 `{0}`）、子群陪集固定岸
   （补集为消去子群 `annFin H`，13C）。三者对两族都成立，
   且补集只依赖固定岸、服务一切伙伴——是真共用，不是
   各自铺砌。
4. **消费接线（条件于受限 FKMS）**：两族供给 ⇒
   `CommonComplement122` 相应实例 ⇒ 整周期谱对双岸铺砌
   （`tiles_both_of_periodP_odd23_of_fkms`、
   `tiles_both_of_periodP_binaryClose_of_fkms`，经 4C
   `tiles_both_of_periodP_common`）。受限 FKMS 一旦证出，
   三处消费（PeriodExit216 / WedgeAnchor215 /
   periodCarry 的该族实例）同时解锁；在此之前顶层正向
   仍吃供给，不标过 Lean。

## 最小卡点（两族共同）

FKMS Lemma 3.6 在 `Red 2 3 p`、`Red 3 2 p`（`p` 奇素数
≠ 3）与 `Red q r 2`（`max(q,r) ≤ 2*min(q,r)`）上的实例：
固定谱 `S` 铺砌、有限族每员与 `S` 成真谱对 ⇒ 一个补集
铺砌全族。纸稿对应：族 (i) note-207 canonical 本体
（结构定理 _202 + 互反纯表，Lean 侧收缩为
`CanonicalFamilySupply` + 纯标记互反，见 3C
`oddSupply'_of_canonicalFamily`，两件均未证）；族 (ii)
note-216 §3 估值分流审计（奇估值缺失/为二、`n = 2qr/qr`
特殊分流，含继承的无纯顶 q/r 比较——该继承标记在一般
`BinaryCommonComplementSupply'` 签名里不存在，签名比
216 §3 的实际消费场景更强，这正是它不能由 216 §3 原样
形式化直接得到的原因之一）。note-215 §6 的 canonical
共用补集是交叉楔分支内的实际图册结论，不给一般固定岸
供给。真实整周期低图/继承标记不足以分族闭合一般供给，
故按派单交已证归约 + 最小卡点，不弱化命题、不加新素数/
大小限制、不把 Coverage45 塞进顶层。

## 依赖方向

通用核心（§1：三轴群 `ZMod m × ZMod n × ZMod k` 上有限族
共同补集 ⟺ 全体伙伴共同补集、铺砌 ⇒ 非空）不依赖平方
应用；平方应用（§2–§6）消费核心 + 12B/13C/4C/3C
已证签名。Terra A 独占的 S3 unitless、
`AtlasCrossPeriodRow11`、S4 folded reciprocal/switch
未触碰、无重复模块；接口相接处仅登记消费签名
（`CommonComplement122` 实例形）。
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.tacticAnalysis.introMerge false

namespace PaqBRC.SquareBatch52A

open Finset
open PaqBRC.SquareMissing

/-! ## 1. 通用核心：有限族共同补集 ⟺ 全体伙伴共同补集

三轴环境 `ZMod m × ZMod n × ZMod k`（`Red a b c` 即
`m = a², n = b², k = c`）。核心只用伙伴全体可有限指标化
（`Finset` 的子类型在有限群上是 `Fintype`）与铺砌定义，
不涉及素数、平方指数或任何供给 Prop。 -/

variable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]

/-- 铺砌的集合非空：`0` 的唯一表示给出一个元素。
（FKMS 形状里 `TilesG S` 蕴含固定谱非空，供给签名需要。） -/
theorem nonempty_of_tilesG {S : Finset (ZMod m × ZMod n × ZMod k)}
    (hS : TilesG S) : S.Nonempty := by
  obtain ⟨C, hC⟩ := hS
  obtain ⟨⟨⟨s, hs⟩, -⟩, -, -⟩ := hC 0
  exact ⟨s, hs⟩

/-- **核心（有限族 ⇒ 全体伙伴）**：固定谱 `S` 本身铺砌，
且每个有限同谱族有共同补集（FKMS 形状），则同一补集
（对伙伴全体指标化取之）服务一切与 `S` 成真谱对的伙伴。
补集只依赖 `S`，不同切片/伙伴共用同一实际补集。 -/
theorem exists_common_of_finite_family
    {S : Finset (ZMod m × ZMod n × ZMod k)}
    (hfkms : ∀ {ι : Type} [Fintype ι],
      ∀ Z : ι → Finset (ZMod m × ZMod n × ZMod k),
        (∀ i, IsSpectralPair S (Z i)) → TilesG S →
        ∃ C' : Set (ZMod m × ZMod n × ZMod k),
          ∀ i, TilesWith (Z i) C')
    (htiles : TilesG S) :
    ∃ C' : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y' : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair S Y' → TilesWith Y' C' := by
  classical
  obtain ⟨C', hC'⟩ := hfkms
    (fun Y' : {Y' : Finset (ZMod m × ZMod n × ZMod k) //
      IsSpectralPair S Y'} => Y'.val)
    (fun Y' => Y'.property) htiles
  exact ⟨C', fun Y' hs => hC' ⟨Y', hs⟩⟩

/-- **核心（全体伙伴 ⇒ 有限族）**：全体伙伴共同补集直接
限制到任一有限同谱族；不需要 `TilesG S` 以外的任何输入，
事实上连它也不需要（保留签名与 FKMS 形状逐字对齐）。 -/
theorem finite_family_of_exists_common
    {S : Finset (ZMod m × ZMod n × ZMod k)}
    (hcommon : ∃ C' : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y' : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair S Y' → TilesWith Y' C')
    {ι : Type} [Fintype ι]
    (Z : ι → Finset (ZMod m × ZMod n × ZMod k))
    (hs : ∀ i, IsSpectralPair S (Z i)) (_htiles : TilesG S) :
    ∃ C' : Set (ZMod m × ZMod n × ZMod k),
      ∀ i, TilesWith (Z i) C' := by
  obtain ⟨C', hC'⟩ := hcommon
  exact ⟨C', fun i => hC' (Z i) (hs i)⟩

/-! ## 2. 两族供给与受限 FKMS 的精确签名

供给签名逐字复用既有定义（3C `OddSingletonCanonicalSupply'`、
4C `BinaryCommonComplementSupply'`），只加族条件量化；
受限 FKMS 是 12B `CommonSpectrumComplement` 的形状限制到
该族环境（固定谱铺砌 + 有限同谱族 ⇒ 共同补集）。 -/

/-- **族 (i) 供给**：周期轴 `p` 奇、另两轴 `{2,3}`。
`Red 2 3 p` 与 `Red 3 2 p` 两序位都登记（周期商固定岸
经 `rot122` 落在 `Red q r p`，`{q,r} = {2,3}` 两序都出现）。 -/
def FamilyOdd23Supply : Prop :=
  ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
    SquareBatch3C.OddSingletonCanonicalSupply' 2 3 p ∧
    SquareBatch3C.OddSingletonCanonicalSupply' 3 2 p

/-- **族 (i) 受限 FKMS**：Lemma 3.6 形状限制到
`Red 2 3 p` / `Red 3 2 p`（`p` 异于 2,3 的素数）。 -/
def FKMSOdd23 : Prop :=
  ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
    (∀ {ι : Type} [Fintype ι]
      (S : Finset (Red 2 3 p)) (Z : ι → Finset (Red 2 3 p)),
      (∀ i, IsSpectralPair S (Z i)) → TilesG S →
      ∃ C' : Set (Red 2 3 p), ∀ i, TilesWith (Z i) C') ∧
    (∀ {ι : Type} [Fintype ι]
      (S : Finset (Red 3 2 p)) (Z : ι → Finset (Red 3 2 p)),
      (∀ i, IsSpectralPair S (Z i)) → TilesG S →
      ∃ C' : Set (Red 3 2 p), ∀ i, TilesWith (Z i) C')

/-- **族 (ii) 供给**：周期轴 `2`、`q r` 不同奇素数且
`max(q,r) ≤ 2*min(q,r)` 时的二元公共补集供给。 -/
def FamilyBinaryCloseSupply : Prop :=
  ∀ q r : ℕ, [NeZero q] → [NeZero r] →
    q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    max q r ≤ 2 * min q r →
    SquareBatch4C.BinaryCommonComplementSupply' q r

/-- **族 (ii) 受限 FKMS**：Lemma 3.6 形状限制到
`Red q r 2`（`max(q,r) ≤ 2*min(q,r)`）。 -/
def FKMSBinaryClose : Prop :=
  ∀ q r : ℕ, [NeZero q] → [NeZero r] →
    q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    max q r ≤ 2 * min q r →
    ∀ {ι : Type} [Fintype ι]
      (S : Finset (Red q r 2)) (Z : ι → Finset (Red q r 2)),
      (∀ i, IsSpectralPair S (Z i)) → TilesG S →
      ∃ C' : Set (Red q r 2), ∀ i, TilesWith (Z i) C'

/-! ## 3. 主定理：两族供给 ⟺ 受限 FKMS（小包为显式参数，已证于 13A）

正向（供给 ⇒ 受限 FKMS）只用核心 §1 与铺砌 ⇒ 非空；
反向用已证小包给固定岸普通铺砌（有伙伴时），无伙伴时
真空。普通铺砌在此只作 FKMS 的 `TilesG S` 输入，
共用性全部来自受限 FKMS——这正是「不能用各自铺砌代替
共用」的精确分界。 -/

/-- **族 (i) 精确等价**（note-207 canonical 该族实例
⟺ 受限 FKMS）。 -/
theorem familyOdd23Supply_iff_fkmsOdd23
    (hpack : SquareBatch12B.SmallPackV2Ordinary) :
    FamilyOdd23Supply ↔ FKMSOdd23 := by
  constructor
  · intro hsup p _ hp hp2 hp3
    haveI : NeZero p := ⟨hp.pos.ne'⟩
    obtain ⟨h23, h32⟩ := hsup p hp hp2 hp3
    constructor
    · intro ι _ S Z hs htiles
      exact finite_family_of_exists_common
        (h23 (by norm_num) (by norm_num) hp hp2 (by norm_num)
          hp2 hp3 S (nonempty_of_tilesG htiles))
        Z hs htiles
    · intro ι _ S Z hs htiles
      exact finite_family_of_exists_common
        (h32 (by norm_num) (by norm_num) hp hp2 (by norm_num)
          hp3 hp2 S (nonempty_of_tilesG htiles))
        Z hs htiles
  · intro hfkms p _ hp hp2 hp3
    haveI : NeZero p := ⟨hp.pos.ne'⟩
    obtain ⟨h23, h32⟩ := hfkms p hp hp2 hp3
    constructor
    · intro _ _ _ _ _ _ _ S hS
      classical
      by_cases hex : ∃ Y₀ : Finset (Red 2 3 p),
          IsSpectralPair S Y₀
      · obtain ⟨Y₀, hY₀⟩ := hex
        have htiles : TilesG S :=
          (hpack (by norm_num) (by norm_num) hp (by norm_num)
            hp2 hp3 S Y₀ hS hY₀).1
        exact exists_common_of_finite_family
          (fun Z hs ht => h23 S Z hs ht) htiles
      · exact ⟨∅, fun Y' hs => absurd ⟨Y', hs⟩ hex⟩
    · intro _ _ _ _ _ _ _ S hS
      classical
      by_cases hex : ∃ Y₀ : Finset (Red 3 2 p),
          IsSpectralPair S Y₀
      · obtain ⟨Y₀, hY₀⟩ := hex
        have htiles : TilesG S :=
          (hpack (by norm_num) (by norm_num) hp (by norm_num)
            hp3 hp2 S Y₀ hS hY₀).1
        exact exists_common_of_finite_family
          (fun Z hs ht => h32 S Z hs ht) htiles
      · exact ⟨∅, fun Y' hs => absurd ⟨Y', hs⟩ hex⟩

/-- **族 (ii) 精确等价**（note-216 §3 公共性该族实例
⟺ 受限 FKMS）。 -/
theorem familyBinaryCloseSupply_iff_fkmsBinaryClose
    (hpack : SquareBatch12B.SmallPackV2Ordinary) :
    FamilyBinaryCloseSupply ↔ FKMSBinaryClose := by
  constructor
  · intro hsup q r _ _ hq hr hq2 hr2 hqr hclose
    intro ι _ S Z hs htiles
    exact finite_family_of_exists_common
      (hsup q r hq hr hq2 hr2 hqr hclose hq hr hq2 hr2 hqr S
        (nonempty_of_tilesG htiles)) Z hs htiles
  · intro hfkms q r _ _ hq hr hq2 hr2 hqr hclose
    intro _ _ _ _ _ S hS
    classical
    by_cases hex : ∃ Y₀ : Finset (Red q r 2),
        IsSpectralPair S Y₀
    · obtain ⟨Y₀, hY₀⟩ := hex
      have htiles : TilesG S :=
        (hpack hq hr
          Nat.prime_two hqr (Ne.symm hq2) (Ne.symm hr2)
          S Y₀ hS hY₀).1
      exact exists_common_of_finite_family
        (fun Z hs ht =>
          hfkms q r hq hr hq2 hr2 hqr hclose S Z hs ht) htiles
    · exact ⟨∅, fun Y' hs => absurd ⟨Y', hs⟩ hex⟩

/-! ## 4. Uyar 路由失效式与普通铺砌登记

已有 Uyar C 签名（13B 路由版）在两族上条件无解，
逐族给出实际失败式；小包给的逐对普通铺砌登记在案，
明确它不含共用性。 -/

/-- **族 (i) Uyar 路由无解**：`Red 2 3 p` / `Red 3 2 p`
（`p` 异于 2,3 的素数）的路由条件
`∃ P Q, {P,Q} = {2,3} ∧ Odd P ∧ (Q=2 → 4 < P) ∧ …`
不成立：`P = 2` 非奇，`P = 3, Q = 2` 需 `4 < 3`。
失败式即 `¬ (4 < 3)` 与 `¬ Odd 2`。 -/
theorem no_uyar_route_odd23 {p : ℕ} (_hp : p.Prime)
    (_hp2 : p ≠ 2) (_hp3 : p ≠ 3) :
    ¬ ∃ P Q : ℕ,
      ((P = 2 ∧ Q = 3) ∨ (P = 3 ∧ Q = 2)) ∧ Odd P ∧
        (Q ≠ 2 → Nat.gcd 2 p * Q < P) ∧ (Q = 2 → 4 < P) := by
  rintro ⟨P, Q, hPQ, hPodd, -, hcond⟩
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hPodd (by decide)
  · exact absurd (hcond rfl) (by norm_num)

/-- **族 (ii) Uyar 路由无解**：`Red q r 2` 且
`max(q,r) ≤ 2*min(q,r)` 时路由条件需
`Nat.gcd 2 2 * min(q,r) = 2*min(q,r) < max(q,r)`，
与族条件恰相反。失败式即该严格不等式不成立。 -/
theorem no_uyar_route_binaryClose {q r : ℕ}
    (hclose : max q r ≤ 2 * min q r) :
    ¬ ∃ P Q : ℕ,
      ((P = q ∧ Q = r) ∨ (P = r ∧ Q = q)) ∧ Odd P ∧
        (Q ≠ 2 → Nat.gcd 2 2 * Q < P) ∧ (Q = 2 → 4 < P) := by
  rintro ⟨P, Q, hPQ, -, hcond, hcond2⟩
  have hgcd : Nat.gcd 2 2 = 2 := rfl
  rcases hPQ with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · -- P = q, Q = r：需 2r < q，但 max(q,r) ≤ 2*min(q,r) ≤ 2r
    by_cases hr2 : Q = 2
    · rw [← hP, ← hQ, hr2] at hclose
      have h := hcond2 hr2
      have hmin : min P 2 ≤ 2 := min_le_right P 2
      have hmax : P ≤ max P 2 := le_max_left P 2
      omega
    · have h := hcond hr2
      rw [hgcd, hP, hQ] at h
      have hmin : min q r ≤ r := min_le_right q r
      have hmax : q ≤ max q r := le_max_left q r
      omega
  · -- P = r, Q = q：需 2q < r，但 max(q,r) ≤ 2*min(q,r) ≤ 2q
    by_cases hq2 : Q = 2
    · rw [← hQ, ← hP, hq2] at hclose
      have h := hcond2 hq2
      have hmin : min 2 P ≤ 2 := min_le_left 2 P
      have hmax : P ≤ max 2 P := le_max_right 2 P
      omega
    · have h := hcond hq2
      rw [hgcd, hP, hQ] at h
      have hmin : min q r ≤ q := min_le_left q r
      have hmax : r ≤ max q r := le_max_right q r
      omega

/-- **普通铺砌登记（族 i）**：小包已给固定岸与每个伙伴
各自普通铺砌；补集可依赖伙伴，**不**含共用性，
不能代替 `FamilyOdd23Supply`。 -/
theorem tilesG_each_odd23
    (hpack : SquareBatch12B.SmallPackV2Ordinary)
    {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S Y' : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (hs : IsSpectralPair S Y') :
    TilesG S ∧ TilesG Y' :=
  hpack (by norm_num) (by norm_num) hp (by norm_num) hp2 hp3
    S Y' hS hs

/-- **普通铺砌登记（族 ii）**：同上，`Red q r 2` 版；
`max(q,r) ≤ 2*min(q,r)` 条件甚至不需要。 -/
theorem tilesG_each_binaryClose
    (hpack : SquareBatch12B.SmallPackV2Ordinary)
    {q r : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {S Y' : Finset (Red q r 2)} (hS : S.Nonempty)
    (hs : IsSpectralPair S Y') :
    TilesG S ∧ TilesG Y' :=
  hpack hq hr Nat.prime_two hqr (Ne.symm hq2) (Ne.symm hr2)
    S Y' hS hs

/-! ## 5. 无条件子情形：基数 1 / 满基数 / 陪集固定岸

三者都给只依赖固定岸的实际补集、服务一切伙伴
（真共用），对两族统一成立；复用 3C 基数定理与
13C 陪集定理，不重证。 -/

/-- 基数 1 固定岸（两族通用形）：补集 `univ`。 -/
theorem exists_common_odd23_of_card_eq_one {p : ℕ} [NeZero p]
    {S : Finset (Red 2 3 p)} (hS : S.card = 1) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y' : Finset (Red 2 3 p), IsSpectralPair S Y' →
        TilesWith Y' C' :=
  SquareBatch3C.exists_common_complement_of_card_eq_one hS

/-- 满基数固定岸（两族通用形）：补集 `{0}`。 -/
theorem exists_common_odd23_of_card_eq_group {p : ℕ} [NeZero p]
    {S : Finset (Red 2 3 p)}
    (hS : S.card = Fintype.card (Red 2 3 p)) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y' : Finset (Red 2 3 p), IsSpectralPair S Y' →
        TilesWith Y' C' :=
  SquareBatch3C.exists_common_complement_of_card_eq_group hS

/-- 基数 1 固定岸（族 ii）：补集 `univ`。 -/
theorem exists_common_binaryClose_of_card_eq_one
    {q r : ℕ} [NeZero q] [NeZero r]
    {S : Finset (Red q r 2)} (hS : S.card = 1) :
    ∃ C' : Set (Red q r 2),
      ∀ Y' : Finset (Red q r 2), IsSpectralPair S Y' →
        TilesWith Y' C' :=
  SquareBatch3C.exists_common_complement_of_card_eq_one hS

/-- 满基数固定岸（族 ii）：补集 `{0}`。 -/
theorem exists_common_binaryClose_of_card_eq_group
    {q r : ℕ} [NeZero q] [NeZero r]
    {S : Finset (Red q r 2)}
    (hS : S.card = Fintype.card (Red q r 2)) :
    ∃ C' : Set (Red q r 2),
      ∀ Y' : Finset (Red q r 2), IsSpectralPair S Y' →
        TilesWith Y' C' :=
  SquareBatch3C.exists_common_complement_of_card_eq_group hS

/-- 陪集固定岸（族 i）：`S` 是子群 `H` 的陪集时，
消去子群 `annFin H` 是只依赖 `S` 的共用补集（13C）。 -/
theorem exists_common_odd23_of_coset {p : ℕ} [NeZero p]
    {H : AddSubgroup (Red 2 3 p)} {s₀ : Red 2 3 p}
    {S : Finset (Red 2 3 p)}
    (hS : ∀ x, x ∈ S ↔ x - s₀ ∈ H) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y' : Finset (Red 2 3 p), IsSpectralPair S Y' →
        TilesWith Y' C' :=
  SquareBatch13C.exists_common_complement_coset hS

/-- 陪集固定岸（族 ii）：同上，`Red q r 2` 版。 -/
theorem exists_common_binaryClose_of_coset
    {q r : ℕ} [NeZero q] [NeZero r]
    {H : AddSubgroup (Red q r 2)} {s₀ : Red q r 2}
    {S : Finset (Red q r 2)}
    (hS : ∀ x, x ∈ S ↔ x - s₀ ∈ H) :
    ∃ C' : Set (Red q r 2),
      ∀ Y' : Finset (Red q r 2), IsSpectralPair S Y' →
        TilesWith Y' C' :=
  SquareBatch13C.exists_common_complement_coset hS

/-! ## 6. 消费接线（条件于受限 FKMS）

受限 FKMS ⇒ 两族供给（§3）⇒ `CommonComplement122`
实例（4C 轴轮换 transport，尺度/物理数位原样：
商岸 `G122 p q r` 与 `Red q r p` 只差坐标轮换）
⇒ 整周期谱对双岸铺砌（4C 核心提回）。这是三处消费
（PeriodExit216 / WedgeAnchor215 / periodCarry）在
本两族的共同入口签名；受限 FKMS 未证前为条件结论。 -/

/-- 族 (i) 消费签名：受限 FKMS ⇒ 商公共补集
`CommonComplement122 p 2 3` 与 `CommonComplement122 p 3 2`。 -/
theorem common122_odd23_of_fkms
    (hpack : SquareBatch12B.SmallPackV2Ordinary)
    (hfkms : FKMSOdd23)
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) :
    SquareBatch4C.CommonComplement122 p 2 3 ∧
    SquareBatch4C.CommonComplement122 p 3 2 := by
  obtain ⟨h23, h32⟩ :=
    (familyOdd23Supply_iff_fkmsOdd23 hpack).mpr hfkms p hp hp2 hp3
  exact ⟨SquareBatch4C.common122_of_oddSupply hp (by norm_num)
      (by norm_num) hp2 hp2 hp3 (by norm_num) h23,
    SquareBatch4C.common122_of_oddSupply hp (by norm_num)
      (by norm_num) hp2 hp3 hp2 (by norm_num) h32⟩

/-- 族 (ii) 消费签名：受限 FKMS ⇒ 商公共补集
`CommonComplement122 2 q r`。 -/
theorem common122_binaryClose_of_fkms
    (hpack : SquareBatch12B.SmallPackV2Ordinary)
    (hfkms : FKMSBinaryClose)
    {q r : ℕ} [NeZero q] [NeZero r] (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hclose : max q r ≤ 2 * min q r) :
    SquareBatch4C.CommonComplement122 2 q r :=
  SquareBatch4C.common122_two_of_binaryCommon hq hr hq2 hr2 hqr
    ((familyBinaryCloseSupply_iff_fkmsBinaryClose hpack).mpr hfkms
      q r hq hr hq2 hr2 hqr hclose)

/-- 族 (i) 整周期出口（条件于受限 FKMS）：`p` 奇、
另两轴 `{2,3}`，整顶 `p` 周期谱对双岸铺砌。
固定小谱为商岸、不同低位片重置像共用同一补集，
经 4C 核心提回原两岸。 -/
theorem tiles_both_of_periodP_odd23_of_fkms
    (hpack : SquareBatch12B.SmallPackV2Ordinary)
    (hfkms : FKMSOdd23)
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3)
    {X Y : Finset (SquareBranches.Sq p 2 3)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hper : SquareBranches.PeriodP X) :
    TilesG X ∧ TilesG Y :=
  SquareBatch4C.tiles_both_of_periodP_common
    (common122_odd23_of_fkms hpack hfkms hp hp2 hp3).1 hp hs hX hper

/-- 族 (ii) 整周期出口（条件于受限 FKMS）：周期轴 `2`、
`max(q,r) ≤ 2*min(q,r)`，整顶二元周期谱对双岸铺砌。 -/
theorem tiles_both_of_periodP_binaryClose_of_fkms
    (hpack : SquareBatch12B.SmallPackV2Ordinary)
    (hfkms : FKMSBinaryClose)
    {q r : ℕ} [NeZero q] [NeZero r] (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hclose : max q r ≤ 2 * min q r)
    {X Y : Finset (SquareBranches.Sq 2 q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hper : SquareBranches.PeriodP X) :
    TilesG X ∧ TilesG Y :=
  SquareBatch4C.tiles_both_of_periodP_common
    (common122_binaryClose_of_fkms hpack hfkms hq hr hq2 hr2 hqr
      hclose) Nat.prime_two hs hX hper

/-! ## 7. 真含 2 正例（真调用主定理与子情形） -/

/-- 例一（族 i，`p = 5`）：单点固定岸在 `Red 2 3 5`
有共用补集，真调用基数 1 子情形。 -/
theorem example_odd23_card_one_235 :
    ∃ C' : Set (Red 2 3 5),
      ∀ Y' : Finset (Red 2 3 5),
        IsSpectralPair {(0, 0, 0)} Y' → TilesWith Y' C' :=
  exists_common_odd23_of_card_eq_one (by simp)

/-- 例二（族 i，`p = 5`）：全群固定岸（陪集，`H = ⊤`）
在 `Red 2 3 5` 有共用补集，真调用陪集子情形。 -/
theorem example_odd23_coset_univ_235 :
    ∃ C' : Set (Red 2 3 5),
      ∀ Y' : Finset (Red 2 3 5),
        IsSpectralPair Finset.univ Y' → TilesWith Y' C' :=
  exists_common_odd23_of_coset (H := ⊤) (s₀ := 0) (by simp)

/-- 例三（族 ii，`(q,r) = (3,5)`，`max = 5 ≤ 2*3`）：
单点固定岸在 `Red 3 5 2` 有共用补集，且 Uyar 路由
在此例确实无解（需 `2*3 < 5`，假）。 -/
theorem example_binaryClose_352 :
    (∃ C' : Set (Red 3 5 2),
      ∀ Y' : Finset (Red 3 5 2),
        IsSpectralPair {(0, 0, 0)} Y' → TilesWith Y' C') ∧
    ¬ ∃ P Q : ℕ,
      ((P = 3 ∧ Q = 5) ∨ (P = 5 ∧ Q = 3)) ∧ Odd P ∧
        (Q ≠ 2 → Nat.gcd 2 2 * Q < P) ∧ (Q = 2 → 4 < P) :=
  ⟨exists_common_binaryClose_of_card_eq_one (by simp),
    no_uyar_route_binaryClose (by norm_num)⟩

/-- 例四（族 i，`p = 5`）：Uyar 路由无解的数值实例，
真调用 `no_uyar_route_odd23`。 -/
theorem example_no_uyar_route_235 :
    ¬ ∃ P Q : ℕ,
      ((P = 2 ∧ Q = 3) ∨ (P = 3 ∧ Q = 2)) ∧ Odd P ∧
        (Q ≠ 2 → Nat.gcd 2 5 * Q < P) ∧ (Q = 2 → 4 < P) :=
  no_uyar_route_odd23 (by norm_num) (by norm_num) (by norm_num)

/-! ## 验收：签名与公理 -/

#check @nonempty_of_tilesG
#check @exists_common_of_finite_family
#check @finite_family_of_exists_common
#check @FamilyOdd23Supply
#check @FKMSOdd23
#check @FamilyBinaryCloseSupply
#check @FKMSBinaryClose
#check @familyOdd23Supply_iff_fkmsOdd23
#check @familyBinaryCloseSupply_iff_fkmsBinaryClose
#check @no_uyar_route_odd23
#check @no_uyar_route_binaryClose
#check @tilesG_each_odd23
#check @tilesG_each_binaryClose
#check @exists_common_odd23_of_card_eq_one
#check @exists_common_binaryClose_of_coset
#check @common122_odd23_of_fkms
#check @common122_binaryClose_of_fkms
#check @tiles_both_of_periodP_odd23_of_fkms
#check @tiles_both_of_periodP_binaryClose_of_fkms
#check @example_odd23_card_one_235
#check @example_binaryClose_352

#print axioms nonempty_of_tilesG
#print axioms exists_common_of_finite_family
#print axioms finite_family_of_exists_common
#print axioms familyOdd23Supply_iff_fkmsOdd23
#print axioms familyBinaryCloseSupply_iff_fkmsBinaryClose
#print axioms no_uyar_route_odd23
#print axioms no_uyar_route_binaryClose
#print axioms tilesG_each_odd23
#print axioms tilesG_each_binaryClose
#print axioms exists_common_odd23_of_coset
#print axioms exists_common_binaryClose_of_coset
#print axioms common122_odd23_of_fkms
#print axioms common122_binaryClose_of_fkms
#print axioms tiles_both_of_periodP_odd23_of_fkms
#print axioms tiles_both_of_periodP_binaryClose_of_fkms
#print axioms example_odd23_card_one_235
#print axioms example_binaryClose_352

end PaqBRC.SquareBatch52A
