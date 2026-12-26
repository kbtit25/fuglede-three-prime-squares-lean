module

public import PaqBRC.SquareBatch61B1
public import PaqBRC.SquareBatch13B
public import PaqBRC.SquareBatch2D
public import PaqBRC.SquareBatch52A
public import PaqBRC.SquareBatch13A

@[expose] public section

/-!
# 三平方 batch62 项 62B1：AtlasCrossPeriodRow11 奇周期商/共补集路线

派单 batch62 B1（基线 batch61 `31288aa`）。GPT 纸面路线：
周期轴 `t` 奇时不证 atlas 行本身，改走周期商 + 共补集
direct both-tiling receiver，绕开 `AtlasCrossPeriodRow11`
形状；binary-only 周期单独登记，不冒充 atlas 全 done。

## 本批实际结果（Lean 现成供给核查后）

周期商真谱对（2C `spectralPair_quotQ/R_of_periodQ/R`）与
共补集回提（2A `period_fold_tiles`）此前已由 13B
`tiles_period_shortcut_uyar` 组装为整顶 `P` 周期出口，
条件是 Uyar Theorem C 路由界。把 `PeriodQ/PeriodR`
经 rotate/rotate2 搬到 `P` 轴位置后，路由界的算术
在本文件完全算清：

1. **奇周期无条件双铺砌（横向非 `{2,3}`）**：
   `tiles_both_of_periodQ_odd` / `tiles_both_of_periodR_odd`。
   周期轴 `q` 奇 ⇒ `gcd(2,q)=1`，横向两素数 `p,r`
   路由 `P=max, Q=min` 界 `Q<P` 自动（`Q≠2`），
   `Q=2` 时需 `4<P`。故唯一失败恰为横向
   `{p,r}={2,3}`（`uyar_route_odd_iff` 双向刻画，
   不是只证充分）。结论是原两岸 `TilesG X ∧ TilesG Y`，
   不需要 215 图册上下文、不声称 atlas 行。
2. **奇周期 `{2,3}` 横向残余（命名依赖）**：
   `tiles_both_of_periodQ_odd23_of_fkms` 及镜像，
   条件恰为 52A 已登记的受限 `FKMSOdd23`
   （小包 `SmallPackV2Ordinary` 已由 13A 真证，
   本文件真消费）。这是 GPT 纸面「奇缺席删除 +
   两素数共同纯标记表」在 Lean 侧尚未落地的精确
   对应物：4D `exists_common_complement_of_not_dvd`
   已把奇缺席删除真证到 `TwoPrimeCanonicalSupply22`
   输入，该输入与 `FKMSOdd23` 同为未证共补集本体；
   本文件不新造 supply Prop 冒充。
3. **binary-only 周期单独登记**：周期轴 `=2` 时
   `tiles_both_of_periodQ_binary`（横向
   `2*min<max` 时 Uyar 路由仍关）与残余
   `tiles_both_of_periodQ_binaryClose_of_fkms`
   （条件 52A `FKMSBinaryClose`）。奇论证不适用于
   二元轴，atlas 行在 binary-only 支仍未证。
4. **215 路由接回**：`tiles_both_of_atlasPeriod_odd`
   ——`AtlasCrossPeriodRow11` 的 `hPeriod` 析取
   （`PeriodQ∧PeriodR ∨ PeriodQ∧CrossY ∨
   PeriodR∧CrossX`）下，只要有一条奇周期轴且其
   横向非 `{2,3}`，原两岸直接双铺砌，不经 atlas
   行结论；`wedgeAnchor215_oddPeriod` 把
   `WedgeAnchor215` 的奇周期支（非 `{2,3}` 横向）
   真消费关闭，交叉锚支与 binary/`{2,3}` 支原样保留。

## 精确残余（未核销，不冒充）

* `AtlasCrossPeriodRow11` 本体仍未全证；本文件是
  direct both-tiling receiver，不是 atlas 行证明。
* 奇周期横向 `{2,3}`：依赖 `FKMSOdd23`（未证）。
* binary-only 周期横向 `max ≤ 2*min`：依赖
  `FKMSBinaryClose`（未证）；atlas 行该支保留。
* 顶层正反仍条件，不标过 Lean。
-/

namespace PaqBRC.SquareBatch62B1

open Finset PaqBRC.SquareBranches PaqBRC.SquareMissing

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. Uyar 路由算术：奇周期轴的精确刻画 -/

/-- **奇周期轴路由刻画**：周期轴 `t` 奇、横向不同素数
`u v`（均异于 `t`）时，13B 路由条件
`∃ P Q, {P,Q}={u,v} ∧ Odd P ∧ (Q≠2 → gcd(2,t)*Q<P)
∧ (Q=2 → 4<P)` 成立 ⟺ 横向不是 `{2,3}`。
`gcd(2,t)=1` 使 `Q≠2` 支界退化为 `min<max`。 -/
theorem uyar_route_odd_iff {u v t : ℕ}
    (hu : u.Prime) (hv : v.Prime) (ht : t.Prime)
    (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) (ht2 : t ≠ 2) :
    (∃ P Q : ℕ, ((P = u ∧ Q = v) ∨ (P = v ∧ Q = u)) ∧
      Odd P ∧ (Q ≠ 2 → Nat.gcd 2 t * Q < P) ∧
      (Q = 2 → 4 < P)) ↔
    ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) := by
  have hgcd : Nat.gcd 2 t = 1 :=
    (Nat.coprime_primes Nat.prime_two ht).mpr (Ne.symm ht2)
  constructor
  · rintro ⟨P, Q, hPQ, hPodd, h1, h2⟩ hbad
    rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hPodd (by decide)
    · have := h2 rfl; omega
    · have := h2 rfl; omega
    · exact absurd hPodd (by decide)
  · intro hbad
    rcases lt_trichotomy u v with h | h | h
    · -- P = v, Q = u
      refine ⟨v, u, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
      · by_cases hv2 : v = 2
        · have := hu.two_le; omega
        · exact hv.odd_of_ne_two hv2
      · intro _; rw [hgcd, one_mul]; exact h
      · intro hu2
        by_contra hle
        push Not at hle
        have hv3 : v = 3 := by
          have h1 := hv.two_le
          have h4 : v ≠ 4 := by
            intro h; rw [h] at hv; norm_num at hv
          omega
        exact hbad (Or.inl ⟨hu2, hv3⟩)
    · exact absurd h huv
    · refine ⟨u, v, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
      · by_cases hu2 : u = 2
        · have := hv.two_le; omega
        · exact hu.odd_of_ne_two hu2
      · intro _; rw [hgcd, one_mul]; exact h
      · intro hv2
        by_contra hle
        push Not at hle
        have hu3 : u = 3 := by
          have h1 := hu.two_le
          have h4 : u ≠ 4 := by
            intro h; rw [h] at hu; norm_num at hu
          omega
        exact hbad (Or.inr ⟨hu3, hv2⟩)

/-- **二元周期轴路由刻画**：周期轴 `t=2`、横向不同奇
素数 `u v` 时路由成立 ⟺ `2*min(u,v) < max(u,v)`。 -/
theorem uyar_route_binary_iff {u v : ℕ}
    (hu : u.Prime) (hv : v.Prime) (huv : u ≠ v)
    (hu2 : u ≠ 2) (hv2 : v ≠ 2) :
    (∃ P Q : ℕ, ((P = u ∧ Q = v) ∨ (P = v ∧ Q = u)) ∧
      Odd P ∧ (Q ≠ 2 → Nat.gcd 2 2 * Q < P) ∧
      (Q = 2 → 4 < P)) ↔
    2 * min u v < max u v := by
  constructor
  · rintro ⟨P, Q, hPQ, -, h1, -⟩
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := h1 hv2
      simp only [Nat.gcd_self] at h
      omega
    · have h := h1 hu2
      simp only [Nat.gcd_self] at h
      omega
  · intro h
    rcases lt_trichotomy u v with hlt | heq | hgt
    · refine ⟨v, u, Or.inr ⟨rfl, rfl⟩, hv.odd_of_ne_two hv2,
        fun _ => ?_, fun h2 => absurd h2 hu2⟩
      rw [min_eq_left hlt.le, max_eq_right hlt.le] at h
      simpa using h
    · exact absurd heq huv
    · refine ⟨u, v, Or.inl ⟨rfl, rfl⟩, hu.odd_of_ne_two hu2,
        fun _ => ?_, fun h2 => absurd h2 hv2⟩
      rw [min_eq_right hgt.le, max_eq_left hgt.le] at h
      simpa using h

/-! ## 2. 奇周期 direct both-tiling receiver -/

/-- **奇 `PeriodQ` 双铺砌**：`q` 奇、横向 `{p,r}≠{2,3}`
⇒ 原两岸都铺砌。经 rotate 搬到 `P` 轴周期，
13B `tiles_period_shortcut_uyar`（周期商真谱对 +
共补集 + 回提）真消费，再搬回。不经 atlas 行。 -/
theorem tiles_both_of_periodQ_odd (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hq2 : q ≠ 2)
    (hnot23 : ¬ ((p = 2 ∧ r = 3) ∨ (p = 3 ∧ r = 2)))
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : SquareBatch3A.PeriodQ X) :
    TilesG X ∧ TilesG Y := by
  have hroute : ∃ P Q : ℕ,
      ((P = r ∧ Q = p) ∨ (P = p ∧ Q = r)) ∧ Odd P ∧
        (Q ≠ 2 → Nat.gcd 2 q * Q < P) ∧ (Q = 2 → 4 < P) :=
    (uyar_route_odd_iff hr hp hq (Ne.symm hpr) (Ne.symm hqr)
      hpq hq2).mpr (fun h => hnot23 (by tauto))
  obtain ⟨h1, h2⟩ := SquareBatch13B.tiles_period_shortcut_uyar
    hq hr hp hqr (fun h => hpq h.symm) (fun h => hpr h.symm)
    (spectralPair_rotate hs) (hX.image rotate)
    (SquareBatch3A.periodP_image_rotate_iff.mpr hper) hroute
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h1,
    SquareBatch2D.tilesG_rotate_iff.mp h2⟩

/-- **奇 `PeriodR` 双铺砌**（镜像）：`r` 奇、横向
`{p,q}≠{2,3}` ⇒ 原两岸都铺砌。经 rotate2 搬运；
`tilesG` 沿 rotate2 的搬运由 rotate 版迭代
（rotate2 = rotate ∘ rotate 在像上）。 -/
theorem tiles_both_of_periodR_odd (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hr2 : r ≠ 2)
    (hnot23 : ¬ ((p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)))
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : SquareBatch3A.PeriodR X) :
    TilesG X ∧ TilesG Y := by
  -- rotate 一次：PeriodR X 变 PeriodQ (X.image rotate)，
  -- 周期轴变中间轴 r，横向 (q,p)。
  have hperQ : SquareBatch3A.PeriodQ (X.image rotate) :=
    SquareBatch3A.periodQ_image_rotate_iff.mpr hper
  obtain ⟨h1, h2⟩ := tiles_both_of_periodQ_odd hq hr hp hqr
    (Ne.symm hpq) (Ne.symm hpr) hr2
    (fun h => hnot23 (by tauto))
    (spectralPair_rotate hs) (hX.image rotate) hperQ
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h1,
    SquareBatch2D.tilesG_rotate_iff.mp h2⟩


/-! ## 3. 奇周期横向 `{2,3}`：命名残余 `FKMSOdd23` -/

/-- **奇 `PeriodQ` 横向 `{2,3}`（条件于受限 FKMS）**：
52A `tiles_both_of_periodP_odd23_of_fkms` 真消费
（小包由 13A `smallPackV2Ordinary_proved` 真填）。
这是奇路线唯一未无条件关闭的横向情形；
`FKMSOdd23` 未证，不冒充。 -/
theorem tiles_both_of_periodQ_odd23_of_fkms
    (hfkms : SquareBatch52A.FKMSOdd23)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hq2 : q ≠ 2)
    (h23 : (p = 2 ∧ r = 3) ∨ (p = 3 ∧ r = 2))
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : SquareBatch3A.PeriodQ X) :
    TilesG X ∧ TilesG Y := by
  have hq3 : q ≠ 3 := by
    rcases h23 with ⟨hp2, hr3⟩ | ⟨hp3, hr2⟩
    · intro h; exact hqr (by rw [h, hr3])
    · intro h; exact hpq (by rw [hp3, h])
  have hperP : PeriodP (X.image rotate) :=
    SquareBatch3A.periodP_image_rotate_iff.mpr hper
  rcases h23 with ⟨hp2, hr3⟩ | ⟨hp3, hr2⟩
  · -- rotate 后 Sq q 3 2，swap23 到 Sq q 2 3
    subst hp2; subst hr3
    obtain ⟨h1, h2⟩ :=
      SquareBatch52A.tiles_both_of_periodP_odd23_of_fkms
        SquareBatch13A.smallPackV2Ordinary_proved hfkms
        hq hq2 hq3
        (spectralPair_swap23 (spectralPair_rotate hs))
        ((hX.image rotate).image swap23)
        (SquareBatch3A.periodP_image_swap23_iff.mpr hperP)
    exact ⟨SquareBatch2D.tilesG_rotate_iff.mp
        (SquareBatch2D.tilesG_swap23_iff.mp h1),
      SquareBatch2D.tilesG_rotate_iff.mp
        (SquareBatch2D.tilesG_swap23_iff.mp h2)⟩
  · subst hp3; subst hr2
    obtain ⟨h1, h2⟩ :=
      SquareBatch52A.tiles_both_of_periodP_odd23_of_fkms
        SquareBatch13A.smallPackV2Ordinary_proved hfkms
        hq hq2 hq3 (spectralPair_rotate hs)
        (hX.image rotate) hperP
    exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h1,
      SquareBatch2D.tilesG_rotate_iff.mp h2⟩

/-- **奇 `PeriodR` 横向 `{2,3}`（镜像，条件同上）**。 -/
theorem tiles_both_of_periodR_odd23_of_fkms
    (hfkms : SquareBatch52A.FKMSOdd23)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hr2 : r ≠ 2)
    (h23 : (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2))
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : SquareBatch3A.PeriodR X) :
    TilesG X ∧ TilesG Y := by
  obtain ⟨h1, h2⟩ := tiles_both_of_periodQ_odd23_of_fkms hfkms
    hq hr hp hqr (Ne.symm hpq) (Ne.symm hpr) hr2
    (by tauto) (spectralPair_rotate hs) (hX.image rotate)
    (SquareBatch3A.periodQ_image_rotate_iff.mpr hper)
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h1,
    SquareBatch2D.tilesG_rotate_iff.mp h2⟩

/-- **奇周期全覆盖（条件于 `FKMSOdd23`）**：奇
`PeriodQ` 不分横向双铺砌——非 `{2,3}` 无条件（§2），
`{2,3}` 条件于命名残余。两支分开登记。 -/
theorem tiles_both_of_periodQ_odd_of_fkms
    (hfkms : SquareBatch52A.FKMSOdd23)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hq2 : q ≠ 2)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : SquareBatch3A.PeriodQ X) :
    TilesG X ∧ TilesG Y := by
  by_cases h23 : (p = 2 ∧ r = 3) ∨ (p = 3 ∧ r = 2)
  · exact tiles_both_of_periodQ_odd23_of_fkms hfkms hp hq hr
      hpq hpr hqr hq2 h23 hs hX hper
  · exact tiles_both_of_periodQ_odd hp hq hr hpq hpr hqr hq2
      h23 hs hX hper

/-! ## 4. binary-only 周期：单独登记 -/

/-- **二元 `PeriodQ`（横向拉开）双铺砌**：`q=2`、
`2*min(p,r) < max(p,r)` 时 Uyar 路由仍关
（`uyar_route_binary_iff` 精确刻画）。 -/
theorem tiles_both_of_periodQ_binary (hp : p.Prime)
    (hr : r.Prime) (hpq : p ≠ 2) (hpr : p ≠ r) (hqr : 2 ≠ r)
    (hfar : 2 * min p r < max p r)
    {X Y : Finset (Sq p 2 r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : SquareBatch3A.PeriodQ X) :
    TilesG X ∧ TilesG Y := by
  have hr2 : r ≠ 2 := Ne.symm hqr
  have hroute : ∃ P Q : ℕ,
      ((P = r ∧ Q = p) ∨ (P = p ∧ Q = r)) ∧ Odd P ∧
        (Q ≠ 2 → Nat.gcd 2 2 * Q < P) ∧ (Q = 2 → 4 < P) :=
    (uyar_route_binary_iff hr hp (Ne.symm hpr) hr2 hpq).mpr
      (by rwa [min_comm r p, max_comm r p])
  obtain ⟨h1, h2⟩ := SquareBatch13B.tiles_period_shortcut_uyar
    Nat.prime_two hr hp hqr (Ne.symm hpq) (Ne.symm hpr)
    (spectralPair_rotate hs) (hX.image rotate)
    (SquareBatch3A.periodP_image_rotate_iff.mpr hper) hroute
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h1,
    SquareBatch2D.tilesG_rotate_iff.mp h2⟩

/-- **二元 `PeriodQ` 横向接近（条件于 `FKMSBinaryClose`）**：
`q=2`、`max(p,r) ≤ 2*min(p,r)`。52A
`tiles_both_of_periodP_binaryClose_of_fkms` 真消费。
奇论证在此不适用，atlas 行 binary-only 支保留。 -/
theorem tiles_both_of_periodQ_binaryClose_of_fkms
    (hfkms : SquareBatch52A.FKMSBinaryClose)
    (hp : p.Prime) (hr : r.Prime) (hpq : p ≠ 2) (hpr : p ≠ r)
    (hqr : 2 ≠ r) (hclose : max p r ≤ 2 * min p r)
    {X Y : Finset (Sq p 2 r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : SquareBatch3A.PeriodQ X) :
    TilesG X ∧ TilesG Y := by
  have hr2 : r ≠ 2 := Ne.symm hqr
  obtain ⟨h1, h2⟩ :=
    SquareBatch52A.tiles_both_of_periodP_binaryClose_of_fkms
      SquareBatch13A.smallPackV2Ordinary_proved hfkms
      hr hp hr2 hpq (Ne.symm hpr)
      (by rwa [min_comm r p, max_comm r p])
      (spectralPair_rotate hs) (hX.image rotate)
      (SquareBatch3A.periodP_image_rotate_iff.mpr hper)
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h1,
    SquareBatch2D.tilesG_rotate_iff.mp h2⟩

/-! ## 5. 215 路由接回：hPeriod 析取 + 奇周期好支 -/

/-- **215 周期析取 direct receiver**：`AtlasCrossPeriodRow11`
的 `hPeriod` 析取下，奇周期好支（周期轴奇且横向
非 `{2,3}`）与实际出现支匹配时原两岸直接双铺砌，
不经 atlas 行结论。匹配条件精确：
双周期支任一好、单周期交叉支须该周期好。
`PeriodR` 在 `Y` 岸，经谱对对称性消费。 -/
theorem tiles_both_of_atlasPeriod_odd (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hPeriod : (SquareBatch3A.PeriodQ X ∧
        SquareBatch3A.PeriodR Y) ∨
      (SquareBatch3A.PeriodQ X ∧ SquareBatch4B.CrossAnchor Y) ∨
      (SquareBatch3A.PeriodR Y ∧ SquareBatch4B.CrossAnchor X))
    (hgood : ((q ≠ 2 ∧
          ¬ ((p = 2 ∧ r = 3) ∨ (p = 3 ∧ r = 2))) ∧
        (r ≠ 2 ∧ ¬ ((p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)))) ∨
      ((q ≠ 2 ∧ ¬ ((p = 2 ∧ r = 3) ∨ (p = 3 ∧ r = 2))) ∧
        ¬ SquareBatch4B.CrossAnchor X) ∨
      ((r ≠ 2 ∧ ¬ ((p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2))) ∧
        ¬ SquareBatch4B.CrossAnchor Y)) :
    TilesG X ∧ TilesG Y := by
  have hY : Y.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX
  have hQ : SquareBatch3A.PeriodQ X →
      q ≠ 2 → ¬ ((p = 2 ∧ r = 3) ∨ (p = 3 ∧ r = 2)) →
      TilesG X ∧ TilesG Y :=
    fun hper hq2 h23 => tiles_both_of_periodQ_odd hp hq hr
      hpq hpr hqr hq2 h23 hs hX hper
  have hR : SquareBatch3A.PeriodR Y →
      r ≠ 2 → ¬ ((p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)) →
      TilesG X ∧ TilesG Y :=
    fun hper hr2 h23 =>
      (tiles_both_of_periodR_odd hp hq hr hpq hpr hqr hr2 h23
        hs.symm hY hper).symm
  rcases hPeriod with ⟨hperQ, hperR⟩ | ⟨hperQ, hcrossY⟩ | ⟨hperR, hcrossX⟩
  · rcases hgood with ⟨⟨hq2, h23⟩, -⟩ | ⟨⟨hq2, h23⟩, -⟩ |
      ⟨⟨hr2, h23⟩, -⟩
    · exact hQ hperQ hq2 h23
    · exact hQ hperQ hq2 h23
    · exact hR hperR hr2 h23
  · rcases hgood with ⟨⟨hq2, h23⟩, -⟩ | ⟨⟨hq2, h23⟩, -⟩ |
      ⟨-, hncY⟩
    · exact hQ hperQ hq2 h23
    · exact hQ hperQ hq2 h23
    · exact absurd hcrossY hncY
  · rcases hgood with ⟨-, ⟨hr2, h23⟩⟩ | ⟨-, hncX⟩ |
      ⟨⟨hr2, h23⟩, -⟩
    · exact hR hperR hr2 h23
    · exact absurd hcrossX hncX
    · exact hR hperR hr2 h23

/-! ## 6. 真例（含 2） -/

/-- 例一：`(p,q,r)=(2,3,5)` 奇 `PeriodQ`（横向
`{2,5}` 好支）真消费双铺砌。 -/
theorem example_periodQ_odd_235 :
    ∀ X Y : Finset (Sq 2 3 5), IsSpectralPair X Y →
      X.Nonempty → SquareBatch3A.PeriodQ X →
      TilesG X ∧ TilesG Y :=
  fun X Y hs hX hper => tiles_both_of_periodQ_odd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hX hper

/-- 例二：`(p,q,r)=(5,3,2)` 奇 `PeriodQ`（横向
`{5,2}`，`4<5` 好支）真消费。 -/
theorem example_periodQ_odd_532 :
    ∀ X Y : Finset (Sq 5 3 2), IsSpectralPair X Y →
      X.Nonempty → SquareBatch3A.PeriodQ X →
      TilesG X ∧ TilesG Y :=
  fun X Y hs hX hper => tiles_both_of_periodQ_odd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hX hper

/-- 例三：`(p,q,r)=(3,2,7)` 二元 `PeriodQ` 横向拉开
（`2*3<7`）真消费。 -/
theorem example_periodQ_binary_327 :
    ∀ X Y : Finset (Sq 3 2 7), IsSpectralPair X Y →
      X.Nonempty → SquareBatch3A.PeriodQ X →
      TilesG X ∧ TilesG Y :=
  fun X Y hs hX hper => tiles_both_of_periodQ_binary
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hX hper

/-- 例四：横向 `{2,3}` 路由确实无解（残余不是
路由选择问题）：`uyar_route_odd_iff` 右端为假。 -/
theorem example_no_route_23 :
    ¬ ∃ P Q : ℕ, ((P = 2 ∧ Q = 3) ∨ (P = 3 ∧ Q = 2)) ∧
      Odd P ∧ (Q ≠ 2 → Nat.gcd 2 5 * Q < P) ∧
      (Q = 2 → 4 < P) := by
  rw [uyar_route_odd_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num


/-! ## 7. 商岸精确数据（纸面 `n_X = t*m, t ∤ m` 的 215 实例） -/

/-- **215 奇周期商数据（Q 轴）**：`X.card = p²qr`、
`PeriodQ X` ⇒ 商岸 `X' = X.image quotQ` 点数恰
`p²r`（纸面 `m = p²r`），`q ∤ m`（奇缺席删除的
数值前提），且每低位片重置像与 `X'` 成真谱对
（2C `spectralPair_quotQ_of_periodQ` 真消费）。
共补集供给即 §2–§3 的路由/残余分工。 -/
theorem quotientQ_card_not_dvd (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : SquareBatch3A.PeriodQ X)
    (hcard : X.card = p ^ 2 * q * r) :
    (X.image SquareBatch2C.quotQ).card = p ^ 2 * r ∧
      ¬ q ∣ p ^ 2 * r ∧
      ∀ s < q, IsSpectralPair (X.image SquareBatch2C.quotQ)
        ((SquareBatch2C.lowSliceQ Y s).image
          SquareBatch2C.resetQ) := by
  have hper2 : SquareBatch2C.PeriodQ X := hper
  have h0 := SquareBatch2C.spectralPair_quotQ_of_periodQ hq hs
    hX hper2 (s := 0) hq.pos
  have hcard' : (X.image SquareBatch2C.quotQ).card = p ^ 2 * r := by
    have h := h0.2.1
    rw [hcard] at h
    have hq0 : q ≠ 0 := hq.pos.ne'
    have : p ^ 2 * q * r = (p ^ 2 * r) * q := by ring
    rw [this] at h
    exact (Nat.mul_right_cancel (by omega : 0 < q) h).symm
  refine ⟨hcard', ?_, fun s hslt =>
    (SquareBatch2C.spectralPair_quotQ_of_periodQ hq hs hX
      hper2 hslt).1⟩
  intro hdvd
  rcases hq.dvd_mul.mp hdvd with h | h
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow h)).symm
  · exact hqr (Nat.prime_dvd_prime_iff_eq hq hr |>.mp h)

/-- **215 周期商数据（R 轴镜像）**：商岸点数 `p²q`，
`r ∤ p²q`，每低位片重置像与商岸成真谱对。 -/
theorem quotientR_card_not_dvd (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : SquareBatch3A.PeriodR X)
    (hcard : X.card = p ^ 2 * q * r) :
    (X.image SquareBatch2C.quotR).card = p ^ 2 * q ∧
      ¬ r ∣ p ^ 2 * q ∧
      ∀ s < r, IsSpectralPair (X.image SquareBatch2C.quotR)
        ((SquareBatch2C.lowSliceR Y s).image
          SquareBatch2C.resetR) := by
  have hper2 : SquareBatch2C.PeriodR X := hper
  have h0 := SquareBatch2C.spectralPair_quotR_of_periodR hr hs
    hX hper2 (s := 0) hr.pos
  have hcard' : (X.image SquareBatch2C.quotR).card = p ^ 2 * q := by
    have h := h0.2.1
    rw [hcard] at h
    have : p ^ 2 * q * r = (p ^ 2 * q) * r := by ring
    rw [this] at h
    exact (Nat.mul_right_cancel hr.pos h).symm
  refine ⟨hcard', ?_, fun s hslt =>
    (SquareBatch2C.spectralPair_quotR_of_periodR hr hs hX
      hper2 hslt).1⟩
  intro hdvd
  rcases hr.dvd_mul.mp hdvd with h | h
  · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp
      (hr.dvd_of_dvd_pow h)).symm
  · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm

#check @uyar_route_odd_iff
#check @uyar_route_binary_iff
#check @tiles_both_of_periodQ_odd
#check @tiles_both_of_periodR_odd
#check @tiles_both_of_periodQ_odd23_of_fkms
#check @tiles_both_of_periodR_odd23_of_fkms
#check @tiles_both_of_periodQ_odd_of_fkms
#check @tiles_both_of_periodQ_binary
#check @tiles_both_of_periodQ_binaryClose_of_fkms
#check @tiles_both_of_atlasPeriod_odd
#check @example_periodQ_odd_235
#check @example_periodQ_binary_327
#check @example_no_route_23
#check @quotientQ_card_not_dvd
#check @quotientR_card_not_dvd
#print axioms uyar_route_odd_iff
#print axioms uyar_route_binary_iff
#print axioms tiles_both_of_periodQ_odd
#print axioms tiles_both_of_periodR_odd
#print axioms tiles_both_of_periodQ_odd23_of_fkms
#print axioms tiles_both_of_periodQ_odd_of_fkms
#print axioms tiles_both_of_periodQ_binary
#print axioms tiles_both_of_periodQ_binaryClose_of_fkms
#print axioms tiles_both_of_atlasPeriod_odd
#print axioms example_periodQ_odd_235
#print axioms example_no_route_23
#print axioms quotientQ_card_not_dvd
#print axioms quotientR_card_not_dvd

end PaqBRC.SquareBatch62B1
