module

public import PaqBRC.SquareBatch60A1
public import PaqBRC.CRTBridge

@[expose] public section

/-!
# 三平方 batch61 项 61A1：Bell 10.11 一般 `m > 1` 原体（`a, b ≥ 2`）+ Red 回提

派单：batch61（`04c66c8`）61A1，基线 batch60 `b9e3e17`。
文献：Alexander Okezue Bell, arXiv:2611.00307v1 §10.3
（Lemma 10.8 纯行/标记唯一、Lemma 10.10 collapsing prime、
Theorem 10.11 六点周期二分）。本文件按 60A1 已核的论证骨架
独立推广，不复制外部代码；60A1 的一般 `N` 部件
（kind 分类 `kindA_or_kindT`、纯阶分圆标记
`kindA/T_cyclotomic_dvd`、标记唯一性
`not_two_cyclotomic_dvd_mask_six`）直接真消费，
`n = 2^a 3^b` 专属部件（估值锚定、(R) 原理、纤维计数、
collapsing `q = 2, 3`）在此推广到一般 `N` / 一般 `m`。

## note-222 最小签名核实

Odd23 残支的实际环境是 `Red 2 3 p = ZMod 4 × ZMod 9 × ZMod p`
（`p` 素、`p ≠ 2, 3`），经 CRT 即循环群 `ZMod (2^2 * 3^2 * p)`：
Bell 记号中 `a = b = 2`、`m = p`。故本文件主定理取
`N = 2^a * 3^b * m`、`2 ≤ a`、`2 ≤ b`、`Nat.Coprime m 6`
（即 `v₂(N) = a`、`v₃(N) = b`）、`¬ 5 ∣ N`，覆盖 Red 形
（`p ≠ 5` 时 `¬ 5 ∣ 36p`）；不声称 `a = 1` 或 `b = 1` 的
一般 `m > 1` 情形（60A1 的单位行收尾在 `m > 1` 时失效，
见下 case3 处理），亦不声称 `5 ∣ N`（`p = 5`）情形：
59A1 的 exotic 排除是乘积形 `ZMod m × ZMod n × ZMod 5` 的
字符值模式，搬运到循环形 kind 分类尚缺一层 CRT 模式搬运，
精确残余登记于文件尾。

## 已真证（本文件目标签名）

`(D, S)` 为 `ZMod (2^a * 3^b * m)` 中 reduced 六点对：
`|D| = |S| = 6`、`0 ∈ D ∩ S`、两岸 primitive
（55C `IsPrimitive55`）、真实谱对（56A
`IsCyclicSpectralPair D S`），`2 ≤ a`、`2 ≤ b`、
`Coprime m 6`、`¬ 5 ∣ 2^a * 3^b * m`。则

* `bell_10_11_general61`：`D` 有二阶周期元或三阶周期元；
* `bell_10_11_general61_dual`：对偶岸 `S` 同理；
* `bell_10_11_red23_61`：`Red 2 3 p` 形（`p` 素、`p ≠ 2,3,5`，
  两岸 primitive、含 `0`、真谱对）⇒ 固定岸有周期
  `(2, 0, 0)` 或 `(0, 3, 0)`（60A2 §5 周期形状的原签名），
  经 CRTBridge `crtPhi₃/crtPsi₃` 真搬运；
* `bell_10_11_red23_61_dual`：伙伴岸同理。

论证：行 kind A/T 分类与标记恒定同 60A1（一般 `N` 真消费）；
纯 A/T 行存在由估值锚定（`α = a` 奇行、`β = b` 互素 3 行）
+ 模 2/3 鸽巢，推广到 `v₂(N) = a, v₃(N) = b`。
三分：一切奇行 kind T ⇒ collapsing `q = 2` 给三阶周期
（`ρ₂` 纤维基数 3 + (R) 原理，推广到一般 `m`）；
一切互素 3 行 kind A ⇒ collapsing `q = 3` 给二阶周期
（`ρ₃` 纤维基数 2、`(4,2)` 型由 kind T 行排除 + (R)）。
余下 case3（有奇 kind A 行且有互素 3 kind T 行）：
标记恒定迫使 kind A 行皆奇、kind T 行皆互素 3，
故 `S` 无被 6 整除的差、`S` 模 6 完全剩余系，
有互素 6 的行 `l`。`l` kind A 时用 `σ = castHom` 到
`ZMod (3^(b-1))`：kind T 互素 3 行给 `σ` 纤维基数
`∈ {0, 3, 6}`，kind A 互素 3 行给 `ρ₃` 纤维基数 2，
`ρ₃` 纤维含于 `σ` 纤维迫使 `σ` 在 `D` 上恒定
（基数 3 的 `σ` 纤维装不下两个不交的基数 2 的
`ρ₃` 纤维），`b ≥ 2` 与 `D` primitive 矛盾；
`l` kind T 时对称用 `τ = castHom` 到 `ZMod (2^(a-1))`
（`τ` 纤维基数偶、`ρ₂` 纤维基数 3），`a ≥ 2` 矛盾。
此即 60A1 单位行收尾在 `a, b ≥ 2` 时的替代，
不假设未经证的周期/纯标记。

## 残余登记（未证，不冒充）

* `p = 5`（`5 ∣ N`）：kind 分类需 59A1 乘积形 exotic
  排除经 CRT 搬运到循环形，未做；主定理以 `¬ 5 ∣ N`
  为显式假设（Red 形即 `p ≠ 5`）。
* `a = 1` 或 `b = 1` 且 `m > 1`：case3 的 `σ/τ` 纤维
  矛盾失效（`σ/τ` 目标为平凡群），单位行亦不存在；
  未覆盖。note-222 的 Red 形 `a = b = 2` 不受影响。
* 伙伴非 primitive 时的 Lemma 10.2 约化/回提
  （固定岸 primitive、伙伴任意 ⇒ 伙伴周期）未做：
  本文件两岸 primitive 是显式假设。反例方向说明其必要：
  区间六点集的谱伙伴可非 primitive 且固定岸无周期。
  Odd23 `|S| = 6` 接口因此只删去「`m = 1`」与
  「周期二分未证」两项，伙伴 primitive 化仍是上游输入。
* Thm 10.13 一致标记、10.14 证书存在性不在本文件
  （61A2）；Odd23 基数 6 无条件替换仍未闭合，
  顶层双向仍条件，不标过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch61A1

open Finset
open PaqBRC.SquareMissing

/-! ## §1 一般 `N` 基础设施（60A1 专属部件的推广） -/

section Generic

variable {N : ℕ} [NeZero N] {D S : Finset (ZMod N)}

/-- 行：`S` 的非零差（60A1 `IsRow` 的一般 `N` 形）。 -/
def IsRow61 (S : Finset (ZMod N)) (l : ZMod N) : Prop :=
  ∃ s ∈ S, ∃ s' ∈ S, s ≠ s' ∧ l = s' - s

theorem castHom_apply_val61 {q : ℕ} (hq : q ∣ N) (l : ZMod N) :
    ZMod.castHom hq (ZMod q) l = (l.val : ZMod q) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val l]
  rw [map_natCast]

theorem dvd_val_iff_castHom_eq_zero61 {q : ℕ} [NeZero q]
    (hq : q ∣ N) (l : ZMod N) :
    q ∣ l.val ↔ ZMod.castHom hq (ZMod q) l = 0 := by
  rw [castHom_apply_val61]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    rw [hk]
    simp [Nat.cast_mul, ZMod.natCast_self]
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hv

/-- primitive 集不能全落在 `q` 的核里（Bell (G) 锚定形，
一般 `N`）。 -/
theorem exists_mem_not_dvd_of_primitive61 {q : ℕ} (hq1 : 1 < q)
    (hq : q ∣ N)
    (hSprim : SquareBatch55C.IsPrimitive55 S) :
    ∃ s ∈ S, ¬ q ∣ s.val := by
  haveI : NeZero q := ⟨by omega⟩
  by_contra hcon
  push Not at hcon
  set φ := ZMod.castHom hq (ZMod q) with hφ
  have hker : AddSubgroup.closure
        {d | ∃ x ∈ S, ∃ y ∈ S, x - y = d}
      ≤ AddMonoidHom.ker φ.toAddMonoidHom := by
    rw [AddSubgroup.closure_le]
    rintro d ⟨x, hx, y, hy, rfl⟩
    have hφx : φ x = 0 :=
      (dvd_val_iff_castHom_eq_zero61 hq x).mp (hcon x hx)
    have hφy : φ y = 0 :=
      (dvd_val_iff_castHom_eq_zero61 hq y).mp (hcon y hy)
    exact AddMonoidHom.mem_ker.mpr (by
      show φ (x - y) = 0
      rw [map_sub, hφx, hφy, sub_self])
  rw [hSprim] at hker
  have h1mem : (1 : ZMod N)
      ∈ AddMonoidHom.ker φ.toAddMonoidHom :=
    hker (AddSubgroup.mem_top 1)
  rw [AddMonoidHom.mem_ker] at h1mem
  change φ 1 = 0 at h1mem
  rw [map_one] at h1mem
  have h1ne : (1 : ZMod q) ≠ 0 := by
    intro e
    haveI : Fact (1 < q) := ⟨hq1⟩
    have hv := congrArg ZMod.val e
    rw [ZMod.val_one, ZMod.val_zero] at hv
    simp at hv
  exact h1ne h1mem

/-- 鸽巢：六点集模 `q ≤ 3` 有同余两点（一般 `N`）。 -/
theorem exists_row_dvd61 {q : ℕ} (hq1 : 1 < q) (hq3 : q ≤ 3)
    (hq : q ∣ N) (hS : S.card = 6) :
    ∃ l, IsRow61 S l ∧ q ∣ l.val := by
  haveI : NeZero q := ⟨by omega⟩
  set φ := ZMod.castHom hq (ZMod q) with hφ
  obtain ⟨s, hs, s', hs', hne, hφeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := S) (t := Finset.univ) (f := φ)
      (by rw [hS, Finset.card_univ, ZMod.card]; omega)
      (fun s _ => Finset.mem_univ (φ s))
  refine ⟨s' - s, ⟨s, hs, s', hs', hne, rfl⟩, ?_⟩
  rw [dvd_val_iff_castHom_eq_zero61 hq, map_sub, hφeq, sub_self]

/-- **(R) 原理**（一般 `N`）：`l * x ∈ U` 对一切与 `q`
互素的行成立 ⇒ `x ∈ U`。 -/
theorem mem_of_forall_row_mul_mem61 {q : ℕ} (hq1 : 1 < q)
    (hq : q ∣ N)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    {U : AddSubgroup (ZMod N)} {x : ZMod N}
    (h : ∀ l, IsRow61 S l → ¬ q ∣ l.val → l * x ∈ U) :
    x ∈ U := by
  haveI : NeZero q := ⟨by omega⟩
  set φ := ZMod.castHom hq (ZMod q) with hφ
  set H : AddSubgroup (ZMod N) :=
    { carrier := {l | l * x ∈ U}
      add_mem' := by
        intro l₁ l₂ h₁ h₂
        show (l₁ + l₂) * x ∈ U
        rw [add_mul]
        exact AddSubgroup.add_mem _ h₁ h₂
      zero_mem' := by
        show (0 : ZMod N) * x ∈ U
        rw [zero_mul]
        exact AddSubgroup.zero_mem _
      neg_mem' := by
        intro l hl
        show (-l) * x ∈ U
        rw [neg_mul]
        exact AddSubgroup.neg_mem _ hl } with hH
  have hdiff : ∀ u ∈ S, ∀ v ∈ S, (u - v) ∈ H := by
    intro u hu v hv
    by_cases hqdv : q ∣ (u - v).val
    · obtain ⟨s₂, hs₂, hs₂ne⟩ :
          ∃ s₂ ∈ S, φ s₂ ≠ φ u := by
        by_contra hcon
        push Not at hcon
        have hker : AddSubgroup.closure
              {d | ∃ x ∈ S, ∃ y ∈ S, x - y = d}
            ≤ AddMonoidHom.ker φ.toAddMonoidHom := by
          rw [AddSubgroup.closure_le]
          rintro d ⟨p, hp, r, hr, rfl⟩
          exact AddMonoidHom.mem_ker.mpr (by
            show φ (p - r) = 0
            rw [map_sub, hcon p hp, hcon r hr, sub_self])
        rw [hSprim] at hker
        have h1mem := hker (AddSubgroup.mem_top (1 : ZMod N))
        rw [AddMonoidHom.mem_ker] at h1mem
        change φ 1 = 0 at h1mem
        rw [map_one] at h1mem
        have h1ne : (1 : ZMod q) ≠ 0 := by
          intro e
          haveI : Fact (1 < q) := ⟨hq1⟩
          have hv := congrArg ZMod.val e
          rw [ZMod.val_one, ZMod.val_zero] at hv
          simp at hv
        exact h1ne h1mem
      have hφu : φ u = φ v := by
        have h0 : φ (u - v) = 0 :=
          (dvd_val_iff_castHom_eq_zero61 hq (u - v)).mp hqdv
        rw [map_sub, sub_eq_zero] at h0
        exact h0
      have h1 : ¬ q ∣ (u - s₂).val := by
        rw [dvd_val_iff_castHom_eq_zero61 hq, map_sub,
          sub_eq_zero]
        exact fun e => hs₂ne e.symm
      have h2 : ¬ q ∣ (v - s₂).val := by
        rw [dvd_val_iff_castHom_eq_zero61 hq, map_sub,
          sub_eq_zero, ← hφu]
        exact fun e => hs₂ne e.symm
      have hu2 : u ≠ s₂ := by
        intro e
        apply hs₂ne
        rw [e]
      have hv2 : v ≠ s₂ := by
        intro e
        apply hs₂ne
        rw [hφu, e]
      have hm1 : (u - s₂) * x ∈ U :=
        h (u - s₂) ⟨s₂, hs₂, u, hu, fun e => hu2 e.symm, rfl⟩ h1
      have hm2 : (v - s₂) * x ∈ U :=
        h (v - s₂) ⟨s₂, hs₂, v, hv, fun e => hv2 e.symm, rfl⟩ h2
      show (u - v) * x ∈ U
      have e : (u - v) * x = (u - s₂) * x - (v - s₂) * x := by
        ring
      rw [e]
      exact AddSubgroup.sub_mem _ hm1 hm2
    · by_cases huv : u = v
      · subst huv
        show (u - u) * x ∈ U
        rw [sub_self, zero_mul]
        exact AddSubgroup.zero_mem _
      · exact h (u - v) ⟨v, hv, u, hu, fun e => huv e.symm, rfl⟩
          hqdv
  have hle : AddSubgroup.closure
        {d | ∃ x ∈ S, ∃ y ∈ S, x - y = d} ≤ H := by
    rw [AddSubgroup.closure_le]
    rintro d ⟨u, hu, v, hv, rfl⟩
    exact hdiff u hu v hv
  rw [hSprim] at hle
  have h1H : (1 : ZMod N) ∈ H := hle (AddSubgroup.mem_top 1)
  have h1x : (1 : ZMod N) * x ∈ U := h1H
  rwa [one_mul] at h1x

/-- 多重集计数 = 纤维基数（一般 `N`）。 -/
theorem count_map_eq_card_filter61 {M : ℕ}
    (f : ZMod N → ZMod M) (v : ZMod M) :
    (D.val.map f).count v
      = (D.filter (fun d => f d = v)).card := by
  classical
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map,
    Multiset.card_map, ← Finset.filter_val]
  exact congrArg Finset.card
    (Finset.filter_congr (fun d _ => eq_comm))

/-- 纤维基数转移（一般 `N`）：`ρ l` 单位时 `ρ` 纤维基数 =
`ρ(lD)` 中 `ρ l * w` 的计数。 -/
theorem fiber_card_eq_count61 {M : ℕ} [NeZero M]
    (ρ : ZMod N →+* ZMod M)
    {l : ZMod N} (hunit : IsUnit (ρ l)) (w : ZMod M) :
    (D.filter (fun d => ρ d = w)).card
      = ((D.val.map (l * ·)).map ρ).count (ρ l * w) := by
  classical
  rw [Multiset.map_map, count_map_eq_card_filter61]
  congr 1
  apply Finset.filter_congr
  intro d _
  show ρ d = w ↔ ρ (l * d) = ρ l * w
  rw [map_mul]
  constructor
  · intro e; rw [e]
  · intro e
    obtain ⟨u, hu⟩ := hunit
    have hcan := congrArg
      (fun z => ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * z) e
    simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul]
      at hcan
    exact hcan

/-- primitive 集在非平凡同态下不全消失（一般 `N`）。 -/
theorem exists_mem_map_ne_zero_of_primitive61
    {R : Type*} [CommRing R]
    (φ : ZMod N →+* R) (hφ1 : φ 1 ≠ 0)
    (hprim : SquareBatch55C.IsPrimitive55 D) :
    ∃ d ∈ D, φ d ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hker : AddSubgroup.closure
        {d | ∃ x ∈ D, ∃ y ∈ D, x - y = d}
      ≤ AddMonoidHom.ker φ.toAddMonoidHom := by
    rw [AddSubgroup.closure_le]
    rintro d ⟨p, hp, r, hr, rfl⟩
    exact AddMonoidHom.mem_ker.mpr (by
      show φ (p - r) = 0
      rw [map_sub, hcon p hp, hcon r hr, sub_self])
  rw [hprim] at hker
  have h1mem := hker (AddSubgroup.mem_top (1 : ZMod N))
  rw [AddMonoidHom.mem_ker] at h1mem
  change φ 1 = 0 at h1mem
  exact hφ1 h1mem

/-- 周期不变 ⇒ 双向周期（三阶，一般 `N`）。 -/
theorem period_iff_of_invariant_three61
    {t : ZMod N} (h3 : t + t + t = 0)
    (hinv : ∀ x ∈ D, x + t ∈ D) :
    ∀ x, x ∈ D ↔ x + t ∈ D := by
  intro x
  constructor
  · exact hinv x
  · intro hx
    have h1 := hinv (x + t) hx
    have h2 := hinv (x + t + t) h1
    have e : x + t + t + t = x := by
      linear_combination h3
    rwa [e] at h2

/-- 周期不变 ⇒ 双向周期（二阶，一般 `N`）。 -/
theorem period_iff_of_invariant_two61
    {t : ZMod N} (h2 : t + t = 0)
    (hinv : ∀ x ∈ D, x + t ∈ D) :
    ∀ x, x ∈ D ↔ x + t ∈ D := by
  intro x
  constructor
  · exact hinv x
  · intro hx
    have h1 := hinv (x + t) hx
    have e : x + t + t = x := by linear_combination h2
    rwa [e] at h1

/-- `addOrderOf l` 的 `p` 估值公式（一般 `N`）：
`v_p(addOrderOf l) = v_p(N) - min (v_p(N)) (v_p(l.val))`
（`l ≠ 0`）。 -/
theorem factorization_addOrderOf61 {p e : ℕ} (hp : p.Prime)
    (hN : N.factorization p = e)
    {l : ZMod N} (hl : l ≠ 0) :
    (addOrderOf l).factorization p
      = e - min e (l.val.factorization p) := by
  have hval : l.val ≠ 0 := by
    intro hv
    apply hl
    rw [← ZMod.natCast_zmod_val l, hv]
    simp
  have hord : addOrderOf l = N / Nat.gcd N l.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val l]
    rw [ZMod.addOrderOf_coe _ (NeZero.ne N)]
  rw [hord, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Finsupp.tsub_apply, hN,
    Nat.factorization_gcd (NeZero.ne N) hval,
    Finsupp.inf_apply, hN]

end Generic

/-! ## §2 一般 `m`：`N = 2^a * 3^b * m`，`a, b ≥ 2`，`(m, 6) = 1` -/

section General61

variable {a b m : ℕ} [NeZero m] (ha : 2 ≤ a) (hb : 2 ≤ b)
  (hm : Nat.Coprime m 6)
  {D S : Finset (ZMod (2 ^ a * 3 ^ b * m))}

include ha hb hm in
theorem m_pos61 : 0 < m := by
  by_contra h
  push_neg at h
  interval_cases m
  simp [Nat.Coprime] at hm

include ha hb hm in
theorem neZero61 : NeZero (2 ^ a * 3 ^ b * m) :=
  ⟨by
    have hpos := m_pos61 ha hb hm
    positivity⟩

include ha hb hm in
theorem not_two_dvd_m61 : ¬ 2 ∣ m := by
  intro h
  have h2 : Nat.gcd m 6 = 1 := hm
  have hdvd : 2 ∣ Nat.gcd m 6 :=
    Nat.dvd_gcd h (by norm_num)
  rw [h2] at hdvd
  norm_num at hdvd

include ha hb hm in
theorem not_three_dvd_m61 : ¬ 3 ∣ m := by
  intro h
  have h3 : Nat.gcd m 6 = 1 := hm
  have hdvd : 3 ∣ Nat.gcd m 6 :=
    Nat.dvd_gcd h (by norm_num)
  rw [h3] at hdvd
  norm_num at hdvd

include ha hb hm in
theorem factorization_two_N61 :
    (2 ^ a * 3 ^ b * m).factorization 2 = a := by
  have hm0 : m ≠ 0 := (m_pos61 ha hb hm).ne'
  rw [Nat.factorization_mul (by positivity) hm0,
    Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3),
    Nat.factorization_eq_zero_of_not_dvd (not_two_dvd_m61 ha hb hm)]
  simp

include ha hb hm in
theorem factorization_three_N61 :
    (2 ^ a * 3 ^ b * m).factorization 3 = b := by
  have hm0 : m ≠ 0 := (m_pos61 ha hb hm).ne'
  rw [Nat.factorization_mul (by positivity) hm0,
    Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3),
    Nat.factorization_eq_zero_of_not_dvd (not_three_dvd_m61 ha hb hm)]
  simp

include ha hb hm in
theorem two_dvd_N61 : 2 ∣ 2 ^ a * 3 ^ b * m :=
  dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _

include ha hb hm in
theorem three_dvd_N61 : 3 ∣ 2 ^ a * 3 ^ b * m :=
  dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _) _

include ha hb hm in
/-- 奇行锚定：`α(l) = a`。 -/
theorem factorization_two_eq_a_of_odd61
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 2 ∣ l.val) :
    (addOrderOf l).factorization 2 = a := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  have hl0 : l ≠ 0 := by
    intro e; apply hl; rw [e]; simp
  rw [factorization_addOrderOf61 (by norm_num)
    (factorization_two_N61 ha hb hm) hl0,
    Nat.factorization_eq_zero_of_not_dvd hl]
  simp

include ha hb hm in
/-- 偶行：`α(l) < a`。 -/
theorem factorization_two_lt_a_of_even61
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl0 : l ≠ 0)
    (hl : 2 ∣ l.val) :
    (addOrderOf l).factorization 2 < a := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  rw [factorization_addOrderOf61 (by norm_num)
    (factorization_two_N61 ha hb hm) hl0]
  have hval : l.val ≠ 0 := by
    intro hv
    apply hl0
    rw [← ZMod.natCast_zmod_val l, hv]
    simp
  have h1 : 1 ≤ l.val.factorization 2 := by
    rw [← Nat.Prime.dvd_iff_one_le_factorization
      (by norm_num : Nat.Prime 2) hval]
    exact hl
  omega

include ha hb hm in
/-- 互素 3 行锚定：`β(l) = b`。 -/
theorem factorization_three_eq_b_of_not_dvd61
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 3 ∣ l.val) :
    (addOrderOf l).factorization 3 = b := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  have hl0 : l ≠ 0 := by
    intro e; apply hl; rw [e]; simp
  rw [factorization_addOrderOf61 (by norm_num)
    (factorization_three_N61 ha hb hm) hl0,
    Nat.factorization_eq_zero_of_not_dvd hl]
  simp

include ha hb hm in
/-- 被 3 整除行：`β(l) < b`。 -/
theorem factorization_three_lt_b_of_dvd61
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl0 : l ≠ 0)
    (hl : 3 ∣ l.val) :
    (addOrderOf l).factorization 3 < b := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  rw [factorization_addOrderOf61 (by norm_num)
    (factorization_three_N61 ha hb hm) hl0]
  have hval : l.val ≠ 0 := by
    intro hv
    apply hl0
    rw [← ZMod.natCast_zmod_val l, hv]
    simp
  have h1 : 1 ≤ l.val.factorization 3 := by
    rw [← Nat.Prime.dvd_iff_one_le_factorization
      (by norm_num : Nat.Prime 3) hval]
    exact hl
  omega

include ha hb hm in
/-- 标记恒定（kind A，一般 `m`）：真消费 60A1 分圆标记。 -/
theorem kindA_factorization_eq61 (hD : D.card = 6)
    (h0D : 0 ∈ D) {l l' : ZMod (2 ^ a * 3 ^ b * m)}
    (hA : SquareBatch60A1.KindA D l)
    (hA' : SquareBatch60A1.KindA D l') :
    (addOrderOf l).factorization 2
      = (addOrderOf l').factorization 2 := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  by_contra hne
  obtain ⟨hα, hdvd⟩ :=
    SquareBatch60A1.kindA_cyclotomic_dvd h0D hA
  obtain ⟨hα', hdvd'⟩ :=
    SquareBatch60A1.kindA_cyclotomic_dvd h0D hA'
  exact SquareBatch60A1.not_two_cyclotomic_dvd_mask_six
    (by norm_num) (by norm_num) hD hα hα' hne hdvd hdvd'

include ha hb hm in
/-- 标记恒定（kind T，一般 `m`）。 -/
theorem kindT_factorization_eq61 (hD : D.card = 6)
    (h0D : 0 ∈ D) {l l' : ZMod (2 ^ a * 3 ^ b * m)}
    (hT : SquareBatch60A1.KindT D l)
    (hT' : SquareBatch60A1.KindT D l') :
    (addOrderOf l).factorization 3
      = (addOrderOf l').factorization 3 := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  by_contra hne
  obtain ⟨hβ, hdvd⟩ :=
    SquareBatch60A1.kindT_cyclotomic_dvd h0D hT
  obtain ⟨hβ', hdvd'⟩ :=
    SquareBatch60A1.kindT_cyclotomic_dvd h0D hT'
  exact SquareBatch60A1.not_two_cyclotomic_dvd_mask_six
    (by norm_num) (by norm_num) hD hβ hβ' hne hdvd hdvd'

include ha hb hm in
/-- 行分类（一般 `m`，`5 ∤ N`）：真消费 60A1
`kindA_or_kindT`（其 exotic 排除走 58A1 指数论证）。 -/
theorem row_kindA_or_kindT61 (h5 : ¬ 5 ∣ 2 ^ a * 3 ^ b * m)
    (hD : D.card = 6)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S)
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : IsRow61 S l) :
    SquareBatch60A1.KindA D l ∨ SquareBatch60A1.KindT D l := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  obtain ⟨s, hs, s', hs', hne, rfl⟩ := hl
  exact SquareBatch60A1.kindA_or_kindT h5 hD hspec hs hs' hne

include ha hb hm in
/-- **纯 A 行存在**（Lemma 10.8，一般 `m`）。 -/
theorem exists_pure_kindA_row61 (h5 : ¬ 5 ∣ 2 ^ a * 3 ^ b * m)
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    ∃ l, IsRow61 S l ∧ SquareBatch60A1.KindA D l
      ∧ ¬ SquareBatch60A1.KindT D l := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  by_contra hcon
  push Not at hcon
  have hallT : ∀ l, IsRow61 S l →
      SquareBatch60A1.KindT D l := by
    intro l hl
    rcases row_kindA_or_kindT61 ha hb hm h5 hD hspec hl with hA | hT
    · exact hcon l hl hA
    · exact hT
  obtain ⟨s₁, hs₁, hs₁3⟩ := exists_mem_not_dvd_of_primitive61
    (q := 3) (by norm_num) (three_dvd_N61 ha hb hm) hSprim
  have hs₁0 : s₁ ≠ 0 := by
    intro e; apply hs₁3; rw [e]; simp
  have hrow₁ : IsRow61 S s₁ :=
    ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm, by simp⟩
  have hβ₁ : (addOrderOf s₁).factorization 3 = b :=
    factorization_three_eq_b_of_not_dvd61 ha hb hm hs₁3
  obtain ⟨l₂, hl₂, hl₂3⟩ := exists_row_dvd61 (q := 3)
    (by norm_num) (by norm_num) (three_dvd_N61 ha hb hm) hS
  have hl₂0 : l₂ ≠ 0 := by
    obtain ⟨x, -, y, -, hxy, rfl⟩ := hl₂
    intro e
    apply hxy
    exact (eq_of_sub_eq_zero e).symm
  have hβ₂ : (addOrderOf l₂).factorization 3 < b :=
    factorization_three_lt_b_of_dvd61 ha hb hm hl₂0 hl₂3
  have heq := kindT_factorization_eq61 ha hb hm hD h0D
    (hallT s₁ hrow₁) (hallT l₂ hl₂)
  omega

include ha hb hm in
/-- **纯 T 行存在**（Lemma 10.8，一般 `m`）。 -/
theorem exists_pure_kindT_row61 (h5 : ¬ 5 ∣ 2 ^ a * 3 ^ b * m)
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    ∃ l, IsRow61 S l ∧ SquareBatch60A1.KindT D l
      ∧ ¬ SquareBatch60A1.KindA D l := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  by_contra hcon
  push Not at hcon
  have hallA : ∀ l, IsRow61 S l →
      SquareBatch60A1.KindA D l := by
    intro l hl
    rcases row_kindA_or_kindT61 ha hb hm h5 hD hspec hl with hA | hT
    · exact hA
    · exact hcon l hl hT
  obtain ⟨s₁, hs₁, hs₁2⟩ := exists_mem_not_dvd_of_primitive61
    (q := 2) (by norm_num) (two_dvd_N61 ha hb hm) hSprim
  have hs₁0 : s₁ ≠ 0 := by
    intro e; apply hs₁2; rw [e]; simp
  have hrow₁ : IsRow61 S s₁ :=
    ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm, by simp⟩
  have hα₁ : (addOrderOf s₁).factorization 2 = a :=
    factorization_two_eq_a_of_odd61 ha hb hm hs₁2
  obtain ⟨l₂, hl₂, hl₂2⟩ := exists_row_dvd61 (q := 2)
    (by norm_num) (by norm_num) (two_dvd_N61 ha hb hm) hS
  have hl₂0 : l₂ ≠ 0 := by
    obtain ⟨x, -, y, -, hxy, rfl⟩ := hl₂
    intro e
    apply hxy
    exact (eq_of_sub_eq_zero e).symm
  have hα₂ : (addOrderOf l₂).factorization 2 < a :=
    factorization_two_lt_a_of_even61 ha hb hm hl₂0 hl₂2
  have heq := kindA_factorization_eq61 ha hb hm hD h0D
    (hallA s₁ hrow₁) (hallA l₂ hl₂)
  omega

/-! ### 标准二阶/三阶元与三阶子群 -/

include ha hb hm in
/-- 标准三阶元 `N / 3`。 -/
def t061 (a b m : ℕ) : ZMod (2 ^ a * 3 ^ b * m) :=
  ((2 ^ a * 3 ^ (b - 1) * m : ℕ) : ZMod (2 ^ a * 3 ^ b * m))

/-- 标准二阶元 `N / 2`。 -/
def h061 (a b m : ℕ) : ZMod (2 ^ a * 3 ^ b * m) :=
  ((2 ^ (a - 1) * 3 ^ b * m : ℕ) : ZMod (2 ^ a * 3 ^ b * m))

include ha hb hm in
theorem t061_val (hmpos : 0 < m) :
    (t061 a b m).val = 2 ^ a * 3 ^ (b - 1) * m := by
  rw [t061, ZMod.val_natCast, Nat.mod_eq_of_lt]
  have h1 : 3 ^ (b - 1) < 3 ^ b := by
    apply Nat.pow_lt_pow_right (by norm_num)
    omega
  have h2 : 2 ^ a * 3 ^ (b - 1) * m < 2 ^ a * 3 ^ b * m := by
    apply Nat.mul_lt_mul_of_pos_right _ hmpos
    exact Nat.mul_lt_mul_of_pos_left h1 (by positivity)
  exact h2

include ha hb hm in
theorem h061_val (hmpos : 0 < m) :
    (h061 a b m).val = 2 ^ (a - 1) * 3 ^ b * m := by
  rw [h061, ZMod.val_natCast, Nat.mod_eq_of_lt]
  have h1 : 2 ^ (a - 1) < 2 ^ a := by
    apply Nat.pow_lt_pow_right (by norm_num)
    omega
  have h2 : 2 ^ (a - 1) * 3 ^ b * m < 2 ^ a * 3 ^ b * m := by
    apply Nat.mul_lt_mul_of_pos_right _ hmpos
    exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
  exact h2

include ha hb hm in
theorem t061_add_self_add_self :
    t061 a b m + t061 a b m + t061 a b m = 0 := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have e : (3 : ZMod (2 ^ a * 3 ^ (b' + 1) * m))
      * t061 a (b' + 1) m = 0 := by
    rw [t061]
    simp only [Nat.add_sub_cancel]
    have hcast : ((3 * (2 ^ a * 3 ^ b' * m) : ℕ) :
        ZMod (2 ^ a * 3 ^ (b' + 1) * m)) = 0 := by
      have he : 3 * (2 ^ a * 3 ^ b' * m)
          = 2 ^ a * 3 ^ (b' + 1) * m := by
        rw [pow_succ]; ring
      rw [he, ZMod.natCast_self]
    push_cast at hcast
    push_cast
    exact hcast
  have hsum : t061 a (b' + 1) m + t061 a (b' + 1) m
      + t061 a (b' + 1) m = 3 * t061 a (b' + 1) m := by ring
  rw [hsum, e]

include ha hb hm in
theorem t061_ne_zero : t061 a b m ≠ 0 := by
  intro e
  have hv := congrArg ZMod.val e
  rw [t061_val ha hb hm (m_pos61 ha hb hm), ZMod.val_zero] at hv
  have hpos : 0 < 2 ^ a * 3 ^ (b - 1) * m := by
    have := m_pos61 ha hb hm
    positivity
  omega

include ha hb hm in
theorem h061_add_self : h061 a b m + h061 a b m = 0 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have e : (2 : ZMod (2 ^ (a' + 1) * 3 ^ b * m))
      * h061 (a' + 1) b m = 0 := by
    rw [h061]
    simp only [Nat.add_sub_cancel]
    have hcast : ((2 * (2 ^ a' * 3 ^ b * m) : ℕ) :
        ZMod (2 ^ (a' + 1) * 3 ^ b * m)) = 0 := by
      have he : 2 * (2 ^ a' * 3 ^ b * m)
          = 2 ^ (a' + 1) * 3 ^ b * m := by
        rw [pow_succ]; ring
      rw [he, ZMod.natCast_self]
    push_cast at hcast
    push_cast
    exact hcast
  have hsum : h061 (a' + 1) b m + h061 (a' + 1) b m
      = 2 * h061 (a' + 1) b m := by ring
  rw [hsum, e]

include ha hb hm in
theorem h061_ne_zero : h061 a b m ≠ 0 := by
  intro e
  have hv := congrArg ZMod.val e
  rw [h061_val ha hb hm (m_pos61 ha hb hm), ZMod.val_zero] at hv
  have hpos : 0 < 2 ^ (a - 1) * 3 ^ b * m := by
    have := m_pos61 ha hb hm
    positivity
  omega

include ha hb hm in
/-- 三阶元只有 `t061, 2 * t061`（一般 `m`）。 -/
theorem eq_t061_or_two_t061
    {t : ZMod (2 ^ a * 3 ^ b * m)}
    (h3 : t + t + t = 0) (h0t : t ≠ 0) :
    t = t061 a b m ∨ t = 2 * t061 a b m := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  have hdvd : 2 ^ a * 3 ^ b * m ∣ 3 * t.val := by
    have e : ((3 * t.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have h3' : (3 : ZMod (2 ^ a * 3 ^ b * m)) * t
          = t + t + t := by ring
      rw [h3', h3]
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hv
  have hN : 2 ^ a * 3 ^ b * m
      = 3 * (2 ^ a * 3 ^ (b - 1) * m) := by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]; ring
  have hdvd2 : 3 * (2 ^ a * 3 ^ (b - 1) * m) ∣ 3 * t.val := by
    simpa only [hN] using hdvd
  have hdvd' : 2 ^ a * 3 ^ (b - 1) * m ∣ t.val :=
    (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp hdvd2
  obtain ⟨k, hk⟩ := hdvd'
  have hklt : k < 3 := by
    have h1 : t.val < 3 * (2 ^ a * 3 ^ (b - 1) * m) := by
      have hlt := ZMod.val_lt t
      simpa only [hN] using hlt
    rw [hk] at h1
    have hpos : 0 < 2 ^ a * 3 ^ (b - 1) * m := by
      have := m_pos61 ha hb hm
      positivity
    nlinarith [h1, hpos]
  have hk0 : k ≠ 0 := by
    intro e
    apply h0t
    rw [← ZMod.natCast_zmod_val t, hk, e]
    simp
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  interval_cases k
  · left
    calc t = ((t.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m)) :=
          (ZMod.natCast_zmod_val t).symm
    _ = t061 a b m := congrArg
          (fun k : ℕ => (k : ZMod (2 ^ a * 3 ^ b * m)))
          (by rw [hk]; simp [t061])
  · right
    calc t = ((t.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m)) :=
          (ZMod.natCast_zmod_val t).symm
    _ = 2 * t061 a b m := by
          have e := congrArg
            (fun k : ℕ => (k : ZMod (2 ^ a * 3 ^ b * m))) hk
          rw [t061]
          push_cast at e ⊢
          linear_combination e

include ha hb hm in
/-- 二阶元只有 `h061`（一般 `m`）。 -/
theorem eq_h061
    {h : ZMod (2 ^ a * 3 ^ b * m)}
    (h2 : h + h = 0) (h0h : h ≠ 0) :
    h = h061 a b m := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  have hdvd : 2 ^ a * 3 ^ b * m ∣ 2 * h.val := by
    have e : ((2 * h.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have h2' : (2 : ZMod (2 ^ a * 3 ^ b * m)) * h = h + h := by
        ring
      rw [h2', h2]
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hv
  have hN : 2 ^ a * 3 ^ b * m
      = 2 * (2 ^ (a - 1) * 3 ^ b * m) := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]; ring
  have hdvd2 : 2 * (2 ^ (a - 1) * 3 ^ b * m) ∣ 2 * h.val := by
    simpa only [hN] using hdvd
  have hdvd' : 2 ^ (a - 1) * 3 ^ b * m ∣ h.val :=
    (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd2
  obtain ⟨k, hk⟩ := hdvd'
  have hklt : k < 2 := by
    have h1 : h.val < 2 * (2 ^ (a - 1) * 3 ^ b * m) := by
      have hlt := ZMod.val_lt h
      simpa only [hN] using hlt
    rw [hk] at h1
    have hpos : 0 < 2 ^ (a - 1) * 3 ^ b * m := by
      have := m_pos61 ha hb hm
      positivity
    nlinarith [h1, hpos]
  have hk0 : k ≠ 0 := by
    intro e
    apply h0h
    rw [← ZMod.natCast_zmod_val h, hk, e]
    simp
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  interval_cases k
  calc h = ((h.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m)) :=
        (ZMod.natCast_zmod_val h).symm
  _ = h061 a b m := congrArg
        (fun k : ℕ => (k : ZMod (2 ^ a * 3 ^ b * m)))
        (by rw [hk]; simp [h061])

include ha hb hm in
/-- 三阶子群 `T₃ = ⟨t061⟩`。 -/
def U361 (a b m : ℕ) : AddSubgroup (ZMod (2 ^ a * 3 ^ b * m)) :=
  AddSubgroup.closure {t061 a b m}

include ha hb hm in
theorem t061_mem_U361 : t061 a b m ∈ U361 a b m :=
  AddSubgroup.subset_closure rfl

include ha hb hm in
theorem mem_U361_iff {x : ZMod (2 ^ a * 3 ^ b * m)} :
    x ∈ U361 a b m
      ↔ x = 0 ∨ x = t061 a b m ∨ x = 2 * t061 a b m := by
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      right; left; exact hy
    | zero => left; rfl
    | add y z _ _ ihy ihz =>
      have h3 := t061_add_self_add_self ha hb hm (a := a) (b := b)
        (m := m)
      rcases ihy with rfl | rfl | rfl <;>
        rcases ihz with rfl | rfl | rfl <;>
        (try simp only [zero_add, add_zero]) <;>
        (solve
          | (left; linear_combination h3)
          | (left; simp)
          | (right; left; linear_combination h3)
          | (right; left; simp)
          | (right; right; linear_combination h3)
          | (right; right; ring)
          | (right; right; simp))
    | neg y _ ihy =>
      have h3 := t061_add_self_add_self ha hb hm (a := a) (b := b)
        (m := m)
      rcases ihy with rfl | rfl | rfl <;>
        (try simp only [neg_zero]) <;>
        (solve
          | (left; simp)
          | (right; right; linear_combination -h3)
          | (right; left; linear_combination -h3))
  · rintro (rfl | rfl | rfl)
    · exact AddSubgroup.zero_mem _
    · exact t061_mem_U361 ha hb hm
    · have h2t : (2 : ZMod (2 ^ a * 3 ^ b * m)) * t061 a b m
          = t061 a b m + t061 a b m := by ring
      rw [h2t]
      exact AddSubgroup.add_mem _ (t061_mem_U361 ha hb hm) (t061_mem_U361 ha hb hm)

/-! ### 投影 `ρ₂, ρ₃` 与纤维计数 -/

/-- `ρ₂ = castHom` 到 `ZMod (2^a)`。 -/
noncomputable def ρ261 (a b m : ℕ) :
    ZMod (2 ^ a * 3 ^ b * m) →+* ZMod (2 ^ a) :=
  ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

/-- `ρ₃ = castHom` 到 `ZMod (3^b)`。 -/
noncomputable def ρ361 (a b m : ℕ) :
    ZMod (2 ^ a * 3 ^ b * m) →+* ZMod (3 ^ b) :=
  ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

include ha hb hm in
theorem ρ261_apply (l : ZMod (2 ^ a * 3 ^ b * m)) :
    ρ261 a b m l = (l.val : ZMod (2 ^ a)) := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  exact castHom_apply_val61 _ l

include ha hb hm in
theorem ρ361_apply (l : ZMod (2 ^ a * 3 ^ b * m)) :
    ρ361 a b m l = (l.val : ZMod (3 ^ b)) := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  exact castHom_apply_val61 _ l

include ha hb hm in
theorem isUnit_ρ261_of_odd
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 2 ∣ l.val) :
    IsUnit (ρ261 a b m l) := by
  have ha' := ha
  rw [ρ261_apply ha hb hm, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (by omega : 0 < a)]
  exact ((Nat.Prime.coprime_iff_not_dvd
    (by norm_num : Nat.Prime 2)).mpr hl).symm

include ha hb hm in
theorem isUnit_ρ361_of_not_dvd
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 3 ∣ l.val) :
    IsUnit (ρ361 a b m l) := by
  have hb' := hb
  rw [ρ361_apply ha hb hm, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (by omega : 0 < b)]
  exact ((Nat.Prime.coprime_iff_not_dvd
    (by norm_num : Nat.Prime 3)).mpr hl).symm

include ha hb hm in
theorem one_ne_zero_zmod_pow_two61 : (1 : ZMod (2 ^ a)) ≠ 0 := by
  have ha' := ha
  haveI : Fact (1 < 2 ^ a) := ⟨by
    calc 1 < 2 := by norm_num
    _ ≤ 2 ^ a := Nat.le_self_pow (by omega) 2⟩
  exact one_ne_zero

include ha hb hm in
theorem one_ne_zero_zmod_pow_three61 : (1 : ZMod (3 ^ b)) ≠ 0 := by
  have hb' := hb
  haveI : Fact (1 < 3 ^ b) := ⟨by
    calc 1 < 3 := by norm_num
    _ ≤ 3 ^ b := Nat.le_self_pow (by omega) 3⟩
  exact one_ne_zero

include ha hb hm in
/-- 三阶元在 `ρ₂` 下消失。 -/
theorem ρ261_eq_zero_of_order_three
    {t : ZMod (2 ^ a * 3 ^ b * m)} (h3 : t + t + t = 0) :
    ρ261 a b m t = 0 := by
  have ha' := ha
  have h3t : (3 : ZMod (2 ^ a)) * ρ261 a b m t = 0 := by
    have e : ρ261 a b m (t + t + t) = 0 := by rw [h3]; simp
    rw [map_add, map_add] at e
    have h3' : (3 : ZMod (2 ^ a)) * ρ261 a b m t
        = ρ261 a b m t + ρ261 a b m t + ρ261 a b m t := by ring
    rw [h3', e]
  have hunit : IsUnit (3 : ZMod (2 ^ a)) := by
    rw [show (3 : ZMod (2 ^ a)) = ((3 : ℕ) : ZMod (2 ^ a)) by
      norm_num, ZMod.isUnit_iff_coprime,
      Nat.coprime_pow_right_iff (by omega : 0 < a)]
    decide
  obtain ⟨u, hu⟩ := hunit
  have hcan := congrArg
    (fun z => ((u⁻¹ : (ZMod (2 ^ a))ˣ) : ZMod (2 ^ a)) * z) h3t
  simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul,
    mul_zero] at hcan
  exact hcan

include ha hb hm in
/-- 二阶元在 `ρ₃` 下消失。 -/
theorem ρ361_eq_zero_of_order_two
    {h : ZMod (2 ^ a * 3 ^ b * m)} (h2 : h + h = 0) :
    ρ361 a b m h = 0 := by
  have hb' := hb
  have h2h : (2 : ZMod (3 ^ b)) * ρ361 a b m h = 0 := by
    have e : ρ361 a b m (h + h) = 0 := by rw [h2]; simp
    rw [map_add] at e
    have h2' : (2 : ZMod (3 ^ b)) * ρ361 a b m h
        = ρ361 a b m h + ρ361 a b m h := by ring
    rw [h2', e]
  have hunit : IsUnit (2 : ZMod (3 ^ b)) := by
    rw [show (2 : ZMod (3 ^ b)) = ((2 : ℕ) : ZMod (3 ^ b)) by
      norm_num, ZMod.isUnit_iff_coprime,
      Nat.coprime_pow_right_iff (by omega : 0 < b)]
    decide
  obtain ⟨u, hu⟩ := hunit
  have hcan := congrArg
    (fun z => ((u⁻¹ : (ZMod (3 ^ b))ˣ) : ZMod (3 ^ b)) * z) h2h
  simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul,
    mul_zero] at hcan
  exact hcan

include ha hb hm in
theorem ρ361_t061_ne_zero : ρ361 a b m (t061 a b m) ≠ 0 := by
  have hb' := hb
  rw [ρ361_apply ha hb hm, t061_val ha hb hm (m_pos61 ha hb hm)]
  intro e
  have hv := congrArg ZMod.val e
  rw [ZMod.val_natCast, ZMod.val_zero] at hv
  have hdvd : 3 ^ b ∣ 2 ^ a * 3 ^ (b - 1) * m :=
    Nat.dvd_of_mod_eq_zero hv
  have hle := Nat.factorization_le_iff_dvd
    (by positivity : (3 ^ b) ≠ 0)
    (by
      have hpos := m_pos61 ha hb hm
      positivity : (2 ^ a * 3 ^ (b - 1) * m) ≠ 0) |>.mpr hdvd
  have h3 := hle 3
  rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3),
    Nat.factorization_mul (by positivity)
      (by
        have hpos := m_pos61 ha hb hm
        positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3),
    Nat.factorization_eq_zero_of_not_dvd
      (not_three_dvd_m61 ha hb hm)] at h3
  simp at h3
  omega

include ha hb hm in
/-- kind T 奇行 ⇒ `ρ₂` 纤维基数被 3 整除。 -/
theorem three_dvd_fiber_card_ρ261
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 2 ∣ l.val)
    (hT : SquareBatch60A1.KindT D l) (w : ZMod (2 ^ a)) :
    3 ∣ (D.filter (fun d => ρ261 a b m d = w)).card := by
  haveI : NeZero (2 ^ a) := ⟨by positivity⟩
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  obtain ⟨t, y₁, y₂, ht3, ht0, hM⟩ := hT
  rw [fiber_card_eq_count61 (ρ261 a b m)
    (isUnit_ρ261_of_odd ha hb hm hl) w, hM]
  have hρt : ρ261 a b m t = 0 :=
    ρ261_eq_zero_of_order_three ha hb hm ht3
  have hρ2t : ρ261 a b m (2 * t) = 0 := by
    rw [map_mul, hρt, mul_zero]
  have hmap : ({y₁, y₁ + t, y₁ + 2 * t, y₂, y₂ + t,
        y₂ + 2 * t} :
        Multiset (ZMod (2 ^ a * 3 ^ b * m))).map (ρ261 a b m)
      = {ρ261 a b m y₁, ρ261 a b m y₁, ρ261 a b m y₁,
        ρ261 a b m y₂, ρ261 a b m y₂, ρ261 a b m y₂} := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, map_add, map_mul, hρt, mul_zero,
      add_zero]
  rw [hmap]
  classical
  simp only [Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton]
  split_ifs <;> omega

include ha hb hm in
/-- kind A 互素 3 行 ⇒ `ρ₃` 纤维基数偶。 -/
theorem two_dvd_fiber_card_ρ361
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 3 ∣ l.val)
    (hA : SquareBatch60A1.KindA D l) (w : ZMod (3 ^ b)) :
    2 ∣ (D.filter (fun d => ρ361 a b m d = w)).card := by
  haveI : NeZero (3 ^ b) := ⟨by positivity⟩
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  obtain ⟨h, x₁, x₂, x₃, hh2, hh0, hM⟩ := hA
  rw [fiber_card_eq_count61 (ρ361 a b m)
    (isUnit_ρ361_of_not_dvd ha hb hm hl) w, hM]
  have hρh : ρ361 a b m h = 0 :=
    ρ361_eq_zero_of_order_two ha hb hm hh2
  have hmap : ({x₁, x₁ + h, x₂, x₂ + h, x₃, x₃ + h} :
        Multiset (ZMod (2 ^ a * 3 ^ b * m))).map (ρ361 a b m)
      = {ρ361 a b m x₁, ρ361 a b m x₁, ρ361 a b m x₂,
        ρ361 a b m x₂, ρ361 a b m x₃, ρ361 a b m x₃} := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, map_add, hρh, add_zero]
  rw [hmap]
  classical
  simp only [Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton]
  split_ifs <;> omega

include ha hb hm in
/-- `ρ₂` 纤维基数恰 3。 -/
theorem fiber_card_ρ261_eq_three
    (hD : D.card = 6) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 2 ∣ l.val)
    (hT : SquareBatch60A1.KindT D l)
    {x : ZMod (2 ^ a * 3 ^ b * m)} (hx : x ∈ D) :
    (D.filter (fun d => ρ261 a b m d = ρ261 a b m x)).card
      = 3 := by
  classical
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  have hdvd := three_dvd_fiber_card_ρ261 ha hb hm hl hT (ρ261 a b m x)
  have hpos : 0 <
      (D.filter (fun d => ρ261 a b m d = ρ261 a b m x)).card := by
    apply Finset.card_pos.mpr
    exact ⟨x, by simp [hx]⟩
  have hle :
      (D.filter (fun d => ρ261 a b m d = ρ261 a b m x)).card
        ≤ 6 := by
    calc _ ≤ D.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
    _ = 6 := hD
  have hne6 :
      (D.filter (fun d => ρ261 a b m d = ρ261 a b m x)).card
        ≠ 6 := by
    intro h6
    have hfilter :
        D.filter (fun d => ρ261 a b m d = ρ261 a b m x) = D :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [hD, h6])
    have hall : ∀ d ∈ D, ρ261 a b m d = ρ261 a b m x := by
      intro d hd
      have hdmem :
          d ∈ D.filter (fun d => ρ261 a b m d = ρ261 a b m x) := by
        rw [hfilter]; exact hd
      exact (Finset.mem_filter.mp hdmem).2
    have hx0 : ρ261 a b m x = 0 := by
      have h0 := hall 0 h0D
      simpa using h0.symm
    obtain ⟨d, hd, hd0⟩ :=
      exists_mem_map_ne_zero_of_primitive61 (ρ261 a b m)
        (by rw [map_one]; exact one_ne_zero_zmod_pow_two61 ha hb hm)
        hDprim
    exact hd0 (by rw [hall d hd, hx0])
  obtain ⟨k, hk⟩ := hdvd
  omega

include ha hb hm in
/-- kind T 多重集在 `+t` 平移下不变（一般 `m`）。 -/
theorem kindT_map_add_self61
    {l t y₁ y₂ : ZMod (2 ^ a * 3 ^ b * m)}
    (ht3 : t + t + t = 0)
    (hM : D.val.map (l * ·)
      = {y₁, y₁ + t, y₁ + 2 * t, y₂, y₂ + t, y₂ + 2 * t}) :
    (D.val.map (l * ·)).map (· + t) = D.val.map (l * ·) := by
  classical
  rw [hM]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton]
  have e1 : y₁ + 2 * t + t = y₁ := by linear_combination ht3
  have e2 : y₂ + 2 * t + t = y₂ := by linear_combination ht3
  have e3 : y₁ + t + t = y₁ + 2 * t := by ring
  have e4 : y₂ + t + t = y₂ + 2 * t := by ring
  rw [e1, e2, e3, e4]
  rw [Multiset.ext]
  intro z
  simp only [Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> omega

include ha hb hm in
/-- 计数在平移下不变。 -/
theorem count_map_add61 {M : Multiset (ZMod (3 ^ b))}
    (z c : ZMod (3 ^ b)) :
    (M.map (· + c)).count (z + c) = M.count z := by
  classical
  induction M using Multiset.induction with
  | empty => simp
  | cons x M ih =>
    simp only [Multiset.map_cons, Multiset.count_cons]
    by_cases hxz : x = z
    · subst hxz
      simp [ih]
    · have hne : x + c ≠ z + c :=
        fun e => hxz (add_right_cancel e)
      simp [hxz, hne, ih]

include ha hb hm in
/-- `ρ₃` 纤维基数恰 2（`(4,2)` 型由 kind T 行排除，
一般 `m`）。 -/
theorem fiber_card_ρ361_eq_two
    (hD : D.card = 6) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 3 ∣ l.val)
    (hA : SquareBatch60A1.KindA D l)
    {l' : ZMod (2 ^ a * 3 ^ b * m)}
    (hT : SquareBatch60A1.KindT D l')
    {x : ZMod (2 ^ a * 3 ^ b * m)} (hx : x ∈ D) :
    (D.filter (fun d => ρ361 a b m d = ρ361 a b m x)).card
      = 2 := by
  classical
  haveI : NeZero (3 ^ b) := ⟨by positivity⟩
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  have hdvd := two_dvd_fiber_card_ρ361 ha hb hm hl hA (ρ361 a b m x)
  have hpos : 0 <
      (D.filter (fun d => ρ361 a b m d = ρ361 a b m x)).card := by
    apply Finset.card_pos.mpr
    exact ⟨x, by simp [hx]⟩
  have hle :
      (D.filter (fun d => ρ361 a b m d = ρ361 a b m x)).card
        ≤ 6 := by
    calc _ ≤ D.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
    _ = 6 := hD
  have hne6 :
      (D.filter (fun d => ρ361 a b m d = ρ361 a b m x)).card
        ≠ 6 := by
    intro h6
    have hfilter :
        D.filter (fun d => ρ361 a b m d = ρ361 a b m x) = D :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [hD, h6])
    have hall : ∀ d ∈ D, ρ361 a b m d = ρ361 a b m x := by
      intro d hd
      have hdmem :
          d ∈ D.filter (fun d => ρ361 a b m d = ρ361 a b m x) := by
        rw [hfilter]; exact hd
      exact (Finset.mem_filter.mp hdmem).2
    have hx0 : ρ361 a b m x = 0 := by
      have h0 := hall 0 h0D
      simpa using h0.symm
    obtain ⟨d, hd, hd0⟩ :=
      exists_mem_map_ne_zero_of_primitive61 (ρ361 a b m)
        (by rw [map_one]; exact one_ne_zero_zmod_pow_three61 ha hb hm)
        hDprim
    exact hd0 (by rw [hall d hd, hx0])
  have hne4 :
      (D.filter (fun d => ρ361 a b m d = ρ361 a b m x)).card
        ≠ 4 := by
    intro h4
    obtain ⟨t, y₁, y₂, ht3, ht0, hM⟩ := hT
    have hρt_ne : ρ361 a b m t ≠ 0 := by
      rcases eq_t061_or_two_t061 ha hb hm ht3 ht0 with rfl | rfl
      · exact ρ361_t061_ne_zero ha hb hm
      · rw [map_mul]
        have hρ2 : ρ361 a b m (2 : ZMod (2 ^ a * 3 ^ b * m)) = 2 :=
          map_ofNat _ _
        rw [hρ2]
        intro e
        have hunit : IsUnit (2 : ZMod (3 ^ b)) := by
          rw [show (2 : ZMod (3 ^ b))
              = ((2 : ℕ) : ZMod (3 ^ b)) by norm_num,
            ZMod.isUnit_iff_coprime,
            Nat.coprime_pow_right_iff (by omega : 0 < b)]
          decide
        haveI : Nontrivial (ZMod (3 ^ b)) := by
          haveI : Fact (1 < 3 ^ b) := ⟨by
            calc 1 < 3 := by norm_num
            _ ≤ 3 ^ b := Nat.le_self_pow (by omega) 3⟩
          infer_instance
        apply ρ361_t061_ne_zero ha hb hm
        obtain ⟨u, hu⟩ := hunit
        have hcan := congrArg
          (fun z => ((u⁻¹ : (ZMod (3 ^ b))ˣ) : ZMod (3 ^ b)) * z)
          e
        simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul,
          mul_zero] at hcan
        exact hcan
    set M := (D.val.map (l' * ·)).map (ρ361 a b m) with hMdef
    set z := ρ361 a b m l' * ρ361 a b m x with hzdef
    have hcount_ge : 4 ≤ M.count z := by
      rw [hMdef, Multiset.map_map, count_map_eq_card_filter61]
      calc 4 = (D.filter
              (fun d => ρ361 a b m d = ρ361 a b m x)).card :=
            h4.symm
      _ ≤ (D.filter
              (fun d => ρ361 a b m (l' * d) = z)).card := by
          apply Finset.card_le_card
          intro d hd
          rw [Finset.mem_filter] at hd ⊢
          refine ⟨hd.1, ?_⟩
          rw [map_mul, hd.2, hzdef]
    have hcount_shift : ∀ w : ZMod (3 ^ b),
        M.count (w + ρ361 a b m t) = M.count w := by
      intro w
      have e : M.map (· + ρ361 a b m t) = M := by
        calc M.map (· + ρ361 a b m t)
            = ((D.val.map (l' * ·)).map (· + t)).map
                (ρ361 a b m) := by
              rw [hMdef, Multiset.map_map, Multiset.map_map]
              conv_rhs => rw [Multiset.map_map, Multiset.map_map]
              apply Multiset.map_congr rfl
              intro d _
              simp [map_add]
        _ = M := by
              rw [hMdef, kindT_map_add_self61 ha hb hm ht3 hM]
      calc M.count (w + ρ361 a b m t)
          = (M.map (· + ρ361 a b m t)).count
              (w + ρ361 a b m t) := by rw [e]
      _ = M.count w := count_map_add61 ha hb hm w (ρ361 a b m t)
    have hc1 : M.count (z + ρ361 a b m t) = M.count z :=
      hcount_shift z
    have hc2 : M.count (z + 2 * ρ361 a b m t) = M.count z := by
      have e : z + 2 * ρ361 a b m t
          = (z + ρ361 a b m t) + ρ361 a b m t := by ring
      rw [e, hcount_shift, hc1]
    have hdistinct : z ≠ z + ρ361 a b m t
        ∧ z ≠ z + 2 * ρ361 a b m t
        ∧ z + ρ361 a b m t ≠ z + 2 * ρ361 a b m t := by
      refine ⟨?_, ?_, ?_⟩
      · intro e
        apply hρt_ne
        have e' : z + ρ361 a b m t = z + 0 := by
          rw [← e, add_zero]
        exact add_left_cancel e'
      · intro e
        have h2 : (2 : ZMod (3 ^ b)) * ρ361 a b m t = 0 := by
          have e' : z + 2 * ρ361 a b m t = z + 0 := by
            rw [← e, add_zero]
          exact add_left_cancel e'
        have hunit : IsUnit (2 : ZMod (3 ^ b)) := by
          rw [show (2 : ZMod (3 ^ b))
              = ((2 : ℕ) : ZMod (3 ^ b)) by norm_num,
            ZMod.isUnit_iff_coprime,
            Nat.coprime_pow_right_iff (by omega : 0 < b)]
          decide
        haveI : Nontrivial (ZMod (3 ^ b)) := by
          haveI : Fact (1 < 3 ^ b) := ⟨by
            calc 1 < 3 := by norm_num
            _ ≤ 3 ^ b := Nat.le_self_pow (by omega) 3⟩
          infer_instance
        apply hρt_ne
        obtain ⟨u, hu⟩ := hunit
        have hcan := congrArg
          (fun z => ((u⁻¹ : (ZMod (3 ^ b))ˣ) : ZMod (3 ^ b)) * z)
          h2
        simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul,
          mul_zero] at hcan
        exact hcan
      · intro e
        apply hρt_ne
        have e' : (z + ρ361 a b m t) + ρ361 a b m t
            = (z + ρ361 a b m t) + 0 := by
          rw [add_zero]
          linear_combination -e
        exact add_left_cancel e'
    have hsum_le : M.count z + M.count (z + ρ361 a b m t)
        + M.count (z + 2 * ρ361 a b m t) ≤ 6 := by
      have hcardM : M.card = 6 := by
        rw [hMdef, Multiset.card_map, Multiset.card_map]
        exact hD
      have hsum := Multiset.toFinset_sum_count_eq M
      rw [hcardM] at hsum
      have hsub : ({z, z + ρ361 a b m t,
          z + 2 * ρ361 a b m t} : Finset (ZMod (3 ^ b)))
          ⊆ M.toFinset := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [Multiset.mem_toFinset, ← Multiset.count_pos]
        rcases hw with rfl | rfl | rfl
        · omega
        · rw [hc1]; omega
        · rw [hc2]; omega
      calc M.count z + M.count (z + ρ361 a b m t)
            + M.count (z + 2 * ρ361 a b m t)
          = ∑ w ∈ ({z, z + ρ361 a b m t,
              z + 2 * ρ361 a b m t} : Finset (ZMod (3 ^ b))),
              M.count w := by
            rw [Finset.sum_insert (by
              simp [hdistinct.1, hdistinct.2.1]),
              Finset.sum_insert (by simp [hdistinct.2.2]),
              Finset.sum_singleton]
            ring
      _ ≤ ∑ w ∈ M.toFinset, M.count w :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun w _ _ => Nat.zero_le _)
      _ = 6 := hsum
    omega
  obtain ⟨k, hk⟩ := hdvd
  omega

/-! ### collapsing `q = 2`：一切奇行 kind T ⇒ 三阶周期 -/

include ha hb hm in
/-- kind T 行的两个三角形 `ρ₂` 值不同（一般 `m`）。 -/
theorem ρ261_triangles_ne61
    (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 2 ∣ l.val)
    {t y₁ y₂ : ZMod (2 ^ a * 3 ^ b * m)}
    (ht3 : t + t + t = 0)
    (hM : D.val.map (l * ·)
      = {y₁, y₁ + t, y₁ + 2 * t, y₂, y₂ + t, y₂ + 2 * t}) :
    ρ261 a b m y₁ ≠ ρ261 a b m y₂ := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  intro hv
  have hρt : ρ261 a b m t = 0 :=
    ρ261_eq_zero_of_order_three ha hb hm ht3
  have hρ2t : ρ261 a b m (2 * t) = 0 := by
    rw [map_mul, hρt, mul_zero]
  have hall : ∀ d ∈ D, ρ261 a b m d = 0 := by
    intro d hd
    have hmem : l * d ∈ D.val.map (l * ·) := by
      rw [Multiset.mem_map]
      exact ⟨d, hd, rfl⟩
    rw [hM] at hmem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hmem
    have hρld : ρ261 a b m (l * d) = ρ261 a b m y₁ := by
      rcases hmem with e | e | e | e | e | e <;>
        have hce := congrArg (ρ261 a b m) e <;>
        simp only [map_add, map_mul, hρt, mul_zero, add_zero]
          at hce ⊢ <;>
        (solve
          | exact hce
          | rw [hce, hv])
    have hρy₁ : ρ261 a b m y₁ = 0 := by
      have hmem0 : l * (0 : ZMod (2 ^ a * 3 ^ b * m))
          ∈ D.val.map (l * ·) := by
        rw [Multiset.mem_map]
        exact ⟨0, h0D, rfl⟩
      rw [hM] at hmem0
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hmem0
      rcases hmem0 with e | e | e | e | e | e <;>
        have hce := congrArg (ρ261 a b m) e <;>
        simp only [mul_zero, map_zero, map_add, map_mul, hρt,
          mul_zero, add_zero] at hce <;>
        (solve
          | exact hce.symm
          | rw [hv]; exact hce.symm)
    rw [hρy₁] at hρld
    rw [map_mul] at hρld
    have hunit := isUnit_ρ261_of_odd ha hb hm hl
    haveI : Nontrivial (ZMod (2 ^ a)) := by
      haveI : Fact (1 < 2 ^ a) := ⟨by
        calc 1 < 2 := by norm_num
        _ ≤ 2 ^ a := Nat.le_self_pow (by omega) 2⟩
      infer_instance
    obtain ⟨u, hu⟩ := hunit
    have hcan := congrArg
      (fun z => ((u⁻¹ : (ZMod (2 ^ a))ˣ) : ZMod (2 ^ a)) * z)
      hρld
    simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul,
      mul_zero] at hcan
    exact hcan
  obtain ⟨d, hd, hd0⟩ :=
    exists_mem_map_ne_zero_of_primitive61 (ρ261 a b m)
      (by rw [map_one]; exact one_ne_zero_zmod_pow_two61 ha hb hm)
      hDprim
  exact hd0 (hall d hd)

include ha hb hm in
/-- 奇行 kind T：同一 `ρ₂` 纤维两点的差像落在 `T₃`
（同三角形论证，一般 `m`）。 -/
theorem mul_sub_mem_U361
    (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 2 ∣ l.val)
    (hT : SquareBatch60A1.KindT D l)
    {d d' : ZMod (2 ^ a * 3 ^ b * m)}
    (hd : d ∈ D) (hd' : d' ∈ D)
    (hρeq : ρ261 a b m d = ρ261 a b m d') :
    l * (d - d') ∈ U361 a b m := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  obtain ⟨t, y₁, y₂, ht3, ht0, hM⟩ := hT
  have hvne := ρ261_triangles_ne61 ha hb hm h0D hDprim hl ht3 hM
  have hρt : ρ261 a b m t = 0 :=
    ρ261_eq_zero_of_order_three ha hb hm ht3
  have htU : t ∈ U361 a b m := by
    rcases eq_t061_or_two_t061 ha hb hm ht3 ht0 with rfl | rfl
    · exact t061_mem_U361 ha hb hm
    · exact (mem_U361_iff ha hb hm).mpr (Or.inr (Or.inr rfl))
  have hrep : ∀ z ∈ D.val.map (l * ·),
      (∃ k : ℤ, z = y₁ + k • t) ∨ (∃ k : ℤ, z = y₂ + k • t) := by
    intro z hz
    rw [hM] at hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, by simp⟩
    · exact Or.inl ⟨1, by simp⟩
    · refine Or.inl ⟨2, ?_⟩
      rw [zsmul_eq_mul]
      push_cast
      ring
    · exact Or.inr ⟨0, by simp⟩
    · exact Or.inr ⟨1, by simp⟩
    · refine Or.inr ⟨2, ?_⟩
      rw [zsmul_eq_mul]
      push_cast
      ring
  have hρrep : ∀ {z y : ZMod (2 ^ a * 3 ^ b * m)} {k : ℤ},
      z = y + k • t → ρ261 a b m z = ρ261 a b m y := by
    intro z y k hz
    rw [hz, map_add, map_zsmul, hρt, smul_zero, add_zero]
  have hmem : l * d ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨d, hd, rfl⟩
  have hmem' : l * d' ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨d', hd', rfl⟩
  have hρeq' : ρ261 a b m (l * d) = ρ261 a b m (l * d') := by
    rw [map_mul, map_mul, hρeq]
  rcases hrep _ hmem with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    rcases hrep _ hmem' with ⟨k', hk'⟩ | ⟨k', hk'⟩
  · have e : l * (d - d') = (k - k') • t := by
      have h1 : l * d - l * d' = (k - k') • t := by
        rw [hk, hk']
        module
      calc l * (d - d') = l * d - l * d' := by ring
      _ = (k - k') • t := h1
    rw [e]
    exact zsmul_mem htU _
  · exfalso
    apply hvne
    rw [← hρrep hk, hρeq', hρrep hk']
  · exfalso
    apply hvne
    rw [← hρrep hk', ← hρeq', hρrep hk]
  · have e : l * (d - d') = (k - k') • t := by
      have h1 : l * d - l * d' = (k - k') • t := by
        rw [hk, hk']
        module
      calc l * (d - d') = l * d - l * d' := by ring
      _ = (k - k') • t := h1
    rw [e]
    exact zsmul_mem htU _

include ha hb hm in
/-- **Lemma 10.10(a)（`q = 2`，一般 `m`）**：一切奇行
kind T ⇒ `D` 有三阶周期。 -/
theorem period_three_of_forall_odd_row_kindT61
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hT : ∀ l, IsRow61 S l → ¬ 2 ∣ l.val →
      SquareBatch60A1.KindT D l) :
    ∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ D ↔ x + t ∈ D := by
  classical
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  obtain ⟨s₁, hs₁, hs₁2⟩ := exists_mem_not_dvd_of_primitive61
    (q := 2) (by norm_num) (two_dvd_N61 ha hb hm) hSprim
  have hs₁0 : s₁ ≠ 0 := by
    intro e; apply hs₁2; rw [e]; simp
  have hrow₁ : IsRow61 S s₁ :=
    ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm, by simp⟩
  set D0 := D.filter (fun d => ρ261 a b m d = 0) with hD0def
  have hD0card : D0.card = 3 := by
    have h := fiber_card_ρ261_eq_three ha hb hm hD h0D hDprim hs₁2
      (hT s₁ hrow₁ hs₁2) h0D
    simpa [hD0def] using h
  obtain ⟨d₁, hd₁, hd₁0⟩ :=
    exists_mem_map_ne_zero_of_primitive61 (ρ261 a b m)
      (by rw [map_one]; exact one_ne_zero_zmod_pow_two61 ha hb hm)
      hDprim
  set v := ρ261 a b m d₁ with hvdef
  set D1 := D.filter (fun d => ρ261 a b m d = v) with hD1def
  have hD1card : D1.card = 3 :=
    fiber_card_ρ261_eq_three ha hb hm hD h0D hDprim hs₁2
      (hT s₁ hrow₁ hs₁2) hd₁
  have hdisj : Disjoint D0 D1 := by
    rw [Finset.disjoint_left]
    intro y hy0 hy1
    have e0 : ρ261 a b m y = 0 := (Finset.mem_filter.mp hy0).2
    have e1 : ρ261 a b m y = v := (Finset.mem_filter.mp hy1).2
    exact hd₁0 (by rw [← e1, e0])
  have hunion : D0 ∪ D1 = D := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset
        (by rw [hD0def]; exact Finset.filter_subset _ _)
        (by rw [hD1def]; exact Finset.filter_subset _ _)
    · rw [hD, Finset.card_union_of_disjoint hdisj, hD0card,
        hD1card]
  set U3fin : Finset (ZMod (2 ^ a * 3 ^ b * m)) :=
    {0, t061 a b m, 2 * t061 a b m} with hU3findef
  have ht0ne : t061 a b m ≠ 0 := t061_ne_zero ha hb hm
  have h2t0ne : 2 * t061 a b m ≠ 0 := by
    intro e
    apply ht0ne
    have h3 := t061_add_self_add_self ha hb hm (a := a) (b := b)
      (m := m)
    linear_combination h3 - e
  have ht02t0 : t061 a b m ≠ 2 * t061 a b m := by
    intro e
    apply ht0ne
    linear_combination -e
  have hU3card : U3fin.card = 3 := by
    rw [hU3findef]
    simp [Finset.card_insert_of_notMem, ht0ne, h2t0ne, ht02t0,
      Ne.symm ht0ne, Ne.symm h2t0ne, Ne.symm ht02t0]
  have hmemU3fin : ∀ x, x ∈ U3fin ↔ x ∈ U361 a b m := by
    intro x
    rw [hU3findef, mem_U361_iff ha hb hm]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hD0sub : D0 ⊆ U3fin := by
    intro d hd
    rw [hmemU3fin]
    have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
    have hd0 : ρ261 a b m d = 0 := (Finset.mem_filter.mp hd).2
    have h := mem_of_forall_row_mul_mem61 (q := 2) (by norm_num)
      (two_dvd_N61 ha hb hm) hSprim
      (U := U361 a b m) (x := d)
      (fun l hlrow hlodd => by
        have hsub := mul_sub_mem_U361 ha hb hm h0D hDprim hlodd
          (hT l hlrow hlodd) hdD h0D (by rw [hd0]; simp)
        simpa using hsub)
    exact h
  have hD0eq : D0 = U3fin :=
    Finset.eq_of_subset_of_card_le hD0sub
      (by rw [hU3card, hD0card])
  have hD1sub : D1 ⊆ U3fin.image (d₁ + ·) := by
    intro x hx
    have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
    have hxv : ρ261 a b m x = v := (Finset.mem_filter.mp hx).2
    have hdiffU : x - d₁ ∈ U361 a b m :=
      mem_of_forall_row_mul_mem61 (q := 2) (by norm_num)
        (two_dvd_N61 ha hb hm) hSprim
        (fun l hlrow hlodd =>
          mul_sub_mem_U361 ha hb hm h0D hDprim hlodd
            (hT l hlrow hlodd) hxD hd₁ (by rw [hxv]))
    rw [Finset.mem_image]
    exact ⟨x - d₁, (hmemU3fin _).mpr hdiffU, by abel⟩
  have himagecard : (U3fin.image (d₁ + ·)).card = 3 := by
    rw [Finset.card_image_of_injective _
      (fun x y h => add_left_cancel h), hU3card]
  have hD1eq : D1 = U3fin.image (d₁ + ·) :=
    Finset.eq_of_subset_of_card_le hD1sub
      (by rw [himagecard, hD1card])
  refine ⟨t061 a b m, t061_add_self_add_self ha hb hm, ht0ne, ?_⟩
  apply period_iff_of_invariant_three61
    (t061_add_self_add_self ha hb hm)
  intro x hx
  have hx01 : x ∈ D0 ∪ D1 := by rw [hunion]; exact hx
  rcases Finset.mem_union.mp hx01 with hx0 | hx1
  · have hxU : x ∈ U361 a b m := (hmemU3fin x).mp (by
      rw [← hD0eq]; exact hx0)
    have hxD0 : x + t061 a b m ∈ D0 := by
      rw [hD0eq]
      exact (hmemU3fin _).mpr
        (AddSubgroup.add_mem _ hxU (t061_mem_U361 ha hb hm))
    exact (Finset.mem_filter.mp hxD0).1
  · rw [hD1eq, Finset.mem_image] at hx1
    obtain ⟨u, hu, rfl⟩ := hx1
    have huU : u ∈ U361 a b m := (hmemU3fin u).mp hu
    have hmem : d₁ + u + t061 a b m ∈ D1 := by
      rw [hD1eq, Finset.mem_image]
      exact ⟨u + t061 a b m,
        (hmemU3fin _).mpr
          (AddSubgroup.add_mem _ huU (t061_mem_U361 ha hb hm)), by abel⟩
    exact (Finset.mem_filter.mp hmem).1

/-! ### collapsing `q = 3`：一切互素 3 行 kind A ⇒ 二阶周期 -/

include ha hb hm in
/-- `ρ₃(lD)` 中每个值计数至多 2（一般 `m`）。 -/
theorem count_ρ361_le_two61
    (hD : D.card = 6) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 3 ∣ l.val)
    (hA : SquareBatch60A1.KindA D l)
    {l' : ZMod (2 ^ a * 3 ^ b * m)}
    (hT : SquareBatch60A1.KindT D l') (z : ZMod (3 ^ b)) :
    ((D.val.map (l * ·)).map (ρ361 a b m)).count z ≤ 2 := by
  classical
  haveI : NeZero (3 ^ b) := ⟨by positivity⟩
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  by_cases hz : z ∈ (D.val.map (l * ·)).map (ρ361 a b m)
  · rw [Multiset.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [Multiset.mem_map] at hy
    obtain ⟨d, hd, rfl⟩ := hy
    have hcount : ((D.val.map (l * ·)).map (ρ361 a b m)).count
          (ρ361 a b m (l * d)) = 2 := by
      rw [map_mul, ← fiber_card_eq_count61 (ρ361 a b m)
        (isUnit_ρ361_of_not_dvd ha hb hm hl) (ρ361 a b m d)]
      exact fiber_card_ρ361_eq_two ha hb hm hD h0D hDprim hl hA hT hd
    rw [hcount]
  · rw [Multiset.count_eq_zero_of_notMem hz]
    exact Nat.zero_le 2

include ha hb hm in
/-- kind A 行的三个对径对 `ρ₃` 值两两不同（一般 `m`）。 -/
theorem ρ361_pairs_ne61
    (hD : D.card = 6) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 3 ∣ l.val)
    {h x₁ x₂ x₃ : ZMod (2 ^ a * 3 ^ b * m)}
    (hh2 : h + h = 0) (hh0 : h ≠ 0)
    (hM : D.val.map (l * ·)
      = {x₁, x₁ + h, x₂, x₂ + h, x₃, x₃ + h})
    {l' : ZMod (2 ^ a * 3 ^ b * m)}
    (hT : SquareBatch60A1.KindT D l') :
    ρ361 a b m x₁ ≠ ρ361 a b m x₂
      ∧ ρ361 a b m x₁ ≠ ρ361 a b m x₃
      ∧ ρ361 a b m x₂ ≠ ρ361 a b m x₃ := by
  classical
  haveI : NeZero (3 ^ b) := ⟨by positivity⟩
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  have hA : SquareBatch60A1.KindA D l :=
    ⟨h, x₁, x₂, x₃, hh2, hh0, hM⟩
  have hρh : ρ361 a b m h = 0 :=
    ρ361_eq_zero_of_order_two ha hb hm hh2
  have hmap : (D.val.map (l * ·)).map (ρ361 a b m)
      = {ρ361 a b m x₁, ρ361 a b m x₁, ρ361 a b m x₂,
        ρ361 a b m x₂, ρ361 a b m x₃, ρ361 a b m x₃} := by
    rw [hM]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, map_add, hρh, add_zero]
  have hcount_le := fun z => count_ρ361_le_two61 ha hb hm hD h0D
    hDprim hl hA hT z
  refine ⟨?_, ?_, ?_⟩ <;> intro hv
  · have hge : 4 ≤ ((D.val.map (l * ·)).map
        (ρ361 a b m)).count (ρ361 a b m x₁) := by
      rw [hmap]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton]
      split_ifs <;> omega
    have hle := hcount_le (ρ361 a b m x₁)
    omega
  · have hge : 4 ≤ ((D.val.map (l * ·)).map
        (ρ361 a b m)).count (ρ361 a b m x₁) := by
      rw [hmap]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton]
      split_ifs <;> omega
    have hle := hcount_le (ρ361 a b m x₁)
    omega
  · have hge : 4 ≤ ((D.val.map (l * ·)).map
        (ρ361 a b m)).count (ρ361 a b m x₂) := by
      rw [hmap]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton]
      split_ifs <;> omega
    have hle := hcount_le (ρ361 a b m x₂)
    omega

include ha hb hm in
/-- 互素 3 行 kind A：同一 `ρ₃` 纤维两点差的二倍像为零
（同对径对论证，一般 `m`）。 -/
theorem mul_two_sub_eq_zero61
    (hD : D.card = 6) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 3 ∣ l.val)
    (hA : SquareBatch60A1.KindA D l)
    {l' : ZMod (2 ^ a * 3 ^ b * m)}
    (hT : SquareBatch60A1.KindT D l')
    {d d' : ZMod (2 ^ a * 3 ^ b * m)}
    (hd : d ∈ D) (hd' : d' ∈ D)
    (hρeq : ρ361 a b m d = ρ361 a b m d') :
    l * (2 * (d - d')) = 0 := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  obtain ⟨h, x₁, x₂, x₃, hh2, hh0, hM⟩ := hA
  obtain ⟨hv12, hv13, hv23⟩ := ρ361_pairs_ne61 ha hb hm hD h0D
    hDprim hl hh2 hh0 hM hT
  have hρh : ρ361 a b m h = 0 :=
    ρ361_eq_zero_of_order_two ha hb hm hh2
  have hrep : ∀ z ∈ D.val.map (l * ·),
      (∃ k : ℤ, z = x₁ + k • h) ∨ (∃ k : ℤ, z = x₂ + k • h)
        ∨ (∃ k : ℤ, z = x₃ + k • h) := by
    intro z hz
    rw [hM] at hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, by simp⟩
    · exact Or.inl ⟨1, by simp⟩
    · exact Or.inr (Or.inl ⟨0, by simp⟩)
    · exact Or.inr (Or.inl ⟨1, by simp⟩)
    · exact Or.inr (Or.inr ⟨0, by simp⟩)
    · exact Or.inr (Or.inr ⟨1, by simp⟩)
  have hρrep : ∀ {z y : ZMod (2 ^ a * 3 ^ b * m)} {k : ℤ},
      z = y + k • h → ρ361 a b m z = ρ361 a b m y := by
    intro z y k hz
    rw [hz, map_add, map_zsmul, hρh, smul_zero, add_zero]
  have hmem : l * d ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨d, hd, rfl⟩
  have hmem' : l * d' ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨d', hd', rfl⟩
  have hρeq' : ρ361 a b m (l * d) = ρ361 a b m (l * d') := by
    rw [map_mul, map_mul, hρeq]
  have hsame : ∀ {y : ZMod (2 ^ a * 3 ^ b * m)} {k k' : ℤ},
      l * d = y + k • h → l * d' = y + k' • h →
      l * (2 * (d - d')) = 0 := by
    intro y k k' hk hk'
    have hdiff : l * d - l * d' = (k - k') • h := by
      rw [hk, hk']
      module
    have h2h : (2 : ℤ) • h = 0 := by
      rw [show (2 : ℤ) • h = h + h by module]
      exact hh2
    calc l * (2 * (d - d')) = (2 : ℤ) • (l * d - l * d') := by
          rw [zsmul_eq_mul]
          push_cast
          ring
    _ = (k - k') • ((2 : ℤ) • h) := by
          rw [hdiff, smul_smul]
          ring_nf
    _ = 0 := by rw [h2h, smul_zero]
  rcases hrep _ hmem with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    rcases hrep _ hmem' with ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨k', hk'⟩
  · exact hsame hk hk'
  · exfalso; exact hv12 (by rw [← hρrep hk, hρeq', hρrep hk'])
  · exfalso; exact hv13 (by rw [← hρrep hk, hρeq', hρrep hk'])
  · exfalso; exact hv12 (by rw [← hρrep hk', ← hρeq', hρrep hk])
  · exact hsame hk hk'
  · exfalso; exact hv23 (by rw [← hρrep hk, hρeq', hρrep hk'])
  · exfalso; exact hv13 (by rw [← hρrep hk', ← hρeq', hρrep hk])
  · exfalso; exact hv23 (by rw [← hρrep hk', ← hρeq', hρrep hk])
  · exact hsame hk hk'

include ha hb hm in
/-- **Lemma 10.10(b)（`q = 3`，一般 `m`）**：一切互素 3 行
kind A（且有 kind T 行排除 `(4,2)` 型）⇒ `D` 有二阶周期。 -/
theorem period_two_of_forall_not_dvd3_row_kindA61
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hA : ∀ l, IsRow61 S l → ¬ 3 ∣ l.val →
      SquareBatch60A1.KindA D l)
    {l' : ZMod (2 ^ a * 3 ^ b * m)} (hl'row : IsRow61 S l')
    (hT : SquareBatch60A1.KindT D l') :
    ∃ t, t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ D ↔ x + t ∈ D := by
  classical
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  obtain ⟨s₁, hs₁, hs₁3⟩ := exists_mem_not_dvd_of_primitive61
    (q := 3) (by norm_num) (three_dvd_N61 ha hb hm) hSprim
  have hs₁0 : s₁ ≠ 0 := by
    intro e; apply hs₁3; rw [e]; simp
  have hrow₁ : IsRow61 S s₁ :=
    ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm, by simp⟩
  refine ⟨h061 a b m, h061_add_self ha hb hm, h061_ne_zero ha hb hm, ?_⟩
  apply period_iff_of_invariant_two61 (h061_add_self ha hb hm)
  intro x hx
  set F := D.filter (fun d => ρ361 a b m d = ρ361 a b m x)
    with hFdef
  have hFcard : F.card = 2 :=
    fiber_card_ρ361_eq_two ha hb hm hD h0D hDprim hs₁3
      (hA s₁ hrow₁ hs₁3) hT hx
  have hxF : x ∈ F := by simp [hFdef, hx]
  obtain ⟨x', hx'F, hx'ne⟩ : ∃ x' ∈ F, x' ≠ x := by
    by_contra hcon
    push Not at hcon
    have hsub : F ⊆ {x} := by
      intro y hy
      simp only [Finset.mem_singleton]
      exact hcon y hy
    have hcardle := Finset.card_le_card hsub
    rw [hFcard] at hcardle
    simp at hcardle
  have hx'D : x' ∈ D := (Finset.mem_filter.mp hx'F).1
  have hρeq : ρ361 a b m x = ρ361 a b m x' :=
    ((Finset.mem_filter.mp hx'F).2).symm
  have h2sub : (2 : ZMod (2 ^ a * 3 ^ b * m)) * (x - x') = 0 := by
    have hmem := mem_of_forall_row_mul_mem61 (q := 3)
      (by norm_num) (three_dvd_N61 ha hb hm) hSprim
      (U := (⊥ : AddSubgroup (ZMod (2 ^ a * 3 ^ b * m))))
      (x := 2 * (x - x'))
      (fun l hlrow hl3 => by
        rw [AddSubgroup.mem_bot]
        exact mul_two_sub_eq_zero61 ha hb hm hD h0D hDprim hl3
          (hA l hlrow hl3) hT hx hx'D hρeq)
    rwa [AddSubgroup.mem_bot] at hmem
  have hsub_ne : x - x' ≠ 0 := by
    intro e
    exact hx'ne (eq_of_sub_eq_zero e).symm
  have hsub_eq : x - x' = h061 a b m := by
    apply eq_h061 ha hb hm _ hsub_ne
    linear_combination h2sub
  have e : x + h061 a b m = x' := by
    have hh := h061_add_self ha hb hm (a := a) (b := b) (m := m)
    linear_combination hsub_eq + hh
  rw [e]
  exact hx'D

/-! ### case3：`σ/τ` 纤维计数矛盾（`a, b ≥ 2`） -/

/-- `σ = castHom` 到 `ZMod (3^(b-1))`。 -/
noncomputable def σ61 (a b m : ℕ) :
    ZMod (2 ^ a * 3 ^ b * m) →+* ZMod (3 ^ (b - 1)) :=
  ZMod.castHom
    (dvd_trans (pow_dvd_pow 3 (Nat.sub_le b 1))
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)) _

/-- `τ = castHom` 到 `ZMod (2^(a-1))`。 -/
noncomputable def τ61 (a b m : ℕ) :
    ZMod (2 ^ a * 3 ^ b * m) →+* ZMod (2 ^ (a - 1)) :=
  ZMod.castHom
    (dvd_trans (pow_dvd_pow 2 (Nat.sub_le a 1))
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) _

include ha hb hm in
theorem σ61_apply (l : ZMod (2 ^ a * 3 ^ b * m)) :
    σ61 a b m l = (l.val : ZMod (3 ^ (b - 1))) := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  exact castHom_apply_val61 _ l

include ha hb hm in
theorem τ61_apply (l : ZMod (2 ^ a * 3 ^ b * m)) :
    τ61 a b m l = (l.val : ZMod (2 ^ (a - 1))) := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  exact castHom_apply_val61 _ l

include ha hb hm in
theorem isUnit_σ61_of_not_dvd
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 3 ∣ l.val) :
    IsUnit (σ61 a b m l) := by
  rw [σ61_apply ha hb hm, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (by omega : 0 < b - 1)]
  exact ((Nat.Prime.coprime_iff_not_dvd
    (by norm_num : Nat.Prime 3)).mpr hl).symm

include ha hb hm in
theorem isUnit_τ61_of_odd
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 2 ∣ l.val) :
    IsUnit (τ61 a b m l) := by
  rw [τ61_apply ha hb hm, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (by omega : 0 < a - 1)]
  exact ((Nat.Prime.coprime_iff_not_dvd
    (by norm_num : Nat.Prime 2)).mpr hl).symm

include ha hb hm in
/-- 三阶元在 `σ` 下消失（`3^(b-1) ∣ t.val`）。 -/
theorem σ61_eq_zero_of_order_three
    {t : ZMod (2 ^ a * 3 ^ b * m)} (h3 : t + t + t = 0) :
    σ61 a b m t = 0 := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  haveI : NeZero (3 ^ (b - 1)) := ⟨by positivity⟩
  show ZMod.castHom _ _ t = 0
  rw [← dvd_val_iff_castHom_eq_zero61]
  have hdvd : 2 ^ a * 3 ^ b * m ∣ 3 * t.val := by
    have e : ((3 * t.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have h3' : (3 : ZMod (2 ^ a * 3 ^ b * m)) * t
          = t + t + t := by ring
      rw [h3', h3]
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hv
  have hN : 2 ^ a * 3 ^ b * m
      = 3 * (2 ^ a * 3 ^ (b - 1) * m) := by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]; ring
  have hdvd2 : 3 * (2 ^ a * 3 ^ (b - 1) * m) ∣ 3 * t.val := by
    simpa only [hN] using hdvd
  have hdvd' : 2 ^ a * 3 ^ (b - 1) * m ∣ t.val :=
    (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp hdvd2
  exact dvd_trans
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hdvd'

include ha hb hm in
/-- 二阶元在 `τ` 下消失（`2^(a-1) ∣ h.val`）。 -/
theorem τ61_eq_zero_of_order_two
    {h : ZMod (2 ^ a * 3 ^ b * m)} (h2 : h + h = 0) :
    τ61 a b m h = 0 := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  haveI : NeZero (2 ^ (a - 1)) := ⟨by positivity⟩
  show ZMod.castHom _ _ h = 0
  rw [← dvd_val_iff_castHom_eq_zero61]
  have hdvd : 2 ^ a * 3 ^ b * m ∣ 2 * h.val := by
    have e : ((2 * h.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have h2' : (2 : ZMod (2 ^ a * 3 ^ b * m)) * h = h + h := by
        ring
      rw [h2', h2]
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hv
  have hN : 2 ^ a * 3 ^ b * m
      = 2 * (2 ^ (a - 1) * 3 ^ b * m) := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]; ring
  have hdvd2 : 2 * (2 ^ (a - 1) * 3 ^ b * m) ∣ 2 * h.val := by
    simpa only [hN] using hdvd
  have hdvd' : 2 ^ (a - 1) * 3 ^ b * m ∣ h.val :=
    (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd2
  exact dvd_trans
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hdvd'

include ha hb hm in
/-- kind T 互素 3 行 ⇒ `σ` 纤维基数 `∈ {0, 3, 6}`。 -/
theorem σ61_fiber_card_mem
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 3 ∣ l.val)
    (hT : SquareBatch60A1.KindT D l) (w : ZMod (3 ^ (b - 1))) :
    (D.filter (fun d => σ61 a b m d = w)).card = 0
      ∨ (D.filter (fun d => σ61 a b m d = w)).card = 3
      ∨ (D.filter (fun d => σ61 a b m d = w)).card = 6 := by
  haveI : NeZero (3 ^ (b - 1)) := ⟨by positivity⟩
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  obtain ⟨t, y₁, y₂, ht3, ht0, hM⟩ := hT
  rw [fiber_card_eq_count61 (σ61 a b m)
    (isUnit_σ61_of_not_dvd ha hb hm hl) w, hM]
  have hσt : σ61 a b m t = 0 :=
    σ61_eq_zero_of_order_three ha hb hm ht3
  have hmap : ({y₁, y₁ + t, y₁ + 2 * t, y₂, y₂ + t,
        y₂ + 2 * t} :
        Multiset (ZMod (2 ^ a * 3 ^ b * m))).map (σ61 a b m)
      = {σ61 a b m y₁, σ61 a b m y₁, σ61 a b m y₁,
        σ61 a b m y₂, σ61 a b m y₂, σ61 a b m y₂} := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, map_add, map_mul, hσt, mul_zero,
      add_zero]
  rw [hmap]
  classical
  simp only [Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton]
  split_ifs <;> omega

include ha hb hm in
/-- kind A 奇行 ⇒ `τ` 纤维基数偶。 -/
theorem τ61_fiber_card_even
    {l : ZMod (2 ^ a * 3 ^ b * m)} (hl : ¬ 2 ∣ l.val)
    (hA : SquareBatch60A1.KindA D l) (w : ZMod (2 ^ (a - 1))) :
    Even (D.filter (fun d => τ61 a b m d = w)).card := by
  haveI : NeZero (2 ^ (a - 1)) := ⟨by positivity⟩
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  obtain ⟨h, x₁, x₂, x₃, hh2, hh0, hM⟩ := hA
  rw [fiber_card_eq_count61 (τ61 a b m)
    (isUnit_τ61_of_odd ha hb hm hl) w, hM]
  have hτh : τ61 a b m h = 0 :=
    τ61_eq_zero_of_order_two ha hb hm hh2
  have hmap : ({x₁, x₁ + h, x₂, x₂ + h, x₃, x₃ + h} :
        Multiset (ZMod (2 ^ a * 3 ^ b * m))).map (τ61 a b m)
      = {τ61 a b m x₁, τ61 a b m x₁, τ61 a b m x₂,
        τ61 a b m x₂, τ61 a b m x₃, τ61 a b m x₃} := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, map_add, hτh, add_zero]
  rw [hmap]
  classical
  simp only [Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton]
  split_ifs <;> decide

include ha hb hm in
/-- `ρ₃ d = 0 ⇒ σ d = 0`。 -/
theorem σ61_eq_zero_of_ρ361_eq_zero
    {d : ZMod (2 ^ a * 3 ^ b * m)} (h : ρ361 a b m d = 0) :
    σ61 a b m d = 0 := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  haveI : NeZero (3 ^ b) := ⟨by positivity⟩
  haveI : NeZero (3 ^ (b - 1)) := ⟨by positivity⟩
  have hdvd : 3 ^ b ∣ d.val :=
    (dvd_val_iff_castHom_eq_zero61 _ d).mpr h
  exact (dvd_val_iff_castHom_eq_zero61 _ d).mp
    (dvd_trans (pow_dvd_pow 3 (Nat.sub_le b 1)) hdvd)

include ha hb hm in
/-- `ρ₂ d = 0 ⇒ τ d = 0`。 -/
theorem τ61_eq_zero_of_ρ261_eq_zero
    {d : ZMod (2 ^ a * 3 ^ b * m)} (h : ρ261 a b m d = 0) :
    τ61 a b m d = 0 := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  haveI : NeZero (2 ^ a) := ⟨by positivity⟩
  haveI : NeZero (2 ^ (a - 1)) := ⟨by positivity⟩
  have hdvd : 2 ^ a ∣ d.val :=
    (dvd_val_iff_castHom_eq_zero61 _ d).mpr h
  exact (dvd_val_iff_castHom_eq_zero61 _ d).mp
    (dvd_trans (pow_dvd_pow 2 (Nat.sub_le a 1)) hdvd)

include ha hb hm in
/-- **case3 矛盾（`σ` 侧）**：有互素 3 的 kind A 行与
kind T 行、`b ≥ 2`、`D` primitive ⇒ 矛盾。 -/
theorem case3_sigma_contra61
    (hD : D.card = 6) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {lA : ZMod (2 ^ a * 3 ^ b * m)} (hlA : ¬ 3 ∣ lA.val)
    (hA : SquareBatch60A1.KindA D lA)
    {lT : ZMod (2 ^ a * 3 ^ b * m)} (hlT : ¬ 3 ∣ lT.val)
    (hT : SquareBatch60A1.KindT D lT) : False := by
  classical
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  set F := D.filter (fun d => σ61 a b m d = 0) with hFdef
  have h0F : (0 : ZMod (2 ^ a * 3 ^ b * m)) ∈ F := by
    simp [hFdef, h0D]
  have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨0, h0F⟩
  rcases σ61_fiber_card_mem ha hb hm hlT hT 0 with h | h | h
  · have hF0 : F.card = 0 := h
    omega
  · have hF3 : F.card = 3 := h
    -- F.card = 3：装不下两个不交的 ρ₃ 纤维（各基数 2）
    set G0 := D.filter
      (fun d => ρ361 a b m d = ρ361 a b m 0) with hG0def
    have hG0card : G0.card = 2 :=
      fiber_card_ρ361_eq_two ha hb hm hD h0D hDprim hlA hA hT h0D
    have hG0sub : G0 ⊆ F := by
      intro d hd
      rw [hFdef, Finset.mem_filter]
      refine ⟨(Finset.mem_filter.mp hd).1, ?_⟩
      have hρ : ρ361 a b m d = 0 := by
        have hρ' := (Finset.mem_filter.mp hd).2
        simpa using hρ'
      exact σ61_eq_zero_of_ρ361_eq_zero ha hb hm hρ
    obtain ⟨d, hdF, hdG0⟩ : ∃ d ∈ F, d ∉ G0 := by
      by_contra hcon
      push Not at hcon
      have hsub : F ⊆ G0 := fun x hx => hcon x hx
      have hcardle := Finset.card_le_card hsub
      omega
    have hdD : d ∈ D := (Finset.mem_filter.mp hdF).1
    set G := D.filter
      (fun x => ρ361 a b m x = ρ361 a b m d) with hGdef
    have hGcard : G.card = 2 :=
      fiber_card_ρ361_eq_two ha hb hm hD h0D hDprim hlA hA hT hdD
    have hGsub : G ⊆ F := by
      intro x hx
      rw [hFdef, Finset.mem_filter]
      refine ⟨(Finset.mem_filter.mp hx).1, ?_⟩
      have hσd : σ61 a b m d = 0 := (Finset.mem_filter.mp hdF).2
      have hρx : ρ361 a b m x = ρ361 a b m d :=
        (Finset.mem_filter.mp hx).2
      -- σ x = σ d：σ 经 ρ₃ 因子化（val 读数）
      rw [σ61_apply ha hb hm] at hσd ⊢
      have hdvd : 3 ^ (b - 1) ∣ d.val := by
        haveI : NeZero (3 ^ (b - 1)) := ⟨by positivity⟩
        have hv := congrArg ZMod.val hσd
        rw [ZMod.val_natCast, ZMod.val_zero] at hv
        exact Nat.dvd_of_mod_eq_zero hv
      have hρval : (x.val : ZMod (3 ^ b))
          = (d.val : ZMod (3 ^ b)) := by
        rw [← ρ361_apply ha hb hm, ← ρ361_apply ha hb hm]
        exact hρx
      have hcong : x.val ≡ d.val [MOD 3 ^ b] := by
        have hv := congrArg ZMod.val hρval
        rw [ZMod.val_natCast, ZMod.val_natCast] at hv
        exact hv
      have hdvd' : 3 ^ (b - 1) ∣ x.val := by
        have hmod : x.val % 3 ^ (b - 1) = 0 := by
          have h1 : x.val % 3 ^ (b - 1)
              = d.val % 3 ^ (b - 1) := by
            have h2 := Nat.ModEq.of_dvd
              (pow_dvd_pow 3 (Nat.sub_le b 1)) hcong
            exact h2
          rw [h1, Nat.mod_eq_zero_of_dvd hdvd]
        exact Nat.dvd_of_mod_eq_zero hmod
      obtain ⟨k, hk⟩ := hdvd'
      rw [hk]
      simp [Nat.cast_mul, ZMod.natCast_self]
    have hdisj : Disjoint G0 G := by
      rw [Finset.disjoint_left]
      intro x hx0 hxG
      have hρ0 : ρ361 a b m x = ρ361 a b m 0 :=
        (Finset.mem_filter.mp hx0).2
      have hρd : ρ361 a b m x = ρ361 a b m d :=
        (Finset.mem_filter.mp hxG).2
      apply hdG0
      rw [hG0def, Finset.mem_filter]
      exact ⟨hdD, by rw [← hρd, hρ0]⟩
    have hunion : (G0 ∪ G).card ≤ F.card :=
      Finset.card_le_card (Finset.union_subset hG0sub hGsub)
    rw [Finset.card_union_of_disjoint hdisj, hG0card, hGcard]
      at hunion
    omega
  · -- F.card = 6：σ 在 D 上恒零，与 primitive 矛盾
    have hF6 : F.card = 6 := h
    have hF_eq : F = D :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [hD, hF6])
    obtain ⟨d, hd, hd3⟩ := exists_mem_not_dvd_of_primitive61
      (q := 3) (by norm_num) (three_dvd_N61 ha hb hm) hDprim
    apply hd3
    have hdF : d ∈ F := by rw [hF_eq]; exact hd
    have hσd : σ61 a b m d = 0 := (Finset.mem_filter.mp hdF).2
    rw [σ61_apply ha hb hm] at hσd
    haveI : NeZero (3 ^ (b - 1)) := ⟨by positivity⟩
    have hv := congrArg ZMod.val hσd
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    have hdvd : 3 ^ (b - 1) ∣ d.val :=
      Nat.dvd_of_mod_eq_zero hv
    exact dvd_trans (by
      have h1 : (3 : ℕ) ∣ 3 ^ (b - 1) :=
        dvd_pow_self 3 (by omega)
      exact h1) hdvd

include ha hb hm in
/-- **case3 矛盾（`τ` 侧）**：有奇 kind A 行与奇 kind T 行、
`a ≥ 2`、`D` primitive ⇒ 矛盾。 -/
theorem case3_tau_contra61
    (hD : D.card = 6) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {lA : ZMod (2 ^ a * 3 ^ b * m)} (hlA : ¬ 2 ∣ lA.val)
    (hA : SquareBatch60A1.KindA D lA)
    {lT : ZMod (2 ^ a * 3 ^ b * m)} (hlT : ¬ 2 ∣ lT.val)
    (hT : SquareBatch60A1.KindT D lT) : False := by
  classical
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  set F := D.filter (fun d => τ61 a b m d = 0) with hFdef
  have hFeven : Even F.card :=
    τ61_fiber_card_even ha hb hm hlA hA 0
  set G0 := D.filter
    (fun d => ρ261 a b m d = ρ261 a b m 0) with hG0def
  have hG0card : G0.card = 3 :=
    fiber_card_ρ261_eq_three ha hb hm hD h0D hDprim hlT hT h0D
  have hG0sub : G0 ⊆ F := by
    intro d hd
    rw [hFdef, Finset.mem_filter]
    refine ⟨(Finset.mem_filter.mp hd).1, ?_⟩
    have hρ : ρ261 a b m d = 0 := by
      have hρ' := (Finset.mem_filter.mp hd).2
      simpa using hρ'
    exact τ61_eq_zero_of_ρ261_eq_zero ha hb hm hρ
  have hFge : 3 ≤ F.card := by
    calc 3 = G0.card := hG0card.symm
    _ ≤ F.card := Finset.card_le_card hG0sub
  have hFle : F.card ≤ 6 := by
    calc F.card ≤ D.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
    _ = 6 := hD
  obtain ⟨k, hk⟩ := hFeven
  have hF46 : F.card = 4 ∨ F.card = 6 := by omega
  rcases hF46 with hF4 | hF6
  · obtain ⟨d, hdD, hdF⟩ : ∃ d ∈ D, d ∉ F := by
      by_contra hcon
      push Not at hcon
      have hsub : D ⊆ F := fun x hx => hcon x hx
      have hcardle := Finset.card_le_card hsub
      omega
    set F' := D.filter (fun x => τ61 a b m x = τ61 a b m d)
      with hF'def
    have hF'even : Even F'.card :=
      τ61_fiber_card_even ha hb hm hlA hA (τ61 a b m d)
    set G := D.filter
      (fun x => ρ261 a b m x = ρ261 a b m d) with hGdef
    have hGcard : G.card = 3 :=
      fiber_card_ρ261_eq_three ha hb hm hD h0D hDprim hlT hT hdD
    have hGsub : G ⊆ F' := by
      intro x hx
      rw [hF'def, Finset.mem_filter]
      refine ⟨(Finset.mem_filter.mp hx).1, ?_⟩
      have hρx : ρ261 a b m x = ρ261 a b m d :=
        (Finset.mem_filter.mp hx).2
      rw [τ61_apply ha hb hm, τ61_apply ha hb hm]
      have hρval : (x.val : ZMod (2 ^ a))
          = (d.val : ZMod (2 ^ a)) := by
        rw [← ρ261_apply ha hb hm, ← ρ261_apply ha hb hm]
        exact hρx
      have hcong : x.val ≡ d.val [MOD 2 ^ a] := by
        have hv := congrArg ZMod.val hρval
        rw [ZMod.val_natCast, ZMod.val_natCast] at hv
        exact hv
      have h2 := Nat.ModEq.of_dvd
        (pow_dvd_pow 2 (Nat.sub_le a 1)) hcong
      apply ZMod.val_injective
      rw [ZMod.val_natCast, ZMod.val_natCast]
      exact h2
    have hF'ge : 4 ≤ F'.card := by
      have hge : 3 ≤ F'.card := by
        calc 3 = G.card := hGcard.symm
        _ ≤ F'.card := Finset.card_le_card hGsub
      obtain ⟨k', hk'⟩ := hF'even
      omega
    have hdisj : Disjoint F F' := by
      rw [Finset.disjoint_left]
      intro x hxF hxF'
      have hτ0 : τ61 a b m x = 0 := (Finset.mem_filter.mp hxF).2
      have hτd : τ61 a b m x = τ61 a b m d :=
        (Finset.mem_filter.mp hxF').2
      apply hdF
      rw [hFdef, Finset.mem_filter]
      exact ⟨hdD, by rw [← hτd, hτ0]⟩
    have hunion : (F ∪ F').card ≤ D.card :=
      Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint hdisj, hF4, hD] at hunion
    omega
  · have hF_eq : F = D :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [hD, hF6])
    obtain ⟨d, hd, hd2⟩ := exists_mem_not_dvd_of_primitive61
      (q := 2) (by norm_num) (two_dvd_N61 ha hb hm) hDprim
    apply hd2
    have hdF : d ∈ F := by rw [hF_eq]; exact hd
    have hτd : τ61 a b m d = 0 := (Finset.mem_filter.mp hdF).2
    rw [τ61_apply ha hb hm] at hτd
    haveI : NeZero (2 ^ (a - 1)) := ⟨by positivity⟩
    have hv := congrArg ZMod.val hτd
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    have hdvd : 2 ^ (a - 1) ∣ d.val :=
      Nat.dvd_of_mod_eq_zero hv
    exact dvd_trans (dvd_pow_self 2 (by omega)) hdvd

/-! ### 主定理：Bell Thm 10.11 一般 `m` 形（`a, b ≥ 2`） -/

include ha hb hm in
/-- **Bell Theorem 10.11（六点二分，一般 `m` 形）**：
reduced 六点对 `(D, S)` 在 `ZMod (2^a * 3^b * m)` 中
（`2 ≤ a`、`2 ≤ b`、`Coprime m 6`、`¬ 5 ∣ N`），
`D` 有二阶周期或三阶周期。 -/
theorem bell_10_11_general61
    (h5 : ¬ 5 ∣ 2 ^ a * 3 ^ b * m)
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ D ↔ x + t ∈ D)
      ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
        ∀ x, x ∈ D ↔ x + t ∈ D) := by
  classical
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  by_cases hcase1 : ∀ l, IsRow61 S l → ¬ 2 ∣ l.val →
      SquareBatch60A1.KindT D l
  · right
    exact period_three_of_forall_odd_row_kindT61 ha hb hm
      hD hS h0D h0S hDprim hSprim hcase1
  · by_cases hcase2 : ∀ l, IsRow61 S l → ¬ 3 ∣ l.val →
        SquareBatch60A1.KindA D l
    · left
      obtain ⟨l', hl'row, hT, -⟩ :=
        exists_pure_kindT_row61 ha hb hm h5 hD hS h0D h0S
          hSprim hspec
      exact period_two_of_forall_not_dvd3_row_kindA61 ha hb hm
        hD hS h0D h0S hDprim hSprim hcase2 hl'row hT
    · -- case3：奇 kind A 行 + 互素 3 kind T 行
      exfalso
      push Not at hcase1 hcase2
      obtain ⟨lA, hlArow, hlAodd, hlAnotT⟩ := hcase1
      obtain ⟨lT, hlTrow, hlT3, hlTnotA⟩ := hcase2
      have hA : SquareBatch60A1.KindA D lA := by
        rcases row_kindA_or_kindT61 ha hb hm h5 hD hspec hlArow
          with h | h
        · exact h
        · exact absurd h hlAnotT
      have hT : SquareBatch60A1.KindT D lT := by
        rcases row_kindA_or_kindT61 ha hb hm h5 hD hspec hlTrow
          with h | h
        · exact absurd h hlTnotA
        · exact h
      -- 标记恒定：kind A 行皆奇，kind T 行皆互素 3
      have hAodd : ∀ l, IsRow61 S l →
          SquareBatch60A1.KindA D l → ¬ 2 ∣ l.val := by
        intro l hlrow hlA
        by_contra h2dvd
        have hl0 : l ≠ 0 := by
          obtain ⟨s, -, s', -, hne, rfl⟩ := hlrow
          intro e
          apply hne
          exact (eq_of_sub_eq_zero e).symm
        have hαl : (addOrderOf l).factorization 2 = a := by
          rw [kindA_factorization_eq61 ha hb hm hD h0D hlA hA]
          exact factorization_two_eq_a_of_odd61 ha hb hm hlAodd
        have hαlt : (addOrderOf l).factorization 2 < a :=
          factorization_two_lt_a_of_even61 ha hb hm hl0 h2dvd
        omega
      have hT3 : ∀ l, IsRow61 S l →
          SquareBatch60A1.KindT D l → ¬ 3 ∣ l.val := by
        intro l hlrow hlT
        by_contra h3dvd
        have hl0 : l ≠ 0 := by
          obtain ⟨s, -, s', -, hne, rfl⟩ := hlrow
          intro e
          apply hne
          exact (eq_of_sub_eq_zero e).symm
        have hβl : (addOrderOf l).factorization 3 = b := by
          rw [kindT_factorization_eq61 ha hb hm hD h0D hlT hT]
          exact factorization_three_eq_b_of_not_dvd61 ha hb hm
            hlT3
        have hβlt : (addOrderOf l).factorization 3 < b :=
          factorization_three_lt_b_of_dvd61 ha hb hm hl0 h3dvd
        omega
      -- S 无被 6 整除的差
      have hno6 : ∀ l, IsRow61 S l → ¬ 6 ∣ l.val := by
        intro l hlrow h6
        have h2 : 2 ∣ l.val := dvd_trans (by norm_num) h6
        have h3 : 3 ∣ l.val := dvd_trans (by norm_num) h6
        rcases row_kindA_or_kindT61 ha hb hm h5 hD hspec hlrow
          with h | h
        · exact hAodd l hlrow h h2
        · exact hT3 l hlrow h h3
      -- S 模 6 完全剩余系，取互素 6 的行
      have h6dvdN : 6 ∣ 2 ^ a * 3 ^ b * m := by
        have h6 : (6 : ℕ) ∣ 2 ^ a * 3 ^ b := by
          have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
          have h3 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
          calc (6 : ℕ) = 2 * 3 := by norm_num
          _ ∣ 2 ^ a * 3 ^ b := mul_dvd_mul h2 h3
        exact dvd_trans h6 (dvd_mul_right _ _)
      haveI : NeZero 6 := ⟨by norm_num⟩
      set φ := ZMod.castHom h6dvdN (ZMod 6) with hφdef
      have hinj : Set.InjOn φ (↑S : Set (ZMod (2 ^ a * 3 ^ b * m))) := by
        intro s hs s' hs' hφeq
        by_contra hne
        have hrow : IsRow61 S (s' - s) :=
          ⟨s, hs, s', hs', hne, rfl⟩
        apply hno6 _ hrow
        rw [dvd_val_iff_castHom_eq_zero61 h6dvdN, map_sub,
          hφeq, sub_self]
      have himage : S.image φ = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injOn hinj, hS, ZMod.card]
      obtain ⟨s0, hs0, hs0φ⟩ : ∃ s ∈ S, φ s = 0 := by
        have hmem : (0 : ZMod 6) ∈ S.image φ := by
          rw [himage]; exact Finset.mem_univ 0
        rw [Finset.mem_image] at hmem
        obtain ⟨s, hs, hφs⟩ := hmem
        exact ⟨s, hs, hφs⟩
      obtain ⟨s1, hs1, hs1φ⟩ : ∃ s ∈ S, φ s = 1 := by
        have hmem : (1 : ZMod 6) ∈ S.image φ := by
          rw [himage]; exact Finset.mem_univ 1
        rw [Finset.mem_image] at hmem
        obtain ⟨s, hs, hφs⟩ := hmem
        exact ⟨s, hs, hφs⟩
      have hs01 : s0 ≠ s1 := by
        intro e
        rw [e, hs1φ] at hs0φ
        exact (by decide : (1 : ZMod 6) ≠ 0) hs0φ
      set l := s1 - s0 with hldef
      have hlrow : IsRow61 S l := ⟨s0, hs0, s1, hs1, hs01, rfl⟩
      have hφl : φ l = 1 := by
        rw [hldef, map_sub, hs1φ, hs0φ, sub_zero]
      have hlmod : l.val % 6 = 1 := by
        have hval : φ l = (l.val : ZMod 6) :=
          castHom_apply_val61 h6dvdN l
        rw [hval] at hφl
        have hv := congrArg ZMod.val hφl
        rw [ZMod.val_natCast] at hv
        have h1 : ((1 : ZMod 6)).val = 1 := by decide
        rw [h1] at hv
        exact hv
      have hl2 : ¬ 2 ∣ l.val := by
        intro h2
        obtain ⟨k, hk⟩ := h2
        omega
      have hl3 : ¬ 3 ∣ l.val := by
        intro h3
        obtain ⟨k, hk⟩ := h3
        omega
      rcases row_kindA_or_kindT61 ha hb hm h5 hD hspec hlrow
        with h | h
      · exact case3_sigma_contra61 ha hb hm hD h0D hDprim
          hl3 h hlT3 hT
      · exact case3_tau_contra61 ha hb hm hD h0D hDprim
          hlAodd hA hl2 h

include ha hb hm in
/-- 对偶岸 `S` 同理（谱对转置真消费）。 -/
theorem bell_10_11_general61_dual
    (h5 : ¬ 5 ∣ 2 ^ a * 3 ^ b * m)
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ S ↔ x + t ∈ S)
      ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
        ∀ x, x ∈ S ↔ x + t ∈ S) := by
  haveI := neZero61 ha hb hm (a := a) (b := b) (m := m)
  have hspec' : SquareBatch56A.IsCyclicSpectralPair S D := by
    have ht := hspec.transpose (fun x _ y _ => by
      unfold SquareBatch56A.cycChar
      simp [ZMod.stdAddChar_apply, Circle.norm_coe])
    have he : (fun y x : ZMod (2 ^ a * 3 ^ b * m) =>
        SquareBatch56A.cycChar x y)
        = SquareBatch56A.cycChar := by
      funext y x
      unfold SquareBatch56A.cycChar
      congr 1
      exact mul_comm x y
    rw [he] at ht
    exact ht
  exact bell_10_11_general61 ha hb hm h5 hS hD h0S h0D
    hSprim hDprim hspec'

end General61

/-! ## §3 Red 2 3 p 接口（CRT 回提） -/

section Transport61

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  [DecidableEq G] [DecidableEq H]

/-- primitive 沿加法等价搬运（正向）。 -/
theorem primitive_image_addEquiv61 (e : G ≃+ H)
    {S : Finset G} (hS : SquareBatch55C.IsPrimitive55 S) :
    SquareBatch55C.IsPrimitive55 (S.image e) := by
  have key : ∀ z ∈ AddSubgroup.closure
      {d | ∃ x ∈ S, ∃ y ∈ S, x - y = d},
      e z ∈ AddSubgroup.closure
        {d | ∃ x ∈ S.image e, ∃ y ∈ S.image e, x - y = d} := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem d hd =>
      obtain ⟨x, hx, x', hx', rfl⟩ := hd
      apply AddSubgroup.subset_closure
      exact ⟨e x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        e x', Finset.mem_image.mpr ⟨x', hx', rfl⟩, by
        rw [← map_sub]⟩
    | zero =>
      simp
    | add d₁ d₂ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact AddSubgroup.add_mem _ ih₁ ih₂
    | neg d _ ih =>
      rw [map_neg]
      exact AddSubgroup.neg_mem _ ih
  rw [SquareBatch55C.IsPrimitive55, AddSubgroup.eq_top_iff']
  intro y
  have hy : e.symm y ∈ AddSubgroup.closure
      {d | ∃ x ∈ S, ∃ y ∈ S, x - y = d} := by
    rw [hS]
    exact AddSubgroup.mem_top _
  have h := key _ hy
  rwa [AddEquiv.apply_symm_apply] at h

/-- 周期沿加法等价搬运。 -/
theorem period_image_addEquiv61 (e : G ≃+ H)
    {S : Finset G} {t : G}
    (hper : ∀ x, x ∈ S ↔ x + t ∈ S) :
    ∀ x, x ∈ S.image e ↔ x + e t ∈ S.image e := by
  intro x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨u + t, (hper u).mp hu, by rw [map_add]⟩
  · intro hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨u, hu, hu'⟩ := hx
    have h1 : u = e.symm x + t := by
      have h2 : e u = e (e.symm x + t) := by
        rw [map_add, AddEquiv.apply_symm_apply]
        exact hu'
      exact e.injective h2
    refine ⟨e.symm x, ?_, AddEquiv.apply_symm_apply e x⟩
    apply (hper (e.symm x)).mpr
    rw [← h1]
    exact hu

end Transport61

section Red61

variable {p : ℕ} [NeZero p]

/-- `Red 2 3 p ≃+ Crt 2 3 p 2 2 1`（第三坐标 `p^1 = p` 识别）。 -/
def redCrtEquiv61 :
    Red 2 3 p ≃+ CRTBox.Crt 2 3 p 2 2 1 where
  toFun x := (x.1, x.2.1,
    ZMod.ringEquivCongr (pow_one p).symm x.2.2)
  invFun x := (x.1, x.2.1,
    ZMod.ringEquivCongr (pow_one p) x.2.2)
  left_inv x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply ZMod.val_injective
    simp [ZMod.ringEquivCongr_val]
  right_inv x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply ZMod.val_injective
    simp [ZMod.ringEquivCongr_val]
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp [map_add]

theorem productChar_redCrtEquiv61 (x y : Red 2 3 p) :
    productChar (redCrtEquiv61 x) (redCrtEquiv61 y)
      = productChar x y := by
  unfold productChar redCrtEquiv61
  simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [← map_mul, SquareBatch54C.stdAddChar_ringEquivCongr]

/-- 二阶元坐标识别（`Red 2 3 p`，`p` 奇素数）：
`t + t = 0`、`t ≠ 0` ⇒ `t = (2, 0, 0)`。 -/
theorem eq_two_zero_zero_of_add_self61 (hp : p.Prime) (hp2 : p ≠ 2)
    {t : Red 2 3 p} (h2 : t + t = 0) (h0 : t ≠ 0) :
    t = (2, 0, 0) := by
  have h1 : t.1 + t.1 = 0 := congrArg Prod.fst h2
  have h2' : t.2.1 + t.2.1 = 0 :=
    congrArg (fun x : Red 2 3 p => x.2.1) h2
  have h3 : t.2.2 + t.2.2 = 0 :=
    congrArg (fun x : Red 2 3 p => x.2.2) h2
  have ht2 : t.2.1 = 0 := by
    have hdvd : 9 ∣ 2 * t.2.1.val := by
      have e : ((2 * t.2.1.val : ℕ) : ZMod (3 ^ 2)) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        have h2'' : (2 : ZMod (3 ^ 2)) * t.2.1
            = t.2.1 + t.2.1 := by ring
        rw [h2'', h2']
      have hv := congrArg ZMod.val e
      rw [ZMod.val_natCast, ZMod.val_zero] at hv
      exact Nat.dvd_of_mod_eq_zero hv
    have h9 : 9 ∣ t.2.1.val :=
      (Nat.Coprime.dvd_of_dvd_mul_left
        (by norm_num : Nat.Coprime 9 2)) hdvd
    have hlt := ZMod.val_lt t.2.1
    have hval : t.2.1.val = 0 := by omega
    rw [← ZMod.natCast_zmod_val t.2.1, hval]
    simp
  have ht3 : t.2.2 = 0 := by
    have hdvd : p ∣ 2 * t.2.2.val := by
      have e : ((2 * t.2.2.val : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        have h2'' : (2 : ZMod p) * t.2.2 = t.2.2 + t.2.2 := by
          ring
        rw [h2'', h3]
      have hv := congrArg ZMod.val e
      rw [ZMod.val_natCast, ZMod.val_zero] at hv
      exact Nat.dvd_of_mod_eq_zero hv
    have hpdvd : p ∣ t.2.2.val := by
      rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
      · exact absurd (Nat.le_of_dvd (by norm_num) h) (by
          have hple := hp.two_le
          omega)
      · exact h
    have hlt := ZMod.val_lt t.2.2
    have hval : t.2.2.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hpdvd hlt
    rw [← ZMod.natCast_zmod_val t.2.2, hval]
    simp
  have ht1 : t.1 = 2 := by
    have hlt := ZMod.val_lt t.1
    have hdvd : 4 ∣ 2 * t.1.val := by
      have e : ((2 * t.1.val : ℕ) : ZMod (2 ^ 2)) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        have h1' : (2 : ZMod (2 ^ 2)) * t.1 = t.1 + t.1 := by
          ring
        rw [h1', h1]
      have hv := congrArg ZMod.val e
      rw [ZMod.val_natCast, ZMod.val_zero] at hv
      exact Nat.dvd_of_mod_eq_zero hv
    have hval : t.1.val = 0 ∨ t.1.val = 2 := by omega
    rcases hval with h0v | h2v
    · exfalso
      apply h0
      apply Prod.ext _ (Prod.ext ht2 ht3)
      rw [← ZMod.natCast_zmod_val t.1, h0v]
      simp
    · rw [← ZMod.natCast_zmod_val t.1, h2v]
      norm_num
  exact Prod.ext ht1 (Prod.ext ht2 ht3)

/-- 三阶元坐标识别（`Red 2 3 p`，`p ≠ 3`）：
`t + t + t = 0`、`t ≠ 0` ⇒ `t = (0, 3, 0) ∨ t = (0, 6, 0)`。 -/
theorem eq_zero_three_or_six_of_order_three61
    (hp : p.Prime) (hp3 : p ≠ 3)
    {t : Red 2 3 p} (h3 : t + t + t = 0) (h0 : t ≠ 0) :
    t = (0, 3, 0) ∨ t = (0, 6, 0) := by
  have h1 : t.1 + t.1 + t.1 = 0 := congrArg Prod.fst h3
  have h2' : t.2.1 + t.2.1 + t.2.1 = 0 :=
    congrArg (fun x : Red 2 3 p => x.2.1) h3
  have h3' : t.2.2 + t.2.2 + t.2.2 = 0 :=
    congrArg (fun x : Red 2 3 p => x.2.2) h3
  have ht1 : t.1 = 0 := by
    have hdvd : 4 ∣ 3 * t.1.val := by
      have e : ((3 * t.1.val : ℕ) : ZMod (2 ^ 2)) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        have h1' : (3 : ZMod (2 ^ 2)) * t.1
            = t.1 + t.1 + t.1 := by ring
        rw [h1', h1]
      have hv := congrArg ZMod.val e
      rw [ZMod.val_natCast, ZMod.val_zero] at hv
      exact Nat.dvd_of_mod_eq_zero hv
    have h4 : 4 ∣ t.1.val :=
      (Nat.Coprime.dvd_of_dvd_mul_left
        (by norm_num : Nat.Coprime 4 3)) hdvd
    have hlt := ZMod.val_lt t.1
    have hval : t.1.val = 0 := by omega
    rw [← ZMod.natCast_zmod_val t.1, hval]
    simp
  have ht3 : t.2.2 = 0 := by
    have hdvd : p ∣ 3 * t.2.2.val := by
      have e : ((3 * t.2.2.val : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        have h3'' : (3 : ZMod p) * t.2.2
            = t.2.2 + t.2.2 + t.2.2 := by ring
        rw [h3'', h3']
      have hv := congrArg ZMod.val e
      rw [ZMod.val_natCast, ZMod.val_zero] at hv
      exact Nat.dvd_of_mod_eq_zero hv
    have hpdvd : p ∣ t.2.2.val := by
      rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
      · have hple : p ≤ 3 := Nat.le_of_dvd (by norm_num) h
        have hpge := hp.two_le
        interval_cases p
        · norm_num at h
        · exact absurd rfl hp3
      · exact h
    have hlt := ZMod.val_lt t.2.2
    have hval : t.2.2.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hpdvd hlt
    rw [← ZMod.natCast_zmod_val t.2.2, hval]
    simp
  have ht2 : t.2.1 = 3 ∨ t.2.1 = 6 := by
    have hdvd : 9 ∣ 3 * t.2.1.val := by
      have e : ((3 * t.2.1.val : ℕ) : ZMod (3 ^ 2)) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        have h2'' : (3 : ZMod (3 ^ 2)) * t.2.1
            = t.2.1 + t.2.1 + t.2.1 := by ring
        rw [h2'', h2']
      have hv := congrArg ZMod.val e
      rw [ZMod.val_natCast, ZMod.val_zero] at hv
      exact Nat.dvd_of_mod_eq_zero hv
    have hlt := ZMod.val_lt t.2.1
    have hval : t.2.1.val = 0 ∨ t.2.1.val = 3
        ∨ t.2.1.val = 6 := by omega
    rcases hval with h0v | h3v | h6v
    · exfalso
      apply h0
      apply Prod.ext ht1 (Prod.ext _ ht3)
      rw [← ZMod.natCast_zmod_val t.2.1, h0v]
      simp
    · left
      rw [← ZMod.natCast_zmod_val t.2.1, h3v]
      norm_num
    · right
      rw [← ZMod.natCast_zmod_val t.2.1, h6v]
      norm_num
  rcases ht2 with h | h
  · exact Or.inl (Prod.ext ht1 (Prod.ext h ht3))
  · exact Or.inr (Prod.ext ht1 (Prod.ext h ht3))

/-- 周期 `(0, 6, 0)` ⇒ 周期 `(0, 3, 0)`。 -/
theorem period_zero_three_of_period_zero_six61
    {S : Finset (Red 2 3 p)}
    (hper : ∀ x, x ∈ S ↔ x + (0, 6, 0) ∈ S) :
    ∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S := by
  intro x
  have hsum : ((0, 3, 0) : Red 2 3 p) + (0, 6, 0) = 0 := by
    apply Prod.ext _ (Prod.ext _ _)
    · simp
    · show (3 : ZMod (3 ^ 2)) + 6 = 0
      decide
    · simp
  constructor
  · intro hx
    have h1 := (hper (x + (0, 3, 0))).mpr
    apply h1
    have e : x + (0, 3, 0) + (0, 6, 0) = x := by
      rw [add_assoc, hsum, add_zero]
    rw [e]
    exact hx
  · intro hx
    have h1 := (hper x).mp
    have e : x + (0, 6, 0) + (0, 3, 0) = x := by
      have hcomm : ((0, 6, 0) : Red 2 3 p) + (0, 3, 0) = 0 := by
        rw [add_comm]
        exact hsum
      rw [add_assoc, hcomm, add_zero]
    have h2 : x + (0, 6, 0) ∈ S := by
      have h3 := (hper (x + (0, 6, 0))).mpr
      apply h3
      have e2 : x + (0, 6, 0) + (0, 6, 0) = x + (0, 3, 0) := by
        have h66 : ((0, 6, 0) : Red 2 3 p) + (0, 6, 0) = (0, 3, 0) := by
          apply Prod.ext _ (Prod.ext _ _)
          · simp
          · show (6 : ZMod (3 ^ 2)) + 6 = 3
            decide
          · simp
        rw [add_assoc]
        congr 1
      rw [e2]
      exact hx
    exact (hper x).mpr h2

/-- **Red 2 3 p 接口（note222 最小签名，`p ≠ 5`）**：
reduced 六点谱对 `(S, Y)` 在 `Red 2 3 p = ZMod 4 × ZMod 9 × ZMod p`
（`p` 素、`p ≠ 2, 3, 5`），两岸各有周期 `(2, 0, 0)` 或 `(0, 3, 0)`
（60A2 §5 周期形状）。经 CRTBridge 拉回循环形
`ZMod (2^2 * 3^2 * p^1)` 调主定理（`a = b = 2`、`m = p^1`）。 -/
theorem bell_10_11_red23_61 (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    {S Y : Finset (Red 2 3 p)}
    (hS : S.card = 6) (hY : Y.card = 6)
    (h0S : 0 ∈ S) (h0Y : 0 ∈ Y)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hYprim : SquareBatch55C.IsPrimitive55 Y)
    (hspec : IsSpectralPair S Y) :
    ((∀ x, x ∈ S ↔ x + (2, 0, 0) ∈ S)
      ∨ (∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S))
    ∧ ((∀ x, x ∈ Y ↔ x + (2, 0, 0) ∈ Y)
      ∨ (∀ x, x ∈ Y ↔ x + (0, 3, 0) ∈ Y)) := by
  classical
  haveI : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (NeZero.ne p)⟩
  have hcop_p2 : Nat.Coprime p 2 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp
      Nat.prime_two).mp h)
  have hcop_p3 : Nat.Coprime p 3 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp
      (by norm_num)).mp h)
  have hpq : (2 ^ 2).Coprime (3 ^ 2) := by decide
  have hpr : (2 ^ 2).Coprime (p ^ 1) :=
    Nat.Coprime.pow _ _ hcop_p2.symm
  have hqr : (3 ^ 2).Coprime (p ^ 1) :=
    Nat.Coprime.pow _ _ hcop_p3.symm
  set e := redCrtEquiv61 (p := p) with hedef
  set Φ := CRTBridge.crtPhi₃ (p := 2) (q := 3) (r := p)
    (a := 2) (b := 2) (c := 1) hpq hpr hqr with hΦdef
  set Ψ := CRTBridge.crtPsi₃ (p := 2) (q := 3) (r := p)
    (a := 2) (b := 2) (c := 1) hpq hpr hqr with hΨdef
  set S' := S.image e with hS'def
  set Y' := Y.image e with hY'def
  set X := S'.image Φ.symm with hXdef
  set Y0 := Y'.image Ψ.symm with hY0def
  have hspec' : IsSpectralPair S' Y' :=
    hspec.image e e
      (fun x _ y _ h => e.injective h)
      (fun x _ y _ h => e.injective h)
      (fun x _ y _ => productChar_redCrtEquiv61 x y)
  have hXimage : X.image Φ = S' := by
    rw [hXdef, Finset.image_image]
    have hcomp : (⇑Φ ∘ ⇑Φ.symm) = id := by
      funext x
      simp
    rw [hcomp, Finset.image_id]
  have hY0image : Y0.image Ψ = Y' := by
    rw [hY0def, Finset.image_image]
    have hcomp : (⇑Ψ ∘ ⇑Ψ.symm) = id := by
      funext x
      simp
    rw [hcomp, Finset.image_id]
  have hspecX : SquareBatch56A.IsCyclicSpectralPair X Y0 := by
    have h := (CRTBridge.isCyclicSpectralPair_crt₃_iff
      hpq hpr hqr).mpr (by
      rw [hXimage, hY0image]
      exact hspec')
    exact h
  have hcardS' : S'.card = 6 := by
    rw [hS'def, Finset.card_image_of_injective _ e.injective, hS]
  have hcardY' : Y'.card = 6 := by
    rw [hY'def, Finset.card_image_of_injective _ e.injective, hY]
  have hcardX : X.card = 6 := by
    rw [hXdef, Finset.card_image_of_injective _
      Φ.symm.injective, hcardS']
  have hcardY0 : Y0.card = 6 := by
    rw [hY0def, Finset.card_image_of_injective _
      Ψ.symm.injective, hcardY']
  have h0S' : 0 ∈ S' :=
    Finset.mem_image.mpr ⟨0, h0S, map_zero e⟩
  have h0Y' : 0 ∈ Y' :=
    Finset.mem_image.mpr ⟨0, h0Y, map_zero e⟩
  have h0X : 0 ∈ X :=
    Finset.mem_image.mpr ⟨0, h0S', map_zero Φ.symm⟩
  have h0Y0 : 0 ∈ Y0 :=
    Finset.mem_image.mpr ⟨0, h0Y', map_zero Ψ.symm⟩
  have hXprim : SquareBatch55C.IsPrimitive55 X :=
    primitive_image_addEquiv61 Φ.symm
      (primitive_image_addEquiv61 e hSprim)
  have hY0prim : SquareBatch55C.IsPrimitive55 Y0 :=
    primitive_image_addEquiv61 Ψ.symm
      (primitive_image_addEquiv61 e hYprim)
  have hcop : Nat.Coprime (p ^ 1) 6 := by
    rw [pow_one]
    have h : Nat.Coprime p (2 * 3) :=
      Nat.coprime_mul_iff_right.mpr ⟨hcop_p2, hcop_p3⟩
    norm_num at h ⊢
    exact h
  have h5 : ¬ 5 ∣ 2 ^ 2 * 3 ^ 2 * p ^ 1 := by
    intro h
    rw [pow_one] at h
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h1 | h1
    · norm_num at h1
    · exact hp5 ((Nat.prime_dvd_prime_iff_eq
        (by norm_num) hp).mp h1).symm
  -- 周期回提：循环岸周期 ⇒ Red 岸 (2,0,0)/(0,3,0) 周期
  have transport : ∀ {Z : Finset (Red 2 3 p)}
      {W : Finset (ZMod (2 ^ 2 * 3 ^ 2 * p ^ 1))}
      (Θ : ZMod (2 ^ 2 * 3 ^ 2 * p ^ 1) ≃+
        CRTBox.Crt 2 3 p 2 2 1),
      W.image Θ = Z.image e →
      ((∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ W ↔ x + t ∈ W)
        ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
          ∀ x, x ∈ W ↔ x + t ∈ W)) →
      (∀ x, x ∈ Z ↔ x + (2, 0, 0) ∈ Z)
        ∨ (∀ x, x ∈ Z ↔ x + (0, 3, 0) ∈ Z) := by
    intro Z W Θ himage hper
    have hZimage : (Z.image e).image e.symm = Z := by
      rw [Finset.image_image]
      have hcomp : (⇑e.symm ∘ ⇑e) = id := by
        funext x
        simp
      rw [hcomp, Finset.image_id]
    rcases hper with ⟨t, ht2, ht0, hperW⟩
      | ⟨t, ht3, ht0, hperW⟩
    · left
      have hper1 := period_image_addEquiv61 Θ hperW
      rw [himage] at hper1
      have hper2 := period_image_addEquiv61 e.symm hper1
      rw [hZimage] at hper2
      set u := e.symm (Θ t) with hudef
      have hu2 : u + u = 0 := by
        rw [hudef, ← map_add, ← map_add, ht2, map_zero, map_zero]
      have hu0 : u ≠ 0 := by
        intro hu
        apply ht0
        apply Θ.injective
        rw [map_zero]
        have h1 : Θ t = e u := by
          rw [hudef, AddEquiv.apply_symm_apply]
        rw [h1, hu, map_zero]
      have hu : u = (2, 0, 0) :=
        eq_two_zero_zero_of_add_self61 hp hp2 hu2 hu0
      rw [← hu]
      exact hper2
    · have hper1 := period_image_addEquiv61 Θ hperW
      rw [himage] at hper1
      have hper2 := period_image_addEquiv61 e.symm hper1
      rw [hZimage] at hper2
      set u := e.symm (Θ t) with hudef
      have hu3 : u + u + u = 0 := by
        rw [hudef, ← map_add, ← map_add, ← map_add, ← map_add, ht3,
          map_zero, map_zero]
      have hu0 : u ≠ 0 := by
        intro hu
        apply ht0
        apply Θ.injective
        rw [map_zero]
        have h1 : Θ t = e u := by
          rw [hudef, AddEquiv.apply_symm_apply]
        rw [h1, hu, map_zero]
      rcases eq_zero_three_or_six_of_order_three61 hp hp3
        hu3 hu0 with hu | hu
      · right
        rw [← hu]
        exact hper2
      · right
        apply period_zero_three_of_period_zero_six61
        rw [← hu]
        exact hper2
  constructor
  · apply transport Φ hXimage
    exact bell_10_11_general61 (a := 2) (b := 2) (m := p ^ 1)
      (le_refl 2) (le_refl 2) hcop h5 hcardX hcardY0
      h0X h0Y0 hXprim hY0prim hspecX
  · apply transport Ψ hY0image
    exact bell_10_11_general61_dual (a := 2) (b := 2)
      (m := p ^ 1) (le_refl 2) (le_refl 2) hcop h5
      hcardX hcardY0 h0X h0Y0 hXprim hY0prim hspecX

end Red61

/-! ## §4 真例 `N = 252 = 2^2 * 3^2 * 7`（真调用主定理）

`D252 = {0, 84, 168} ∪ {1, 85, 169}`（三阶周期 84、primitive），
`Y252 = {0, 126, 1, 127, 2, 128}`（二阶周期 126、primitive），
谱对：`D̂(l) = (1 + χ^l)(1 + χ^{84l} + χ^{168l})`，
`Y` 的非零差或为 126（第一因子零）或不被 3 整除
（第二因子为本原三次单位根和）。 -/

/-- 真例固定岸。 -/
def D252 : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 7)) :=
  {0, 84, 168, 1, 85, 169}

/-- 真例伙伴岸。 -/
def Y252 : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 7)) :=
  {0, 126, 1, 127, 2, 128}

theorem card_D252 : D252.card = 6 := by decide

theorem card_Y252 : Y252.card = 6 := by decide

theorem zero_mem_D252 : 0 ∈ D252 := by decide

theorem zero_mem_Y252 : 0 ∈ Y252 := by decide

theorem primitive_D252 :
    SquareBatch55C.IsPrimitive55 D252 := by
  rw [SquareBatch55C.IsPrimitive55, AddSubgroup.eq_top_iff']
  intro h
  have h1 : (1 : ZMod (2 ^ 2 * 3 ^ 2 * 7)) ∈
      AddSubgroup.closure
        {d | ∃ x ∈ D252, ∃ y ∈ D252, x - y = d} :=
    AddSubgroup.subset_closure
      ⟨1, by decide, 0, by decide, by decide⟩
  have hh : h = (h.val : ℤ) • (1 : ZMod (2 ^ 2 * 3 ^ 2 * 7)) := by
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      mul_one]
  rw [hh]
  exact AddSubgroup.zsmul_mem _ h1 _

theorem primitive_Y252 :
    SquareBatch55C.IsPrimitive55 Y252 := by
  rw [SquareBatch55C.IsPrimitive55, AddSubgroup.eq_top_iff']
  intro h
  have h1 : (1 : ZMod (2 ^ 2 * 3 ^ 2 * 7)) ∈
      AddSubgroup.closure
        {d | ∃ x ∈ Y252, ∃ y ∈ Y252, x - y = d} :=
    AddSubgroup.subset_closure
      ⟨1, by decide, 0, by decide, by decide⟩
  have hh : h = (h.val : ℤ) • (1 : ZMod (2 ^ 2 * 3 ^ 2 * 7)) := by
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      mul_one]
  rw [hh]
  exact AddSubgroup.zsmul_mem _ h1 _

private lemma chi_mul_nat61 (l : ZMod (2 ^ 2 * 3 ^ 2 * 7))
    (n : ℕ) :
    ZMod.stdAddChar (l * (n : ZMod (2 ^ 2 * 3 ^ 2 * 7)))
      = (ZMod.stdAddChar l) ^ n := by
  have h : l * (n : ZMod (2 ^ 2 * 3 ^ 2 * 7)) = n • l := by
    rw [nsmul_eq_mul]
    exact mul_comm l _
  rw [h, AddChar.map_nsmul_eq_pow]

private lemma sum_D252_factor (l : ZMod (2 ^ 2 * 3 ^ 2 * 7)) :
    ∑ d ∈ D252, ZMod.stdAddChar (l * d) =
      (1 + ZMod.stdAddChar l) *
        (1 + (ZMod.stdAddChar l) ^ 84
          + (ZMod.stdAddChar l) ^ 168) := by
  simp only [D252,
    Finset.sum_insert (by decide :
      (0 : ZMod (2 ^ 2 * 3 ^ 2 * 7)) ∉
        ({84, 168, 1, 85, 169} :
          Finset (ZMod (2 ^ 2 * 3 ^ 2 * 7)))),
    Finset.sum_insert (by decide :
      (84 : ZMod (2 ^ 2 * 3 ^ 2 * 7)) ∉
        ({168, 1, 85, 169} :
          Finset (ZMod (2 ^ 2 * 3 ^ 2 * 7)))),
    Finset.sum_insert (by decide :
      (168 : ZMod (2 ^ 2 * 3 ^ 2 * 7)) ∉
        ({1, 85, 169} : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 7)))),
    Finset.sum_insert (by decide :
      (1 : ZMod (2 ^ 2 * 3 ^ 2 * 7)) ∉
        ({85, 169} : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 7)))),
    Finset.sum_insert (by decide :
      (85 : ZMod (2 ^ 2 * 3 ^ 2 * 7)) ∉
        ({169} : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 7)))),
    Finset.sum_singleton]
  rw [show ZMod.stdAddChar (l * 0) = 1 by simp,
    show ZMod.stdAddChar (l * 84) = (ZMod.stdAddChar l) ^ 84 by
      simpa using chi_mul_nat61 l 84,
    show ZMod.stdAddChar (l * 168) = (ZMod.stdAddChar l) ^ 168 by
      simpa using chi_mul_nat61 l 168,
    show ZMod.stdAddChar (l * 1) = ZMod.stdAddChar l by simp,
    show ZMod.stdAddChar (l * 85) = (ZMod.stdAddChar l) ^ 85 by
      simpa using chi_mul_nat61 l 85,
    show ZMod.stdAddChar (l * 169) = (ZMod.stdAddChar l) ^ 169 by
      simpa using chi_mul_nat61 l 169]
  ring

private lemma one_add_chi_eq_zero252
    {l : ZMod (2 ^ 2 * 3 ^ 2 * 7)} (hl : l = 126) :
    1 + ZMod.stdAddChar l = 0 := by
  rw [hl, SquareBatch60A1.stdAddChar_eq_neg_one
    (by decide : (126 : ZMod (2 ^ 2 * 3 ^ 2 * 7)) + 126 = 0)
    (by decide : (126 : ZMod (2 ^ 2 * 3 ^ 2 * 7)) ≠ 0)]
  norm_num

private lemma one_add_chi_pow84_168_252
    {l : ZMod (2 ^ 2 * 3 ^ 2 * 7)}
    (hl : l * 84 = 84 ∨ l * 84 = 168) :
    1 + (ZMod.stdAddChar l) ^ 84
      + (ZMod.stdAddChar l) ^ 168 = 0 := by
  have e84 : (ZMod.stdAddChar l) ^ 84
      = ZMod.stdAddChar (l * 84) := by
    rw [← chi_mul_nat61]
    norm_num
  have e168 : (ZMod.stdAddChar l) ^ 168
      = ZMod.stdAddChar (l * 84 + l * 84) := by
    have h1 : (ZMod.stdAddChar l) ^ 168
        = ZMod.stdAddChar (l * 168) := by
      rw [← chi_mul_nat61]
      norm_num
    rw [h1]
    congr 1
    ring
  rw [e84, e168]
  rcases hl with h | h <;> rw [h]
  · have hθ := SquareBatch60A1.stdAddChar_order_three
      (t := (84 : ZMod (2 ^ 2 * 3 ^ 2 * 7)))
      (by decide) (by decide)
    have h2 : ZMod.stdAddChar
        ((84 : ZMod (2 ^ 2 * 3 ^ 2 * 7)) + 84)
        = (ZMod.stdAddChar (84 : ZMod (2 ^ 2 * 3 ^ 2 * 7))) ^ 2 := by
      rw [AddChar.map_add_eq_mul]; ring
    rw [h2]
    linear_combination hθ.1
  · have hθ := SquareBatch60A1.stdAddChar_order_three
      (t := (168 : ZMod (2 ^ 2 * 3 ^ 2 * 7)))
      (by decide) (by decide)
    have h2 : ZMod.stdAddChar
        ((168 : ZMod (2 ^ 2 * 3 ^ 2 * 7)) + 168)
        = (ZMod.stdAddChar (168 : ZMod (2 ^ 2 * 3 ^ 2 * 7))) ^ 2 := by
      rw [AddChar.map_add_eq_mul]; ring
    rw [h2]
    linear_combination hθ.1

private lemma mem_diff252 {x y : ZMod (2 ^ 2 * 3 ^ 2 * 7)}
    (hx : x ∈ Y252) (hy : y ∈ Y252) :
    x - y ∈ ({0, 1, 2, 124, 125, 126, 127, 128, 250, 251} :
      Finset (ZMod (2 ^ 2 * 3 ^ 2 * 7))) := by
  simp only [Y252, Finset.mem_insert, Finset.mem_singleton]
    at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 0 in
theorem char_sum_D252 {x y : ZMod (2 ^ 2 * 3 ^ 2 * 7)}
    (hx : x ∈ Y252) (hy : y ∈ Y252) (hxy : x ≠ y) :
    ∑ d ∈ D252, ZMod.stdAddChar ((x - y) * d) = 0 := by
  have hdiff := mem_diff252 hx hy
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiff
  rcases hdiff with h | h | h | h | h | h | h | h | h | h
  · exact (hne h).elim
  all_goals
    rw [h, sum_D252_factor, mul_eq_zero]
    first
      | (left; apply one_add_chi_eq_zero252; decide)
      | (right; apply one_add_chi_pow84_168_252; decide)

theorem spectral_D252_Y252 :
    SquareBatch56A.IsCyclicSpectralPair D252 Y252 := by
  refine ⟨by rw [card_D252, card_Y252],
    fun x hx y hy hxy => ?_⟩
  unfold Selector.gram
  have h := char_sum_D252 hy hx (Ne.symm hxy)
  rw [← h]
  apply Finset.sum_congr rfl
  intro d _
  unfold SquareBatch56A.cycChar
  rw [SquareBatch56A.star_cycChar_mul]
  congr 1
  ring

/-- **真例真调用主定理**（`a = b = 2`、`m = 7`）：
`D252` 有二阶或三阶周期。 -/
theorem example252_period :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ D252 ↔ x + t ∈ D252)
    ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ D252 ↔ x + t ∈ D252) :=
  bell_10_11_general61 (a := 2) (b := 2) (m := 7)
    (le_refl 2) (le_refl 2) (by decide) (by decide)
    card_D252 card_Y252 zero_mem_D252 zero_mem_Y252
    primitive_D252 primitive_Y252 spectral_D252_Y252

/-- **真例真调用对偶**：`Y252` 有二阶或三阶周期。 -/
theorem example252_period_dual :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ Y252 ↔ x + t ∈ Y252)
    ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ Y252 ↔ x + t ∈ Y252) :=
  bell_10_11_general61_dual (a := 2) (b := 2) (m := 7)
    (le_refl 2) (le_refl 2) (by decide) (by decide)
    card_D252 card_Y252 zero_mem_D252 zero_mem_Y252
    primitive_D252 primitive_Y252 spectral_D252_Y252

end PaqBRC.SquareBatch61A1

#check @PaqBRC.SquareBatch61A1.bell_10_11_general61
#check @PaqBRC.SquareBatch61A1.bell_10_11_general61_dual
#check @PaqBRC.SquareBatch61A1.bell_10_11_red23_61
#check @PaqBRC.SquareBatch61A1.case3_sigma_contra61
#check @PaqBRC.SquareBatch61A1.case3_tau_contra61
#check @PaqBRC.SquareBatch61A1.period_three_of_forall_odd_row_kindT61
#check @PaqBRC.SquareBatch61A1.period_two_of_forall_not_dvd3_row_kindA61
#check @PaqBRC.SquareBatch61A1.example252_period
#check @PaqBRC.SquareBatch61A1.example252_period_dual
#print axioms PaqBRC.SquareBatch61A1.bell_10_11_general61
#print axioms PaqBRC.SquareBatch61A1.bell_10_11_general61_dual
#print axioms PaqBRC.SquareBatch61A1.bell_10_11_red23_61
#print axioms PaqBRC.SquareBatch61A1.example252_period
#print axioms PaqBRC.SquareBatch61A1.example252_period_dual
