module

public import PaqBRC.SquareBatch62A2
public import PaqBRC.SquareBatch62A1

@[expose] public section

/-!
# 三平方 batch63 项 63A2：aperiodic `3p/6p` 与 `qr/2qr`
# 共补集（Bell 10.13/10.14 scoped hmark/aperiodic 备份路线）

派单：batch63（`ea923d6`）A1+A2 节 A2 部分，基线
batch62 `7dfb84d`。周期支 62A2 已接受不重做；本文件
把 62A2 只列举的特定周期元推广为**任意非平凡周期元
按阶算术分流**，并消费 62A1（含 `p = 5`）的
`bell_10_11_red23_62` 消去六点标记输入中的 `p = 5`
支。不引入 blanket marking 假声明，不新造 supply Prop，
不改原签名。

## 新论证（阶算术）

固定岸 `S` 有非平凡周期 `t`（阶 `e ≥ 2`）时，62A2
切片回提的横截商岸 `D` 满足 `|S| = e·|D|`。残余基数
集合有限，故 `|D|` 落残余集的可能被算术逐一排除或
化归更小残余：

* Odd23 `|S| = 3p`：`|D| ∈ {6, 3p, 6p}` 分别迫使
  `p = 2e`（`p` 奇素，假）、`e = 1`（假）、`|D| > |S|`
  （假）。故**任意**非平凡周期 `3p` 岸共补集无条件，
  不止 `(0,3,0)` 周期与全纤维；剩余恰不变子群平凡
  （全 aperiodic）的 `3p` 本体。
* Odd23 `|S| = 6`：`|D| ∈ {6, 3p, 6p}` 皆不可能
  （`e ≥ 2`、`p ≥ 5`），任意非平凡周期六点岸无条件。
* Odd23 `|S| = 6p`：`|D| = 6`（`e = p`，全纤维形）
  化归六点本体，`|D| = 3p`（`e = 2`）化归已闭合的
  `3p` 全族（aperiodic 输入供给后），`|D| = 6p` 迫使
  `e = 1`。剩余恰全 aperiodic `6p` 本体 + 六点标记。
* BinaryClose `|S| = qr`：`|D| ∈ {qr, 2qr}` 皆不可能，
  任意非平凡周期 `qr` 岸无条件；剩余恰全 aperiodic
  `qr` 本体。
* BinaryClose `|S| = 2qr`：`|D| = qr`（`e = 2`）化归
  `qr` 全族，`|D| = 2qr` 迫使 `e = 1`。剩余恰全
  aperiodic `2qr` 本体。

六点标记输入（Bell 10.13/10.14 scoped 备份）：62A1
`bell_10_11_red23_62` 含 `p = 5`，故全 aperiodic
六点岸有真实伙伴 ⇒ 两岸至少一岸非 primitive
（`p = 5` 支消去）；标记只在此 scoped 情形供给。

顶层双向仍条件，不标过 Lean；不恢复已证假
`CertificateSupplyOdd23/BinaryClose`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch63A2

open Finset
open PaqBRC.SquareMissing

/-! ## §1 不变子群与周期元、全 aperiodic 判据 -/

section InvPeriod

variable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
variable {S : Finset (ZMod m × ZMod n × ZMod k)}

/-- `t ∈ invSubgroup62 S ↔ t` 是 `S` 的周期元
（`∀ x, x ∈ S ↔ x + t ∈ S`）。 -/
theorem mem_invSubgroup62_iff_period63
    {t : ZMod m × ZMod n × ZMod k} :
    t ∈ SquareBatch62A2.invSubgroup62 S ↔
      ∀ x, x ∈ S ↔ x + t ∈ S := by
  constructor
  · intro ht x
    constructor
    · exact ht x
    · intro hx
      have hneg : -t ∈ SquareBatch62A2.invSubgroup62 S :=
        neg_mem ht
      have h := hneg (x + t) hx
      rwa [add_neg_cancel_right] at h
  · intro hper x hx
    exact (hper x).mp hx

/-- 不变子群平凡 ⟺ 无非平凡周期元（全 aperiodic）。 -/
theorem invSubgroup62_eq_bot_iff63 :
    SquareBatch62A2.invSubgroup62 S = ⊥ ↔
      ∀ t : ZMod m × ZMod n × ZMod k, t ≠ 0 →
        ¬ ∀ x, x ∈ S ↔ x + t ∈ S := by
  constructor
  · intro hbot t ht0 hper
    apply ht0
    have ht : t ∈ SquareBatch62A2.invSubgroup62 S :=
      mem_invSubgroup62_iff_period63.mpr hper
    rw [hbot] at ht
    exact AddSubgroup.mem_bot.mp ht
  · intro haper
    rw [AddSubgroup.eq_bot_iff_forall]
    intro t ht
    by_contra ht0
    exact haper t ht0 (mem_invSubgroup62_iff_period63.mp ht)

/-- 周期二分：或全 aperiodic，或有非平凡周期元。 -/
theorem inv_bot_or_exists_period63 :
    SquareBatch62A2.invSubgroup62 S = ⊥ ∨
      ∃ t : ZMod m × ZMod n × ZMod k, t ≠ 0 ∧
        ∀ x, x ∈ S ↔ x + t ∈ S := by
  classical
  by_cases hbot : SquareBatch62A2.invSubgroup62 S = ⊥
  · exact Or.inl hbot
  · right
    rw [invSubgroup62_eq_bot_iff63] at hbot
    push Not at hbot
    exact hbot

/-- 非平凡元阶 `≥ 2`。 -/
theorem two_le_addOrderOf63 {G : Type*} [AddGroup G] [Finite G]
    {t : G} (ht : t ≠ 0) : 2 ≤ addOrderOf t := by
  have hpos : 0 < addOrderOf t := addOrderOf_pos t
  have hne1 : addOrderOf t ≠ 1 :=
    fun h => ht (AddMonoid.addOrderOf_eq_one_iff.mp h)
  omega

end InvPeriod

/-! ## §2 Odd23 任意非平凡周期分流（阶算术） -/

section Odd23Period63

variable {p : ℕ} [NeZero p]

/-- `p` 奇素、`p ≠ 3` ⇒ `5 ≤ p`。 -/
theorem five_le_of_prime_ne_two_three63 (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) : 5 ≤ p := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have := hp.two_le
  omega

/-- **六点任意非平凡周期支无条件核销**：商岸基数
`|D| = 6 / e`（`e ≥ 2`）非残余 `{6, 3p, 6p}`，
55A 非残余共补集经 62A2 切片回提。不止
`(2,0,0)/(0,3,0)` 两周期元。 -/
theorem exists_common_odd23_card_six_period63 (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.card = 6)
    {t : Red 2 3 p} (ht0 : t ≠ 0)
    (hper : ∀ x, x ∈ S ↔ x + t ∈ S) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, hS]; norm_num
  have he : 2 ≤ addOrderOf t := two_le_addOrderOf63 ht0
  have hp5 : 5 ≤ p := five_le_of_prime_ne_two_three63 hp hp2 hp3
  apply SquareBatch62A2.exists_common_of_period_elem62 hSne hper
  intro D _ hDcard hDne
  rw [hS] at hDcard
  apply SquareBatch55A.exists_common_odd23_of_card_not_residual55
    hp hp2 hp3 hDne
  refine ⟨?_, ?_, ?_⟩ <;> intro hD <;> rw [hD] at hDcard <;>
    nlinarith [he, hp5, hp.pos]

/-- **`3p` 任意非平凡周期支无条件核销**：商岸
`|D| ∈ {6, 3p, 6p}` 分别迫使 `p = 2e`、`e = 1`、
`|D| > |S|`，皆假。故 `3p` 剩余恰全 aperiodic 本体，
62A2 的 `(0,3,0)` 周期/全纤维列举被完全吸收。 -/
theorem exists_common_odd23_card_3p_period63 (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hSne : S.Nonempty)
    (hS : S.card = 3 * p)
    {t : Red 2 3 p} (ht0 : t ≠ 0)
    (hper : ∀ x, x ∈ S ↔ x + t ∈ S) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  have he : 2 ≤ addOrderOf t := two_le_addOrderOf63 ht0
  apply SquareBatch62A2.exists_common_of_period_elem62 hSne hper
  intro D _ hDcard hDne
  rw [hS] at hDcard
  apply SquareBatch55A.exists_common_odd23_of_card_not_residual55
    hp hp2 hp3 hDne
  refine ⟨?_, ?_, ?_⟩
  · intro hD
    rw [hD] at hDcard
    have hdvd : 2 ∣ p := ⟨addOrderOf t, by omega⟩
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      hdvd).symm
  · intro hD
    rw [hD] at hDcard
    nlinarith [he, hp.pos]
  · intro hD
    rw [hD] at hDcard
    nlinarith [he, hp.pos]

/-- **`6p` 任意非平凡周期支化归**：商岸 `|D| = 6`
化归六点全族输入，`|D| = 3p` 化归 `3p` 全族输入，
其余非残余无条件（`|D| = 6p` 迫使阶 `1`，假）。
全纤维（阶 `p`）与 `(2,0,0)` 单周期（阶 `2`）皆为
特例，不再单独列举。 -/
theorem exists_common_odd23_card_6p_period63 (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hsix : ∀ D : Finset (Red 2 3 p), D.Nonempty →
      D.card = 6 →
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair D Y →
          TilesWith Y C)
    (h3p : ∀ D : Finset (Red 2 3 p), D.Nonempty →
      D.card = 3 * p →
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair D Y →
          TilesWith Y C)
    {S : Finset (Red 2 3 p)} (hSne : S.Nonempty)
    (hS : S.card = 6 * p)
    {t : Red 2 3 p} (ht0 : t ≠ 0)
    (hper : ∀ x, x ∈ S ↔ x + t ∈ S) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  have he : 2 ≤ addOrderOf t := two_le_addOrderOf63 ht0
  apply SquareBatch62A2.exists_common_of_period_elem62 hSne hper
  intro D _ hDcard hDne
  by_cases hD6 : D.card = 6
  · exact hsix D hDne hD6
  by_cases hD3p : D.card = 3 * p
  · exact h3p D hDne hD3p
  · apply SquareBatch55A.exists_common_odd23_of_card_not_residual55
      hp hp2 hp3 hDne
    refine ⟨hD6, hD3p, ?_⟩
    intro hD6p
    rw [hS, hD6p] at hDcard
    nlinarith [he, hp.pos]

end Odd23Period63

/-! ## §3 六点 scoped 标记（Bell 10.13/10.14 备份，`p = 5` 消去） -/

section Six63

variable {p : ℕ} [NeZero p]

/-- **全 aperiodic 六点岸有真实伙伴 ⇒ 至少一岸非
primitive**（含 `p = 5`）：两岸 primitive 时 62A1
`bell_10_11_red23_62`（平移归一化后真消费）迫使固定
岸有 `(2,0,0)` 或 `(0,3,0)` 周期，与全 aperiodic
矛盾。相对 62A2 `aperiodic_six_nonprimitive_or_p5_62`
消去 `p = 5` 支，且 aperiodic 假设加强为不变子群
平凡（结论不变）。 -/
theorem aperiodic_six_nonprimitive63 (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S Y : Finset (Red 2 3 p)} (hS : S.card = 6)
    (haper : SquareBatch62A2.invSubgroup62 S = ⊥)
    (hs : IsSpectralPair S Y) :
    ¬ SquareBatch55C.IsPrimitive55 S ∨
      ¬ SquareBatch55C.IsPrimitive55 Y := by
  classical
  by_cases hSprim : SquareBatch55C.IsPrimitive55 S
  · by_cases hYprim : SquareBatch55C.IsPrimitive55 Y
    · exfalso
      have hYcard : Y.card = 6 := by
        rw [← hs.card_eq, hS]
      have hSne : S.Nonempty := by
        rw [← Finset.card_pos, hS]; norm_num
      have hYne : Y.Nonempty := by
        rw [← Finset.card_pos, hYcard]; norm_num
      obtain ⟨s0, hs0⟩ := hSne
      obtain ⟨y0, hy0⟩ := hYne
      set S' := S.image (· + (-s0)) with hS'def
      set Y' := Y.image (· + (-y0)) with hY'def
      have hspec' : IsSpectralPair S' Y' :=
        SquareBatch62A2.spectralPair_image_add_right62
          (SquareBatch62A2.spectralPair_image_add_left62 hs (-s0))
          (-y0)
      have hScard' : S'.card = 6 := by
        rw [hS'def, Finset.card_image_of_injective _
          (fun u v huv => add_right_cancel huv), hS]
      have hYcard' : Y'.card = 6 := by
        rw [hY'def, Finset.card_image_of_injective _
          (fun u v huv => add_right_cancel huv), hYcard]
      have h0S' : (0 : Red 2 3 p) ∈ S' := by
        rw [hS'def]
        exact Finset.mem_image.mpr ⟨s0, hs0, add_neg_cancel s0⟩
      have h0Y' : (0 : Red 2 3 p) ∈ Y' := by
        rw [hY'def]
        exact Finset.mem_image.mpr ⟨y0, hy0, add_neg_cancel y0⟩
      have hSprim' : SquareBatch55C.IsPrimitive55 S' :=
        (SquareBatch62A2.primitive_image_add62 (-s0)).mpr hSprim
      have hYprim' : SquareBatch55C.IsPrimitive55 Y' :=
        (SquareBatch62A2.primitive_image_add62 (-y0)).mpr hYprim
      obtain ⟨hperS, -⟩ := SquareBatch62A1.bell_10_11_red23_62
        hp hp2 hp3 hScard' hYcard' h0S' h0Y' hSprim' hYprim'
        hspec'
      have haper' := invSubgroup62_eq_bot_iff63.mp haper
      rcases hperS with h | h
      · exact haper' (2, 0, 0) (by
          intro h0
          have h1 : (2 : ZMod (2 ^ 2)) = 0 :=
            congrArg (fun x : Red 2 3 p => x.1) h0
          exact absurd h1 (by decide))
          ((SquareBatch62A2.period_image_add62 (-s0)
            (2, 0, 0)).mp h)
      · exact haper' (0, 3, 0) (by
          intro h0
          have h1 : (3 : ZMod (3 ^ 2)) = 0 :=
            congrArg (fun x : Red 2 3 p => x.2.1) h0
          exact absurd h1 (by decide))
          ((SquareBatch62A2.period_image_add62 (-s0)
            (0, 3, 0)).mp h)
    · exact Or.inr hYprim
  · exact Or.inl hSprim

/-- **六点岸共补集组装（63A2 弱化输入形）**：任意非
平凡周期支 §2 无条件、空伙伴支空真；标记输入只在
全 aperiodic 且至少一岸非 primitive 时需要（含
`p = 5` 的 primitive 支由 62A1 空真核销）。相对
62A2 `exists_common_odd23_card_six62` 严格弱化。 -/
theorem exists_common_odd23_card_six63 (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.card = 6)
    (hmark : SquareBatch62A2.invSubgroup62 S = ⊥ →
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        (¬ SquareBatch55C.IsPrimitive55 S ∨
          ¬ SquareBatch55C.IsPrimitive55 Y) →
        (∀ d : Red 2 3 p,
          d.1 ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) →
          d.2.1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
          SquareBatch53C.fourierSum53 S d ≠ 0) ∧
        (∀ d : Red 2 3 p, d.1 = 0 →
          d.2.1 ∈ ({1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
          SquareBatch53C.fourierSum53 S d ≠ 0)) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  classical
  rcases inv_bot_or_exists_period63 (S := S) with hbot |
    ⟨t, ht0, hper⟩
  · by_cases hpartner : ∃ Y : Finset (Red 2 3 p),
        IsSpectralPair S Y
    · obtain ⟨Y, hs⟩ := hpartner
      obtain ⟨hm2, hm3⟩ := hmark hbot Y hs
        (aperiodic_six_nonprimitive63 hp hp2 hp3 hS hbot hs)
      exact SquareBatch53C.exists_common_of_certificate
        (SquareBatch60A2.digitB_tiles_of_marking60 hp hp2 hp3 hS
          hm2 hm3).1
    · push Not at hpartner
      exact SquareBatch61A2.exists_common_of_no_partner61
        hpartner
  · exact exists_common_odd23_card_six_period63 hp hp2 hp3 hS
      ht0 hper

/-- **`3p` 全族（aperiodic 输入形）**：全 aperiodic
`3p` 本体输入 ⇒ 一切 `3p` 岸共补集（周期支 §2）。 -/
theorem exists_common_odd23_card_3p63 (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (h3p : ∀ S : Finset (Red 2 3 p), S.Nonempty →
      S.card = 3 * p →
      SquareBatch62A2.invSubgroup62 S = ⊥ →
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          TilesWith Y C)
    {S : Finset (Red 2 3 p)} (hSne : S.Nonempty)
    (hS : S.card = 3 * p) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  rcases inv_bot_or_exists_period63 (S := S) with hbot |
    ⟨t, ht0, hper⟩
  · exact h3p S hSne hS hbot
  · exact exists_common_odd23_card_3p_period63 hp hp2 hp3 hSne
      hS ht0 hper

/-- **Odd23 组装（63A2 弱化输入形）**：相对 62A2
`exists_common_odd23_62`，
* 六点标记只在全 aperiodic 且非 primitive 时需要；
* `3p` 输入只剩全 aperiodic 本体（任意周期支 §2）；
* `6p` 输入只剩全 aperiodic 本体（任意周期支经 §2
  化归六点/`3p` 全族，全纤维与 `(2,0,0)` 单周期
  列举消去）。
剩余恰全 aperiodic `3p/6p` 本体与全 aperiodic
非 primitive 六点标记本体。 -/
theorem exists_common_odd23_63 (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) {S : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (hmark6 : ∀ D : Finset (Red 2 3 p), D.card = 6 →
      SquareBatch62A2.invSubgroup62 D = ⊥ →
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair D Y →
        (¬ SquareBatch55C.IsPrimitive55 D ∨
          ¬ SquareBatch55C.IsPrimitive55 Y) →
        (∀ d : Red 2 3 p,
          d.1 ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) →
          d.2.1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
          SquareBatch53C.fourierSum53 D d ≠ 0) ∧
        (∀ d : Red 2 3 p, d.1 = 0 →
          d.2.1 ∈ ({1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
          SquareBatch53C.fourierSum53 D d ≠ 0))
    (h3p : ∀ S : Finset (Red 2 3 p), S.Nonempty →
      S.card = 3 * p →
      SquareBatch62A2.invSubgroup62 S = ⊥ →
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          TilesWith Y C)
    (h6p : ∀ S : Finset (Red 2 3 p), S.Nonempty →
      S.card = 6 * p →
      SquareBatch62A2.invSubgroup62 S = ⊥ →
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          TilesWith Y C) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  classical
  have hsix_all : ∀ D : Finset (Red 2 3 p), D.Nonempty →
      D.card = 6 →
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair D Y →
          TilesWith Y C :=
    fun D _ hD => exists_common_odd23_card_six63 hp hp2 hp3 hD
      (hmark6 D hD)
  have h3p_all : ∀ D : Finset (Red 2 3 p), D.Nonempty →
      D.card = 3 * p →
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair D Y →
          TilesWith Y C :=
    fun D hDne hD =>
      exists_common_odd23_card_3p63 hp hp2 hp3 h3p hDne hD
  by_cases hcard6 : S.card = 6
  · exact hsix_all S hS hcard6
  by_cases hcard3p : S.card = 3 * p
  · exact h3p_all S hS hcard3p
  by_cases hcard6p : S.card = 6 * p
  · rcases inv_bot_or_exists_period63 (S := S) with hbot |
      ⟨t, ht0, hper⟩
    · exact h6p S hS hcard6p hbot
    · exact exists_common_odd23_card_6p_period63 hp hp2 hp3
        hsix_all h3p_all hS hcard6p ht0 hper
  · exact SquareBatch55A.exists_common_odd23_of_card_not_residual55
      hp hp2 hp3 hS ⟨hcard6, hcard3p, hcard6p⟩

end Six63

/-! ## §4 BinaryClose `qr/2qr` 任意非平凡周期分流 -/

section Binary63

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **`qr` 任意非平凡周期支无条件核销**：商岸
`|D| ∈ {qr, 2qr}` 分别迫使阶 `1`、`|D| > |S|`。
剩余恰全 aperiodic `qr` 本体，62A2 的
`(q,0,0)/(0,r,0)/(q,r,0)` 列举被完全吸收。 -/
theorem exists_common_binary_qr_period63 (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {S : Finset (Red q r 2)} (hSne : S.Nonempty)
    (hS : S.card = q * r)
    {t : Red q r 2} (ht0 : t ≠ 0)
    (hper : ∀ x, x ∈ S ↔ x + t ∈ S) :
    ∃ C : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith Y C := by
  have he : 2 ≤ addOrderOf t := two_le_addOrderOf63 ht0
  apply SquareBatch62A2.exists_common_of_period_elem62 hSne hper
  intro D _ hDcard hDne
  rw [hS] at hDcard
  apply SquareBatch54C.exists_common_binaryClose_of_card_not_residual'
    hq hr hq2 hr2 hqr hDne
  constructor <;> intro hD <;> rw [hD] at hDcard <;>
    nlinarith [he, hq.pos, hr.pos,
      Nat.mul_pos hq.pos hr.pos]

/-- **`qr` 全族（aperiodic 输入形）**。 -/
theorem exists_common_binary_qr63 (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hqr_in : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      SquareBatch62A2.invSubgroup62 S = ⊥ →
      ∃ C : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          TilesWith Y C)
    {S : Finset (Red q r 2)} (hSne : S.Nonempty)
    (hS : S.card = q * r) :
    ∃ C : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith Y C := by
  rcases inv_bot_or_exists_period63 (S := S) with hbot |
    ⟨t, ht0, hper⟩
  · exact hqr_in S hSne hS hbot
  · exact exists_common_binary_qr_period63 hq hr hq2 hr2 hqr
      hSne hS ht0 hper

/-- **`2qr` 任意非平凡周期支化归**：商岸 `|D| = qr`
（阶 `2`）化归 `qr` 全族输入，其余非残余无条件
（`|D| = 2qr` 迫使阶 `1`）。62A2 的七类周期元列举
被完全吸收。 -/
theorem exists_common_binary_2qr_period63 (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hqr_all : ∀ D : Finset (Red q r 2), D.Nonempty →
      D.card = q * r →
      ∃ C : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2), IsSpectralPair D Y →
          TilesWith Y C)
    {S : Finset (Red q r 2)} (hSne : S.Nonempty)
    (hS : S.card = 2 * q * r)
    {t : Red q r 2} (ht0 : t ≠ 0)
    (hper : ∀ x, x ∈ S ↔ x + t ∈ S) :
    ∃ C : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith Y C := by
  have he : 2 ≤ addOrderOf t := two_le_addOrderOf63 ht0
  apply SquareBatch62A2.exists_common_of_period_elem62 hSne hper
  intro D _ hDcard hDne
  by_cases hDqr : D.card = q * r
  · exact hqr_all D hDne hDqr
  · apply SquareBatch54C.exists_common_binaryClose_of_card_not_residual'
      hq hr hq2 hr2 hqr hDne
    refine ⟨hDqr, ?_⟩
    intro hD2qr
    rw [hS, hD2qr] at hDcard
    nlinarith [he, hq.pos, hr.pos,
      Nat.mul_pos hq.pos hr.pos]

/-- **BinaryClose 组装（63A2 弱化输入形）**：相对
62A2 `exists_common_binaryClose_62`，`qr`/`2qr`
输入只剩全 aperiodic 本体（任意非平凡周期支 §4
核销/化归，七类周期元列举消去）。 -/
theorem exists_common_binaryClose_63 (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {S : Finset (Red q r 2)} (hS : S.Nonempty)
    (hqr_in : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      SquareBatch62A2.invSubgroup62 S = ⊥ →
      ∃ C : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          TilesWith Y C)
    (h2qr_in : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      SquareBatch62A2.invSubgroup62 S = ⊥ →
      ∃ C : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          TilesWith Y C) :
    ∃ C : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith Y C := by
  classical
  have hqr_all : ∀ D : Finset (Red q r 2), D.Nonempty →
      D.card = q * r →
      ∃ C : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2), IsSpectralPair D Y →
          TilesWith Y C :=
    fun D hDne hD =>
      exists_common_binary_qr63 hq hr hq2 hr2 hqr hqr_in hDne hD
  by_cases hcardqr : S.card = q * r
  · exact hqr_all S hS hcardqr
  by_cases hcard2qr : S.card = 2 * q * r
  · rcases inv_bot_or_exists_period63 (S := S) with hbot |
      ⟨t, ht0, hper⟩
    · exact h2qr_in S hS hcard2qr hbot
    · exact exists_common_binary_2qr_period63 hq hr hq2 hr2 hqr
        hqr_all hS hcard2qr ht0 hper
  · exact SquareBatch54C.exists_common_binaryClose_of_card_not_residual'
      hq hr hq2 hr2 hqr hS ⟨hcardqr, hcard2qr⟩

end Binary63

/-! ## §5 真例（真调用，非空真） -/

/-- 例一：`3p`（`p = 5`）岸
`{0} ×ˢ {0,3,6} ×ˢ univ ⊆ Red 2 3 5` 有周期元
`(0,3,1)`（62A2 未列举的混合周期元，阶 `15`），
§2 任意周期分流给共补集无条件。 -/
theorem example63_3p_period031 :
    ∃ C : Set (Red 2 3 5),
      ∀ Y : Finset (Red 2 3 5),
        IsSpectralPair
          (({0} : Finset (ZMod (2 ^ 2))) ×ˢ
            ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ
            (Finset.univ : Finset (ZMod 5))) Y →
          TilesWith Y C := by
  apply exists_common_odd23_card_3p_period63 (by norm_num)
    (by norm_num) (by norm_num) (t := ((0, 3, 1) : Red 2 3 5))
  · exact ⟨(0, 0, 0), by decide⟩
  · rw [Finset.card_product, Finset.card_product]
    decide
  · intro h0
    have h1 : (1 : ZMod 5) = 0 :=
      congrArg (fun x : Red 2 3 5 => x.2.2) h0
    exact absurd h1 (by decide)
  · intro x
    simp only [Finset.mem_product, Finset.mem_univ,
      Finset.mem_singleton, and_true]
    have hdec : ∀ a : ZMod (3 ^ 2),
        a ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ↔
          a + 3 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by
      decide
    constructor
    · intro h
      refine ⟨by simpa using h.1, ?_⟩
      show x.2.1 + 3 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2)))
      exact (hdec x.2.1).mp h.2
    · intro h
      refine ⟨by simpa using h.1, ?_⟩
      apply (hdec x.2.1).mpr
      show x.2.1 + 3 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2)))
      exact h.2

/-- 例二：binary `qr`（`q = 3, r = 5`）岸
`{0,3,6} ×ˢ {0,1,2,3,4} ×ˢ {0} ⊆ Red 3 5 2` 有周期元
`(6,0,0)`（非 62A2 列举的 `(q,0,0) = (3,0,0)` 本身），
§4 任意周期分流给共补集无条件。 -/
theorem example63_binary_qr_period600 :
    ∃ C : Set (Red 3 5 2),
      ∀ Y : Finset (Red 3 5 2),
        IsSpectralPair
          (({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ
            ({0, 1, 2, 3, 4} : Finset (ZMod (5 ^ 2))) ×ˢ
            ({0} : Finset (ZMod 2))) Y →
          TilesWith Y C := by
  apply exists_common_binary_qr_period63 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (t := ((6, 0, 0) : Red 3 5 2))
  · exact ⟨(0, 0, 0), by decide⟩
  · rw [Finset.card_product, Finset.card_product]
    decide
  · intro h0
    have h1 : (6 : ZMod (3 ^ 2)) = 0 :=
      congrArg (fun x : Red 3 5 2 => x.1) h0
    exact absurd h1 (by decide)
  · intro x
    simp only [Finset.mem_product, Finset.mem_singleton]
    have hdec : ∀ a : ZMod (3 ^ 2),
        a ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ↔
          a + 6 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by
      decide
    constructor
    · intro h
      refine ⟨?_, by simpa using h.2⟩
      show x.1 + 6 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2)))
      exact (hdec x.1).mp h.1
    · intro h
      refine ⟨?_, by simpa using h.2⟩
      apply (hdec x.1).mpr
      show x.1 + 6 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2)))
      exact h.1

/-- 例三：数字六点岸 `partnerH61 5` 全 aperiodic
（不变子群平凡）、有真实伙伴 `shoreH61 5`——
`p = 5` 时 §3 收缩真调用：至少一岸非 primitive，
不再有 `p = 5` 例外支。 -/
theorem example63_digit_aperiodic_p5 :
    SquareBatch62A2.invSubgroup62
        (SquareBatch61A2.partnerH61 5) = ⊥ ∧
      (¬ SquareBatch55C.IsPrimitive55
          (SquareBatch61A2.partnerH61 5) ∨
        ¬ SquareBatch55C.IsPrimitive55
          (SquareBatch61A2.shoreH61 5)) := by
  have hbot : SquareBatch62A2.invSubgroup62
      (SquareBatch61A2.partnerH61 5) = ⊥ := by
    rw [invSubgroup62_eq_bot_iff63]
    intro t ht0 hper
    apply ht0
    have h0mem : (0 : Red 2 3 5) ∈
        SquareBatch61A2.partnerH61 5 := by
      unfold SquareBatch61A2.partnerH61
      decide
    have htmem : t ∈ SquareBatch61A2.partnerH61 5 := by
      have h := (hper 0).mp h0mem
      rwa [zero_add] at h
    have h12mem : ((1, 2, 0) : Red 2 3 5) ∈
        SquareBatch61A2.partnerH61 5 := by
      unfold SquareBatch61A2.partnerH61
      decide
    have hsum := (hper (1, 2, 0)).mp h12mem
    unfold SquareBatch61A2.partnerH61 at htmem hsum
    rw [Finset.mem_product, Finset.mem_product] at htmem hsum
    have ht1 : t.1 = 0 := by
      have hdec : ∀ a : ZMod (2 ^ 2),
          a ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) →
          1 + a ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) → a = 0 := by
        decide
      exact hdec t.1 htmem.1 hsum.1
    have ht2 : t.2.1 = 0 := by
      have hdec : ∀ a : ZMod (3 ^ 2),
          a ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
          2 + a ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
          a = 0 := by
        decide
      exact hdec t.2.1 htmem.2.1 hsum.2.1
    have ht3 : t.2.2 = 0 := Finset.mem_singleton.mp htmem.2.2
    exact Prod.ext ht1 (Prod.ext ht2 ht3)
  refine ⟨hbot, ?_⟩
  exact aperiodic_six_nonprimitive63 (by norm_num) (by norm_num)
    (by norm_num) (SquareBatch61A2.card_partnerH61 5) hbot
    SquareBatch61A2.spectral_shoreH61.symm

/-! ## 验收登记

* 已真证：不变子群/周期元等价与全 aperiodic 判据；
  Odd23 六点/`3p` 任意非平凡周期无条件核销、`6p`
  任意非平凡周期化归六点+`3p` 全族（阶算术）；
  全 aperiodic 六点有伙伴 ⇒ 非 primitive（含 `p = 5`，
  62A1 真消费）与六点 scoped 标记组装；Odd23 组装
  输入弱化为全 aperiodic `3p/6p` 本体 + 全 aperiodic
  非 primitive 六点标记；BinaryClose `qr` 任意周期
  无条件、`2qr` 任意周期化归 `qr` 全族、组装输入
  弱化为全 aperiodic `qr/2qr` 本体；三真例。
* 未证（残余，精确）：全 aperiodic 非 primitive 六点
  标记本体（Bell 10.13/10.14 genuine aperiodic 支，
  `p = 5` 例外已消）；全 aperiodic `3p/6p` 本体；
  全 aperiodic binary `qr/2qr` 本体。顶层双向仍
  条件，不标过 Lean。
-/

#check @mem_invSubgroup62_iff_period63
#check @invSubgroup62_eq_bot_iff63
#check @inv_bot_or_exists_period63
#check @two_le_addOrderOf63
#check @five_le_of_prime_ne_two_three63
#check @exists_common_odd23_card_six_period63
#check @exists_common_odd23_card_3p_period63
#check @exists_common_odd23_card_6p_period63
#check @aperiodic_six_nonprimitive63
#check @exists_common_odd23_card_six63
#check @exists_common_odd23_card_3p63
#check @exists_common_odd23_63
#check @exists_common_binary_qr_period63
#check @exists_common_binary_qr63
#check @exists_common_binary_2qr_period63
#check @exists_common_binaryClose_63
#check @example63_3p_period031
#check @example63_binary_qr_period600
#check @example63_digit_aperiodic_p5
#print axioms exists_common_odd23_card_six_period63
#print axioms exists_common_odd23_card_3p_period63
#print axioms exists_common_odd23_card_6p_period63
#print axioms aperiodic_six_nonprimitive63
#print axioms exists_common_odd23_card_six63
#print axioms exists_common_odd23_card_3p63
#print axioms exists_common_odd23_63
#print axioms exists_common_binary_qr_period63
#print axioms exists_common_binary_qr63
#print axioms exists_common_binary_2qr_period63
#print axioms exists_common_binaryClose_63
#print axioms example63_3p_period031
#print axioms example63_binary_qr_period600
#print axioms example63_digit_aperiodic_p5

end PaqBRC.SquareBatch63A2
