module

public import PaqBRC.SquareBatch12B
public import PaqBRC.CRTBridge
public import PaqBRC.UyarCyclic.ForwardC

@[expose] public section

/-!
# 三平方 batch13 B 路：Uyar Theorem C 同谱共同补集桥接

依据：`fuglede_github_repo/coordination/MUSE.md` 08:58 更新
（共同补集优先接 Uyar Theorem C，不必等通用 FKMS）。

## 外部输入（公开 Lean 源码，vendored）

Ali Uyar, `github.com/aliuyar1234/fuglede-cyclic-pnm-lean4`
commit `f37d1a414b28823c9a151c5403edd9ced82377ba`
（2026-12-12，Lean/Mathlib v4.35.0，mathlib rev
`56a005855ea17e0b0958f73ec801ae140b0a1679`，与本仓一致；
Apache-2.0，LICENSE 随附）。`theoremC_common_complement`
的依赖闭包 53 文件 vendored 至 `PaqBRC/UyarCyclic/`
（仅改 import 前缀 `FugledeCyclic.` → `PaqBRC.UyarCyclic.`，
保留 module 形；无 sorry/axiom 声明，公理见文末登记）。

定理签名（`FugledeCyclic.theoremC_common_complement`，
ForwardC.lean:92）：不同素数 `p q`、`p` 奇、`1 ≤ n`、`1 ≤ a`、
`m` 无平方因子、`(p*q).Coprime m`、
`q ≠ 2 → gcd(2,m) * q^(a-1) < p`、`q = 2 → 2^a < p` 时，
`ZMod (p^n * q^a * m)` 中每对真谱对 `(A, B)`
（Uyar 语义：`A` 非空、等势、频率差 `b₁-b₂` 上
`∑_{a∈A} charPair a (b₁-b₂) = 0`，`charPair` 即
`stdAddChar (a * ·)`，见其 `charPair_std`）满足
`TilesWith A (commonComplementC p n q a m B)`，
补集只依赖固定谱 `B` 与固定因子分解——同谱共同补集，
不需要固定谱独立铺砌、不调用通用 FKMS。

## 桥接（本文件真证）

降低一轴端点 `Red u v t = C_(u²) × C_(v²) × C_t`：
点侧 `Φred : ZMod (P²*Q²*T) ≃+ Red P Q T`、频率侧
`Ψred`（单位缩放，仿 CRTBridge `crtPhi₃/crtPsi₃` 但第三轴
指数 1 写成 `T` 本身，避免 `T^1` 字面错位），字符恒等式
`productChar (Φred x) (Ψred y) = stdAddChar (x*y)` 真证。
固定谱 `S`（非空）映为循环侧 `B = S.image Ψred.symm`，
成员 `Y'` 映为 `A = Y'.image Φred.symm`；
`IsSpectralPair S Y'` 经对称性 + CRT 字符恒等式恰为
Uyar 谱对 `(A, B)`。Uyar 补集只依赖 `B`，故同一补集
服务一切伙伴（`exists_common_complement_uyar_ordered`），
且固定谱自身铺砌由任一实际伙伴作谱得到
（`tilesG_uyar_routed`）——每一实际小谱成员是输入。

## 精确覆盖与残余（`Red u v t`，`u v t` 两两不同素数）

路由 `p = max(u,v)`、`q = min(u,v)`、`m = t`、`n = a = 2`：

| 情形 | 条件 | 覆盖 |
|---|---|---|
| `u,v,t` 全奇 | `p > q` 自动，`gcd(2,t)=1` | **全覆盖** |
| 单次轴 `t = 2` | 需 `2 * min(u,v) < max(u,v)` | 仅此范围 |
| `2` 是平方轴 | 需另一平方奇素数 `> 4`（即 `≥ 5`） | 仅此范围 |

残余（不标已证）：`t = 2` 且 `max(u,v) ≤ 2*min(u,v)`；
`2` 是平方轴且另一平方素数 `= 3`（如 `Red 2 3 t`/`Red 3 2 t`）；
固定谱为空（此时伙伴亦空、铺砌结论为假，不在接口内）。
覆盖范围内 missing/period 普通回提**两个外部输入
（小包 v2 + FKMS）同时去掉**，原 carry 提回保留
（`tiles_missing_shortcut_uyar` / `tiles_period_shortcut_uyar`）。
S6–S8 强纯标记核心、Core10 本体、两轴 canonical 不被替代；
门槛 G6 固定 mate 无此路由证据，未接入（门槛线未改）。
子群陪集有限特例降为后备，见 `SquareBatch13C`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch13B

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch3C
open PaqBRC.SquareBatch4C
open PaqBRC.SquareBatch12B
open PaqBRC.CRTBridge

variable {P Q T u v t p q r : ℕ}
  [NeZero P] [NeZero Q] [NeZero T] [NeZero u] [NeZero v]
  [NeZero t] [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. Uyar 语义桥：循环谱对与铺砌搬运 -/

/-- 库内循环谱对（`stdAddChar (x*y)` 核）⇒ Uyar 谱对
（`charPair` 差频正交）。语义逐项对齐：非空、等势、
`∑_{a∈A} charPair a (b₁-b₂) = 0`。 -/
theorem uyarPair_of_cyclicPair {N : ℕ} [NeZero N]
    {A B : Finset (ZMod N)} (hA : A.Nonempty)
    (h : IsCyclicSpectralPair A B) :
    FugledeCyclic.IsSpectralPair N A B := by
  refine ⟨hA, h.card_eq, fun b₁ hb₁ b₂ hb₂ hne => ?_⟩
  have horth := h.orthogonal b₂ hb₂ b₁ hb₁ (Ne.symm hne)
  unfold Selector.gram at horth
  rw [← horth]
  apply Finset.sum_congr rfl
  intro a _
  rw [FugledeCyclic.charPair_sub, FugledeCyclic.charPair_std,
    FugledeCyclic.charPair_std, mul_comm]

/-- Uyar 铺砌（有限补集、唯一表示）沿加法等价搬运为库内
`TilesWith`（集合补集）。 -/
theorem tilesWith_image_addEquiv_of_uyar {N : ℕ} {G : Type*}
    [AddCommGroup G] [DecidableEq G] (e : ZMod N ≃+ G)
    {A D : Finset (ZMod N)}
    (h : FugledeCyclic.TilesWith N A D) :
    TilesWith (A.image e) ↑(D.image e) := by
  intro g
  obtain ⟨z, hz, huniq⟩ := h.2.2 (e.symm g)
  refine ⟨(⟨e z.1, Finset.mem_image_of_mem e hz.1⟩,
    ⟨e z.2, by simp [hz.2.1]⟩), ?_, ?_⟩
  · show e z.1 + e z.2 = g
    rw [← map_add, hz.2.2, e.apply_symm_apply]
  · rintro ⟨⟨y, hy⟩, ⟨c, hc⟩⟩ hb
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c₀, hc₀, rfl⟩ := by
      simpa using hc
    have hzc : (y₀, c₀) = z := by
      apply huniq
      refine ⟨hy₀, hc₀, ?_⟩
      apply e.injective
      rw [map_add, hb, e.apply_symm_apply]
    exact Prod.ext (Subtype.ext (congrArg (fun w => e w.1) hzc))
      (Subtype.ext (congrArg (fun w => e w.2) hzc))

/-! ## 2. Red 环境的 CRT 点/频率映射与字符恒等式 -/

/-- 点侧 CRT：`ZMod (P²*Q²*T) ≃+ Red P Q T`。 -/
def phiRed (hPQ : (P ^ 2).Coprime (Q ^ 2))
    (hout : (P ^ 2 * Q ^ 2).Coprime T) :
    ZMod (P ^ 2 * Q ^ 2 * T) ≃+ Red P Q T :=
  ((crtPhi hout).toAddEquiv.trans
    ((crtPhi hPQ).toAddEquiv.prodCongr (AddEquiv.refl _))).trans
    AddEquiv.prodAssoc

/-- 频率侧 CRT（单位缩放）：`ZMod (P²*Q²*T) ≃+ Red P Q T`。 -/
def psiRed (hPQ : (P ^ 2).Coprime (Q ^ 2))
    (hout : (P ^ 2 * Q ^ 2).Coprime T) :
    ZMod (P ^ 2 * Q ^ 2 * T) ≃+ Red P Q T :=
  ((crtPsi hout).trans
    ((crtPsi hPQ).prodCongr (AddEquiv.refl _))).trans
    AddEquiv.prodAssoc

/-- 字符恒等式：点侧 `phiRed`、频率侧 `psiRed` 时
`productChar` 恰为循环字符 `stdAddChar (x*y)`。
两步迭代 CRTBridge 两轴恒等式。 -/
theorem productChar_phiRed_psiRed
    (hPQ : (P ^ 2).Coprime (Q ^ 2))
    (hout : (P ^ 2 * Q ^ 2).Coprime T)
    (x y : ZMod (P ^ 2 * Q ^ 2 * T)) :
    productChar (phiRed hPQ hout x) (psiRed hPQ hout y) =
      ZMod.stdAddChar (x * y) := by
  have h1 := productChar₂_crtPhi_crtPsi hPQ
    (crtPhi hout x).1 (crtPsi hout y).1
  have h2 := productChar₂_crtPhi_crtPsi hout x y
  have hΦ : phiRed hPQ hout x =
      ((crtPhi hPQ (crtPhi hout x).1).1,
        (crtPhi hPQ (crtPhi hout x).1).2, (crtPhi hout x).2) := rfl
  have hΨ : psiRed hPQ hout y =
      ((crtPsi hPQ (crtPsi hout y).1).1,
        (crtPsi hPQ (crtPsi hout y).1).2, (crtPsi hout y).2) := rfl
  rw [hΦ, hΨ]
  unfold productChar
  unfold productChar₂ at h1 h2
  calc ZMod.stdAddChar
          ((crtPhi hPQ (crtPhi hout x).1).1 *
            (crtPsi hPQ (crtPsi hout y).1).1) *
        ZMod.stdAddChar
          ((crtPhi hPQ (crtPhi hout x).1).2 *
            (crtPsi hPQ (crtPsi hout y).1).2) *
        ZMod.stdAddChar ((crtPhi hout x).2 * (crtPsi hout y).2)
      = (ZMod.stdAddChar
            ((crtPhi hPQ (crtPhi hout x).1).1 *
              (crtPsi hPQ (crtPsi hout y).1).1) *
          ZMod.stdAddChar
            ((crtPhi hPQ (crtPhi hout x).1).2 *
              (crtPsi hPQ (crtPsi hout y).1).2)) *
        ZMod.stdAddChar ((crtPhi hout x).2 * (crtPsi hout y).2) := by
        ring
    _ = ZMod.stdAddChar (x * y) := by rw [h1]; exact h2

/-- 循环谱对 ⟺ Red 谱对（点 `phiRed`、频率 `psiRed`）。 -/
theorem isCyclicSpectralPair_red_iff
    (hPQ : (P ^ 2).Coprime (Q ^ 2))
    (hout : (P ^ 2 * Q ^ 2).Coprime T)
    {X Y : Finset (ZMod (P ^ 2 * Q ^ 2 * T))} :
    IsCyclicSpectralPair X Y ↔
      IsSpectralPair (X.image (phiRed hPQ hout))
        (Y.image (psiRed hPQ hout)) :=
  isSpectralTable_image_equiv_iff (phiRed hPQ hout).toEquiv
    (psiRed hPQ hout).toEquiv
    (fun x y => productChar_phiRed_psiRed hPQ hout x y)

/-! ## 3. 有序路由主桥：固定谱的共同补集 -/

/-- Uyar 补集搬回 `Red P Q T`：只依赖固定谱 `S`
（经频率侧 `psiRed.symm`）与固定因子分解 `(P, Q, T)`。 -/
noncomputable def compRed (hPQ : (P ^ 2).Coprime (Q ^ 2))
    (hout : (P ^ 2 * Q ^ 2).Coprime T)
    (S : Finset (Red P Q T)) : Finset (Red P Q T) :=
  (FugledeCyclic.commonComplementC P 2 Q 2 T
    (S.image (psiRed hPQ hout).symm)).image (phiRed hPQ hout)

/-- **有序路由共同补集（主桥）**：`P Q T` 两两不同素数、
`P` 奇、显式界 `(Q≠2 → gcd(2,T)*Q < P) ∧ (Q=2 → 4 < P)`
（即 Uyar `n=a=2` 的两条界），固定谱 `S` 非空，则同一
补集 `compRed` 铺砌一切与 `S` 成真谱对的伙伴。
不需 `TilesG S`、不调用 FKMS/小包。 -/
theorem exists_common_complement_uyar_ordered
    (hP : P.Prime) (hQ : Q.Prime) (hT : T.Prime)
    (hPQ : P ≠ Q) (hPT : P ≠ T) (hQT : Q ≠ T)
    (hPodd : Odd P)
    (hcond : (Q ≠ 2 → Nat.gcd 2 T * Q < P) ∧ (Q = 2 → 4 < P))
    {S : Finset (Red P Q T)} (hS : S.Nonempty) :
    ∃ C' : Set (Red P Q T),
      ∀ Y' : Finset (Red P Q T), IsSpectralPair S Y' →
        TilesWith Y' C' := by
  classical
  have hcopPQ : (P ^ 2).Coprime (Q ^ 2) :=
    ((Nat.coprime_primes hP hQ).mpr hPQ).pow 2 2
  have hout : (P ^ 2 * Q ^ 2).Coprime T :=
    Nat.coprime_mul_iff_left.mpr
      ⟨((Nat.coprime_primes hP hT).mpr hPT).pow_left 2,
        ((Nat.coprime_primes hQ hT).mpr hQT).pow_left 2⟩
  refine ⟨↑(compRed hcopPQ hout S), fun Y' hs => ?_⟩
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hS
  set A := Y'.image (phiRed hcopPQ hout).symm with hA
  set B := S.image (psiRed hcopPQ hout).symm with hB
  have hpair : IsCyclicSpectralPair A B := by
    rw [isCyclicSpectralPair_red_iff hcopPQ hout]
    have hAimg : A.image (phiRed hcopPQ hout) = Y' := by
      simp [hA, Finset.image_image]
    have hBimg : B.image (psiRed hcopPQ hout) = S := by
      simp [hB, Finset.image_image]
    rw [hAimg, hBimg]
    exact hs.symm
  have hcop : (P * Q).Coprime T :=
    Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_primes hP hT).mpr hPT,
        (Nat.coprime_primes hQ hT).mpr hQT⟩
  have hU := FugledeCyclic.theoremC_common_complement hP hQ hPQ
    hPodd (by norm_num) (by norm_num) hT.squarefree hcop
    (fun h => by simpa using hcond.1 h)
    (fun h => by simpa using hcond.2 h)
    B A (uyarPair_of_cyclicPair (hY'.image _) hpair)
  have htiles := tilesWith_image_addEquiv_of_uyar
    (phiRed hcopPQ hout) hU
  have hAimg : A.image (phiRed hcopPQ hout) = Y' := by
    simp [hA, Finset.image_image]
  rw [hAimg] at htiles
  exact htiles

/-! ## 4. 前两轴交换与路由（max/min） -/

/-- 交换前两平方轴：`Red u v t → Red v u t`。 -/
def swap12 : Red u v t → Red v u t :=
  fun x => (x.2.1, x.1, x.2.2)

theorem swap12_add (x y : Red u v t) :
    swap12 (x + y) = swap12 x + swap12 y := rfl

theorem swap12_swap12 (x : Red u v t) :
    swap12 (swap12 x) = x := by
  obtain ⟨a, b, c⟩ := x
  rfl

theorem spectralPair_image_swap12 {X Y : Finset (Red u v t)}
    (hs : IsSpectralPair X Y) :
    IsSpectralPair (X.image swap12) (Y.image swap12) := by
  apply hs.image swap12 swap12
  · intro x _ y _ h
    have := congrArg swap12 h
    rwa [swap12_swap12, swap12_swap12] at this
  · intro x _ y _ h
    have := congrArg swap12 h
    rwa [swap12_swap12, swap12_swap12] at this
  · intro x _ y _
    simp only [productChar, swap12]
    ring

/-- 共同补集存在性在前两轴交换下搬运。 -/
theorem exists_common_complement_swap12
    {S : Finset (Red u v t)}
    (h : ∃ C' : Set (Red v u t),
      ∀ Y' : Finset (Red v u t),
        IsSpectralPair (S.image swap12) Y' → TilesWith Y' C') :
    ∃ C' : Set (Red u v t),
      ∀ Y' : Finset (Red u v t), IsSpectralPair S Y' →
        TilesWith Y' C' := by
  obtain ⟨C', hC'⟩ := h
  refine ⟨swap12 '' C', fun Y' hs => ?_⟩
  have htiles := hC' (Y'.image swap12)
    (spectralPair_image_swap12 hs)
  have hiff := (tilesWith_image_bij
    (swap12 (u := v) (v := u) (t := t))
    (swap12 (u := u) (v := v) (t := t))
    swap12_add swap12_swap12 swap12_swap12
    (Y := Y'.image swap12) (C := C')).mpr htiles
  have himg : (Y'.image swap12).image
      (swap12 (u := v) (v := u) (t := t)) = Y' := by
    rw [Finset.image_image]
    simp [Function.comp_def, swap12_swap12]
  rwa [himg] at hiff

/-- **路由版共同补集**：`{P, Q} = {u, v}`（任一序）、`P` 奇、
显式界成立时，`Red u v t` 中非空固定谱有共同补集。 -/
theorem exists_common_complement_uyar_routed
    (hu : u.Prime) (hv : v.Prime) (ht : t.Prime)
    (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    {S : Finset (Red u v t)} (hS : S.Nonempty)
    (hroute : ∃ P Q : ℕ,
      ((P = u ∧ Q = v) ∨ (P = v ∧ Q = u)) ∧ Odd P ∧
        (Q ≠ 2 → Nat.gcd 2 t * Q < P) ∧ (Q = 2 → 4 < P)) :
    ∃ C' : Set (Red u v t),
      ∀ Y' : Finset (Red u v t), IsSpectralPair S Y' →
        TilesWith Y' C' := by
  obtain ⟨P, Q, hPQord, hPodd, hcond⟩ := hroute
  rcases hPQord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact exists_common_complement_uyar_ordered hu hv ht huv hut
      hvt hPodd ⟨hcond.1, hcond.2⟩ hS
  · apply exists_common_complement_swap12
    exact exists_common_complement_uyar_ordered hv hu ht
      (Ne.symm huv) hvt hut hPodd ⟨hcond.1, hcond.2⟩
      (hS.image swap12)

/-- 全奇情形：`u v t` 两两不同奇素数，路由条件自动
（`p = max(u,v) > min(u,v) = q`，`gcd(2,t) = 1`）。全覆盖。 -/
theorem exists_common_complement_uyar_all_odd
    (hu : u.Prime) (hv : v.Prime) (ht : t.Prime)
    (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (hu2 : u ≠ 2) (hv2 : v ≠ 2) (ht2 : t ≠ 2)
    {S : Finset (Red u v t)} (hS : S.Nonempty) :
    ∃ C' : Set (Red u v t),
      ∀ Y' : Finset (Red u v t), IsSpectralPair S Y' →
        TilesWith Y' C' := by
  have hgcd : Nat.gcd 2 t = 1 :=
    (Nat.coprime_primes Nat.prime_two ht).mpr (Ne.symm ht2)
  rcases lt_trichotomy u v with h | h | h
  · apply exists_common_complement_uyar_routed hu hv ht huv hut
      hvt hS
    exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, hv.odd_of_ne_two hv2,
      fun _ => by rw [hgcd, one_mul]; exact h,
      fun h2 => absurd h2 hu2⟩
  · exact absurd h huv
  · apply exists_common_complement_uyar_routed hu hv ht huv hut
      hvt hS
    exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, hu.odd_of_ne_two hu2,
      fun _ => by rw [hgcd, one_mul]; exact h,
      fun h2 => absurd h2 hv2⟩

/-- 单次轴 `t = 2` 情形：仅覆盖 `2 * min(u,v) < max(u,v)`。
残余 `max(u,v) ≤ 2 * min(u,v)` 不在此列。 -/
theorem exists_common_complement_uyar_singleton_two
    (hu : u.Prime) (hv : v.Prime)
    (huv : u ≠ v) (hu2 : u ≠ 2) (hv2 : v ≠ 2)
    (hcond : 2 * min u v < max u v)
    {S : Finset (Red u v 2)} (hS : S.Nonempty) :
    ∃ C' : Set (Red u v 2),
      ∀ Y' : Finset (Red u v 2), IsSpectralPair S Y' →
        TilesWith Y' C' := by
  rcases lt_trichotomy u v with h | h | h
  · apply exists_common_complement_uyar_routed hu hv
      Nat.prime_two huv hu2 hv2 hS
    refine ⟨v, u, Or.inr ⟨rfl, rfl⟩, hv.odd_of_ne_two hv2,
      fun _ => ?_, fun h2 => absurd h2 hu2⟩
    rw [min_eq_left h.le, max_eq_right h.le] at hcond
    simpa using hcond
  · exact absurd h huv
  · apply exists_common_complement_uyar_routed hu hv
      Nat.prime_two huv hu2 hv2 hS
    refine ⟨u, v, Or.inl ⟨rfl, rfl⟩, hu.odd_of_ne_two hu2,
      fun _ => ?_, fun h2 => absurd h2 hv2⟩
    rw [min_eq_right h.le, max_eq_left h.le] at hcond
    simpa using hcond

/-- `2` 是平方轴情形：仅覆盖另一平方奇素数 `> 4`（`≥ 5`）。
残余另一平方素数 `= 3` 不在此列。 -/
theorem exists_common_complement_uyar_square_two
    (hu : u.Prime) (hv : v.Prime) (ht : t.Prime)
    (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (hcond : (u = 2 ∧ 4 < v) ∨ (v = 2 ∧ 4 < u))
    {S : Finset (Red u v t)} (hS : S.Nonempty) :
    ∃ C' : Set (Red u v t),
      ∀ Y' : Finset (Red u v t), IsSpectralPair S Y' →
        TilesWith Y' C' := by
  rcases hcond with ⟨rfl, hv4⟩ | ⟨rfl, hu4⟩
  · have hv2 : v ≠ 2 := by omega
    apply exists_common_complement_uyar_routed hu hv ht huv hut
      hvt hS
    exact ⟨v, 2, Or.inr ⟨rfl, rfl⟩, hv.odd_of_ne_two hv2,
      fun h => absurd rfl h, fun _ => hv4⟩
  · have hu2 : u ≠ 2 := by omega
    apply exists_common_complement_uyar_routed hu hv ht huv hut
      hvt hS
    exact ⟨u, 2, Or.inl ⟨rfl, rfl⟩, hu.odd_of_ne_two hu2,
      fun h => absurd rfl h, fun _ => hu4⟩

/-- 固定谱自身铺砌：任一实际伙伴作谱，经路由共同补集得到。
不需要小包/FKMS 先证固定谱铺砌。 -/
theorem tilesG_uyar_routed
    (hu : u.Prime) (hv : v.Prime) (ht : t.Prime)
    (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    {S Y₀ : Finset (Red u v t)} (hY₀ : Y₀.Nonempty)
    (hs : IsSpectralPair S Y₀)
    (hroute : ∃ P Q : ℕ,
      ((P = u ∧ Q = v) ∨ (P = v ∧ Q = u)) ∧ Odd P ∧
        (Q ≠ 2 → Nat.gcd 2 t * Q < P) ∧ (Q = 2 → 4 < P)) :
    TilesG S := by
  obtain ⟨C', hC'⟩ := exists_common_complement_uyar_routed
    hu hv ht huv hut hvt hY₀ hroute
  exact ⟨C', hC' S hs.symm⟩

/-! ## 5. 短路覆盖：missing / period 去掉两外部输入（路由范围内） -/

/-- **被动删位短路（Uyar 路由版，无外部输入）**：与 12B
`tiles_missing_shortcut` 同结论同 carry 提回；固定谱
`X.image dataMap ∈ Red q r t` 非空，路由条件对 `(q, r, t)`
成立时小包 v2 与 FKMS 同时去掉。 -/
theorem tiles_missing_shortcut_uyar
    (ht : t.Prime) (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, low y ≠ b)
    (hroute : ∃ P Q : ℕ,
      ((P = q ∧ Q = r) ∨ (P = r ∧ Q = q)) ∧ Odd P ∧
        (Q ≠ 2 → Nat.gcd 2 t * Q < P) ∧ (Q = 2 → 4 < P)) :
    TilesG X ∧ TilesG Y := by
  classical
  have red := square_missing_reduction ht hq hr htq htr hs miss
  have hS : (X.image dataMap).Nonempty := hX.image dataMap
  obtain ⟨C', hC'⟩ := exists_common_complement_uyar_routed
    hq hr ht hqr (Ne.symm htq) (Ne.symm htr) hS hroute
  have hY₀ : (Y.image (sourceMap (fun _ => 0))).Nonempty := by
    have hY : Y.Nonempty := by
      rw [← Finset.card_pos, ← hs.card_eq]
      exact Finset.card_pos.mpr hX
    exact hY.image _
  have hfixed : TilesG (X.image dataMap) :=
    tilesG_uyar_routed hq hr ht hqr (Ne.symm htq) (Ne.symm htr)
      hY₀ (red.spectral (fun _ => 0)) hroute
  have hCall : ∀ s : ℕ → ZMod t,
      TilesWith (Y.image (sourceMap s)) C' :=
    fun s => hC' _ (red.spectral s)
  exact ⟨⟨dataMap ⁻¹' Classical.choose hfixed,
      tilesWith_data_preimage red.data_inj
        (Classical.choose_spec hfixed)⟩,
    ⟨insertSet C', tilesWith_source_insert red.source_inj hCall⟩⟩

/-- **主动折叠短路（Uyar 路由版，无外部输入）**：与 12B
`tiles_period_shortcut` 同结论同提回；固定谱
`(X.image quotP).image rot122 ∈ Red q r p`，路由条件对
`(q, r, p)` 成立时小包 v2 与 FKMS 同时去掉。 -/
theorem tiles_period_shortcut_uyar
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : PeriodP X)
    (hroute : ∃ P Q : ℕ,
      ((P = q ∧ Q = r) ∨ (P = r ∧ Q = q)) ∧ Odd P ∧
        (Q ≠ 2 → Nat.gcd 2 p * Q < P) ∧ (Q = 2 → 4 < P)) :
    TilesG X ∧ TilesG Y := by
  classical
  obtain ⟨hfam, hslice_ne, hX'⟩ :=
    period_same_spectrum_family hp hs hX hper
  have hS : ((X.image quotP).image rot122).Nonempty :=
    hX'.image rot122
  obtain ⟨C', hC'⟩ := exists_common_complement_uyar_routed
    hq hr hp hqr (Ne.symm hpq) (Ne.symm hpr) hS hroute
  have hfixed : TilesG ((X.image quotP).image rot122) :=
    tilesG_uyar_routed hq hr hp hqr (Ne.symm hpq) (Ne.symm hpr)
      ((hslice_ne ⟨0, hp.pos⟩).image rot122)
      (spectralPair_image_rot122 (hfam ⟨0, hp.pos⟩)) hroute
  have hcommon : SquareBatch2A.CommonResetComplement Y
      (unrot122 '' C') := by
    intro s hslt
    rw [shiftedReset_zero_eq_resetP]
    have h : TilesWith
        (((lowSliceP Y s).image resetP).image rot122) C' :=
      hC' _ (spectralPair_image_rot122 (hfam ⟨s, hslt⟩))
    have hiff := (tilesWith_image_bij
      (unrot122 (p := p) (q := q) (r := r))
      (rot122 (p := p) (q := q) (r := r))
      unrot122_add rot122_unrot122 unrot122_rot122
      (Y := ((lowSliceP Y s).image resetP).image rot122)
      (C := C')).mpr h
    rwa [image_unrot122_image_rot122] at hiff
  obtain ⟨D', hD'⟩ := hfixed
  have hD : TilesWith (X.image quotP) (unrot122 '' D') := by
    have hiff := (tilesWith_image_bij
      (unrot122 (p := p) (q := q) (r := r))
      (rot122 (p := p) (q := q) (r := r))
      unrot122_add rot122_unrot122 unrot122_rot122
      (Y := (X.image quotP).image rot122) (C := D')).mpr hD'
    rwa [image_unrot122_image_rot122] at hiff
  exact SquareBatch2A.period_fold_tiles hp hper hD hcommon

/-! ## 6. 含 2 非空真调用例 -/

/-- 例一（单次轴 `t = 2`，`Red 7 3 2`：`2*3 < 7` 在覆盖内）：
单点固定谱（非空）共同补集经 Uyar 路由真给出。 -/
theorem example_uyar_singleton_two_732 :
    ∃ C' : Set (Red 7 3 2),
      ∀ Y' : Finset (Red 7 3 2),
        IsSpectralPair {(0, 0, 0)} Y' → TilesWith Y' C' :=
  exists_common_complement_uyar_singleton_two
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp)

/-- 例二（`2` 是平方轴，`Red 2 5 3`：另一平方素数 `5 > 4`
在覆盖内）：单点固定谱共同补集经 Uyar 路由真给出。 -/
theorem example_uyar_square_two_253 :
    ∃ C' : Set (Red 2 5 3),
      ∀ Y' : Finset (Red 2 5 3),
        IsSpectralPair {(0, 0, 0)} Y' → TilesWith Y' C' :=
  exists_common_complement_uyar_square_two
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Or.inl ⟨rfl, by decide⟩) (by simp)

/-- 例三（missing 短路含 2，`(q,r,t) = (7,3,2)` 路由在覆盖内）：
缺位谱对原两岸普通铺砌，无外部输入。 -/
theorem example_missing_uyar_732 :
    ∀ X Y : Finset (Amb 7 3 2), X.Nonempty →
      IsSpectralPair X Y →
      (∃ b < 2, ∀ y ∈ Y, low y ≠ b) →
      TilesG X ∧ TilesG Y :=
  fun X Y hX hs miss =>
    tiles_missing_shortcut_uyar (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hX hs miss
      ⟨7, 3, Or.inl ⟨rfl, rfl⟩, by decide,
        fun _ => by decide, fun h => by omega⟩

/-! ## 验收：签名与公理 -/

#check @FugledeCyclic.theoremC_common_complement
#check @uyarPair_of_cyclicPair
#check @productChar_phiRed_psiRed
#check @exists_common_complement_uyar_ordered
#check @exists_common_complement_uyar_routed
#check @exists_common_complement_uyar_all_odd
#check @exists_common_complement_uyar_singleton_two
#check @exists_common_complement_uyar_square_two
#check @tilesG_uyar_routed
#check @tiles_missing_shortcut_uyar
#check @tiles_period_shortcut_uyar
#check @example_uyar_singleton_two_732
#check @example_uyar_square_two_253
#check @example_missing_uyar_732

#print axioms FugledeCyclic.theoremC_common_complement
#print axioms exists_common_complement_uyar_ordered
#print axioms exists_common_complement_uyar_all_odd
#print axioms exists_common_complement_uyar_singleton_two
#print axioms exists_common_complement_uyar_square_two
#print axioms tiles_missing_shortcut_uyar
#print axioms tiles_period_shortcut_uyar
#print axioms example_uyar_singleton_two_732
#print axioms example_missing_uyar_732

end PaqBRC.SquareBatch13B
