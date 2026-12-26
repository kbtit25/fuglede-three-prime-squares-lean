module

public import PaqBRC.ParallelS4
public import PaqBRC.ReverseV7
public import PaqBRC.ResetOrder
public import PaqBRC.SmallPackV2.FourierBasics
public import PaqBRC.SmallPackV2.TilingSubgroup
public import PaqBRC.TwoPrimeV7

@[expose] public section

/-!
# 三平方 batch53 项 53M1：S4 折叠 d=1/2 原命题接线

派单：batch53（对方 commit `3c6cf98`，基线 batch52 `cfa49c7`）53M1。
目标：把 `ParallelS4.SwitchFoldedCoreS4 1` 与 `SwitchFoldedCoreS4 2`
从输入供给中删除——即由字面 `FoldedPackage`（含两岸普通铺砌
`TilesG Yq`、`TilesG Xs`、真实非空、开关纤维等原条件）直接导出矛盾，
从而经 `ParallelS4.switchPeriodSmall11_of_foldedCores` 无条件得到
`SwitchPeriodSmall11`。不改命题、不加假设；顶层三平方仍未闭合，
不标过 Lean。

## Terra 附件真实消费登记（原 SHA 核验版，仅去 import 行后拼入本模块，
## 命名空间/签名/证明范围不变；LOW d=2 tail 追加在 LOW 之后，
## D1/D2 tail 为组装正文）

* `Wave52TerraASwitchFinite.lean`（`Wave52TerraASwitchFinite`）：
  `actual_comparison`、`pooled`、`switchPlane` 的有限底座等。
* `Wave52TerraATyped.lean`（`PaqBRC.Wave52TerraA`）：
  `FoldedRMark`、`foldedPackage_false_of_native_pooled_balance`、
  `foldedPackage_false_of_actual_mark_transports`。
* `Wave52TerraAS4Low.lean` + `Wave52TerraAS4D2ExactLow.tail.lean`
  （`PaqBRC.Wave52TerraALow`）：`folded_low_bins_of_finiteT2'`、
  `folded_d2_exact_binary_low_bins_of_finiteT2'`、`exactLowBin`。
* `Wave52TerraAS4High.lean`（`PaqBRC.Wave52TerraAHigh`）：
  `folded_high_bins_of_finiteT2'`、
  `folded_high_nonempty_balanced_top_bin_of_finiteT2'`、`topBin`。
* `Wave52TerraAS4D2ExactHigh.lean`（`PaqBRC.Wave52TerraAD2High`）：
  `folded_d2_exact_binary_high_bins_of_finiteT2'`、`exactTopBin`。
* `Wave52TerraAS4Opposite.lean`（`PaqBRC.Wave52TerraAOpposite`）：
  `opposite_high_of_actual_low_comparison`、
  `folded_d1_opposite_high_of_actual_low_comparison`。
* `Wave52TerraAS4Pooled.lean`（`PaqBRC.Wave52TerraAPooled`）：
  `pooled_balance_of_actual_top_bin_card_balance`。
* `Wave52TerraAS4D1.tail.lean`（`PaqBRC.Wave52TerraAD1`）：
  `FoldedT1`、`FoldedT2`、`folded_d1_false_of_t1_t2'`。
* `Wave52TerraAS4D2.tail.lean`（`PaqBRC.Wave52TerraAD2`）：
  `folded_d2_false_of_t1_t2'`。

上述条件矛盾只吃两岸实际 `FiniteT1` 与修正 `FiniteT2'`（折叠指数
`(2,1,2)`、素数 `(p,2,r)`）。本文件新增的接线（`PaqBRC.SquareBatch53A`）：

1. `tilesG_iff_crtTiles_folded`：折叠环境普通铺砌与
   `CRTBox.Tiles (p,2,r;2,1,2)` 同一定义（`Iff.rfl`）。
2. `folded_finiteT1_of_tilesG`：现有 `ReverseT1.finiteT1_of_tiles`。
3. `folded_finiteT2'_of_tilesG`：派单 ReverseV7 内部复用路线实证——
   `ReverseT2.tiles_cyclicRep_iff` 取循环代表元；
   `p<r` 时 `ReverseV7.maskT2Three_of_tiles_induction`（门槛 `p<r`），
   递归 hard-core 回调由 `ReverseV7.hardCore_exponents_ge_two`
   给出中间指数 `2≤b'`，与 `b'≤1` 矛盾而消去；
   `r<p` 时保持同一代表元坐标，模数 cast 到 `(r,2,p)` 序跑同一归纳，
   再经 `maskT2Three_castSet`、`maskT2Three_swap12`、
   `maskT2Three_cycle` 把 mask 除数序搬回 `(p,2,r)`；
   最后 `ReverseT2.maskT2Three_cyclicRep_iff_finiteT2'` 落到修正
   `FiniteT2'`。两序都覆盖，无外部无许可源复制。
4. `folded_d1_false_of_package` / `folded_d2_false_of_package`：
   从字面 `FoldedPackage` 取两岸 `TilesG`，喂 Terra 条件矛盾。
5. `switchFoldedCoreS4_one` / `switchFoldedCoreS4_two` /
   `switchPeriodSmall11_proved53A`：d=1、d=2 两分支均从输入删除。
-/



/-! ## Terra 附件消费：Wave52TerraASwitchFinite.lean（去 import 行，余原文） -/

namespace Wave52TerraASwitchFinite

private theorem same_bit_of_three (a b c : Bool) : a=b ∨ a=c ∨ b=c := by
  cases a <;> cases b <;> cases c <;> decide

/-- The chosen actual fibre has at least the three indexed rows 0,1,2.
With a binary label, two of their literal labels agree. -/
theorem shared_binary_on_distinct_labels {r : Nat} (hr : 3 ≤ r) (b : Fin r → Bool) :
    ∃ i j, i ≠ j ∧ b i = b j := by
  let a : Fin r := ⟨0,by omega⟩
  let c : Fin r := ⟨1,by omega⟩
  let d : Fin r := ⟨2,by omega⟩
  have ac : a ≠ c := fun e => by have he := congrArg Fin.val e; change 0=1 at he; omega
  have ad : a ≠ d := fun e => by have he := congrArg Fin.val e; change 0=2 at he; omega
  have cd : c ≠ d := fun e => by have he := congrArg Fin.val e; change 1=2 at he; omega
  rcases same_bit_of_three (b a) (b c) (b d) with h | h | h
  · exact ⟨a,c,ac,h⟩
  · exact ⟨a,d,ad,h⟩
  · exact ⟨c,d,cd,h⟩

/-- The labels P and Q are genuine projections of listed rows. Choosing
one actual row per colour gives a same-P/same-binary comparison with
different colours; use colours = high R or low R as appropriate. -/
theorem actual_comparison {A P Q : Type} {r : Nat} (hr : 3 ≤ r)
    (rows : List A) (exP : A → P) (binary : A → Bool)
    (band : A → Q) (colour : A → Fin r) (p : P) (q : Q)
    (covers : ∀ i, ∃ a ∈ rows, exP a = p ∧ band a = q ∧ colour a = i) :
    ∃ a ∈ rows, ∃ b ∈ rows, exP a = exP b ∧ binary a = binary b ∧
      band a = band b ∧ colour a ≠ colour b := by
  let pick (i : Fin r) : A := Classical.choose (covers i)
  have hp (i : Fin r) : pick i ∈ rows ∧ exP (pick i)=p ∧
      band (pick i)=q ∧ colour (pick i)=i := Classical.choose_spec (covers i)
  obtain ⟨i,j,hne,he⟩ := shared_binary_on_distinct_labels hr (fun i => binary (pick i))
  obtain ⟨hi,hpi,hqi,hci⟩ := hp i
  obtain ⟨hj,hpj,hqj,hcj⟩ := hp j
  exact ⟨pick i,hi,pick j,hj,hpi.trans hpj.symm,he,hqi.trans hqj.symm,
    fun hh => hne (hci.symm.trans (hh.trans hcj))⟩

def bit (b : Bool) : Nat := if b then 1 else 0

def pooled {p r : Nat} (plane : Bool → Fin p → Fin r → Bool)
    (i : Fin p) (t : Fin r) : Nat :=
  bit (plane false i t) + bit (plane true i t)

def Switch {p r : Nat} (U : Fin p → Bool) (V : Fin r → Bool)
    (plane : Bool → Fin p → Fin r → Bool) : Prop :=
  (∀ i t, plane false i t = (U i && V t)) ∧
  (∀ i t, plane true i t = (!U i && !V t))

/-- Either orientation breaks pooled high-digit balance, independently
of the actual number of points in the full original spectral set. -/
theorem switch_violates_pooled_top_balance {p r : Nat}
    (U : Fin p → Bool) (V : Fin r → Bool)
    (plane : Bool → Fin p → Fin r → Bool) (h : Switch U V plane)
    (t₁ t₀ : Fin r) (h₁ : V t₁ = true) (h₀ : V t₀ = false) (i : Fin p) :
    pooled plane i t₁ ≠ pooled plane i t₀ := by
  unfold pooled
  rw [h.1 i t₁,h.1 i t₀,h.2 i t₁,h.2 i t₀,h₁,h₀]
  cases U i <;> decide

theorem not_switch_of_pooled_top_balance {p r : Nat}
    (U : Fin p → Bool) (V : Fin r → Bool)
    (plane : Bool → Fin p → Fin r → Bool) (i : Fin p)
    (t₁ t₀ : Fin r) (h₁ : V t₁ = true) (h₀ : V t₀ = false)
    (balance : ∀ t t', pooled plane i t = pooled plane i t') :
    ¬ Switch U V plane :=
  fun h => switch_violates_pooled_top_balance U V plane h t₁ t₀ h₁ h₀ i (balance t₁ t₀)

def U3 (i : Fin 2) : Bool := decide (i=0)
def V3 (t : Fin 3) : Bool := decide (t=1)
def fixture (b : Bool) (i : Fin 2) (t : Fin 3) : Bool :=
  if b then !U3 i && !V3 t else U3 i && V3 t

theorem actual_switch_fixture :
    Switch U3 V3 fixture ∧ ∀ i, pooled fixture i (1 : Fin 3) ≠ pooled fixture i 0 := by
  have h : Switch U3 V3 fixture := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨h,fun i => switch_violates_pooled_top_balance U3 V3 fixture h 1 0
    (by decide) (by decide) i⟩

theorem binary_requires_three_actual_labels :
    ¬ (∃ i j : Fin 2, i ≠ j ∧ decide (i=0) = decide (j=0)) := by decide

#print axioms shared_binary_on_distinct_labels
#print axioms actual_comparison
#print axioms switch_violates_pooled_top_balance
#print axioms not_switch_of_pooled_top_balance
#print axioms actual_switch_fixture
#print axioms binary_requires_three_actual_labels
end Wave52TerraASwitchFinite


/-! ## Terra 附件消费：Wave52TerraATyped.lean（去 import 行，余原文） -/

namespace PaqBRC.Wave52TerraA
open PaqBRC.ParallelS4
open Wave52TerraASwitchFinite
open PaqBRC.SquareBranches

set_option linter.unusedSectionVars false

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

private theorem binary_eq_of_same_zero_bit {x y : ZMod 2}
    (h : decide (x=0) = decide (y=0)) : x=y := by
  apply ZMod.val_injective
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  by_cases hz : x=0
  · have hzy : y=0 := of_decide_eq_true (h.symm.trans (decide_eq_true hz))
    rw [hz,hzy]
  · have hzy : y≠0 := fun e => hz (of_decide_eq_true (h.trans (decide_eq_true e)))
    have hx0 : x.val ≠ 0 := fun e => hz ((ZMod.val_eq_zero x).mp e)
    have hy0 : y.val ≠ 0 := fun e => hzy ((ZMod.val_eq_zero y).mp e)
    omega

/-- A genuine full R-top fibre on one exact P word would supply the
forbidden native comparison in the folded package. -/
theorem pureTopRFold_of_actual_fibre_coverage (hr : 3 ≤ r)
    {S : Finset (FoldAmb p r)} (xP : ZMod (p^2)) (c : ℕ)
    (covers : ∀ t : Fin r, ∃ y ∈ S, y.1=xP ∧ y.2.2.val%r=c ∧
        y.2.2.val/r=t.val) : PureTopRFold S := by
  classical
  let lab (y : FoldAmb p r) : Fin r :=
    ⟨y.2.2.val/r, Nat.div_lt_of_lt_mul (by simpa only [pow_two] using ZMod.val_lt y.2.2)⟩
  have hc : ∀ t, ∃ y ∈ S.toList, y.1=xP ∧ y.2.2.val%r=c ∧ lab y=t := by
    intro t
    obtain ⟨y,hy,hp,hc,ht⟩ := covers t
    exact ⟨y,by simpa using hy,hp,hc,Fin.ext ht⟩
  obtain ⟨u,hu,v,hv,hp,hbit,hrl,hrt⟩ :=
    actual_comparison hr S.toList (fun y => y.1) (fun y => decide (y.2.1=0))
      (fun y => y.2.2.val%r) lab xP c hc
  exact ⟨u,by simpa using hu,v,by simpa using hv,hp,
    binary_eq_of_same_zero_bit hbit,hrl,
    fun e => hrt (Fin.ext e)⟩

/-- Low-band variation with equal exact P and binary labels is the literal
comparer used to force the opposite high R mark. The Fourier step is
separate. -/
theorem folded_comparison_of_actual_low_coverage (hr : 3 ≤ r)
    {S : Finset (FoldAmb p r)} (xP : ZMod (p^2))
    (covers : ∀ c : Fin r, ∃ y ∈ S, y.1=xP ∧ y.2.2.val%r=c.val) :
    ∃ u ∈ S, ∃ v ∈ S, u.1=v.1 ∧ u.2.1=v.2.1 ∧
      u.2.2.val%r ≠ v.2.2.val%r := by
  classical
  let lab (y : FoldAmb p r) : Fin r := ⟨y.2.2.val%r,Nat.mod_lt _ (by exact NeZero.pos r)⟩
  have hc : ∀ c, ∃ y ∈ S.toList, y.1=xP ∧ ()=() ∧ lab y=c := by
    intro c
    obtain ⟨y,hy,hp,hl⟩ := covers c
    exact ⟨y,by simpa using hy,hp,rfl,Fin.ext hl⟩
  obtain ⟨u,hu,v,hv,hp,hbit,_,hrl⟩ :=
    actual_comparison hr S.toList (fun y => y.1) (fun y => decide (y.2.1=0))
      (fun _ => ()) lab xP () hc
  exact ⟨u,by simpa using hu,v,by simpa using hv,hp,
    binary_eq_of_same_zero_bit hbit,fun e => hrl (Fin.ext e)⟩

def nativeTopBin (S : Finset (FoldAmb p r)) (xP : ZMod (p^2)) (c : ℕ)
    (t : Fin r) : Finset (FoldAmb p r) :=
  S.filter fun y => y.1=xP ∧ y.2.2.val%r=c ∧ y.2.2.val/r=t.val

def nativeLowBin (S : Finset (FoldAmb p r)) (xP : ZMod (p^2))
    (c : Fin r) : Finset (FoldAmb p r) :=
  S.filter fun y => y.1=xP ∧ y.2.2.val%r=c.val

theorem pureTopRFold_of_actual_nonempty_balanced_top_bins (hr : 3 ≤ r)
    {S : Finset (FoldAmb p r)} (xP : ZMod (p^2)) (c : ℕ)
    (anchor : ∃ t, (nativeTopBin S xP c t).Nonempty)
    (balanced : ∀ t t', (nativeTopBin S xP c t).card = (nativeTopBin S xP c t').card) :
    PureTopRFold S := by
  apply pureTopRFold_of_actual_fibre_coverage hr xP c
  intro t
  obtain ⟨t',ht'⟩ := anchor
  have ht : (nativeTopBin S xP c t).Nonempty := Finset.card_pos.mp
    (by rw [balanced t t']; exact Finset.card_pos.mpr ht')
  obtain ⟨y,hy⟩ := ht
  have hh := Finset.mem_filter.mp hy
  exact ⟨y,hh.1,hh.2⟩

theorem folded_comparison_of_actual_nonempty_balanced_low_bins (hr : 3 ≤ r)
    {S : Finset (FoldAmb p r)} (xP : ZMod (p^2))
    (anchor : ∃ c, (nativeLowBin S xP c).Nonempty)
    (balanced : ∀ c c', (nativeLowBin S xP c).card = (nativeLowBin S xP c').card) :
    ∃ u ∈ S, ∃ v ∈ S, u.1=v.1 ∧ u.2.1=v.2.1 ∧
      u.2.2.val%r ≠ v.2.2.val%r := by
  apply folded_comparison_of_actual_low_coverage hr xP
  intro c
  obtain ⟨c',hc'⟩ := anchor
  have hc : (nativeLowBin S xP c).Nonempty := Finset.card_pos.mp
    (by rw [balanced c c']; exact Finset.card_pos.mpr hc')
  obtain ⟨y,hy⟩ := hc
  have hh := Finset.mem_filter.mp hy
  exact ⟨y,hh.1,hh.2⟩

noncomputable def switchPlane (S : Finset (FoldAmb p r)) (a c : ℕ)
    (b : Bool) (i : Fin p) (t : Fin r) : Bool :=
  decide ((((a+p*i.val : ℕ) : ZMod (p^2)), (if b then 1 else 0 : ZMod 2),
        ((c+r*t.val : ℕ) : ZMod (r^2))) ∈ S)

theorem no_native_switch_of_pooled_balance
    {S : Finset (FoldAmb p r)} {a c : ℕ}
    {U : Finset (Fin p)} {V : Finset (Fin r)}
    (hp : 0 < p) (hne : V.Nonempty) (hne' : V ≠ Finset.univ)
    (balance : ∀ i t t', pooled (switchPlane S a c) i t = pooled (switchPlane S a c) i t') :
    ¬ SwitchFiberFold S a c U V := by
  classical
  intro h
  have hSwitch : Switch (fun i => decide (i∈U)) (fun t => decide (t∈V))
      (switchPlane S a c) := by
    constructor
    · intro i t
      have ht := (h i.val i.isLt t.val t.isLt).1
      apply Bool.eq_iff_iff.mpr
      simpa [switchPlane] using ht
    · intro i t
      have ht := (h i.val i.isLt t.val t.isLt).2
      apply Bool.eq_iff_iff.mpr
      simpa [switchPlane] using ht
  obtain ⟨t₁,h₁⟩ := hne
  have hneg : ∃ t : Fin r, t ∉ V := by
    by_contra hn
    push Not at hn
    exact hne' (Finset.eq_univ_of_forall hn)
  obtain ⟨t₀,h₀⟩ := hneg
  let i : Fin p := ⟨0,hp⟩
  exact not_switch_of_pooled_top_balance _ _ _ i t₁ t₀
    (by simp [h₁]) (by simp [h₀]) (balance i) hSwitch

/-- Named literal R mark on the unchanged folded environment. -/
abbrev FoldedRMark (S : Finset (FoldAmb p r)) (level : ℕ) : Prop :=
  CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 2 level

theorem foldedPackage_false_of_native_pooled_balance
    {a c d : ℕ} {U : Finset (Fin p)} {V : Finset (Fin r)}
    {Yq Xs : Finset (FoldAmb p r)}
    (hp : 0 < p) (h : FoldedPackage p r a c d U V Yq Xs)
    (balance : ∀ i t t', pooled (switchPlane Xs a c) i t = pooled (switchPlane Xs a c) i t') :
    False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,U',V',_,hV,hV',hf⟩ := h
  exact no_native_switch_of_pooled_balance hp hV hV' balance hf

/-- Receiver for the actual reciprocal-mark proof. The two separate
Fourier-to-fibre implications and the terminal pooled balance are explicit
premises; ordinary tiling is NOT used as a substitute for any of them. -/
theorem foldedPackage_false_of_actual_mark_transports
    {a c d : ℕ} {U : Finset (Fin p)} {V : Finset (Fin r)}
    {Yq Xs : Finset (FoldAmb p r)} (hp : 0 < p) (hr : 3 ≤ r)
    (pack : FoldedPackage p r a c d U V Yq Xs)
    (oneMark : FoldedRMark Yq 1 ∨ FoldedRMark Yq 2)
    (topFibre : FoldedRMark Yq 2 → ∃ xP c,
      (∃ t, (nativeTopBin Yq xP c t).Nonempty) ∧
      ∀ t t', (nativeTopBin Yq xP c t).card = (nativeTopBin Yq xP c t').card)
    (lowFibre : FoldedRMark Yq 1 → ∃ xP,
      (∃ c, (nativeLowBin Yq xP c).Nonempty) ∧
      ∀ c c', (nativeLowBin Yq xP c).card = (nativeLowBin Yq xP c').card)
    (oppositeMark :
      (∃ u ∈ Yq, ∃ v ∈ Yq, u.1=v.1 ∧ u.2.1=v.2.1 ∧
        u.2.2.val%r ≠ v.2.2.val%r) → FoldedRMark Xs 2)
    (pooledHigh : FoldedRMark Xs 2 →
      ∀ i t t', pooled (switchPlane Xs a c) i t = pooled (switchPlane Xs a c) i t') :
    False := by
  have hNoTop : ¬ PureTopRFold Yq := by
    obtain ⟨_,_,_,_,_,_,_,h,_,_⟩ := pack
    exact h
  rcases oneMark with hlow | hhigh
  · obtain ⟨P,hP,hbal⟩ := lowFibre hlow
    exact foldedPackage_false_of_native_pooled_balance hp pack
      (pooledHigh (oppositeMark (folded_comparison_of_actual_nonempty_balanced_low_bins hr P hP hbal)))
  · obtain ⟨P,c,hP,hbal⟩ := topFibre hhigh
    exact hNoTop (pureTopRFold_of_actual_nonempty_balanced_top_bins hr P c hP hbal)

#print axioms pureTopRFold_of_actual_fibre_coverage
#print axioms folded_comparison_of_actual_low_coverage
#print axioms pureTopRFold_of_actual_nonempty_balanced_top_bins
#print axioms folded_comparison_of_actual_nonempty_balanced_low_bins
#print axioms no_native_switch_of_pooled_balance
#print axioms foldedPackage_false_of_native_pooled_balance
#print axioms foldedPackage_false_of_actual_mark_transports

end PaqBRC.Wave52TerraA


/-! ## Terra 附件消费：Wave52TerraAS4Low.lean（去 import 行，余原文） -/

namespace PaqBRC.Wave52TerraALow
open PaqBRC.ParallelS4
open FugledeP2Q2R
open scoped BigOperators ZMod
set_option linter.unusedSectionVars false

variable {p r : ℕ} [NeZero p] [NeZero r]

private theorem lowCharShared {r k : ℕ} [NeZero r] [NeZero k] [NeZero (r*k)]
    (v : ZMod r) (z : ZMod (r*k)) :
    ZMod.stdAddChar (z * ((v.val : ZMod (r*k)) * (k : ZMod (r*k)))) =
      character r (z.val : ZMod r) v := by
  have hh := character_scaledPoint v z
  let f := ZMod.castHom (Nat.dvd_mul_right r k) (ZMod r)
  have hz : f z = (z.val : ZMod r) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
  change character (r*k) (scaledPoint r k v) z = character r v (f z) at hh
  rw [hz] at hh
  simp only [character_eq_stdAddChar, scaledPoint] at hh ⊢
  rw [mul_comm z, mul_comm (z.val : ZMod r) v]
  exact hh

def lowMode (v : ZMod r) : ZMod (r^2) := (v.val : ZMod (r^2))*r

private theorem lowMode_order (v : ZMod r) :
    addOrderOf (lowMode v) = addOrderOf v := by
  have aux (N : ℕ) [NeZero N] (he : N = r*r) :
      addOrderOf ((v.val : ZMod N) * (r : ZMod N)) = addOrderOf v := by
    subst N
    exact scaledPoint_addOrder (m:=r) (k:=r) v
  exact aux (r^2) (pow_two r)

private theorem lowChar (v : ZMod r) (z : ZMod (r^2)) :
    ZMod.stdAddChar (z * lowMode v) = character r (z.val : ZMod r) v := by
  have aux (N : ℕ) [NeZero N] (he : N = r*r) (z : ZMod N) :
      ZMod.stdAddChar (z * ((v.val : ZMod N) * (r : ZMod N))) =
        character r (z.val : ZMod r) v := by
    subst N
    exact lowCharShared (k:=r) v z
  exact aux (r^2) (pow_two r) z

private theorem lowMode_order_prime (hr : r.Prime) (v : ZMod r) (hv : v ≠ 0) :
    addOrderOf (lowMode v) = r := by
  rw [lowMode_order]
  have h : addOrderOf v ∣ r :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  rcases (Nat.dvd_prime hr).mp h with h | h
  · exact (hv (AddMonoid.addOrderOf_eq_one_iff.mp h)).elim
  · exact h

/-- The precise mixed-order consequence supplied by genuine folded (T2).
Neither ordinary tiling nor the single R mark alone is a premise in place of (T2). -/
theorem folded_low_modes_of_finiteT2' (hp : p.Prime) (hr : r.Prime)
    {S : Finset (FoldAmb p r)}
    (t2 : ReverseT2.FiniteT2' (p:=p) (q:=2) (r:=r) (a:=2) (b:=1) (c:=2) S)
    (hp₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 1) (hp₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 2)
    (hr₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 2 1)
    (u : ZMod (p^2)) (v : ZMod r) (hv : v ≠ 0) :
    ReverseDirection.fourier S (u, (0 : ZMod 2), lowMode v) = 0 := by
  obtain ⟨j,hj,hu⟩ := ResetOrder.order_power hp u 0
  rw [sub_zero] at hu
  have hjmark : j=0 ∨ CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 j := by
    obtain h | h | h : j=0 ∨ j=1 ∨ j=2 := by omega
    · exact Or.inl h
    · rw [h]; exact Or.inr hp₁
    · rw [h]; exact Or.inr hp₂
  exact t2 j 0 1 hj (by decide) (by decide) hjmark (Or.inl rfl)
    (Or.inr hr₁) (by omega) _ hu (by simp) (by simpa using lowMode_order_prime hr v hv)

noncomputable def lowSliceMode (S : Finset (FoldAmb p r)) (x : ZMod (p^2)) (v : ZMod r) : ℂ :=
  ∑ z ∈ S.filter (fun z => z.1 = x), character r (z.2.2.val : ZMod r) v

/-- One Fourier inversion on P extracts each actual exact-P coefficient separately,
with the binary coordinate pooled. -/
theorem local_low_modes_of_global (S : Finset (FoldAmb p r))
    (h : ∀ (u : ZMod (p^2)) (v : ZMod r), v ≠ 0 →
      ReverseDirection.fourier S (u,(0 : ZMod 2),lowMode v) = 0)
    (x : ZMod (p^2)) (v : ZMod r) (hv : v ≠ 0) :
    lowSliceMode S x v = 0 := by
  classical
  have hd (u : ZMod (p^2)) :
      𝓕 (fun y => lowSliceMode S y v) u =
        ReverseDirection.fourier S (-u,(0 : ZMod 2),lowMode v) := by
    rw [dft_eq_sum_character, ReverseDirection.fourier]
    let H (z : FoldAmb p r) : ℂ :=
      character (p^2) z.1 (-u) * character r (z.2.2.val : ZMod r) v
    calc
      _ = ∑ y : ZMod (p^2), ∑ z ∈ S.filter (fun z => z.1 = y), H z := by
        apply Finset.sum_congr rfl
        intro y _
        rw [lowSliceMode, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        exact congrArg (fun w => character (p^2) w (-u) * character r (z.2.2.val : ZMod r) v)
          ((Finset.mem_filter.mp hz).2.symm)
      _ = ∑ z ∈ S, H z := Finset.sum_fiberwise S (fun z => z.1) H
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        simp only [H, productChar, mul_zero, AddChar.map_zero_eq_one, mul_one, lowChar, character_eq_stdAddChar]
  have he : 𝓕 (fun y => lowSliceMode S y v) = 𝓕 (fun _ : ZMod (p^2) => (0 : ℂ)) := by
    funext u
    rw [hd, h (-u) v hv, dft_eq_sum_character]
    simp
  exact congrFun ((ZMod.dft (N:=p^2) (E:=ℂ)).injective he) x

def lowBin (S : Finset (FoldAmb p r)) (x : ZMod (p^2)) (c : Fin r) :
    Finset (FoldAmb p r) := S.filter fun z => z.1=x ∧ z.2.2.val%r=c.val

/-- Actual LOW transport for d=1: real P-slice counts including both binary
values are equal, under the stated native corrected finite T2 and pure marks.
The type of the terminal filtered count is definally the checked Wave52 receiver's nativeLowBin. -/
theorem folded_low_bins_of_finiteT2' (hp : p.Prime) (hr : r.Prime)
    {S : Finset (FoldAmb p r)} (t2 : ReverseT2.FiniteT2' (p:=p) (q:=2) (r:=r) (a:=2) (b:=1) (c:=2) S)
    (hp₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 1) (hp₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 2) (hr₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 2 1)
    (x : ZMod (p^2)) (c c' : Fin r) :
    (lowBin S x c).card = (lowBin S x c').card := by
  classical
  let W := S.filter (fun z => z.1=x)
  let b (z : FoldAmb p r) : ZMod r := (z.2.2.val : ZMod r)
  let F (u : ZMod r) : ℂ := (W.filter (fun z => b z=u)).card
  have hF (v : ZMod r) :
      𝓕 F v = lowSliceMode S x (-v) := by
    rw [dft_eq_sum_character]
    unfold lowSliceMode
    change _ = ∑ z ∈ W, character r (b z) (-v)
    rw [← Finset.sum_fiberwise W b (fun z => character r (b z) (-v))]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [F]
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro z hz
    rw [(Finset.mem_filter.mp hz).2]
  have hzero (v : ZMod r) (hv : v ≠ 0) : 𝓕 F v = 0 := by
    rw [hF]
    exact local_low_modes_of_global S (folded_low_modes_of_finiteT2' hp hr t2 hp₁ hp₂ hr₁)
      x (-v) (neg_ne_zero.mpr hv)
  have hconstant (t : ZMod r) : F t = (r : ℂ)⁻¹ * 𝓕 F 0 := by
    rw [fourier_inversion F t]
    congr 1
    rw [Finset.sum_eq_single (0 : ZMod r)]
    · simp [character_eq_stdAddChar]
    · intro v _ hv
      rw [hzero v hv, mul_zero]
    · simp
  have hbin (a : Fin r) :
      W.filter (fun z => b z=(a.val : ZMod r)) = lowBin S x a := by
    ext z
    have hh : b z = (a.val : ZMod r) ↔ z.2.2.val%r=a.val := by
      constructor
      · intro he
        simpa only [b, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt] using congrArg ZMod.val he
      · intro he
        apply ZMod.val_injective r
        simpa only [b, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt] using he
    simp only [W, lowBin, Finset.mem_filter, hh, and_assoc]
  have hc := (hconstant (c.val : ZMod r)).trans (hconstant (c'.val : ZMod r)).symm
  dsimp only [F] at hc
  rw [hbin c,hbin c'] at hc
  exact Nat.cast_injective (R:=ℂ) hc

#print axioms folded_low_modes_of_finiteT2'
#print axioms local_low_modes_of_global
#print axioms folded_low_bins_of_finiteT2'
end PaqBRC.Wave52TerraALow


/-! ## Terra 附件消费：Wave52TerraAS4D2ExactLow.tail.lean（去 import 行，余原文） -/

namespace PaqBRC.Wave52TerraALow
open PaqBRC.ParallelS4
open FugledeP2Q2R
open scoped BigOperators ZMod
set_option linter.unusedSectionVars false
variable {p r : ℕ} [NeZero p] [NeZero r]

/-- The precise mixed-order consequence supplied by genuine folded (T2).
Neither ordinary tiling nor the single R mark alone is a premise in place of (T2). -/
theorem folded_signed_low_modes_of_finiteT2' (hp : p.Prime) (hr : r.Prime)
    {S : Finset (FoldAmb p r)}
    (t2 : ReverseT2.FiniteT2' (p:=p) (q:=2) (r:=r) (a:=2) (b:=1) (c:=2) S)
    (hp₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 1) (hp₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 2)
    (hr₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 2 1)
    (hb₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 1 1)
    (u : ZMod (p^2)) (w : ZMod 2) (v : ZMod r) (hv : v ≠ 0) :
    ReverseDirection.fourier S (u, w, lowMode v) = 0 := by
  obtain ⟨j,hj,hu⟩ := ResetOrder.order_power hp u 0
  rw [sub_zero] at hu
  have hjmark : j=0 ∨ CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 j := by
    obtain h | h | h : j=0 ∨ j=1 ∨ j=2 := by omega
    · exact Or.inl h
    · rw [h]; exact Or.inr hp₁
    · rw [h]; exact Or.inr hp₂
  obtain ⟨k,hk,hw⟩ := ResetOrder.order_power (r:=2) (D:=1) Nat.prime_two w 0
  rw [sub_zero] at hw
  have hkmark : k=0 ∨ CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 1 k := by
    obtain h | h : k=0 ∨ k=1 := by omega
    · exact Or.inl h
    · rw [h]; exact Or.inr hb₁
  exact t2 j k 1 hj hk (by decide) hjmark hkmark (Or.inr hr₁) (by omega) _ hu hw
    (by simpa using lowMode_order_prime hr v hv)

noncomputable def weightedLowSliceMode (S : Finset (FoldAmb p r)) (x : ZMod (p^2)) (w : ZMod 2) (v : ZMod r) : ℂ :=
  ∑ z ∈ S.filter (fun z => z.1 = x), character 2 z.2.1 w * character r (z.2.2.val : ZMod r) v

/-- One Fourier inversion on P extracts each actual exact-P coefficient separately,
with its actual signed binary character retained. -/
theorem local_weighted_low_modes_of_global (S : Finset (FoldAmb p r))
    (h : ∀ (u : ZMod (p^2)) (w : ZMod 2) (v : ZMod r), v ≠ 0 →
      ReverseDirection.fourier S (u,w,lowMode v) = 0)
    (x : ZMod (p^2)) (w : ZMod 2) (v : ZMod r) (hv : v ≠ 0) :
    weightedLowSliceMode S x w v = 0 := by
  classical
  have hd (u : ZMod (p^2)) :
      𝓕 (fun y => weightedLowSliceMode S y w v) u =
        ReverseDirection.fourier S (-u,w,lowMode v) := by
    rw [dft_eq_sum_character, ReverseDirection.fourier]
    let H (z : FoldAmb p r) : ℂ :=
      character (p^2) z.1 (-u) * (character 2 z.2.1 w * character r (z.2.2.val : ZMod r) v)
    calc
      _ = ∑ y : ZMod (p^2), ∑ z ∈ S.filter (fun z => z.1 = y), H z := by
        apply Finset.sum_congr rfl
        intro y _
        rw [weightedLowSliceMode, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        exact congrArg (fun a : ZMod (p^2) => character (p^2) a (-u) * (character 2 z.2.1 w * character r (z.2.2.val : ZMod r) v))
          ((Finset.mem_filter.mp hz).2.symm)
      _ = ∑ z ∈ S, H z := Finset.sum_fiberwise S (fun z => z.1) H
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        simp only [H, productChar, lowChar, character_eq_stdAddChar, mul_assoc]
  have he : 𝓕 (fun y => weightedLowSliceMode S y w v) = 𝓕 (fun _ : ZMod (p^2) => (0 : ℂ)) := by
    funext u
    rw [hd, h (-u) w v hv, dft_eq_sum_character]
    simp
  exact congrFun ((ZMod.dft (N:=p^2) (E:=ℂ)).injective he) x

noncomputable def exactLowSliceMode (S : Finset (FoldAmb p r)) (x : ZMod (p^2))
    (b : ZMod 2) (v : ZMod r) : ℂ :=
  ∑ z ∈ S.filter (fun z => z.1 = x ∧ z.2.1=b), character r (z.2.2.val : ZMod r) v

theorem local_exact_binary_low_modes_of_global (S : Finset (FoldAmb p r))
    (h : ∀ (u : ZMod (p^2)) (w : ZMod 2) (v : ZMod r), v ≠ 0 →
      ReverseDirection.fourier S (u,w,lowMode v) = 0)
    (x : ZMod (p^2)) (b : ZMod 2) (v : ZMod r) (hv : v ≠ 0) :
    exactLowSliceMode S x b v = 0 := by
  classical
  let W := S.filter (fun z => z.1=x)
  have hd (w : ZMod 2) :
      𝓕 (fun b' => exactLowSliceMode S x b' v) w = weightedLowSliceMode S x (-w) v := by
    rw [dft_eq_sum_character, weightedLowSliceMode]
    let H (z : FoldAmb p r) : ℂ := character 2 z.2.1 (-w) * character r (z.2.2.val : ZMod r) v
    change _ = ∑ z ∈ W, H z
    rw [← Finset.sum_fiberwise W (fun z => z.2.1) H]
    apply Finset.sum_congr rfl
    intro b' _
    rw [exactLowSliceMode, Finset.mul_sum]
    have hfilter : S.filter (fun z => z.1=x ∧ z.2.1=b') =
        W.filter (fun z => z.2.1=b') := by
      ext z
      simp only [W, Finset.mem_filter, and_assoc]
    rw [hfilter]
    apply Finset.sum_congr rfl
    intro z hz
    change character 2 b' (-w) * character r (z.2.2.val : ZMod r) v =
      character 2 z.2.1 (-w) * character r (z.2.2.val : ZMod r) v
    rw [(Finset.mem_filter.mp hz).2]
  have he : 𝓕 (fun b' => exactLowSliceMode S x b' v) =
      𝓕 (fun _ : ZMod 2 => (0 : ℂ)) := by
    funext w
    rw [hd, local_weighted_low_modes_of_global S h x (-w) v hv, dft_eq_sum_character]
    simp
  exact congrFun ((ZMod.dft (N:=2) (E:=ℂ)).injective he) b

def exactLowBin (S : Finset (FoldAmb p r)) (x : ZMod (p^2)) (bin : ZMod 2) (c : Fin r) :
    Finset (FoldAmb p r) := S.filter fun z => z.1=x ∧ z.2.1=bin ∧ z.2.2.val%r=c.val

/-- Actual d=2 LOW transport, keeping both exact P and exact binary data. -/
theorem folded_d2_exact_binary_low_bins_of_finiteT2' (hp : p.Prime) (hr : r.Prime)
    {S : Finset (FoldAmb p r)} (t2 : ReverseT2.FiniteT2' (p:=p) (q:=2) (r:=r) (a:=2) (b:=1) (c:=2) S)
    (hp₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 1) (hp₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 2) (hr₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 2 1)
    (hb₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 1 1)
    (x : ZMod (p^2)) (bin : ZMod 2) (c c' : Fin r) :
    (exactLowBin S x bin c).card = (exactLowBin S x bin c').card := by
  classical
  let W := S.filter (fun z => z.1=x ∧ z.2.1=bin)
  let b (z : FoldAmb p r) : ZMod r := (z.2.2.val : ZMod r)
  let F (u : ZMod r) : ℂ := (W.filter (fun z => b z=u)).card
  have hF (v : ZMod r) :
      𝓕 F v = exactLowSliceMode S x bin (-v) := by
    rw [dft_eq_sum_character]
    unfold exactLowSliceMode
    change _ = ∑ z ∈ W, character r (b z) (-v)
    rw [← Finset.sum_fiberwise W b (fun z => character r (b z) (-v))]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [F]
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro z hz
    rw [(Finset.mem_filter.mp hz).2]
  have hzero (v : ZMod r) (hv : v ≠ 0) : 𝓕 F v = 0 := by
    rw [hF]
    exact local_exact_binary_low_modes_of_global S (folded_signed_low_modes_of_finiteT2' hp hr t2 hp₁ hp₂ hr₁ hb₁)
      x bin (-v) (neg_ne_zero.mpr hv)
  have hconstant (t : ZMod r) : F t = (r : ℂ)⁻¹ * 𝓕 F 0 := by
    rw [fourier_inversion F t]
    congr 1
    rw [Finset.sum_eq_single (0 : ZMod r)]
    · simp [character_eq_stdAddChar]
    · intro v _ hv
      rw [hzero v hv, mul_zero]
    · simp
  have hbin (a : Fin r) :
      W.filter (fun z => b z=(a.val : ZMod r)) = exactLowBin S x bin a := by
    ext z
    have hh : b z = (a.val : ZMod r) ↔ z.2.2.val%r=a.val := by
      constructor
      · intro he
        simpa only [b, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt] using congrArg ZMod.val he
      · intro he
        apply ZMod.val_injective r
        simpa only [b, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt] using he
    simp only [W, exactLowBin, Finset.mem_filter, hh, and_assoc]
  have hc := (hconstant (c.val : ZMod r)).trans (hconstant (c'.val : ZMod r)).symm
  dsimp only [F] at hc
  rw [hbin c,hbin c'] at hc
  exact Nat.cast_injective (R:=ℂ) hc


#print axioms folded_signed_low_modes_of_finiteT2'
#print axioms local_exact_binary_low_modes_of_global
#print axioms folded_d2_exact_binary_low_bins_of_finiteT2'
end PaqBRC.Wave52TerraALow


/-! ## Terra 附件消费：Wave52TerraAS4High.lean（去 import 行，余原文） -/

namespace PaqBRC.Wave52TerraAHigh
open PaqBRC.ParallelS4 PaqBRC.SquareBranches
open FugledeP2Q2R
open scoped BigOperators ZMod
set_option linter.unusedSectionVars false

variable {p r : ℕ} [NeZero p] [NeZero r]

/-- The precise mixed-order consequence supplied by genuine folded (T2).
Neither ordinary tiling nor the single R mark alone is a premise in place of (T2). -/
theorem folded_high_modes_of_finiteT2' (hp : p.Prime)
    {S : Finset (FoldAmb p r)}
    (t2 : ReverseT2.FiniteT2' (p:=p) (q:=2) (r:=r) (a:=2) (b:=1) (c:=2) S)
    (hp₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 1) (hp₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 2)
    (hr₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 2 2)
    (u : ZMod (p^2)) (v : ZMod (r^2)) (hv : addOrderOf v = r^2) :
    ReverseDirection.fourier S (u, (0 : ZMod 2), v) = 0 := by
  obtain ⟨j,hj,hu⟩ := ResetOrder.order_power hp u 0
  rw [sub_zero] at hu
  have hjmark : j=0 ∨ CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 j := by
    obtain h | h | h : j=0 ∨ j=1 ∨ j=2 := by omega
    · exact Or.inl h
    · rw [h]; exact Or.inr hp₁
    · rw [h]; exact Or.inr hp₂
  exact t2 j 0 2 hj (by decide) (by decide) hjmark (Or.inl rfl)
    (Or.inr hr₂) (by omega) _ hu (by simp) hv

noncomputable def highSliceMode (S : Finset (FoldAmb p r)) (x : ZMod (p^2)) (v : ZMod (r^2)) : ℂ :=
  ∑ z ∈ S.filter (fun z => z.1 = x), character (r^2) z.2.2 v

/-- One Fourier inversion on P extracts each actual exact-P coefficient separately,
with the binary coordinate pooled. -/
theorem local_high_modes_of_global (S : Finset (FoldAmb p r))
    (h : ∀ (u : ZMod (p^2)) (v : ZMod (r^2)), addOrderOf v = r^2 →
      ReverseDirection.fourier S (u,(0 : ZMod 2),v) = 0)
    (x : ZMod (p^2)) (v : ZMod (r^2)) (hv : addOrderOf v = r^2) :
    highSliceMode S x v = 0 := by
  classical
  have hd (u : ZMod (p^2)) :
      𝓕 (fun y => highSliceMode S y v) u =
        ReverseDirection.fourier S (-u,(0 : ZMod 2),v) := by
    rw [dft_eq_sum_character, ReverseDirection.fourier]
    let H (z : FoldAmb p r) : ℂ :=
      character (p^2) z.1 (-u) * character (r^2) z.2.2 v
    calc
      _ = ∑ y : ZMod (p^2), ∑ z ∈ S.filter (fun z => z.1 = y), H z := by
        apply Finset.sum_congr rfl
        intro y _
        rw [highSliceMode, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        exact congrArg (fun w => character (p^2) w (-u) * character (r^2) z.2.2 v)
          ((Finset.mem_filter.mp hz).2.symm)
      _ = ∑ z ∈ S, H z := Finset.sum_fiberwise S (fun z => z.1) H
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        simp only [H, productChar, mul_zero, AddChar.map_zero_eq_one, mul_one, character_eq_stdAddChar]
  have he : 𝓕 (fun y => highSliceMode S y v) = 𝓕 (fun _ : ZMod (p^2) => (0 : ℂ)) := by
    funext u
    rw [hd, h (-u) v hv, dft_eq_sum_character]
    simp
  exact congrFun ((ZMod.dft (N:=p^2) (E:=ℂ)).injective he) x

/-- The actual high bin keeps exact P, fixes R-low, and pools the two binary values. -/
def topBin (S : Finset (FoldAmb p r)) (x : ZMod (p^2)) (c : ℕ) (t : Fin r) :
    Finset (FoldAmb p r) :=
  S.filter fun z => z.1=x ∧ z.2.2.val%r=c ∧ z.2.2.val/r=t.val

/-- Localized HIGH transport: after the primitive R modes vanish, the
actual pooled R histogram is invariant by the true r-step. -/
theorem folded_high_bins_of_finiteT2' (hp : p.Prime) (hr : r.Prime)
    {S : Finset (FoldAmb p r)}
    (t2 : ReverseT2.FiniteT2' (p:=p) (q:=2) (r:=r) (a:=2) (b:=1) (c:=2) S)
    (hp₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 1)
    (hp₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 2)
    (hr₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 2 2)
    (x : ZMod (p^2)) (c : ℕ) (hc : c < r) (t t' : Fin r) :
    (topBin S x c t).card = (topBin S x c t').card := by
  classical
  let W := S.filter (fun z => z.1=x)
  let F (u : ZMod (r^2)) : ℂ := (W.filter (fun z => z.2.2=u)).card
  have hF (v : ZMod (r^2)) :
      𝓕 F v = highSliceMode S x (-v) := by
    rw [dft_eq_sum_character]
    unfold highSliceMode
    change _ = ∑ z ∈ W, character (r^2) z.2.2 (-v)
    rw [← Finset.sum_fiberwise W (fun z => z.2.2) (fun z => character (r^2) z.2.2 (-v))]
    apply Finset.sum_congr rfl
    intro u _
    dsimp only [F]
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro z hz
    rw [(Finset.mem_filter.mp hz).2]
  have hzero (v : ZMod (r^2)) (hv : addOrderOf v = r^2) : 𝓕 F v = 0 := by
    rw [hF]
    exact local_high_modes_of_global S (folded_high_modes_of_finiteT2' hp t2 hp₁ hp₂ hr₂)
      x (-v) (by rwa [addOrderOf_neg])
  have hperiod : ∀ u, F (u + (r : ZMod (r^2))) = F u := by
    apply (periodic_iff_fourier_support F (r : ZMod (r^2))).mpr
    intro v hv
    obtain ⟨j,hj,ho⟩ := ResetOrder.order_power hr v 0
    rw [sub_zero] at ho
    have hj' : j ≤ 1 := by
      by_contra h
      have he : j = 2 := by omega
      rw [he] at ho
      exact hv (hzero v ho)
    have horder : addOrderOf v ∣ r := by
      rw [ho]
      simpa only [pow_one] using (show r ^ j ∣ r ^ 1 from Nat.pow_dvd_pow r hj')
    rw [character_eq_stdAddChar, ← nsmul_eq_mul,
      addOrderOf_dvd_iff_nsmul_eq_zero.mp horder, AddChar.map_zero_eq_one]
  have hconst (i : ℕ) : F ((c+r*i : ℕ) : ZMod (r^2)) = F (c : ZMod (r^2)) := by
    induction i with
    | zero => simp
    | succ i hi =>
      have he : ((c+r*(i+1) : ℕ) : ZMod (r^2)) =
          ((c+r*i : ℕ) : ZMod (r^2)) + (r : ZMod (r^2)) := by push_cast; ring
      change F ((c+r*(i+1) : ℕ) : ZMod (r^2)) = _
      rw [he, hperiod, hi]
  have hbin (i : Fin r) : W.filter
      (fun z => z.2.2 = ((c+r*i.val : ℕ) : ZMod (r^2))) = topBin S x c i := by
    ext z
    have he : z.2.2 = ((c+r*i.val : ℕ) : ZMod (r^2)) ↔
        z.2.2.val%r=c ∧ z.2.2.val/r=i.val := by
      constructor
      · intro h
        rw [h, val_mkCoord hc i.isLt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
          Nat.add_mul_div_left _ _ hr.pos, Nat.div_eq_of_lt hc, zero_add]
        exact ⟨rfl,rfl⟩
      · rintro ⟨hl,ht⟩
        apply ZMod.val_injective (r^2)
        rw [val_mkCoord hc i.isLt, ← hl, ← ht, Nat.mod_add_div]
    simp only [W, topBin, Finset.mem_filter, he, and_assoc]
  have he := (hconst t.val).trans (hconst t'.val).symm
  dsimp only [F] at he
  rw [hbin t, hbin t'] at he
  exact Nat.cast_injective (R:=ℂ) he

/-- Exists an actual nonempty anchored HIGH bin; no nonemptiness is invented for
other exact-P / old-R fibres. This has the earlier Switch receiver's literal premise. -/
theorem folded_high_nonempty_balanced_top_bin_of_finiteT2' (hp : p.Prime) (hr : r.Prime)
    {S : Finset (FoldAmb p r)} (hS : S.Nonempty)
    (t2 : ReverseT2.FiniteT2' (p:=p) (q:=2) (r:=r) (a:=2) (b:=1) (c:=2) S)
    (hp₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 1)
    (hp₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 2)
    (hr₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 2 2) :
    ∃ x c, (∃ t, (topBin S x c t).Nonempty) ∧
      ∀ t t', (topBin S x c t).card = (topBin S x c t').card := by
  classical
  obtain ⟨z,hz⟩ := hS
  let t : Fin r := ⟨z.2.2.val/r, Nat.div_lt_of_lt_mul (by simpa only [pow_two] using ZMod.val_lt z.2.2)⟩
  refine ⟨z.1,z.2.2.val%r,⟨t,z,Finset.mem_filter.mpr ⟨hz,rfl,rfl,rfl⟩⟩,?_⟩
  exact folded_high_bins_of_finiteT2' hp hr t2 hp₁ hp₂ hr₂ _ _
    (Nat.mod_lt _ hr.pos)

#print axioms folded_high_modes_of_finiteT2'
#print axioms local_high_modes_of_global
#print axioms folded_high_bins_of_finiteT2'
#print axioms folded_high_nonempty_balanced_top_bin_of_finiteT2'
end PaqBRC.Wave52TerraAHigh


/-! ## Terra 附件消费：Wave52TerraAS4D2ExactHigh.lean（去 import 行，余原文） -/

namespace PaqBRC.Wave52TerraAD2High
open PaqBRC.ParallelS4 PaqBRC.SquareBranches
open FugledeP2Q2R
open scoped BigOperators ZMod
set_option linter.unusedSectionVars false

variable {p r : ℕ} [NeZero p] [NeZero r]

/-- The precise mixed-order consequence supplied by genuine folded (T2).
Neither ordinary tiling nor the single R mark alone is a premise in place of (T2). -/
theorem folded_signed_high_modes_of_finiteT2' (hp : p.Prime)
    {S : Finset (FoldAmb p r)}
    (t2 : ReverseT2.FiniteT2' (p:=p) (q:=2) (r:=r) (a:=2) (b:=1) (c:=2) S)
    (hp₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 1) (hp₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 2)
    (hr₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 2 2)
    (hb₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 1 1)
    (u : ZMod (p^2)) (w : ZMod 2) (v : ZMod (r^2)) (hv : addOrderOf v = r^2) :
    ReverseDirection.fourier S (u, w, v) = 0 := by
  obtain ⟨j,hj,hu⟩ := ResetOrder.order_power hp u 0
  rw [sub_zero] at hu
  have hjmark : j=0 ∨ CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 j := by
    obtain h | h | h : j=0 ∨ j=1 ∨ j=2 := by omega
    · exact Or.inl h
    · rw [h]; exact Or.inr hp₁
    · rw [h]; exact Or.inr hp₂
  obtain ⟨k,hk,hw⟩ := ResetOrder.order_power (r:=2) (D:=1) Nat.prime_two w 0
  rw [sub_zero] at hw
  have hkmark : k=0 ∨ CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 1 k := by
    obtain h | h : k=0 ∨ k=1 := by omega
    · exact Or.inl h
    · rw [h]; exact Or.inr hb₁
  exact t2 j k 2 hj hk (by decide) hjmark hkmark (Or.inr hr₂) (by omega) _ hu hw hv

noncomputable def weightedHighSliceMode (S : Finset (FoldAmb p r)) (x : ZMod (p^2)) (w : ZMod 2) (v : ZMod (r^2)) : ℂ :=
  ∑ z ∈ S.filter (fun z => z.1 = x), character 2 z.2.1 w * character (r^2) z.2.2 v

/-- One Fourier inversion on P extracts each actual exact-P coefficient separately,
with its actual signed binary character retained. -/
theorem local_weighted_high_modes_of_global (S : Finset (FoldAmb p r))
    (h : ∀ (u : ZMod (p^2)) (w : ZMod 2) (v : ZMod (r^2)), addOrderOf v = r^2 →
      ReverseDirection.fourier S (u,w,v) = 0)
    (x : ZMod (p^2)) (w : ZMod 2) (v : ZMod (r^2)) (hv : addOrderOf v = r^2) :
    weightedHighSliceMode S x w v = 0 := by
  classical
  have hd (u : ZMod (p^2)) :
      𝓕 (fun y => weightedHighSliceMode S y w v) u =
        ReverseDirection.fourier S (-u,w,v) := by
    rw [dft_eq_sum_character, ReverseDirection.fourier]
    let H (z : FoldAmb p r) : ℂ :=
      character (p^2) z.1 (-u) * (character 2 z.2.1 w * character (r^2) z.2.2 v)
    calc
      _ = ∑ y : ZMod (p^2), ∑ z ∈ S.filter (fun z => z.1 = y), H z := by
        apply Finset.sum_congr rfl
        intro y _
        rw [weightedHighSliceMode, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        exact congrArg (fun a : ZMod (p^2) => character (p^2) a (-u) * (character 2 z.2.1 w * character (r^2) z.2.2 v))
          ((Finset.mem_filter.mp hz).2.symm)
      _ = ∑ z ∈ S, H z := Finset.sum_fiberwise S (fun z => z.1) H
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        simp only [H, productChar, character_eq_stdAddChar, mul_assoc]
  have he : 𝓕 (fun y => weightedHighSliceMode S y w v) = 𝓕 (fun _ : ZMod (p^2) => (0 : ℂ)) := by
    funext u
    rw [hd, h (-u) w v hv, dft_eq_sum_character]
    simp
  exact congrFun ((ZMod.dft (N:=p^2) (E:=ℂ)).injective he) x

noncomputable def exactHighSliceMode (S : Finset (FoldAmb p r)) (x : ZMod (p^2))
    (b : ZMod 2) (v : ZMod (r^2)) : ℂ :=
  ∑ z ∈ S.filter (fun z => z.1 = x ∧ z.2.1=b), character (r^2) z.2.2 v

theorem local_exact_binary_high_modes_of_global (S : Finset (FoldAmb p r))
    (h : ∀ (u : ZMod (p^2)) (w : ZMod 2) (v : ZMod (r^2)), addOrderOf v = r^2 →
      ReverseDirection.fourier S (u,w,v) = 0)
    (x : ZMod (p^2)) (b : ZMod 2) (v : ZMod (r^2)) (hv : addOrderOf v = r^2) :
    exactHighSliceMode S x b v = 0 := by
  classical
  let W := S.filter (fun z => z.1=x)
  have hd (w : ZMod 2) :
      𝓕 (fun b' => exactHighSliceMode S x b' v) w = weightedHighSliceMode S x (-w) v := by
    rw [dft_eq_sum_character, weightedHighSliceMode]
    let H (z : FoldAmb p r) : ℂ := character 2 z.2.1 (-w) * character (r^2) z.2.2 v
    change _ = ∑ z ∈ W, H z
    rw [← Finset.sum_fiberwise W (fun z => z.2.1) H]
    apply Finset.sum_congr rfl
    intro b' _
    rw [exactHighSliceMode, Finset.mul_sum]
    have hfilter : S.filter (fun z => z.1=x ∧ z.2.1=b') =
        W.filter (fun z => z.2.1=b') := by
      ext z
      simp only [W, Finset.mem_filter, and_assoc]
    rw [hfilter]
    apply Finset.sum_congr rfl
    intro z hz
    change character 2 b' (-w) * character (r^2) z.2.2 v =
      character 2 z.2.1 (-w) * character (r^2) z.2.2 v
    rw [(Finset.mem_filter.mp hz).2]
  have he : 𝓕 (fun b' => exactHighSliceMode S x b' v) =
      𝓕 (fun _ : ZMod 2 => (0 : ℂ)) := by
    funext w
    rw [hd, local_weighted_high_modes_of_global S h x (-w) v hv, dft_eq_sum_character]
    simp
  exact congrFun ((ZMod.dft (N:=2) (E:=ℂ)).injective he) b

/-- The actual high bin keeps exact P, binary, and R-low. -/
def exactTopBin (S : Finset (FoldAmb p r)) (x : ZMod (p^2)) (b : ZMod 2) (c : ℕ) (t : Fin r) :
    Finset (FoldAmb p r) :=
  S.filter fun z => z.1=x ∧ z.2.1=b ∧ z.2.2.val%r=c ∧ z.2.2.val/r=t.val

/-- Localized HIGH transport: after the primitive R modes vanish, the
actual binary-resolved R histogram is invariant by the true r-step. -/
theorem folded_d2_exact_binary_high_bins_of_finiteT2' (hp : p.Prime) (hr : r.Prime)
    {S : Finset (FoldAmb p r)}
    (t2 : ReverseT2.FiniteT2' (p:=p) (q:=2) (r:=r) (a:=2) (b:=1) (c:=2) S)
    (hp₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 1)
    (hp₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 2)
    (hr₂ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 2 2)
    (hb₁ : CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 1 1)
    (x : ZMod (p^2)) (b : ZMod 2) (c : ℕ) (hc : c < r) (t t' : Fin r) :
    (exactTopBin S x b c t).card = (exactTopBin S x b c t').card := by
  classical
  let W := S.filter (fun z => z.1=x ∧ z.2.1=b)
  let F (u : ZMod (r^2)) : ℂ := (W.filter (fun z => z.2.2=u)).card
  have hF (v : ZMod (r^2)) :
      𝓕 F v = exactHighSliceMode S x b (-v) := by
    rw [dft_eq_sum_character]
    unfold exactHighSliceMode
    change _ = ∑ z ∈ W, character (r^2) z.2.2 (-v)
    rw [← Finset.sum_fiberwise W (fun z => z.2.2) (fun z => character (r^2) z.2.2 (-v))]
    apply Finset.sum_congr rfl
    intro u _
    dsimp only [F]
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro z hz
    rw [(Finset.mem_filter.mp hz).2]
  have hzero (v : ZMod (r^2)) (hv : addOrderOf v = r^2) : 𝓕 F v = 0 := by
    rw [hF]
    exact local_exact_binary_high_modes_of_global S (folded_signed_high_modes_of_finiteT2' hp t2 hp₁ hp₂ hr₂ hb₁)
      x b (-v) (by rwa [addOrderOf_neg])
  have hperiod : ∀ u, F (u + (r : ZMod (r^2))) = F u := by
    apply (periodic_iff_fourier_support F (r : ZMod (r^2))).mpr
    intro v hv
    obtain ⟨j,hj,ho⟩ := ResetOrder.order_power hr v 0
    rw [sub_zero] at ho
    have hj' : j ≤ 1 := by
      by_contra h
      have he : j = 2 := by omega
      rw [he] at ho
      exact hv (hzero v ho)
    have horder : addOrderOf v ∣ r := by
      rw [ho]
      simpa only [pow_one] using (show r ^ j ∣ r ^ 1 from Nat.pow_dvd_pow r hj')
    rw [character_eq_stdAddChar, ← nsmul_eq_mul,
      addOrderOf_dvd_iff_nsmul_eq_zero.mp horder, AddChar.map_zero_eq_one]
  have hconst (i : ℕ) : F ((c+r*i : ℕ) : ZMod (r^2)) = F (c : ZMod (r^2)) := by
    induction i with
    | zero => simp
    | succ i hi =>
      have he : ((c+r*(i+1) : ℕ) : ZMod (r^2)) =
          ((c+r*i : ℕ) : ZMod (r^2)) + (r : ZMod (r^2)) := by push_cast; ring
      change F ((c+r*(i+1) : ℕ) : ZMod (r^2)) = _
      rw [he, hperiod, hi]
  have hbin (i : Fin r) : W.filter
      (fun z => z.2.2 = ((c+r*i.val : ℕ) : ZMod (r^2))) = exactTopBin S x b c i := by
    ext z
    have he : z.2.2 = ((c+r*i.val : ℕ) : ZMod (r^2)) ↔
        z.2.2.val%r=c ∧ z.2.2.val/r=i.val := by
      constructor
      · intro h
        rw [h, val_mkCoord hc i.isLt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
          Nat.add_mul_div_left _ _ hr.pos, Nat.div_eq_of_lt hc, zero_add]
        exact ⟨rfl,rfl⟩
      · rintro ⟨hl,ht⟩
        apply ZMod.val_injective (r^2)
        rw [val_mkCoord hc i.isLt, ← hl, ← ht, Nat.mod_add_div]
    simp only [W, exactTopBin, Finset.mem_filter, he, and_assoc]
  have he := (hconst t.val).trans (hconst t'.val).symm
  dsimp only [F] at he
  rw [hbin t, hbin t'] at he
  exact Nat.cast_injective (R:=ℂ) he

#print axioms folded_signed_high_modes_of_finiteT2'
#print axioms local_exact_binary_high_modes_of_global
#print axioms folded_d2_exact_binary_high_bins_of_finiteT2'
end PaqBRC.Wave52TerraAD2High


/-! ## Terra 附件消费：Wave52TerraAS4Opposite.lean（去 import 行，余原文） -/

namespace PaqBRC.Wave52TerraAOpposite
open PaqBRC.ParallelS4
set_option linter.unusedSectionVars false

variable {p r : ℕ} [NeZero p] [NeZero r]

/-- In the actual square R coordinate, a different low residue makes the
difference primitive of order r². -/
theorem order_square_of_ne_low (hr : r.Prime) {u v : ZMod (r^2)}
    (hne : u.val % r ≠ v.val % r) :
    addOrderOf (u-v) = r^2 := by
  obtain ⟨j,hj,ho⟩ := ResetOrder.order_power hr u v
  have hj₂ : j=2 := by
    by_contra hn
    have hj₁ : j ≤ 1 := by omega
    have hd : addOrderOf (u-v) ∣ r^(2-1) := by
      rw [ho]
      exact Nat.pow_dvd_pow r hj₁
    have he := (SupportTiling.order_mod (p:=r) (D:=2) u v (n:=1) (by decide)).mp hd
    exact hne (by simpa only [pow_one] using he)
  rw [ho,hj₂]

/-- The actual same-exact-P, same-binary LOW comparison in Yq forces the
opposite native HIGH mark in Xs. No T1, T2, or tiling hypothesis. -/
theorem opposite_high_of_actual_low_comparison (hr : r.Prime)
    {Yq Xs : Finset (FoldAmb p r)} (hs : IsSpectralPair Yq Xs)
    (h : ∃ u ∈ Yq, ∃ v ∈ Yq, u.1=v.1 ∧ u.2.1=v.2.1 ∧
      u.2.2.val%r ≠ v.2.2.val%r) :
    CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) Xs 2 2 := by
  obtain ⟨u,hu,v,hv,hP,hB,hl⟩ := h
  have hn : u ≠ v := fun e => hl (congrArg (fun z : FoldAmb p r => z.2.2.val%r) e)
  have hM : PrefixRankNorm.PureMark (r:=r) (B:=2) Xs 2 :=
    PrefixRankNorm.pureMark_of_same_H hr hs hu hv hn hP hB
      (by decide) (by decide) (order_square_of_ne_low hr hl)
  exact (TwoPrimeV7.pureZero_axis_two_iff
    (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) (k:=2)).mpr hM

/-- Literal d=1 folded package receiver; the earlier Switch assembly's
oppositeMark premise is now supplied directly by package spectrality. -/
theorem folded_d1_opposite_high_of_actual_low_comparison (hr : r.Prime)
    {a c : ℕ} {U : Finset (Fin p)} {V : Finset (Fin r)}
    {Yq Xs : Finset (FoldAmb p r)}
    (pack : FoldedPackage p r a c 1 U V Yq Xs)
    (h : ∃ u ∈ Yq, ∃ v ∈ Yq, u.1=v.1 ∧ u.2.1=v.2.1 ∧
      u.2.2.val%r ≠ v.2.2.val%r) :
    CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) Xs 2 2 :=
  opposite_high_of_actual_low_comparison hr pack.1 h

#print axioms order_square_of_ne_low
#print axioms opposite_high_of_actual_low_comparison
#print axioms folded_d1_opposite_high_of_actual_low_comparison

end PaqBRC.Wave52TerraAOpposite


/-! ## Terra 附件消费：Wave52TerraAS4Pooled.lean（去 import 行，余原文） -/

namespace PaqBRC.Wave52TerraAPooled
open PaqBRC.ParallelS4 PaqBRC.SquareBranches
open Wave52TerraASwitchFinite
set_option linter.unusedSectionVars false
variable {p r : ℕ} [NeZero p] [NeZero r]

private theorem zmod2_zero_or_one (w : ZMod 2) : w=0 ∨ w=1 := by
  have hw := ZMod.val_lt w
  obtain h | h : w.val=0 ∨ w.val=1 := by omega
  · exact Or.inl ((ZMod.val_eq_zero w).mp h)
  · right
    apply ZMod.val_injective 2
    exact h.trans (show (1 : ZMod 2).val = 1 by decide).symm

theorem r_address_iff (c : ℕ) (hc : c<r) (t : Fin r) (z : ZMod (r^2)) :
    z = ((c+r*t.val : ℕ) : ZMod (r^2)) ↔ z.val%r=c ∧ z.val/r=t.val := by
  constructor
  · intro h
    rw [h, val_mkCoord hc t.isLt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
      Nat.add_mul_div_left _ _ (NeZero.pos r), Nat.div_eq_of_lt hc, zero_add]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h₁,h₂⟩
    apply ZMod.val_injective (r^2)
    rw [val_mkCoord hc t.isLt, ← h₁, ← h₂, Nat.mod_add_div]

/-- The actual top bin is cut from the two literal points over its fixed addresses. -/
theorem actual_top_bin_eq_filtered_two_binary_points
    (S : Finset (FoldAmb p r)) (a c : ℕ) (hc : c<r) (i : Fin p) (t : Fin r) :
    S.filter (fun z =>
      z.1 = ((a+p*i.val : ℕ) : ZMod (p^2)) ∧ z.2.2.val%r=c ∧ z.2.2.val/r=t.val) =
      ({(((a+p*i.val : ℕ) : ZMod (p^2)), (0 : ZMod 2),
            ((c+r*t.val : ℕ) : ZMod (r^2))),
        (((a+p*i.val : ℕ) : ZMod (p^2)), (1 : ZMod 2),
            ((c+r*t.val : ℕ) : ZMod (r^2)))} : Finset (FoldAmb p r)).filter (·∈S) := by
  classical
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz,hP,hl,ht⟩
    have hR := (r_address_iff c hc t z.2.2).mpr ⟨hl,ht⟩
    obtain hb | hb := zmod2_zero_or_one z.2.1
    · exact ⟨Or.inl (Prod.ext hP (Prod.ext hb hR)), hz⟩
    · exact ⟨Or.inr (Prod.ext hP (Prod.ext hb hR)), hz⟩
  · rintro ⟨he,hz⟩
    have hR := (r_address_iff c hc t (((c+r*t.val : ℕ) : ZMod (r^2)))).mp rfl
    rcases he with he | he
    · subst z
      exact ⟨hz,rfl,hR⟩
    · subst z
      exact ⟨hz,rfl,hR⟩

/-- The lhs is the earlier switchPlane formula. The rhs is the earlier
topBin formula. This is literal membership accounting, not a spectral inference. -/
theorem pooled_eq_actual_top_bin_card
    (S : Finset (FoldAmb p r)) (a c : ℕ) (hc : c<r) (i : Fin p) (t : Fin r) :
    pooled (fun b u v => decide
      ((((a+p*u.val : ℕ) : ZMod (p^2)), (if b then 1 else 0 : ZMod 2),
        ((c+r*v.val : ℕ) : ZMod (r^2))) ∈ S)) i t =
      (S.filter (fun z =>
        z.1 = ((a+p*i.val : ℕ) : ZMod (p^2)) ∧ z.2.2.val%r=c ∧ z.2.2.val/r=t.val)).card := by
  classical
  let z₀ : FoldAmb p r := (((a+p*i.val : ℕ) : ZMod (p^2)), 0,
    ((c+r*t.val : ℕ) : ZMod (r^2)))
  let z₁ : FoldAmb p r := (((a+p*i.val : ℕ) : ZMod (p^2)), 1,
    ((c+r*t.val : ℕ) : ZMod (r^2)))
  have hne : z₀ ≠ z₁ := by
    intro he
    exact (show (0 : ZMod 2) ≠ 1 by decide)
      (congrArg (fun z : FoldAmb p r => z.2.1) he)
  rw [actual_top_bin_eq_filtered_two_binary_points S a c hc i t]
  change bit (decide (z₀∈S)) + bit (decide (z₁∈S)) =
    (({z₀,z₁} : Finset (FoldAmb p r)).filter (·∈S)).card
  by_cases h₀ : z₀ ∈ S
  · by_cases h₁ : z₁ ∈ S
    · have hpair : (({z₀,z₁} : Finset (FoldAmb p r)).filter (·∈S)) = {z₀,z₁} := by
        rw [Finset.filter_insert, if_pos h₀, Finset.filter_singleton, if_pos h₁]
      rw [hpair, Finset.card_pair_eq_two_iff.mpr hne]
      simp [bit,h₀,h₁]
    · simp [bit, Finset.filter_insert, Finset.filter_singleton, h₀, h₁]
  · by_cases h₁ : z₁ ∈ S <;>
      simp [bit, Finset.filter_insert, Finset.filter_singleton, h₀, h₁]

theorem pooled_balance_of_actual_top_bin_card_balance
    (S : Finset (FoldAmb p r)) (a c : ℕ) (hc : c<r)
    (h : ∀ i : Fin p, ∀ t t' : Fin r,
      (S.filter (fun z =>
        z.1 = ((a+p*i.val : ℕ) : ZMod (p^2)) ∧ z.2.2.val%r=c ∧ z.2.2.val/r=t.val)).card =
      (S.filter (fun z =>
        z.1 = ((a+p*i.val : ℕ) : ZMod (p^2)) ∧ z.2.2.val%r=c ∧ z.2.2.val/r=t'.val)).card) :
    ∀ (i : Fin p) (t t' : Fin r),
      pooled (fun b u v => decide
        ((((a+p*u.val : ℕ) : ZMod (p^2)), (if b then 1 else 0 : ZMod 2),
          ((c+r*v.val : ℕ) : ZMod (r^2))) ∈ S)) i t =
      pooled (fun b u v => decide
        ((((a+p*u.val : ℕ) : ZMod (p^2)), (if b then 1 else 0 : ZMod 2),
          ((c+r*v.val : ℕ) : ZMod (r^2))) ∈ S)) i t' := by
  intro i t t'
  exact (pooled_eq_actual_top_bin_card S a c hc i t).trans
    ((h i t t').trans (pooled_eq_actual_top_bin_card S a c hc i t').symm)

#print axioms r_address_iff
#print axioms actual_top_bin_eq_filtered_two_binary_points
#print axioms pooled_eq_actual_top_bin_card
#print axioms pooled_balance_of_actual_top_bin_card_balance
end PaqBRC.Wave52TerraAPooled


/-! ## Terra 附件消费：Wave52TerraAS4D1.tail.lean（去 import 行，余原文） -/

namespace PaqBRC.Wave52TerraAD1
open PaqBRC.ParallelS4 PaqBRC.Wave52TerraA
set_option linter.unusedSectionVars false
variable {p r : ℕ} [NeZero p] [NeZero r]

abbrev FoldedT1 (S : Finset (FoldAmb p r)) :=
  ReverseDirection.FiniteT1 (p:=p) (q:=2) (r:=r) (a:=2) (b:=1) (c:=2) S

abbrev FoldedT2 (S : Finset (FoldAmb p r)) :=
  ReverseT2.FiniteT2' (p:=p) (q:=2) (r:=r) (a:=2) (b:=1) (c:=2) S

abbrev FoldedPMark (S : Finset (FoldAmb p r)) (j : ℕ) :=
  CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 0 j

/-- Pure mark arithmetic after genuine folded T1 has been supplied.
This does not infer T1 from ordinary tiling. -/
theorem folded_d1_marks_of_t1 (hp : p.Prime) (hr : r.Prime)
    (hp₂ : p ≠ 2) (hpr : p ≠ r) (h₂r : 2 ≠ r)
    {S : Finset (FoldAmb p r)} (hN : S.card=p^2*r) (hT : FoldedT1 S) :
    FoldedPMark S 1 ∧ FoldedPMark S 2 ∧ (FoldedRMark S 1 ∨ FoldedRMark S 2) := by
  classical
  let marks := ReverseDirection.pureLevels (p:=p) (q:=2) (r:=r) (a:=2) (b:=1) (c:=2) S
  let m0 := (marks 0).card
  let m1 := (marks 1).card
  let m2 := (marks 2).card
  have hfac : p^2*r = p^m0*2^m1*r^m2 := by
    have hh := hT
    unfold FoldedT1 ReverseDirection.FiniteT1 at hh
    rw [Fin.prod_univ_three] at hh
    simpa only [hN, CRTBox.axes, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, m0, m1, m2, marks]
      using hh
  have hPCop : Nat.Coprime (p^2) (2^m1*r^m2) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hp Nat.prime_two).mpr hp₂).pow 2 m1)
      (((Nat.coprime_primes hp hr).mpr hpr).pow 2 m2)
  have hPDvd : p^2 ∣ p^m0*(2^m1*r^m2) := by
    rw [← mul_assoc, ← hfac]
    exact Nat.dvd_mul_right _ _
  have hPcount : 2 ≤ m0 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (hPCop.dvd_of_dvd_mul_right hPDvd)
  have hPsub : marks 0 ⊆ Finset.Icc 1 2 := by
    intro k hk
    obtain ⟨h1,h2,_⟩ := ReverseT1.mem_pureLevels.mp hk
    exact Finset.mem_Icc.mpr ⟨h1,by simpa [CRTBox.axes] using h2⟩
  have hPfull : marks 0 = Finset.Icc 1 2 := by
    apply Finset.eq_of_subset_of_card_le hPsub
    simpa [Nat.card_Icc, m0] using hPcount
  have hP (k : ℕ) (hk : k ∈ Finset.Icc 1 2) : FoldedPMark S k :=
    (ReverseT1.mem_pureLevels.mp (show k ∈ marks 0 by rwa [hPfull])).2.2
  have hRCop : Nat.Coprime r (p^m0*2^m1) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hr hp).mpr hpr.symm).pow_right m0)
      (((Nat.coprime_primes hr Nat.prime_two).mpr h₂r.symm).pow_right m1)
  have hRDvd : r ∣ r^m2*(p^m0*2^m1) := by
    rw [mul_comm, ← hfac]
    exact Nat.dvd_mul_left _ _
  have hRcount : 1 ≤ m2 := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp
    (show r^1 ∣ r^m2 by simpa only [pow_one] using hRCop.dvd_of_dvd_mul_right hRDvd)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (marks 2).card from hRcount)
  obtain ⟨hk1,hk2,hR⟩ := ReverseT1.mem_pureLevels.mp hk
  have hk2' : k ≤ 2 := by simpa [CRTBox.axes] using hk2
  refine ⟨hP 1 (by decide), hP 2 (by decide), ?_⟩
  obtain e | e : k=1 ∨ k=2 := by omega
  · rw [e] at hR
    exact Or.inl hR
  · rw [e] at hR
    exact Or.inr hR

/-- Actual d=1 fold: only corrected T2 on the two actual sets and the exact
reciprocal pure marks remain as analytic inputs. No extra geometry. -/
theorem folded_d1_false_of_marks_and_t2
    (hp : p.Prime) (hr : r.Prime) (hr3 : 3 ≤ r)
    {a c : ℕ} (hc : c<r)
    {U : Finset (Fin p)} {V : Finset (Fin r)} {Yq Xs : Finset (FoldAmb p r)}
    (pack : FoldedPackage p r a c 1 U V Yq Xs)
    (tY : FoldedT2 Yq) (tX : FoldedT2 Xs)
    (yP1 : FoldedPMark Yq 1) (yP2 : FoldedPMark Yq 2)
    (xP1 : FoldedPMark Xs 1) (xP2 : FoldedPMark Xs 2)
    (yR : FoldedRMark Yq 1 ∨ FoldedRMark Yq 2) : False := by
  have hY : Yq.Nonempty := pack.2.2.2.1
  apply foldedPackage_false_of_actual_mark_transports hp.pos hr3 pack yR
  · exact Wave52TerraAHigh.folded_high_nonempty_balanced_top_bin_of_finiteT2'
      hp hr hY tY yP1 yP2
  · intro lo
    obtain ⟨z,hz⟩ := hY
    let k : Fin r := ⟨z.2.2.val%r, Nat.mod_lt _ hr.pos⟩
    refine ⟨z.1,⟨k,z,Finset.mem_filter.mpr ⟨hz,rfl,rfl⟩⟩,?_⟩
    exact Wave52TerraALow.folded_low_bins_of_finiteT2' hp hr tY yP1 yP2 lo z.1
  · exact Wave52TerraAOpposite.folded_d1_opposite_high_of_actual_low_comparison hr pack
  · intro hi
    apply Wave52TerraAPooled.pooled_balance_of_actual_top_bin_card_balance Xs a c hc
    intro i t t'
    exact Wave52TerraAHigh.folded_high_bins_of_finiteT2'
      hp hr tX xP1 xP2 hi _ c hc t t'

/-- Actual native d=1 contradiction under *only* the four named, ordinary-side
T1 / corrected T2 supplies. T1 count arithmetic supplies the marks internally. -/
theorem folded_d1_false_of_t1_t2'
    (hp : p.Prime) (hr : r.Prime) (hp₂ : p≠2) (hpr : p≠r) (h₂r : 2≠r)
    {a c : ℕ} (hc : c<r)
    {U : Finset (Fin p)} {V : Finset (Fin r)} {Yq Xs : Finset (FoldAmb p r)}
    (pack : FoldedPackage p r a c 1 U V Yq Xs)
    (sY : FoldedT1 Yq) (sX : FoldedT1 Xs) (tY : FoldedT2 Yq) (tX : FoldedT2 Xs) : False := by
  have hr2 := hr.two_le
  have hr3 : 3 ≤ r := by omega
  have hY : Yq.card = p^2*r := by simpa only [mul_one] using pack.2.1
  have hX : Xs.card = p^2*r := by simpa only [mul_one] using pack.2.2.1
  obtain ⟨yP1,yP2,yR⟩ := folded_d1_marks_of_t1 hp hr hp₂ hpr h₂r hY sY
  obtain ⟨xP1,xP2,_⟩ := folded_d1_marks_of_t1 hp hr hp₂ hpr h₂r hX sX
  exact folded_d1_false_of_marks_and_t2 hp hr hr3 hc pack tY tX yP1 yP2 xP1 xP2 yR

#print axioms folded_d1_marks_of_t1
#print axioms folded_d1_false_of_marks_and_t2
#print axioms folded_d1_false_of_t1_t2'
end PaqBRC.Wave52TerraAD1


/-! ## Terra 附件消费：Wave52TerraAS4D2.tail.lean（去 import 行，余原文） -/

namespace PaqBRC.Wave52TerraAD2
open PaqBRC.ParallelS4 PaqBRC.Wave52TerraA PaqBRC.Wave52TerraAD1
set_option linter.unusedSectionVars false
variable {p r : ℕ} [NeZero p] [NeZero r]

abbrev FoldedBMark (S : Finset (FoldAmb p r)) (j : ℕ) :=
  CRTBox.PureZero (p:=p) (q:=2) (r:=r) (A:=2) (B:=1) (C:=2) S 1 j
/-- Pure mark arithmetic after genuine folded T1 has been supplied.
This does not infer T1 from ordinary tiling. -/
theorem folded_d2_marks_of_t1 (hp : p.Prime) (hr : r.Prime)
    (hp₂ : p ≠ 2) (hpr : p ≠ r) (h₂r : 2 ≠ r)
    {S : Finset (FoldAmb p r)} (hN : S.card=p^2*r*2) (hT : FoldedT1 S) :
    FoldedPMark S 1 ∧ FoldedPMark S 2 ∧ FoldedBMark S 1 ∧ (FoldedRMark S 1 ∨ FoldedRMark S 2) := by
  classical
  let marks := ReverseDirection.pureLevels (p:=p) (q:=2) (r:=r) (a:=2) (b:=1) (c:=2) S
  let m0 := (marks 0).card
  let m1 := (marks 1).card
  let m2 := (marks 2).card
  have hfac : p^2*r*2 = p^m0*2^m1*r^m2 := by
    have hh := hT
    unfold FoldedT1 ReverseDirection.FiniteT1 at hh
    rw [Fin.prod_univ_three] at hh
    simpa only [hN, CRTBox.axes, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, m0, m1, m2, marks]
      using hh
  have hPCop : Nat.Coprime (p^2) (2^m1*r^m2) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hp Nat.prime_two).mpr hp₂).pow 2 m1)
      (((Nat.coprime_primes hp hr).mpr hpr).pow 2 m2)
  have hPDvd : p^2 ∣ p^m0*(2^m1*r^m2) := by
    rw [← mul_assoc, ← hfac, mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hPcount : 2 ≤ m0 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (hPCop.dvd_of_dvd_mul_right hPDvd)
  have hPsub : marks 0 ⊆ Finset.Icc 1 2 := by
    intro k hk
    obtain ⟨h1,h2,_⟩ := ReverseT1.mem_pureLevels.mp hk
    exact Finset.mem_Icc.mpr ⟨h1,by simpa [CRTBox.axes] using h2⟩
  have hPfull : marks 0 = Finset.Icc 1 2 := by
    apply Finset.eq_of_subset_of_card_le hPsub
    simpa [Nat.card_Icc, m0] using hPcount
  have hP (k : ℕ) (hk : k ∈ Finset.Icc 1 2) : FoldedPMark S k :=
    (ReverseT1.mem_pureLevels.mp (show k ∈ marks 0 by rwa [hPfull])).2.2
  have hRCop : Nat.Coprime r (p^m0*2^m1) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hr hp).mpr hpr.symm).pow_right m0)
      (((Nat.coprime_primes hr Nat.prime_two).mpr h₂r.symm).pow_right m1)
  have hRDvd : r ∣ r^m2*(p^m0*2^m1) := by
    rw [mul_comm, ← hfac, show p^2*r*2 = r*(p^2*2) by ring]
    exact Nat.dvd_mul_right _ _
  have hRcount : 1 ≤ m2 := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp
    (show r^1 ∣ r^m2 by simpa only [pow_one] using hRCop.dvd_of_dvd_mul_right hRDvd)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (marks 2).card from hRcount)
  obtain ⟨hk1,hk2,hR⟩ := ReverseT1.mem_pureLevels.mp hk
  have hk2' : k ≤ 2 := by simpa [CRTBox.axes] using hk2
  have hBCop : Nat.Coprime 2 (p^m0*r^m2) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes Nat.prime_two hp).mpr hp₂.symm).pow_right m0)
      (((Nat.coprime_primes Nat.prime_two hr).mpr h₂r).pow_right m2)
  have hBDvd : 2 ∣ 2^m1*(p^m0*r^m2) := by
    rw [show 2^m1*(p^m0*r^m2) = p^m0*2^m1*r^m2 by ring, ← hfac]
    exact Nat.dvd_mul_left _ _
  have hBcount : 1 ≤ m1 := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp
    (show 2^1 ∣ 2^m1 by simpa only [pow_one] using hBCop.dvd_of_dvd_mul_right hBDvd)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (marks 1).card from hBcount)
  obtain ⟨hj1,hj2,hB⟩ := ReverseT1.mem_pureLevels.mp hj
  have hj2' : j ≤ 1 := by simpa [CRTBox.axes] using hj2
  rw [show j=1 by omega] at hB
  refine ⟨hP 1 (by decide), hP 2 (by decide), hB, ?_⟩
  obtain e | e : k=1 ∨ k=2 := by omega
  · rw [e] at hR
    exact Or.inl hR
  · rw [e] at hR
    exact Or.inr hR


/-- At d=2 the occupied exact binary fibre supplies both witnesses directly. -/
theorem folded_d2_false_of_marks_and_t2
    (hp : p.Prime) (hr : r.Prime)
    {a c : ℕ} (hc : c<r)
    {U : Finset (Fin p)} {V : Finset (Fin r)} {Yq Xs : Finset (FoldAmb p r)}
    (pack : FoldedPackage p r a c 2 U V Yq Xs)
    (tY : FoldedT2 Yq) (tX : FoldedT2 Xs)
    (yP1 : FoldedPMark Yq 1) (yP2 : FoldedPMark Yq 2) (yB1 : FoldedBMark Yq 1)
    (xP1 : FoldedPMark Xs 1) (xP2 : FoldedPMark Xs 2)
    (yR : FoldedRMark Yq 1 ∨ FoldedRMark Yq 2) : False := by
  classical
  have hY : Yq.Nonempty := pack.2.2.2.1
  have hNoTop : ¬ PureTopRFold Yq := by
    obtain ⟨_,_,_,_,_,_,_,h,_,_⟩ := pack
    exact h
  obtain ⟨y,hy⟩ := hY
  let l₀ : Fin r := ⟨0,hr.pos⟩
  let l₁ : Fin r := ⟨1,hr.one_lt⟩
  rcases yR with hlo | hhi
  · let l : Fin r := ⟨y.2.2.val % r, Nat.mod_lt _ hr.pos⟩
    have ha : (Wave52TerraALow.exactLowBin Yq y.1 y.2.1 l).Nonempty :=
      ⟨y, Finset.mem_filter.mpr ⟨hy,rfl,rfl,rfl⟩⟩
    have hf (s : Fin r) : ∃ z ∈ Yq,
        z.1=y.1 ∧ z.2.1=y.2.1 ∧ z.2.2.val%r=s.val := by
      have hn : (Wave52TerraALow.exactLowBin Yq y.1 y.2.1 s).Nonempty :=
        Finset.card_pos.mp (by
          rw [Wave52TerraALow.folded_d2_exact_binary_low_bins_of_finiteT2'
            hp hr tY yP1 yP2 hlo yB1 y.1 y.2.1 s l]
          exact Finset.card_pos.mpr ha)
      obtain ⟨z,hz⟩ := hn
      have he := Finset.mem_filter.mp hz
      exact ⟨z,he.1,he.2⟩
    obtain ⟨u,hu,huP,huB,huR⟩ := hf l₀
    obtain ⟨v,hv,hvP,hvB,hvR⟩ := hf l₁
    have hne : u.2.2.val%r ≠ v.2.2.val%r := by
      rw [huR,hvR]
      exact Nat.zero_ne_one
    have hX := Wave52TerraAOpposite.opposite_high_of_actual_low_comparison
      hr pack.1 ⟨u,hu,v,hv,huP.trans hvP.symm,huB.trans hvB.symm,hne⟩
    apply foldedPackage_false_of_native_pooled_balance hp.pos pack
    apply Wave52TerraAPooled.pooled_balance_of_actual_top_bin_card_balance Xs a c hc
    intro i t t'
    exact Wave52TerraAHigh.folded_high_bins_of_finiteT2'
      hp hr tX xP1 xP2 hX _ c hc t t'
  · let c₀ := y.2.2.val%r
    have hc₀ : c₀ < r := Nat.mod_lt _ hr.pos
    let t₀ : Fin r := ⟨y.2.2.val/r,
      Nat.div_lt_of_lt_mul (by simpa only [pow_two] using ZMod.val_lt y.2.2)⟩
    have ha : (Wave52TerraAD2High.exactTopBin Yq y.1 y.2.1 c₀ t₀).Nonempty :=
      ⟨y, Finset.mem_filter.mpr ⟨hy,rfl,rfl,rfl,rfl⟩⟩
    have hf (s : Fin r) : ∃ z ∈ Yq,
        z.1=y.1 ∧ z.2.1=y.2.1 ∧ z.2.2.val%r=c₀ ∧ z.2.2.val/r=s.val := by
      have hn : (Wave52TerraAD2High.exactTopBin Yq y.1 y.2.1 c₀ s).Nonempty :=
        Finset.card_pos.mp (by
          rw [Wave52TerraAD2High.folded_d2_exact_binary_high_bins_of_finiteT2'
            hp hr tY yP1 yP2 hhi yB1 y.1 y.2.1 c₀ hc₀ s t₀]
          exact Finset.card_pos.mpr ha)
      obtain ⟨z,hz⟩ := hn
      have he := Finset.mem_filter.mp hz
      exact ⟨z,he.1,he.2⟩
    obtain ⟨u,hu,huP,huB,huR,huT⟩ := hf l₀
    obtain ⟨v,hv,hvP,hvB,hvR,hvT⟩ := hf l₁
    have hne : u.2.2.val/r ≠ v.2.2.val/r := by
      rw [huT,hvT]
      exact Nat.zero_ne_one
    exact hNoTop ⟨u,hu,v,hv,huP.trans hvP.symm,huB.trans hvB.symm,huR.trans hvR.symm,hne⟩

/-- Native d=2 contradiction: the only remaining analytic inputs are genuine
folded FiniteT1 and corrected FiniteT2' on the two actual ordinary tiles. -/
theorem folded_d2_false_of_t1_t2'
    (hp : p.Prime) (hr : r.Prime) (hp₂ : p≠2) (hpr : p≠r) (h₂r : 2≠r)
    {a c : ℕ} (hc : c<r)
    {U : Finset (Fin p)} {V : Finset (Fin r)} {Yq Xs : Finset (FoldAmb p r)}
    (pack : FoldedPackage p r a c 2 U V Yq Xs)
    (sY : FoldedT1 Yq) (sX : FoldedT1 Xs) (tY : FoldedT2 Yq) (tX : FoldedT2 Xs) : False := by
  obtain ⟨yP1,yP2,yB1,yR⟩ := folded_d2_marks_of_t1 hp hr hp₂ hpr h₂r pack.2.1 sY
  obtain ⟨xP1,xP2,_,_⟩ := folded_d2_marks_of_t1 hp hr hp₂ hpr h₂r pack.2.2.1 sX
  exact folded_d2_false_of_marks_and_t2 hp hr hc pack tY tX yP1 yP2 yB1 xP1 xP2 yR

#print axioms folded_d2_marks_of_t1
#print axioms folded_d2_false_of_marks_and_t2
#print axioms folded_d2_false_of_t1_t2'
end PaqBRC.Wave52TerraAD2

/-! ## 53M1 新增接线：两岸普通铺砌 ⇒ 折叠 FiniteT1 / 修正 FiniteT2'，
## 再喂 Terra 条件矛盾，删除 d=1/2 输入分支 -/

namespace PaqBRC.SquareBatch53A

open PaqBRC.ParallelS4

set_option linter.unusedSectionVars false

variable {p r : ℕ} [NeZero p] [NeZero r]

/-- 折叠环境 `FoldAmb p r = ZMod (p²) × ZMod 2 × ZMod (r²)` 即
CRT 环境 `Crt p 2 r 2 1 2`，普通铺砌与 `CRTBox.Tiles` 同一定义。 -/
theorem tilesG_iff_crtTiles_folded {S : Finset (FoldAmb p r)} :
    SquareMissing.TilesG S ↔
      CRTBox.Tiles (p := p) (q := 2) (r := r) (A := 2) (B := 1) (C := 2) S :=
  Iff.rfl

/-- 两岸实际普通铺砌 ⇒ 折叠 `FiniteT1`（现有 ReverseT1，无门槛）。 -/
theorem folded_finiteT1_of_tilesG (hp : p.Prime) (hr : r.Prime)
    (hp₂ : p ≠ 2) (hpr : p ≠ r) (h₂r : 2 ≠ r)
    {S : Finset (FoldAmb p r)} (h : SquareMissing.TilesG S) :
    Wave52TerraAD1.FoldedT1 S :=
  ReverseT1.finiteT1_of_tiles (p := p) (q := 2) (r := r)
    (a := 2) (b := 1) (c := 2) hp Nat.prime_two hr hp₂ hpr h₂r
    (tilesG_iff_crtTiles_folded.mp h)

/-- 折叠指数 `(2,1,2)` 下递归 hard-core 回调不可能：
`hardCore_exponents_ge_two` 迫使中间指数 `2 ≤ b'`，与 `b' ≤ 1` 矛盾。
素数序 `(u,2,v)` 任意（`u,v` 不同奇素数），供 `p<r` 与 `r<p` 两序共用。 -/
theorem folded_hard_callback_absurd {u v : ℕ}
    (hu : u.Prime) (hv : v.Prime)
    (hu₂ : u ≠ 2) (huv : u ≠ v) (h₂v : 2 ≠ v) :
    ∀ a' b' c' : ℕ, a' ≤ 2 → b' ≤ 1 → c' ≤ 2 →
      0 < a' → 0 < b' → 0 < c' →
      ∀ A B : Finset (ZMod (u ^ a' * 2 ^ b' * v ^ c')),
        ReverseV7.TilesPair A B →
        u ∣ A.card → 2 ∣ A.card → v ∣ A.card →
        u ∣ B.card → 2 ∣ B.card → v ∣ B.card →
        ReverseT2.MaskT2Three u 2 v A := by
  intro a' b' c' _ hb' _ ha0 hb0 hc0 A B hAB huA h2A hvA huB h2B hvB
  have hge := ReverseV7.hardCore_exponents_ge_two hu Nat.prime_two hv
    hu₂ huv h₂v ha0 hb0 hc0 hAB huA h2A hvA huB h2B hvB
  omega

/-- 两岸实际普通铺砌 ⇒ 折叠修正 `FiniteT2'`（派单 ReverseV7 内部复用
路线实证）：循环代表元上跑 `maskT2Three_of_tiles_induction`，
门槛即较小奇素数 `<` 较大奇素数，hard-core 回调由中间指数矛盾消去；
`r<p` 序经模数 cast + mask 除数 swap/cycle 搬回 `(p,2,r)`，
代表元坐标不变。 -/
theorem folded_finiteT2'_of_tilesG (hp : p.Prime) (hr : r.Prime)
    (hp₂ : p ≠ 2) (hpr : p ≠ r) (h₂r : 2 ≠ r)
    {S : Finset (FoldAmb p r)} (h : SquareMissing.TilesG S) :
    Wave52TerraAD1.FoldedT2 S := by
  have hTiles : CRTBox.Tiles (p := p) (q := 2) (r := r)
      (A := 2) (B := 1) (C := 2) S :=
    tilesG_iff_crtTiles_folded.mp h
  have hAtiles : ReflectDigit.Tiles
      (ReverseT2.cyclicRep (a := 2) (b := 1) (c := 2)
        hp Nat.prime_two hr hp₂ hpr h₂r S) :=
    (ReverseT2.tiles_cyclicRep_iff (a := 2) (b := 1) (c := 2)
      hp Nat.prime_two hr hp₂ hpr h₂r S).mp hTiles
  have hMask : ReverseT2.MaskT2Three p 2 r
      (ReverseT2.cyclicRep (a := 2) (b := 1) (c := 2)
        hp Nat.prime_two hr hp₂ hpr h₂r S) := by
    rcases lt_or_gt_of_ne hpr with hlt | hgt
    · -- p < r：门槛 p^(2-1) * 2^(1-1) = p < r
      exact ReverseV7.maskT2Three_of_tiles_induction
        hp Nat.prime_two hr hp₂ hpr h₂r 5 2 1 2 rfl
        (by simpa using hlt)
        (folded_hard_callback_absurd hp hr hp₂ hpr h₂r)
        _ hAtiles
    · -- r < p：同一代表元 cast 到 (r,2,p) 序，mask 序再搬回
      have hM : p ^ 2 * 2 ^ 1 * r ^ 2 = r ^ 2 * 2 ^ 1 * p ^ 2 := by ring
      obtain ⟨B, hAB⟩ := ReverseV7.exists_tilesPair_of_tiles hAtiles
      have hA'tiles : ReflectDigit.Tiles
          (ReverseV7.castSet hM
            (ReverseT2.cyclicRep (a := 2) (b := 1) (c := 2)
              hp Nat.prime_two hr hp₂ hpr h₂r S)) :=
        ReverseV7.tiles_of_tilesPair
          (ReverseV7.tilesPair_castSet hM hAB)
      have hMask' : ReverseT2.MaskT2Three r 2 p
          (ReverseV7.castSet hM
            (ReverseT2.cyclicRep (a := 2) (b := 1) (c := 2)
              hp Nat.prime_two hr hp₂ hpr h₂r S)) :=
        ReverseV7.maskT2Three_of_tiles_induction
          hr Nat.prime_two hp (Ne.symm h₂r) (Ne.symm hpr) (Ne.symm hp₂)
          5 2 1 2 rfl
          (by simpa using hgt)
          (folded_hard_callback_absurd hr hp (Ne.symm h₂r)
            (Ne.symm hpr) (Ne.symm hp₂))
          _ hA'tiles
      have hMask_r2p : ReverseT2.MaskT2Three r 2 p
          (ReverseT2.cyclicRep (a := 2) (b := 1) (c := 2)
            hp Nat.prime_two hr hp₂ hpr h₂r S) :=
        (ReverseV7.maskT2Three_castSet hM hr.pos (by norm_num) hp.pos _).mp
          hMask'
      have hMask_2rp : ReverseT2.MaskT2Three 2 r p
          (ReverseT2.cyclicRep (a := 2) (b := 1) (c := 2)
            hp Nat.prime_two hr hp₂ hpr h₂r S) :=
        (ReverseV7.maskT2Three_swap12 (p := r) (q := 2) (r := p) _).mp
          hMask_r2p
      exact (ReverseV7.maskT2Three_cycle (p := 2) (q := r) (r := p) _).mp
        hMask_2rp
  exact (ReverseT2.maskT2Three_cyclicRep_iff_finiteT2'
    (a := 2) (b := 1) (c := 2) hp Nat.prime_two hr hp₂ hpr h₂r
    hTiles).mp hMask

/-- **d=1 原命题接通**：字面折叠包（两岸普通铺砌为原供给）⇒ 矛盾，
不再需要 `FiniteT1`/`FiniteT2'` 作为输入。 -/
theorem folded_d1_false_of_package (hp : p.Prime) (hr : r.Prime)
    (hp₂ : p ≠ 2) (hpr : p ≠ r) (h₂r : 2 ≠ r)
    {a c : ℕ} (hc : c < r)
    {U : Finset (Fin p)} {V : Finset (Fin r)}
    {Yq Xs : Finset (FoldAmb p r)}
    (pack : FoldedPackage p r a c 1 U V Yq Xs) : False :=
  Wave52TerraAD1.folded_d1_false_of_t1_t2' hp hr hp₂ hpr h₂r hc pack
    (folded_finiteT1_of_tilesG hp hr hp₂ hpr h₂r pack.2.2.2.2.1)
    (folded_finiteT1_of_tilesG hp hr hp₂ hpr h₂r pack.2.2.2.2.2.1)
    (folded_finiteT2'_of_tilesG hp hr hp₂ hpr h₂r pack.2.2.2.2.1)
    (folded_finiteT2'_of_tilesG hp hr hp₂ hpr h₂r pack.2.2.2.2.2.1)

/-- **d=2 原命题接通**：同上，二元共指标案。 -/
theorem folded_d2_false_of_package (hp : p.Prime) (hr : r.Prime)
    (hp₂ : p ≠ 2) (hpr : p ≠ r) (h₂r : 2 ≠ r)
    {a c : ℕ} (hc : c < r)
    {U : Finset (Fin p)} {V : Finset (Fin r)}
    {Yq Xs : Finset (FoldAmb p r)}
    (pack : FoldedPackage p r a c 2 U V Yq Xs) : False :=
  Wave52TerraAD2.folded_d2_false_of_t1_t2' hp hr hp₂ hpr h₂r hc pack
    (folded_finiteT1_of_tilesG hp hr hp₂ hpr h₂r pack.2.2.2.2.1)
    (folded_finiteT1_of_tilesG hp hr hp₂ hpr h₂r pack.2.2.2.2.2.1)
    (folded_finiteT2'_of_tilesG hp hr hp₂ hpr h₂r pack.2.2.2.2.1)
    (folded_finiteT2'_of_tilesG hp hr hp₂ hpr h₂r pack.2.2.2.2.2.1)

/-- **S4 d=1 分支从输入删除**：`SwitchFoldedCoreS4 1` 无条件成立
（原上下文含 `q = 2`、真实非空、周期提回等条件均原样保留，
只用其中折叠包与 `c < r`）。 -/
theorem switchFoldedCoreS4_one : SwitchFoldedCoreS4 1 := by
  intro p q r _ _ _ hp _hq hr hpq hpr hqr hq2 X Y
    _hs _hfmX _hfmY _hfpX _hfpY _hPX _hPY _hRX _hnQX _hQY _hnRY
    _hperY _hno a _ha _b _hb c hc U V _hV _hV' _hcube _hd _hbin
    _hcap _hinv _hunitless _hlam _hne _hLU _hncross _hcap0 hpack
  obtain ⟨Yq, Xs, pack⟩ := hpack
  subst hq2
  exact folded_d1_false_of_package hp hr hpq hpr hqr hc pack

/-- **S4 d=2 分支从输入删除**：`SwitchFoldedCoreS4 2` 无条件成立。 -/
theorem switchFoldedCoreS4_two : SwitchFoldedCoreS4 2 := by
  intro p q r _ _ _ hp _hq hr hpq hpr hqr hq2 X Y
    _hs _hfmX _hfmY _hfpX _hfpY _hPX _hPY _hRX _hnQX _hQY _hnRY
    _hperY _hno a _ha _b _hb c hc U V _hV _hV' _hcube _hd _hbin
    _hcap _hinv _hunitless _hlam _hne _hLU _hncross _hcap0 hpack
  obtain ⟨Yq, Xs, pack⟩ := hpack
  subst hq2
  exact folded_d2_false_of_package hp hr hpq hpr hqr hc pack

/-- 两分支合流：`SwitchPeriodSmall11` 无条件成立（S4 折叠核心核销；
顶层三平方仍依赖其他供给，不标过 Lean）。 -/
theorem switchPeriodSmall11_proved53A :
    SquareBatch11A.SwitchPeriodSmall11 :=
  switchPeriodSmall11_of_foldedCores
    switchFoldedCoreS4_one switchFoldedCoreS4_two

#check @tilesG_iff_crtTiles_folded
#check @folded_finiteT1_of_tilesG
#check @folded_hard_callback_absurd
#check @folded_finiteT2'_of_tilesG
#check @folded_d1_false_of_package
#check @folded_d2_false_of_package
#check @switchFoldedCoreS4_one
#check @switchFoldedCoreS4_two
#check @switchPeriodSmall11_proved53A

#print axioms tilesG_iff_crtTiles_folded
#print axioms folded_finiteT1_of_tilesG
#print axioms folded_hard_callback_absurd
#print axioms folded_finiteT2'_of_tilesG
#print axioms folded_d1_false_of_package
#print axioms folded_d2_false_of_package
#print axioms switchFoldedCoreS4_one
#print axioms switchFoldedCoreS4_two
#print axioms switchPeriodSmall11_proved53A

end PaqBRC.SquareBatch53A
