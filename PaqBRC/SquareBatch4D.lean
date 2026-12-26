module

public import PaqBRC.SquareBatch3C
public import PaqBRC.SquareBatch3D
public import PaqBRC.DeleteSupply
public import PaqBRC.PureListReflection

@[expose] public section

/-!
# 三平方支线第四批 D 路：missing 本体收缩 + 反向 SquareHardCore 推进

纸稿：`note-207.md`（奇单点 canonical 共用补集；§B 旁观者删轴 +
两素数端点、§A 共指标终端）、`note-202.md`（r-once 结构定理，
207 的输入）、`note-205.md`（207 §F 后非必需）、`note-222.md`
§0（缺位降阶与回提）、`note-168.md`（旁观者删除背景）。
分支图 `BRANCH_MAP_SQUARE.md` 与 `REVERSE_SQUARE.md` 只读不改；
门槛线不动。本文件只新建，不改已有文件。

Lean 输入与可复用性审计（结论先行）：

* `SquareBatch3C.OddSingletonCanonicalSupply'` /
  `BinarySingletonEndpointSupply'` 本体仍未证（旧供给已被空对
  证伪，修正版组装已闭合）。
* 项目内 Song–Wang 材料（`SongWangCore/V8`、`TwoPrimeEndpoint`、
  `TwoPrimeV7`）只到两素数**逐对**铺砌的收缩签名
  `SongWangV8.SongWangSupportGapV8 ⇒ BranchCover.SongWangTwoPrime`
  （逐对形见 §1 `TwoPrimeEndpoint22`）；逐对铺砌推不出共同补集，
  故它**不能**直接供给 note-207 canonical 本体——缺的是两素数
  canonical 共用补集（207 §B 的 reflection/reciprocity 内容），
  本文件把它登记为显式更小 Prop `TwoPrimeCanonicalSupply22`。
* note-202 结构定理在项目内无 Lean 对应物；它在 207 路线中只
  服务于 `t ∣ N` 分支。故奇供给按点数拆分后，剩余本体精确为
  `OddRemainingSupply'`（`t ∣ N`、非饱和、非满），旁观者分支
  `t ∤ N` 由已证 `DeleteSupply.delete_spectral_pair_of_not_dvd`
  降到两素数 canonical，饱和点数 `N = q²r²` 与满点数无条件
  给出共同补集（207 §A 共指标终端的本形状特化）。
* 二元供给：饱和点数 `N = q²r²` 由纯标记界
  （`pureMark_of_same_H` + `pureCount_add_le_padicValNat`）
  给投影单射、竖直线补集无条件双岸铺砌；点数 1 /
  满点数已在 3C 闭合。剩余精确为 `BinaryRemainingSupply'`
  （排除三者），其本体仍无项目内对应物（公开二元单点端点）。
* 反向：`SquareBatch3D.SquareHardCore` 本体（LL 2106.14044 +
  2207.11809 的 `|A|=|B|=pqr` 分类）仍未证。本文件推进：
  (i) 硬核对素数置换不变 ⇒ 门槛子情形推广到任意序
  （任一素数 > 另两素数之积即无条件）；(ii) 排序后
  `p*q = r` 不可能，故剩余恰为 `r < p*q`；(iii) 硬核等价于
  层级网格形 `SquareHardCoreLevels`（`α,β,γ ≤ 2` 的 26 个
  混合整除），高层级由已证 `range_of_tilesPair` 排除。
  `pq ≥ r` 的 grid/fibering 分类本体不在本批冒充。

产物：上述拆分/归约/等价全部真证，含 2 真调用例
（奇 `(q,r,t)=(2,5,3)`、二元 `(q,r)=(3,5)`、反向 `(3,2,7)`
任意序门槛与 `(2,3,5)` 剩余判定）。下一站：证
`TwoPrimeCanonicalSupply22`（两素数 reflection）+
`OddRemainingSupply'`（note-202 结构定理形式化）+
`BinaryRemainingSupply'`，及反向 `r < p*q` 的
grid/fibering 分类（LL §§3–9）。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch4D

open Finset Polynomial
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch3C
open PaqBRC.SquareBatch3D
open PaqBRC.ReverseT2
open PaqBRC.ReverseV7
open PaqBRC.PrefixRankNorm

variable {q r t : ℕ} [NeZero q] [NeZero r] [NeZero t]

/-! ## 1. 两素数 canonical 供给（Song–Wang 端点的共同补集形）

审计结论：已有 `SongWangSupportGapV8` 只给逐对铺砌
（`TwoPrimeEndpoint22` 形），共同补集需要下面这个严格更强的
canonical 形（note-207 §B reflection 内容），项目内未证，
登记为显式 Prop，不以外部定理名为公理。 -/

/-- 两轴谱对（指数 (2,2)）：`CRTBridge.productChar₂` 核的谱表，
与 `BranchCover.IsSpectralPair₂` 同型（本文件自备，避免拉入
未建模块链）。 -/
abbrev IsSpectralPair₂₂ {q r : ℕ} [NeZero q] [NeZero r]
    (X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) : Prop :=
  IsSpectralTable CRTBridge.productChar₂ X₀ Y₀

/-- 两轴谱对对称性（transpose + 核对称）。 -/
theorem spectralPair₂₂_symm {q r : ℕ} [NeZero q] [NeZero r]
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hs : IsSpectralPair₂₂ X₀ Y₀) :
    IsSpectralPair₂₂ Y₀ X₀ := by
  have ht := hs.transpose (fun x _ y _ => by
    simp [CRTBridge.productChar₂, ZMod.stdAddChar_apply,
      Circle.norm_coe])
  have he : (fun y x : ZMod (q ^ 2) × ZMod (r ^ 2) =>
      CRTBridge.productChar₂ x y) = CRTBridge.productChar₂ := by
    funext y x
    simp only [CRTBridge.productChar₂, mul_comm]
  rw [he] at ht
  exact ht

/-- **两素数 canonical 共用补集（指数 (2,2)，未证）**：不同素数
`q r`，`C_{q²}×C_{r²}` 中每个非空固定岸 `X₀` 有只依赖 `X₀`
的补集 `C₀`，铺砌一切与 `X₀` 成两轴谱对的源岸 `Y₀`。
这是 note-207 §B 两素数端点 + reflection 的共同补集内容；
逐对版即 Song–Wang 端点在 (2,2) 的特化（下条）。 -/
def TwoPrimeCanonicalSupply22 (q r : ℕ) [NeZero q] [NeZero r] :
    Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)), X₀.Nonempty →
      ∃ C₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2)),
        ∀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
          IsSpectralPair₂₂ X₀ Y₀ → TilesWith Y₀ C₀

/-- 两素数逐对端点（指数 (2,2)）：Song–Wang 端点特化形状，
已有收缩签名 `SongWangSupportGapV8` 的目标形。 -/
def TwoPrimeEndpoint22 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
      X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
      TilesG X₀ ∧ TilesG Y₀

/-- canonical 供给 ⇒ (2,2) 两素数逐对铺砌：共同补集分别以
两岸为固定岸。反向（逐对 ⇒ 共同补集）正是缺失的 reflection。 -/
theorem twoPrimeEndpoint22_of_canonical
    (hcanon : TwoPrimeCanonicalSupply22 q r) :
    TwoPrimeEndpoint22 q r := by
  intro hq hr hqr X₀ Y₀ hX₀ hs
  have hY₀ : Y₀.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX₀
  obtain ⟨C₀, hC₀⟩ := hcanon hq hr hqr X₀ hX₀
  obtain ⟨D₀, hD₀⟩ := hcanon hq hr hqr Y₀ hY₀
  exact ⟨⟨D₀, hD₀ X₀ (spectralPair₂₂_symm hs)⟩,
    ⟨C₀, hC₀ Y₀ hs⟩⟩

/-! ## 2. 奇供给：旁观者分支降到两素数 canonical -/

/-- 投影到横向两轴 `C_{q²}×C_{r²}`（删奇单点轴）。 -/
def projRed (x : Red q r t) : ZMod (q ^ 2) × ZMod (r ^ 2) :=
  (x.1, x.2.1)

/-- **旁观者删除（note-207 §B）**：`t` 奇素数、`t ∤ N` 时，
`Red q r t` 谱对投影到横向两轴仍是两轴谱对，且投影在两岸
单射。经 `redToG` 搬到指数 1 后用已证
`DeleteSupply.delete_spectral_pair_of_not_dvd`（`B = 0, d = 0`
一轮删尽奇单点轴），再忘掉平凡第三坐标。 -/
theorem spectator_pair (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (ht2 : t ≠ 2) (htq : t ≠ q) (htr : t ≠ r)
    {X' Y' : Finset (Red q r t)} (hs : IsSpectralPair X' Y')
    (hN : ¬ t ∣ X'.card) :
    IsSpectralPair₂₂ (X'.image projRed) (Y'.image projRed) ∧
      Set.InjOn projRed (↑X' : Set (Red q r t)) ∧
      Set.InjOn projRed (↑Y' : Set (Red q r t)) := by
  classical
  have hcop : Nat.Coprime t (q ^ 2 * r ^ 2) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes ht hq).mpr htq).pow_right 2)
      (((Nat.coprime_primes ht hr).mpr htr).pow_right 2)
  have hcard : (X'.image redToG).card = X'.card :=
    Finset.card_image_of_injective _ redToG.injective
  obtain ⟨hs0, -, -, hinjX0, hinjY0⟩ :=
    PaqBRC.DeleteSupply.delete_spectral_pair_of_not_dvd
      (p := t) (m := q ^ 2) (k := r ^ 2) (B := 0) (d := 0)
      ht ht2 hcop (le_refl 0) (spectralPair_image_redToG hs)
      (by rwa [hcard])
  -- 忘掉平凡第三坐标 `ZMod (t^0)` 的投影。
  set projTwo : ZMod (q ^ 2) × ZMod (r ^ 2) × ZMod (t ^ 0) →
      ZMod (q ^ 2) × ZMod (r ^ 2) := fun x => (x.1, x.2.1)
    with hprojTwo
  have himg : ∀ Z' : Finset (Red q r t),
      ((Z'.image redToG).image
        (ReflectDigit.deleteAxis 0)).image projTwo
        = Z'.image projRed := by
    intro Z'
    rw [Finset.image_image, Finset.image_image]
    rfl
  have hinjTwo : ∀ Z' : Finset (Red q r t),
      Set.InjOn projTwo
        (↑((Z'.image redToG).image
          (ReflectDigit.deleteAxis 0)) :
          Set (ZMod (q ^ 2) × ZMod (r ^ 2) × ZMod (t ^ 0))) := by
    intro Z' a _ b _ he
    have hsub : Subsingleton (ZMod (t ^ 0)) := by
      rw [pow_zero]; infer_instance
    have h1 : a.1 = b.1 :=
      congrArg (fun w : ZMod (q ^ 2) × ZMod (r ^ 2) => w.1) he
    have h2 : a.2.1 = b.2.1 :=
      congrArg (fun w : ZMod (q ^ 2) × ZMod (r ^ 2) => w.2) he
    exact Prod.ext h1 (Prod.ext h2 (Subsingleton.elim _ _))
  have hs2 : IsSpectralPair₂₂ (X'.image projRed)
      (Y'.image projRed) := by
    have hs0' : IsSpectralPair
        ((X'.image redToG).image (ReflectDigit.deleteAxis 0))
        ((Y'.image redToG).image (ReflectDigit.deleteAxis 0)) := by
      simpa using hs0
    have h : IsSpectralPair₂₂
        (((X'.image redToG).image
          (ReflectDigit.deleteAxis 0)).image projTwo)
        (((Y'.image redToG).image
          (ReflectDigit.deleteAxis 0)).image projTwo) :=
      hs0'.image projTwo projTwo (hinjTwo X') (hinjTwo Y')
      (fun a _ b _ => by
        have hsub : Subsingleton (ZMod (t ^ 0)) := by
          rw [pow_zero]; infer_instance
        have ha3 : a.2.2 = 0 := Subsingleton.elim _ _
        have hb3 : b.2.2 = 0 := Subsingleton.elim _ _
        simp only [hprojTwo, CRTBridge.productChar₂, productChar,
          ha3, hb3, mul_zero, AddChar.map_zero_eq_one, mul_one])
    rwa [himg X', himg Y'] at h
  have hinj : ∀ Z' : Finset (Red q r t),
      Set.InjOn (ReflectDigit.deleteAxis 0)
        (↑(Z'.image redToG) :
          Set (ZMod (q ^ 2) × ZMod (r ^ 2) × ZMod (t ^ 1))) →
      Set.InjOn projRed (↑Z' : Set (Red q r t)) := by
    intro Z' hZ' z hz z' hz' he
    apply redToG.injective
    apply hZ' (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
      (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨z', hz', rfl⟩))
    have hsub : Subsingleton (ZMod (t ^ 0)) := by
      rw [pow_zero]; infer_instance
    have h1 : (ReflectDigit.deleteAxis 0 (redToG z)).1
        = (ReflectDigit.deleteAxis 0 (redToG z')).1 :=
      congrArg (fun w : ZMod (q ^ 2) × ZMod (r ^ 2) => w.1) he
    have h2 : (ReflectDigit.deleteAxis 0 (redToG z)).2.1
        = (ReflectDigit.deleteAxis 0 (redToG z')).2.1 :=
      congrArg (fun w : ZMod (q ^ 2) × ZMod (r ^ 2) => w.2) he
    exact Prod.ext h1 (Prod.ext h2 (Subsingleton.elim _ _))
  exact ⟨hs2, hinj X' hinjX0, hinj Y' hinjY0⟩

/-- **奇供给旁观者分支**：`t ∤ N` 时共同补集由两素数 canonical
供给经投影原像给出（补集只依赖固定岸的投影；无 mate 时空真）。
note-202 结构定理在此分支不需要。 -/
theorem exists_common_complement_of_not_dvd
    (hcanon : TwoPrimeCanonicalSupply22 q r)
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime) (ht2 : t ≠ 2)
    (hqr : q ≠ r) (htq : t ≠ q) (htr : t ≠ r)
    {X' : Finset (Red q r t)} (hX' : X'.Nonempty)
    (hN : ¬ t ∣ X'.card) :
    ∃ C' : Set (Red q r t),
      ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
        TilesWith Y' C' := by
  classical
  by_cases hmate : ∃ Y', IsSpectralPair X' Y'
  · obtain ⟨Y₀, hs₀⟩ := hmate
    obtain ⟨C₀, hC₀⟩ := hcanon hq hr hqr _ (hX'.image _)
    refine ⟨projRed ⁻¹' C₀, fun Y' hs => ?_⟩
    obtain ⟨hs2', -, hinjY'⟩ :=
      spectator_pair hq hr ht ht2 htq htr hs hN
    exact tilesWith_preimage projRed (fun a b => rfl)
      (fun a b => rfl) hinjY' (hC₀ _ hs2')
  · exact ⟨∅, fun Y' hs => absurd ⟨Y', hs⟩ hmate⟩

/-! ## 3. 饱和点数：竖直线补集（207 §A 共指标终端特化） -/

/-- **竖直线铺砌**：`Z ⊂ Red q r t` 投影到横向两轴单射且
点数饱和 `|Z| = q²r²`（投影为全群、即 `Z` 是横向群上的图）
时，竖直线 `{0}×{0}×C_t` 铺砌 `Z`。 -/
theorem tilesWith_vertical_of_injOn_card_eq_sq
    {Z : Finset (Red q r t)}
    (hinj : Set.InjOn projRed (↑Z : Set (Red q r t)))
    (hcard : Z.card = q ^ 2 * r ^ 2) :
    TilesWith Z {z | z.1 = 0 ∧ z.2.1 = 0} := by
  classical
  have hproj_univ : Z.image projRed = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hcard]
    simp [Fintype.card_prod, ZMod.card]
  intro z
  have hz : projRed z ∈ Z.image projRed := by
    rw [hproj_univ]
    exact Finset.mem_univ _
  obtain ⟨y₀, hy₀, hproj₀⟩ := Finset.mem_image.mp hz
  refine ⟨(⟨y₀, hy₀⟩, ⟨z - y₀, ?_, ?_⟩), add_sub_cancel y₀ z, ?_⟩
  · show z.1 - y₀.1 = 0
    have h1 : y₀.1 = z.1 :=
      congrArg (fun w : ZMod (q ^ 2) × ZMod (r ^ 2) => w.1)
        hproj₀
    rw [← h1, sub_self]
  · show z.2.1 - y₀.2.1 = 0
    have h2 : y₀.2.1 = z.2.1 :=
      congrArg (fun w : ZMod (q ^ 2) × ZMod (r ^ 2) => w.2)
        hproj₀
    rw [← h2, sub_self]
  · intro a ha
    obtain ⟨⟨y, hy⟩, ⟨c, hc⟩⟩ := a
    have ha_eq : y + c = z := ha
    have hprojy : projRed y = projRed z := by
      show (y.1, y.2.1) = (z.1, z.2.1)
      have hc1 : c.1 = 0 := hc.1
      have hc2 : c.2.1 = 0 := hc.2
      have e1 : y.1 + c.1 = z.1 := congrArg Prod.fst ha_eq
      have e2 : y.2.1 + c.2.1 = z.2.1 :=
        congrArg (fun w : Red q r t => w.2.1) ha_eq
      rw [hc1, add_zero] at e1
      rw [hc2, add_zero] at e2
      exact Prod.ext e1 e2
    have hy_eq : y = y₀ :=
      hinj hy hy₀ (hprojy.trans hproj₀.symm)
    have hc_eq : c = z - y₀ := by
      rw [← ha_eq, hy_eq]
      exact (add_sub_cancel_left y₀ c).symm
    exact Prod.ext (Subtype.ext hy_eq) (Subtype.ext hc_eq)

/-- **奇供给饱和点数共同补集**：`N = q²r²` 时共同补集取
竖直线。mate 投影单射由 `t ∤ N` 旁观者删除给出。 -/
theorem exists_common_complement_of_card_eq_sq
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime) (ht2 : t ≠ 2)
    (htq : t ≠ q) (htr : t ≠ r)
    {X' : Finset (Red q r t)} (hcard : X'.card = q ^ 2 * r ^ 2) :
    ∃ C' : Set (Red q r t),
      ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
        TilesWith Y' C' := by
  classical
  refine ⟨{z | z.1 = 0 ∧ z.2.1 = 0}, fun Y' hs => ?_⟩
  have hN : ¬ t ∣ X'.card := by
    rw [hcard]
    intro hdvd
    rcases ht.dvd_mul.mp hdvd with h | h
    · exact htq ((Nat.prime_dvd_prime_iff_eq ht hq).mp
        (ht.dvd_of_dvd_pow h))
    · exact htr ((Nat.prime_dvd_prime_iff_eq ht hr).mp
        (ht.dvd_of_dvd_pow h))
  obtain ⟨-, -, hinjY'⟩ :=
    spectator_pair hq hr ht ht2 htq htr hs hN
  exact tilesWith_vertical_of_injOn_card_eq_sq hinjY'
    (by rw [← hs.card_eq, hcard])

/-! ## 4. 奇供给收缩：只剩 `t ∣ N` 非饱和非满分支 -/

/-- **奇供给剩余本体（未证）**：`t ∣ N`、非饱和
（`N ≠ q²r²`）、非满点数时的共同补集。note-207 路线中此分支
由 note-202 结构定理 + 水平指数归纳处理；202 在项目内无
Lean 对应物，这是奇供给的精确剩余签名。 -/
def OddRemainingSupply' (q r t : ℕ) [NeZero q] [NeZero r]
    [NeZero t] : Prop :=
  q.Prime → r.Prime → t.Prime → t ≠ 2 → q ≠ r → t ≠ q → t ≠ r →
    ∀ X' : Finset (Red q r t), X'.Nonempty →
      t ∣ X'.card → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r t) →
      ∃ C' : Set (Red q r t),
        ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
          TilesWith Y' C'

/-- **奇供给收缩**：两素数 canonical + 剩余本体 ⇒ 修正奇供给。
旁观者分支（§2）、饱和分支（§3）、满点数分支（3C）无条件。 -/
theorem oddSupply'_of_canonical_and_remaining
    (hcanon : TwoPrimeCanonicalSupply22 q r)
    (hrem : OddRemainingSupply' q r t) :
    OddSingletonCanonicalSupply' q r t := by
  intro hq hr ht ht2 hqr htq htr X' hX'
  by_cases hN : t ∣ X'.card
  · by_cases hsat : X'.card = q ^ 2 * r ^ 2
    · exact exists_common_complement_of_card_eq_sq hq hr ht ht2
        htq htr hsat
    · by_cases hfull : X'.card = Fintype.card (Red q r t)
      · exact exists_common_complement_of_card_eq_group hfull
      · exact hrem hq hr ht ht2 hqr htq htr X' hX' hN hsat hfull
  · exact exists_common_complement_of_not_dvd hcanon hq hr ht ht2
      hqr htq htr hX' hN

/-- 剩余本体是奇供给的限制（收缩不多不少的必要面）。 -/
theorem oddRemaining_of_oddSupply'
    (hsupply : OddSingletonCanonicalSupply' q r t) :
    OddRemainingSupply' q r t :=
  fun hq hr ht ht2 hqr htq htr X' hX' _ _ _ =>
    hsupply hq hr ht ht2 hqr htq htr X' hX'

/-! ## 5. 二元供给：饱和点数无条件 + 剩余收缩 -/

/-- **二元奇点数投影单射**：`Z W ⊂ Red q r 2` 谱对、点数奇
时投影到横向两轴在 `Z` 上单射。同投影两点之差阶为 2，
`pureMark_of_same_H` 给对岸纯标记层 1，与纯标记界
`pureCount_add_le_padicValNat`（`v₂(N) = 0`）矛盾。 -/
theorem injOn_projRed_of_odd_card
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    {Z W : Finset (Red q r 2)} (hZ : Z.Nonempty)
    (hs : IsSpectralPair Z W) (hodd : Odd Z.card) :
    Set.InjOn projRed (↑Z : Set (Red q r 2)) := by
  classical
  intro z hz z' hz' he
  by_contra hne
  have hs₁ := spectralPair_image_redToG (t := 2) hs
  have hz₁ : redToG z ∈ Z.image redToG :=
    Finset.mem_image.mpr ⟨z, hz, rfl⟩
  have hz'₁ : redToG z' ∈ Z.image redToG :=
    Finset.mem_image.mpr ⟨z', hz', rfl⟩
  have hne₁ : redToG z ≠ redToG z' :=
    fun h => hne (redToG.injective h)
  have h1 : (redToG z).1 = (redToG z').1 :=
    congrArg (fun w : ZMod (q ^ 2) × ZMod (r ^ 2) => w.1) he
  have h2 : (redToG z).2.1 = (redToG z').2.1 :=
    congrArg (fun w : ZMod (q ^ 2) × ZMod (r ^ 2) => w.2) he
  have hδ : (redToG z).2.2 - (redToG z').2.2 ≠ 0 := by
    intro hδ
    apply hne₁
    exact Prod.ext h1 (Prod.ext h2 (sub_eq_zero.mp hδ))
  have hord : addOrderOf ((redToG z).2.2 - (redToG z').2.2)
      = 2 ^ 1 := by
    have hdvd : addOrderOf ((redToG z).2.2 - (redToG z').2.2)
        ∣ 2 ^ 1 := by
      have h := addOrderOf_dvd_card
        (x := (redToG z).2.2 - (redToG z').2.2)
      rwa [ZMod.card] at h
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with
      ⟨k, hk1, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [pow_zero] at hk
      have h1 : (1 : ℕ) • ((redToG z).2.2 - (redToG z').2.2)
          = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hk])
      exact absurd (by simpa using h1) hδ
    · have : k = 1 := by omega
      rw [hk, this]
  have hmark : PureMark (W.image redToG) 1 :=
    pureMark_of_same_H Nat.prime_two hs₁ hz₁ hz'₁ hne₁ h1 h2
      (le_refl 1) (le_refl 1) hord
  have hpc : 1 ≤ pureCount (W.image redToG) 1 := by
    unfold pureCount
    apply Finset.card_pos.mpr
    exact ⟨1, mem_pureMarks.mpr ⟨⟨le_refl 1, le_refl 1⟩, hmark⟩⟩
  have hcop : Nat.Coprime 2 (q ^ 2 * r ^ 2) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes Nat.prime_two hq).mpr
        (Ne.symm hq2)).pow_right 2)
      (((Nat.coprime_primes Nat.prime_two hr).mpr
        (Ne.symm hr2)).pow_right 2)
  have hle := PaqBRC.PureListReflection.pureCount_add_le_padicValNat
    (m := q ^ 2) (n := r ^ 2) (r := 2) (B := 1) (d := 0)
    Nat.prime_two hcop hs₁ (hZ.image _)
    (Nat.zero_le 1)
  rw [PaqBRC.PureListReflection.pureCount_zero,
    Finset.card_image_of_injective _ redToG.injective] at hle
  have hval : padicValNat 2 Z.card = 0 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact padicValNat.eq_zero_of_not_dvd
      (fun h => Nat.not_even_iff_odd.mpr hodd
        (even_iff_two_dvd.mpr h))
  rw [hval] at hle
  norm_num at hle
  omega

/-- **二元饱和点数双岸铺砌（无条件）**：`N = q²r²`（奇）时
两岸投影单射（上条）+ 竖直线补集（§3）。 -/
theorem binary_tiles_both_of_card_eq_sq
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    {X' Y' : Finset (Red q r 2)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y')
    (hcard : X'.card = q ^ 2 * r ^ 2) :
    TilesG X' ∧ TilesG Y' := by
  classical
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  have hcardY : Y'.card = q ^ 2 * r ^ 2 := by
    rw [← hs.card_eq, hcard]
  have hodd : Odd X'.card := by
    rw [hcard]
    exact Odd.mul (Odd.pow (hq.odd_of_ne_two hq2))
      (Odd.pow (hr.odd_of_ne_two hr2))
  have hoddY : Odd Y'.card := by
    rw [hcardY]
    exact Odd.mul (Odd.pow (hq.odd_of_ne_two hq2))
      (Odd.pow (hr.odd_of_ne_two hr2))
  exact ⟨⟨{z | z.1 = 0 ∧ z.2.1 = 0},
      tilesWith_vertical_of_injOn_card_eq_sq
        (injOn_projRed_of_odd_card hq hr hq2 hr2 hX' hs hodd)
        hcard⟩,
    ⟨{z | z.1 = 0 ∧ z.2.1 = 0},
      tilesWith_vertical_of_injOn_card_eq_sq
        (injOn_projRed_of_odd_card hq hr hq2 hr2 hY' hs.symm
          hoddY)
        hcardY⟩⟩

def BinaryRemainingSupply' (q r : ℕ) [NeZero q] [NeZero r] :
    Prop :=
  q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    ∀ X' Y' : Finset (Red q r 2), X'.Nonempty →
      IsSpectralPair X' Y' →
      X'.card ≠ 1 → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r 2) →
      TilesG X' ∧ TilesG Y'

/-- **二元供给收缩**：剩余本体 ⇒ 修正二元供给；点数 1 / 满
点数（3C）与饱和点数（§5）无条件。 -/
theorem binarySupply'_of_remaining
    (hrem : BinaryRemainingSupply' q r) :
    BinarySingletonEndpointSupply' q r := by
  intro hq hr hq2 hr2 hqr X' Y' hX' hs
  by_cases h1 : X'.card = 1
  · exact binary_tiles_both_of_card_eq_one hs h1
  · by_cases hsat : X'.card = q ^ 2 * r ^ 2
    · exact binary_tiles_both_of_card_eq_sq hq hr hq2 hr2 hX' hs
        hsat
    · by_cases hfull : X'.card = Fintype.card (Red q r 2)
      · exact binary_tiles_both_of_card_eq_group hs hfull
      · exact hrem hq hr hq2 hr2 hqr X' Y' hX' hs h1 hsat hfull

/-- 剩余本体是二元供给的限制（必要面）。 -/
theorem binaryRemaining_of_binarySupply'
    (hsupply : BinarySingletonEndpointSupply' q r) :
    BinaryRemainingSupply' q r :=
  fun hq hr hq2 hr2 hqr X' Y' hX' hs _ _ _ =>
    hsupply hq hr hq2 hr2 hqr X' Y' hX' hs

/-! ## 6. 反向：硬核置换不变 + 任意序门槛 + 等号不可能 -/

variable {p : ℕ} [NeZero p]

/-- mask (T2) 对前两素数置换不变（层级同步置换，乘积交换）。 -/
theorem maskT2Three_swap12 {M : ℕ} (A : Finset (ZMod M)) :
    MaskT2Three p q r A ↔ MaskT2Three q p r A := by
  constructor <;> intro h α β γ hα hβ hγ hpos
  · have := h β α γ hβ hα hγ (by omega)
    rw [show p ^ β * q ^ α * r ^ γ = q ^ α * p ^ β * r ^ γ by
      ring] at this
    exact this
  · have := h β α γ hβ hα hγ (by omega)
    rw [show q ^ β * p ^ α * r ^ γ = p ^ α * q ^ β * r ^ γ by
      ring] at this
    exact this

/-- mask (T2) 对后两素数置换不变。 -/
theorem maskT2Three_swap23 {M : ℕ} (A : Finset (ZMod M)) :
    MaskT2Three p q r A ↔ MaskT2Three p r q A := by
  constructor <;> intro h α β γ hα hβ hγ hpos
  · have := h α γ β hα hγ hβ (by omega)
    rw [show p ^ α * q ^ γ * r ^ β = p ^ α * r ^ β * q ^ γ by
      ring] at this
    exact this
  · have := h α γ β hα hγ hβ (by omega)
    rw [show p ^ α * r ^ γ * q ^ β = p ^ α * q ^ β * r ^ γ by
      ring] at this
    exact this

/-- **硬核对前两素数置换不变**：模数经 `castSet` 搬运
（`q²p²r² = p²q²r²`），mask (T2) 同步置换。 -/
theorem squareHardCore_swap12 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) :
    SquareHardCore p q r ↔ SquareHardCore q p r := by
  constructor <;> intro hcore A B hAB hAcard hBcard
  · have hmod : q ^ 2 * p ^ 2 * r ^ 2 = p ^ 2 * q ^ 2 * r ^ 2 := by
      ring
    have h := hcore (castSet hmod A) (castSet hmod B)
      (tilesPair_castSet hmod hAB)
      (by rw [card_castSet, hAcard]; ring)
      (by rw [card_castSet, hBcard]; ring)
    have h' : MaskT2Three p q r A :=
      (maskT2Three_castSet hmod hp.pos hq.pos hr.pos A).mp h
    exact (maskT2Three_swap12 A).mp h'
  · have hmod : p ^ 2 * q ^ 2 * r ^ 2 = q ^ 2 * p ^ 2 * r ^ 2 := by
      ring
    have h := hcore (castSet hmod A) (castSet hmod B)
      (tilesPair_castSet hmod hAB)
      (by rw [card_castSet, hAcard]; ring)
      (by rw [card_castSet, hBcard]; ring)
    have h' : MaskT2Three q p r A :=
      (maskT2Three_castSet hmod hq.pos hp.pos hr.pos A).mp h
    exact (maskT2Three_swap12 A).mpr h'

/-- **硬核对后两素数置换不变**。 -/
theorem squareHardCore_swap23 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) :
    SquareHardCore p q r ↔ SquareHardCore p r q := by
  constructor <;> intro hcore A B hAB hAcard hBcard
  · have hmod : p ^ 2 * r ^ 2 * q ^ 2 = p ^ 2 * q ^ 2 * r ^ 2 := by
      ring
    have h := hcore (castSet hmod A) (castSet hmod B)
      (tilesPair_castSet hmod hAB)
      (by rw [card_castSet, hAcard]; ring)
      (by rw [card_castSet, hBcard]; ring)
    have h' : MaskT2Three p q r A :=
      (maskT2Three_castSet hmod hp.pos hq.pos hr.pos A).mp h
    exact (maskT2Three_swap23 A).mp h'
  · have hmod : p ^ 2 * q ^ 2 * r ^ 2 = p ^ 2 * r ^ 2 * q ^ 2 := by
      ring
    have h := hcore (castSet hmod A) (castSet hmod B)
      (tilesPair_castSet hmod hAB)
      (by rw [card_castSet, hAcard]; ring)
      (by rw [card_castSet, hBcard]; ring)
    have h' : MaskT2Three p r q A :=
      (maskT2Three_castSet hmod hp.pos hr.pos hq.pos A).mp h
    exact (maskT2Three_swap23 A).mpr h'

/-- **任意序门槛子情形无条件关闭**：任一素数大于另两素数之积
（不必排序）⇒ `SquareHardCore p q r`。经置换不变归到 3D 的
排序门槛 `squareHardCore_of_threshold`。 -/
theorem squareHardCore_of_threshold_any
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hthr : p * q < r ∨ p * r < q ∨ q * r < p) :
    SquareHardCore p q r := by
  rcases hthr with h | h | h
  · -- p*q < r：p,q 排序后用 3D
    rcases lt_trichotomy p q with hpq' | hpq' | hpq'
    · exact squareHardCore_of_threshold hp hq hr hpq'
        (by nlinarith [hp.two_le, hq.two_le]) h
    · exact absurd hpq' hpq
    · exact (squareHardCore_swap12 hp hq hr).mpr
        (squareHardCore_of_threshold hq hp hr hpq'
          (by nlinarith [hp.two_le, hq.two_le])
          (by rw [mul_comm] at h; exact h))
  · -- p*r < q：置换到 (p,r,q) 后归上一情形的形状
    have hcore : SquareHardCore p r q := by
      rcases lt_trichotomy p r with hpr' | hpr' | hpr'
      · exact squareHardCore_of_threshold hp hr hq hpr'
          (by nlinarith [hp.two_le, hr.two_le]) h
      · exact absurd hpr' hpr
      · exact (squareHardCore_swap12 hp hr hq).mpr
          (squareHardCore_of_threshold hr hp hq hpr'
            (by nlinarith [hp.two_le, hr.two_le])
            (by rw [mul_comm] at h; exact h))
    exact (squareHardCore_swap23 hp hq hr).mpr hcore
  · -- q*r < p：轮换到 (q,r,p)
    have hcore : SquareHardCore q r p := by
      rcases lt_trichotomy q r with hqr' | hqr' | hqr'
      · exact squareHardCore_of_threshold hq hr hp hqr'
          (by nlinarith [hq.two_le, hr.two_le]) h
      · exact absurd hqr' hqr
      · exact (squareHardCore_swap12 hq hr hp).mpr
          (squareHardCore_of_threshold hr hq hp hqr'
            (by nlinarith [hq.two_le, hr.two_le])
            (by rw [mul_comm] at h; exact h))
    exact (squareHardCore_swap12 hp hq hr).mpr
      ((squareHardCore_swap23 hq hr hp).mp hcore)

/-- **等号边界不可能**：不同素数 `p < q < r` 时 `p * q ≠ r`
（`p ∣ r` 与素数不同矛盾），故门槛二分无等号情形：
剩余恰为 `r < p * q`。 -/
theorem mul_ne_of_prime_lt (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hq2 : 2 ≤ q) : p * q ≠ r := by
  intro h
  have hdvd : p ∣ r := ⟨q, h.symm⟩
  exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp hdvd)

theorem threshold_dichotomy (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    p * q < r ∨ r < p * q := by
  rcases lt_trichotomy (p * q) r with h | h | h
  · exact Or.inl h
  · exact absurd h (mul_ne_of_prime_lt hp hr
      (Nat.ne_of_lt (lt_trans hpq hqr)) hq.two_le)
  · exact Or.inr h

/-! ## 7. 反向：硬核等价于层级网格形（`α,β,γ ≤ 2`） -/

/-- **硬核层级网格形**：只要求 `α,β,γ ≤ 2` 的混合整除
（26 个非平凡层级组合）。LL grid/fibering 分类真正要交付的
是这一形；高层级纯整除在铺砌下不可能（下条等价）。 -/
def SquareHardCoreLevels (p q r : ℕ) : Prop :=
  ∀ A B : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
    TilesPair A B → A.card = p * q * r → B.card = p * q * r →
    ∀ α β γ : ℕ, α ≤ 2 → β ≤ 2 → γ ≤ 2 →
      (α = 0 ∨ cyclotomic (p ^ α) ℤ ∣ mask A) →
      (β = 0 ∨ cyclotomic (q ^ β) ℤ ∣ mask A) →
      (γ = 0 ∨ cyclotomic (r ^ γ) ℤ ∣ mask A) →
      0 < α + β + γ →
      cyclotomic (p ^ α * q ^ β * r ^ γ) ℤ ∣ mask A

/-- **硬核 ⟺ 层级网格形**：`α ≥ 3` 且 `Φ_{p^α} ∣ mask A`
与已证层级范围 `range_of_tilesPair`（指数 (2,2,2)）矛盾，
余类同。故硬核本体精确收缩为 26 个混合整除。 -/
theorem squareHardCore_iff_levels
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    SquareHardCore p q r ↔ SquareHardCoreLevels p q r := by
  constructor
  · intro hcore A B hAB hAcard hBcard α β γ _ _ _
    exact hcore A B hAB hAcard hBcard α β γ
  · intro hlevels A B hAB hAcard hBcard α β γ hα hβ hγ hpos
    have hrange := range_of_tilesPair hp hq hr hpq hpr hqr hAB
    have hα2 : α ≤ 2 := by
      rcases hα with rfl | hdvd
      · exact Nat.zero_le 2
      · rcases Nat.eq_zero_or_pos α with rfl | hαpos
        · exact Nat.zero_le 2
        · rcases hrange p α hp hαpos hdvd with
            ⟨-, hle⟩ | ⟨heq, -⟩ | ⟨heq, -⟩
          · exact hle
          · exact absurd heq hpq
          · exact absurd heq hpr
    have hβ2 : β ≤ 2 := by
      rcases hβ with rfl | hdvd
      · exact Nat.zero_le 2
      · rcases Nat.eq_zero_or_pos β with rfl | hβpos
        · exact Nat.zero_le 2
        · rcases hrange q β hq hβpos hdvd with
            ⟨heq, -⟩ | ⟨-, hle⟩ | ⟨heq, -⟩
          · exact absurd heq (Ne.symm hpq)
          · exact hle
          · exact absurd heq hqr
    have hγ2 : γ ≤ 2 := by
      rcases hγ with rfl | hdvd
      · exact Nat.zero_le 2
      · rcases Nat.eq_zero_or_pos γ with rfl | hγpos
        · exact Nat.zero_le 2
        · rcases hrange r γ hr hγpos hdvd with
            ⟨heq, -⟩ | ⟨heq, -⟩ | ⟨-, hle⟩
          · exact absurd heq (Ne.symm hpr)
          · exact absurd heq (Ne.symm hqr)
          · exact hle
    exact hlevels A B hAB hAcard hBcard α β γ hα2 hβ2 hγ2
      hα hβ hγ hpos

/-- 任意序门槛 ⇒ 层级网格形无条件（与等价合读：门槛情形
26 个混合整除全部无条件，剩余情形恰 `r < p*q` 型）。 -/
theorem squareHardCoreLevels_of_threshold_any
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hthr : p * q < r ∨ p * r < q ∨ q * r < p) :
    SquareHardCoreLevels p q r :=
  (squareHardCore_iff_levels hp hq hr hpq hpr hqr).mp
    (squareHardCore_of_threshold_any hp hq hr hpq hpr hqr hthr)

/-! ## 8. 含 2 真调用例 -/

/-- 例一（奇，`(q,r,t) = (2,5,3)`）：饱和点数 `100` 共同补集
无条件 + 奇供给收缩签名真调用。 -/
theorem example_odd_253 :
    (∀ X' : Finset (Red 2 5 3), X'.card = 100 →
      ∃ C' : Set (Red 2 5 3),
        ∀ Y' : Finset (Red 2 5 3), IsSpectralPair X' Y' →
          TilesWith Y' C') ∧
    (TwoPrimeCanonicalSupply22 2 5 → OddRemainingSupply' 2 5 3 →
      OddSingletonCanonicalSupply' 2 5 3) :=
  ⟨fun X' hcard =>
      exists_common_complement_of_card_eq_sq (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by rw [hcard]; norm_num),
    fun hcanon hrem =>
      oddSupply'_of_canonical_and_remaining hcanon hrem⟩

/-- 例二（二元，`(q,r) = (3,5)`）：饱和点数 `225` 双岸铺砌
无条件（经轴置换 + 奇点数图形）+ 二元供给收缩真调用。 -/
theorem example_binary_35 :
    (∀ X' Y' : Finset (Red 3 5 2), X'.Nonempty →
      IsSpectralPair X' Y' → X'.card = 225 →
      TilesG X' ∧ TilesG Y') ∧
    (BinaryRemainingSupply' 3 5 →
      BinarySingletonEndpointSupply' 3 5) :=
  ⟨fun X' Y' hX' hs hcard =>
      binary_tiles_both_of_card_eq_sq (by decide) (by decide)
        (by decide) (by decide) hX' hs (by rw [hcard]; norm_num),
    fun hrem => binarySupply'_of_remaining hrem⟩

/-- 例三（反向含 2，任意序门槛 `(3,2,7)`）：`3*2 < 7` 故
硬核与层级网格形无条件（3D 排序版不直接适用此序，
经本文件置换不变）；`(2,3,5)` 落剩余支 `5 < 2*3`，
等号情形不存在。 -/
theorem example_reverse_327_235 :
    SquareHardCore 3 2 7 ∧ SquareHardCoreLevels 3 2 7 ∧
      (2 * 3 < 5 ∨ 5 < 2 * 3) ∧ 2 * 3 ≠ 5 :=
  ⟨squareHardCore_of_threshold_any (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by decide)),
    squareHardCoreLevels_of_threshold_any (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by decide)),
    threshold_dichotomy (by decide) (by decide) (by decide)
      (by decide) (by decide),
    mul_ne_of_prime_lt (by decide) (by decide) (by decide)
      (by decide)⟩

/-! ## 验收：签名与公理 -/

#check @TwoPrimeCanonicalSupply22
#check @spectralPair₂₂_symm
#check @TwoPrimeEndpoint22
#check @twoPrimeEndpoint22_of_canonical
#check @spectator_pair
#check @exists_common_complement_of_not_dvd
#check @exists_common_complement_of_card_eq_sq
#check @OddRemainingSupply'
#check @oddSupply'_of_canonical_and_remaining
#check @oddRemaining_of_oddSupply'
#check @tilesWith_vertical_of_injOn_card_eq_sq
#check @injOn_projRed_of_odd_card
#check @binary_tiles_both_of_card_eq_sq
#check @BinaryRemainingSupply'
#check @binarySupply'_of_remaining
#check @binaryRemaining_of_binarySupply'
#check @maskT2Three_swap12
#check @squareHardCore_swap12
#check @squareHardCore_swap23
#check @squareHardCore_of_threshold_any
#check @mul_ne_of_prime_lt
#check @threshold_dichotomy
#check @SquareHardCoreLevels
#check @squareHardCore_iff_levels
#check @squareHardCoreLevels_of_threshold_any
#check @example_odd_253
#check @example_binary_35
#check @example_reverse_327_235

#print axioms twoPrimeEndpoint22_of_canonical
#print axioms spectator_pair
#print axioms exists_common_complement_of_not_dvd
#print axioms exists_common_complement_of_card_eq_sq
#print axioms oddSupply'_of_canonical_and_remaining
#print axioms injOn_projRed_of_odd_card
#print axioms binary_tiles_both_of_card_eq_sq
#print axioms binarySupply'_of_remaining
#print axioms squareHardCore_swap12
#print axioms squareHardCore_of_threshold_any
#print axioms threshold_dichotomy
#print axioms squareHardCore_iff_levels
#print axioms example_odd_253
#print axioms example_binary_35
#print axioms example_reverse_327_235

end PaqBRC.SquareBatch4D
