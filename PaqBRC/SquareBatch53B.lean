module

public import PaqBRC.SquareBatch11C
public import PaqBRC.SquareBatch7C

@[expose] public section

/-!
# 三平方 batch53M2：218 两原接口 + 219 singleton 原 core 消费与 integrated routing

派单：Dot batch53（对方 commit `3c6cf98`，基线 batch52 `cfa49c7`）53M2 项。
Terra 附件按原 SHA 提取核验后在本文件内**原文嵌入**（仅去掉附件自身的
`import` / `#print axioms` 行，命名空间、签名、证明范围不变；纯导入路径/
命名空间安排，派单明文允许），只真实消费下列四份，不批量迁移其余附件、
不外发；219 Inactive 为合并版，未与旧同名版同时导入：

* `Wave52TerraB218.lean`（SHA-256 `82b50479…ad8c`）：
  `residual218Supply_proved`（3B 形）、`residual218Supply2B_proved`（2B 形）、
  原模型真调用 `example_residual_fold_or_div_235`。
* `Wave52TerraB219Singleton.lean`（SHA-256 `af21a925…bee4d2`）：
  `singleton_219_mode`、`modal219SingletonCore11_proved`（11C 原 core 本体）。
* `Wave52TerraB219CubeEdges.lean`（SHA-256 `88e09ac2…7924`）：
  活跃边 `actual_active_low_step_armEntry_constant`、`actual_compare_235`。
* `Wave52TerraB219Inactive.lean`（SHA-256 `aa53fb93…e04`，合并版）：
  inactive 同一轴（R 轴）raw 系数 `actual_inactive_R_raw_coefficients_eq`
  与 selected entries `actual_inactive_R_selected_entries_eq`
  （及其依赖的 separation / one_top，同文件原文）。

## integrated routing 核对结论

* 218：3B 形与 2B 形字面同一供给（附件 `residual218Supply2B_proved`
  即 3B 证明项本身），2B 消费端 `exactlyOne_residual218_conditional`
  由原模型 `example_residual_fold_or_div_235` 在 (2,3,5) 真调用
  （真调用原定理，非 `decide` 绕过；`decide` 仅用于素数/相异等
  数值前提）。218 本体组件（5C 中位 + 7C 二元轴 ⇒ 4C 组装）已在
  集成库，本文件不与旧组件重复证明，只登记两原接口的核销。
* 219 singleton：原 core 本体 `Modal219SingletonCore11` 此前集成库
  只有逐批缩减、无本体证明；本文件消费附件本体后沿集成路由
  11C→10C→9C→8C→7C→6C 逐级核销至 `SquareBatch6C.Modal219SingletonCore`，
  再经 6C `planar219SingletonCore_of_modal` 核销
  `SquareBatch5C.Planar219SingletonCore`。每级均为集成库已有缩减定理
  的真调用，不加额外假设、不改命题。
* 219 活跃边与 inactive R 轴 raw/selected entries 以原签名登记为
  本批消费接口（见 `PaqBRC.SquareBatch53B` 内同名 `_53` 定理）。

## 未核销（如实登记，不冒充）

* 其他轴搬运：inactive 只证 R 轴同一轴 raw 系数与 selected entries；
  P/Q 轴 inactive 搬运、活跃边换轴（retained comparison 改另一轴）
  未证。
* 完整 cube / eigenmode：`Modal219CubeCore11`（立方 ≥2 支）本体未证，
  本批只核销 singleton 支；完整 cube/eigenmode 供给仍缺。
* 220 / 221 核心（`TilesOfBigCube22011`、`TilesOfSqDvd22011`、
  comparator、grid、221 五案等）本批未碰、仍未核销。
* S3 packing→row、有限 Atlas 仅为 receiver，本文件未消费、
  不记作原供给完成。
* 顶层正向/反向仍依赖其余供给，**不标三平方过 Lean**。
-/


/-! ## 附件原文嵌入：Wave52TerraB218.lean（去 import/#print 行，余原文） -/

namespace Wave52TerraB218
open Finset PaqBRC
open PaqBRC.SquareBranches PaqBRC.SquareStar

theorem residual218Supply_proved :
    PaqBRC.SquareBatch3B.Residual218Supply :=
  PaqBRC.SquareBatch4C.residual218Supply_of_median_binary
    PaqBRC.SquareBatch5C.residual218MedianSupply_proved
    PaqBRC.SquareBatch7C.residual218BinaryAxisSupply_proved

theorem residual218Supply2B_proved : PaqBRC.SquareBatch2B.Residual218Supply :=
  residual218Supply_proved

/-- Call the actual `2B` consumer at one concrete set of primes and
one actual retained slice, retaining the witnessed nonempty residue. -/
theorem example_residual_fold_or_div_235 {X Y L R : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hY : FullLowStar Y) (hPure : PureTopP X)
    (hL : L ⊆ centerCube Y) (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq 2 3 5), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (htop : topMoment R = 0) (hRne : R.Nonempty) :
    (PeriodP X ∧
      (IsSpectralPair (X.image quotP) ((lowSliceP Y 0).image resetP) ∧
        X.card = (X.image quotP).card * 2 ∧
        Y.card = 2 * (lowSliceP Y 0).card ∧
        (lowSliceP Y 0).card = (X.image quotP).card)) ∨
    (3 ^ 2 ∣ X.card ∧ 5 ^ 2 ∣ X.card) := by
  have h :=
    PaqBRC.SquareBatch2B.exactlyOne_residual218_conditional
      residual218Supply2B_proved
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hs hX hY hPure ⟨L,R,hL,hR,hdisj,hunion,hline,hfree,htop,hRne⟩
      (s := 0) (by norm_num)
  rcases h with hp | ⟨hd, -⟩
  · exact Or.inl hp
  · exact Or.inr hd

end Wave52TerraB218

/-! ## 附件原文嵌入：Wave52TerraB219Singleton.lean（去 import/#print 行，余原文） -/

namespace PaqBRC.Wave52TerraB219
open Finset SquareBranches
open SquareBatch2B (proj ind)
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

private def key (x : Sq p q r) (i : Fin 3) : ℕ :=
  if i = 0 then lowP x else if i = 1 then lowQ x else lowR x

private def arm (Y : Finset (Sq p q r)) (i : Fin 3) : Finset (Sq p q r) :=
  if i = 0 then armP Y else if i = 1 then armQ Y else armR Y

private noncomputable def K (X Y : Finset (Sq p q r)) (i : Fin 3)
    (x z : Sq p q r) : ℂ := proj X (arm Y i) (ind {z}) x

private theorem arm_mem {Y : Finset (Sq p q r)} {i : Fin 3} {x : Sq p q r} :
    x ∈ arm Y i ↔ x ∈ Y ∧ key x i ≠ 0 ∧ ∀ j, j ≠ i → key x j = 0 := by
  fin_cases i <;> simp [arm,key,armP,armQ,armR,Fin.forall_fin_succ, and_left_comm, and_comm, and_assoc]

private theorem expanded {X A : Finset (Sq p q r)} (v : Sq p q r → ℂ)
    (x : Sq p q r) :
    proj X A v x = ∑ z ∈ X, proj X A (ind {z}) x * v z := by
  classical
  have h (z : Sq p q r) (hz : z ∈ X) :
      proj X A (ind {z}) x = (X.card : ℂ)⁻¹ *
        ∑ f ∈ A, productChar x f * star (productChar z f) := by
    unfold proj
    congr 1
    apply Finset.sum_congr rfl
    intro f _
    rw [SquareBatch2B.ind_sum (Finset.singleton_subset_iff.mpr hz), Finset.sum_singleton]
  rw [Finset.sum_congr rfl (fun z hz => by rw [h z hz])]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold proj
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.mul_sum]

private theorem entry_formula {X Y : Finset (Sq p q r)} (i : Fin 3)
    (x : Sq p q r) {z : Sq p q r} (hz : z ∈ X) :
    K X Y i x z = (X.card : ℂ)⁻¹ *
      ∑ f ∈ arm Y i, productChar x f * star (productChar z f) := by
  unfold K proj
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [SquareBatch2B.ind_sum (Finset.singleton_subset_iff.mpr hz), Finset.sum_singleton]

private theorem diagonal_formula {X Y : Finset (Sq p q r)} (i : Fin 3)
    {x : Sq p q r} (hx : x ∈ X) :
    K X Y i x x = ((arm Y i).card : ℂ) / (X.card : ℂ) := by
  rw [entry_formula i x hx]
  simp only [mul_comm (productChar x _), SquareBatch2B.star_productChar_self, Finset.sum_const,
    nsmul_eq_mul, mul_one, div_eq_mul_inv]
  ring

private theorem conjugate_entry {X Y : Finset (Sq p q r)} (i : Fin 3)
    {x y : Sq p q r} (hx : x ∈ X) (hy : y ∈ X) :
    star (K X Y i x y) = K X Y i y x := by
  rw [entry_formula i x hy,entry_formula i y hx]
  simp [star_sum, mul_comm]

private def Along (i : Fin 3) (x y : Sq p q r) := ∀ j, j ≠ i → key x j = key y j

private theorem fin_three (i j k t : Fin 3) (a : i ≠ j) (b : i ≠ k)
    (c : j ≠ k) (d : t ≠ i) : t=j ∨ t=k := by
  omega

private theorem corner {d e : Fin 3} {x c z y : Sq p q r} (hde : d≠e)
    (hxc : Along d x c) (hcz : Along e c z) (hchange : key x d ≠ key c d)
    (hy : ∃ j, Along j x y) (hkeep : key y d = key z d) : ∀ j, key y j = key c j := by
  obtain ⟨j,hj⟩ := hy
  have h : d=j := by
    by_cases hd : d=j
    · exact hd
    · exact False.elim (hchange ((hj d hd).trans (hkeep.trans (hcz d hde).symm)))
  subst j
  intro t
  by_cases he : t=d
  · subst t
    exact hkeep.trans (hcz d hde).symm
  · exact (hj t he).symm.trans (hxc t he)

/-- Actual complex centerless arm entry receiver. The spectral projections
in this statement are the original SquareBatch2B operators, not matrices
with a supplied modal conclusion. -/
theorem singleton_219_mode {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y) (hcenter : (centerCube Y).card=0)
    (hX : X.Nonempty)
    (hinj : ∀ x ∈ X, ∀ y ∈ X, lowP x=lowP y → lowQ x=lowQ y → lowR x=lowR y → x=y)
    (hproj : SquareBatch11C.ProjData11 p q r X Y) :
    ∃ A : Finset (Sq p q r), A ⊆ Y ∧ ∃ w : Sq p q r → ℂ, ∃ α : ℝ,
      0 < α ∧ α < 1 ∧ (∃ x ∈ X, w x ≠ 0) ∧
      ∀ x ∈ X, proj X A w x = (α : ℂ) * w x := by
  classical
  have same {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
      (h : ∀ i, key x i=key z i) : x=z :=
    hinj x hx z hz (by simpa [key] using h 0) (by simpa [key] using h 1)
      (by simpa [key] using h 2)
  have own (i : Fin 3) {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
      (hn : K X Y i x z ≠ 0) : key x i = key z i := by
    fin_cases i
    · by_contra hn'
      exact hn (hproj.2.1 x hx z hz (by simpa [key] using hn'))
    · by_contra hn'
      exact hn (hproj.2.2.1 x hx z hz (by simpa [key] using hn'))
    · by_contra hn'
      exact hn (hproj.2.2.2.1 x hx z hz (by simpa [key] using hn'))
  have sumzero {x z : Sq p q r} (hx : x ∈ X) (hne : x≠z) : ∑ i, K X Y i x z = 0 := by
    rw [Fin.sum_univ_three]
    simpa [K,arm,ind,hne] using SquareBatch11C.proj_arm_sum_of_centerless hs hY.1
      hcenter (ind {z}) hx
  have another {x z : Sq p q r} (hx : x ∈ X) (hne : x≠z) (i : Fin 3)
      (h : K X Y i x z ≠ 0) : ∃ j, j≠i ∧ K X Y j x z ≠ 0 := by
    by_contra hn
    apply h
    have hz := sumzero hx hne
    rw [Finset.sum_eq_single i] at hz
    · exact hz
    · intro j _ hj
      exact not_not.mp (fun hj' => hn ⟨j,hj,hj'⟩)
    · simp
  have dir {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hne : x≠z)
      (i : Fin 3) (hn : K X Y i x z ≠ 0) :
      ∃ d, Along d x z ∧ key x d ≠ key z d := by
    have hex : ∃ d, key x d ≠ key z d := by
      by_contra hh
      exact hne (same hx hz (fun d => not_not.mp (fun hd => hh ⟨d,hd⟩)))
    obtain ⟨d,hd⟩ := hex
    obtain ⟨j,hji,hj⟩ := another hx hne i hn
    have hdi : d≠i := fun h => hd (h.symm ▸ own i hx hz hn)
    have hdj : d≠j := fun h => hd (h.symm ▸ own j hx hz hj)
    exact ⟨d,fun t ht => (fin_three d i j t hdi hdj hji.symm ht).elim
      (fun h => h.symm ▸ own i hx hz hn) (fun h => h.symm ▸ own j hx hz hj),hd⟩
  have getArm {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hne : x≠z)
      {d i : Fin 3} (hd : key x d ≠ key z d) (hi : i≠d)
      (hi' : ∃ j, K X Y j x z ≠ 0) : K X Y i x z ≠ 0 := by
    obtain ⟨j,hj⟩ := hi'
    intro hh
    have hji : j≠i := fun h => hj (h.symm ▸ hh)
    have hjd : j≠d := fun h => hd (h ▸ own j hx hz hj)
    obtain ⟨k,hkj,hk⟩ := another hx hne j hj
    have hki : k≠i := fun h => hk (h.symm ▸ hh)
    have hkd : k≠d := fun h => hd (h ▸ own k hx hz hk)
    exact (fin_three k j i d hkj hki hji hkd.symm).elim (fun h => hjd h.symm)
      (fun h => hi h.symm)
  have sub (i : Fin 3) : arm Y i ⊆ Y := fun _ h => (arm_mem.mp h).1
  have disj {i j : Fin 3} (h : i≠j) : Disjoint (arm Y i) (arm Y j) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    exact (arm_mem.mp h1).2.1 ((arm_mem.mp h2).2.2 i h)
  have ortho {i j : Fin 3} (h : i≠j) (x z : Sq p q r) :
      ∑ y ∈ X, K X Y i x y * K X Y j y z = 0 := by
    change (∑ y ∈ X, proj X (arm Y i) (ind {y}) x * proj X (arm Y j) (ind {z}) y) = 0
    rw [← expanded, SquareBatch2B.proj_proj_inter hs hX (sub i) (sub j),
      Finset.disjoint_iff_inter_eq_empty.mp (disj h)]
    simp [proj]
  have noTurn {x c z : Sq p q r} (hx : x ∈ X) (hc : c ∈ X) (hz : z ∈ X)
      {d e : Fin 3} (hxc : Along d x c) (hcz : Along e c z)
      (hd : key x d ≠ key c d) (he : key c e ≠ key z e)
      (h1 : ∃ i, K X Y i x c ≠ 0) (h2 : ∃ i, K X Y i c z ≠ 0) : d=e := by
    by_contra hde
    have hed : e ≠ d := Ne.symm hde
    have hE := getArm hx hc (fun h => hd (congrArg (fun y => key y d) h)) hd hed h1
    have hD := getArm hc hz (fun h => he (congrArg (fun y => key y e) h)) he hde h2
    have ht := ortho hed x z
    rw [Finset.sum_eq_single c] at ht
    · exact (mul_ne_zero hE hD) ht
    · intro y hy hyc
      by_cases hp' : K X Y e x y = 0
      · simp [hp']
      by_cases hq' : K X Y d y z = 0
      · simp [hq']
      have hxy : x ≠ y := by
        intro hh
        exact hd ((congrArg (fun t => key t d) hh).trans
          ((own d hy hz hq').trans (hcz d hde).symm))
      obtain ⟨j,hj,_⟩ := dir hx hy hxy e hp'
      exact False.elim (hyc (same hy hc (corner hde hxc hcz hd
        ⟨j,hj⟩ (own d hy hz hq'))))
    · simp [hc]
  obtain ⟨c,hc⟩ := hX
  have pick : ∃ d : Fin 3, ∀ x ∈ X, x≠c → K X Y d x c=0 := by
    by_cases hhas : ∃ x ∈ X, x≠c ∧ ∃ i, K X Y i x c ≠ 0
    · obtain ⟨x,hx,hne,i,hi⟩ := hhas
      obtain ⟨d,hxd,hd⟩ := dir hx hc hne i hi
      refine ⟨d,fun z hz hzc => ?_⟩
      by_contra hzd
      obtain ⟨e,hzc',he⟩ := dir hz hc hzc d hzd
      have hstar : K X Y d c z ≠ 0 := by
        rw [← conjugate_entry d hz hc]
        simpa using hzd
      have ee := noTurn hx hc hz hxd (fun t ht => (hzc' t ht).symm) hd he.symm
        ⟨i,hi⟩ ⟨d,hstar⟩
      exact he (ee ▸ own d hz hc hzd)
    · exact ⟨0,fun x hx hne => not_not.mp (fun hn => hhas ⟨x,hx,hne,0,hn⟩)⟩
  have apos (i : Fin 3) : 0 < (arm Y i).card := by
    apply card_pos.mpr
    fin_cases i
    · obtain ⟨y,hy,a,b,c⟩ := hY.2.1 1 hp.one_lt (by decide)
      exact ⟨y,by simp [arm,armP,hy,a,b,c]⟩
    · obtain ⟨y,hy,a,b,c⟩ := hY.2.2.1 1 hq.one_lt (by decide)
      exact ⟨y,by simp [arm,armQ,hy,a,b,c]⟩
    · obtain ⟨y,hy,a,b,c⟩ := hY.2.2.2 1 hr.one_lt (by decide)
      exact ⟨y,by simp [arm,armR,hy,a,b,c]⟩
  obtain ⟨d,hd⟩ := pick
  let e : Fin 3 := if d=0 then 1 else 0
  have hed : e ≠ d := by unfold e; split <;> omega
  have hlt : (arm Y d).card < X.card := by
    rw [hs.card_eq]
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨sub d,fun he => ?_⟩
    obtain ⟨x,hx⟩ := card_pos.mp (apos e)
    exact (Finset.disjoint_left.mp (disj hed)) hx (he.symm ▸ sub e hx)
  have hn : (0 : ℝ) < X.card := by exact_mod_cast card_pos.mpr (show X.Nonempty from ⟨c,hc⟩)
  let a : ℝ := ((arm Y d).card : ℝ) / (X.card : ℝ)
  refine ⟨arm Y d,sub d,ind {c},a,div_pos (by exact_mod_cast apos d) hn,
    (div_lt_one hn).mpr (by exact_mod_cast hlt),⟨c,hc,by simp [ind]⟩,?_⟩
  intro x hx
  by_cases he : x=c
  · subst x
    change K X Y d c c = (a : ℂ) * ind {c} c
    rw [diagonal_formula d hc]
    simp [a,ind]
  · change K X Y d x c = (a : ℂ) * ind {c} x
    simp [hd x hx he,ind,he]

theorem modal219SingletonCore11_proved : SquareBatch11C.Modal219SingletonCore11 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hc
    hnP hnQ hnR hplan hsingle h01 h02 h12 hcard hpart hA hB hC hlow htile htags hextra
  have hne : X.Nonempty := by obtain ⟨x,hx,-⟩ := hX; exact ⟨x,hx⟩
  exact singleton_219_mode hp hq hr hs hY hc hne htags.2.1 hextra.2.1

end PaqBRC.Wave52TerraB219

/-! ## 附件原文嵌入：Wave52TerraB219CubeEdges.lean（去 import/#print 行，余原文） -/

namespace PaqBRC.Wave52TerraB219CubeEdges
open Finset SquareBranches
open SquareBatch2B (proj ind)
open scoped BigOperators

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

def lowAt (x : Sq p q r) (i : Fin 3) : ℕ :=
  if i = 0 then lowP x else if i = 1 then lowQ x else lowR x

def topAt (x : Sq p q r) (i : Fin 3) : ℕ :=
  if i = 0 then topP x else if i = 1 then topQ x else topR x

def armAt (Y : Finset (Sq p q r)) (i : Fin 3) : Finset (Sq p q r) :=
  if i = 0 then armP Y else if i = 1 then armQ Y else armR Y

noncomputable def armEntry (X Y : Finset (Sq p q r)) (i : Fin 3) (x z : Sq p q r) : ℂ :=
  proj X (armAt Y i) (ind {z}) x

private theorem armEntry_zero_of_own_low_ne {X Y : Finset (Sq p q r)}
    (h : SquareBatch11C.ProjData11 p q r X Y) (i : Fin 3)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (he : lowAt x i ≠ lowAt z i) :
    armEntry X Y i x z = 0 := by
  fin_cases i
  · exact h.2.1 x hx z hz (by simpa [lowAt] using he)
  · exact h.2.2.1 x hx z hz (by simpa [lowAt] using he)
  · exact h.2.2.2.1 x hx z hz (by simpa [lowAt] using he)

private theorem armEntry_agrees_on_cube_top_tag {X Y : Finset (Sq p q r)}
    (h : SquareBatch11C.ProjData11 p q r X Y) (i : Fin 3)
    {x x' z : Sq p q r} (hcube : ∀ j, lowAt x j = lowAt x' j)
    (htop : topAt x i = topAt x' i) :
    armEntry X Y i x z = armEntry X Y i x' z := by
  have hp : lowP x = lowP x' := by simpa [lowAt] using hcube 0
  have hq : lowQ x = lowQ x' := by simpa [lowAt] using hcube 1
  have hr : lowR x = lowR x' := by simpa [lowAt] using hcube 2
  fin_cases i
  · exact h.2.2.2.2.1 (ind {z}) x x' hp hq hr (by simpa [topAt] using htop)
  · exact h.2.2.2.2.2.1 (ind {z}) x x' hp hq hr (by simpa [topAt] using htop)
  · exact h.2.2.2.2.2.2.1 (ind {z}) x x' hp hq hr (by simpa [topAt] using htop)

private theorem sum_arm_entries_zero {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hcenter : (centerCube Y).card = 0)
    {x z : Sq p q r} (hx : x ∈ X) (hne : x ≠ z) :
    ∑ j, armEntry X Y j x z = 0 := by
  rw [Fin.sum_univ_three]
  simpa [armEntry,armAt,ind,hne] using
    SquareBatch11C.proj_arm_sum_of_centerless hs hY hcenter (ind {z}) hx

private theorem three_terms (f : Fin 3 → ℂ) {i d e : Fin 3}
    (hid : i ≠ d) (hie : i ≠ e) (hde : d ≠ e) :
    ∑ j, f j = f i + f d + f e := by
  have hf : (Finset.univ : Finset (Fin 3)) = {i,d,e} := by
    ext j
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    omega
  rw [hf]
  simp [Finset.sum_insert,hid,hie,hde,add_assoc]

/-- Actual note-219 §2 incoming row constancy for either active-axis
retained comparison. Arm d is forbidden by its own changed low label;
arm e has equal entries at the common e-top tag; the remaining arm i
is its exact negative by the genuine centerless sum. No claim for a
retained comparison that changes e instead of d. -/
theorem actual_active_low_step_armEntry_constant {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hcenter : (centerCube Y).card = 0)
    (hproj : SquareBatch11C.ProjData11 p q r X Y)
    {i d e : Fin 3} (hid : i ≠ d) (hie : i ≠ e) (hde : d ≠ e)
    {x x' z : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X) (hz : z ∈ X)
    (hcube : ∀ j, lowAt x j = lowAt x' j)
    (htop : topAt x e = topAt x' e) (hstep : lowAt x d ≠ lowAt z d) :
    armEntry X Y i x z = armEntry X Y i x' z := by
  have hstep' : lowAt x' d ≠ lowAt z d := (hcube d) ▸ hstep
  have hne : x ≠ z := fun h => hstep (congrArg (fun u => lowAt u d) h)
  have hne' : x' ≠ z := fun h => hstep' (congrArg (fun u => lowAt u d) h)
  have h₁ := sum_arm_entries_zero hs hY hcenter hx hne
  have h₂ := sum_arm_entries_zero hs hY hcenter hx' hne'
  rw [three_terms _ hid hie hde, armEntry_zero_of_own_low_ne hproj d hx hz hstep,
    add_zero] at h₁
  rw [three_terms _ hid hie hde, armEntry_zero_of_own_low_ne hproj d hx' hz hstep',
    add_zero] at h₂
  rw [armEntry_agrees_on_cube_top_tag hproj e hcube htop] at h₁
  exact add_right_cancel (h₁.trans h₂.symm)

/-- Real spectral receiver for the P/Q active pair and fixed R top,
with the retained comparison changing Q. -/
theorem actual_compare_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y) (hcenter : (centerCube Y).card = 0)
    {x x' z : Sq 2 3 5} (hx : x ∈ X) (hx' : x' ∈ X) (hz : z ∈ X)
    (hp : lowP x = lowP x') (hq : lowQ x = lowQ x') (hr : lowR x = lowR x')
    (htop : topR x = topR x') (hstep : lowQ x ≠ lowQ z) :
    proj X (armP Y) (ind {z}) x = proj X (armP Y) (ind {z}) x' := by
  have h := SquareBatch11C.projData11_of_hyps
    (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 5)
    (by norm_num) (by norm_num) (by norm_num) hs hY.1
  have hcube : ∀ j, lowAt x j = lowAt x' j := by
    intro j
    fin_cases j
    · simpa [lowAt] using hp
    · simpa [lowAt] using hq
    · simpa [lowAt] using hr
  exact actual_active_low_step_armEntry_constant hs hY.1 hcenter h
    (i := 0) (d := 1) (e := 2) (by decide) (by decide) (by decide) hx hx' hz hcube
    (by simpa [topAt] using htop) (by simpa [lowAt] using hstep)


end PaqBRC.Wave52TerraB219CubeEdges

/-! ## 附件原文嵌入：Wave52TerraB219Inactive.lean（去 import/#print 行，余原文） -/

namespace PaqBRC.Wave52TerraB219Inactive
open Finset SquareBranches
open SquareBatch2B (proj ind)
open scoped BigOperators

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

private noncomputable def ζ (n : ℕ) [NeZero n] : ℂ := ZMod.stdAddChar (1 : ZMod n)

private noncomputable def row (n : ℕ) [NeZero n] (s : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range n, (ζ n ^ s)^i * F i

private theorem sub_cast_top {n a b l : ℕ} [NeZero n]
    (_hn : 0 < n) (ha : a < n) (hb : b < n) :
    ∃ s < n, (s=0 ↔ a=b) ∧
      (((l+n*a : ℕ) : ZMod (n^2)) - ((l+n*b : ℕ) : ZMod (n^2))) =
        ((n*s : ℕ) : ZMod (n^2)) := by
  have hz : (n : ZMod (n^2)) * n = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  by_cases h : b ≤ a
  · refine ⟨a-b,by omega,by omega,?_⟩
    have he : ((a-b : ℕ) : ZMod (n^2)) = (a : ZMod (n^2))-b := Nat.cast_sub h
    push_cast
    rw [he]
    ring
  · refine ⟨a+n-b,by omega,by omega,?_⟩
    have he : ((a+n-b : ℕ) : ZMod (n^2)) = (a : ZMod (n^2))+n-b := by
      rw [Nat.cast_sub (by omega : b ≤ a+n), Nat.cast_add]
    push_cast
    rw [he, mul_sub, mul_add, hz, add_zero]
    ring

noncomputable def cP (Y : Finset (Sq p q r)) (x z : Sq p q r) (i : ℕ) : ℂ :=
  ∑ y ∈ (armP Y).filter (fun y => lowP y=i), ZMod.stdAddChar ((x.2.2-z.2.2)*y.2.2)

noncomputable def cQ (Y : Finset (Sq p q r)) (x z : Sq p q r) (i : ℕ) : ℂ :=
  ∑ y ∈ (armQ Y).filter (fun y => lowQ y=i), ZMod.stdAddChar ((x.2.2-z.2.2)*y.2.2)

private theorem cP_zero (Y : Finset (Sq p q r)) (x z : Sq p q r) : cP Y x z 0 = 0 := by
  apply Finset.sum_eq_zero
  intro y hy
  rcases (mem_filter.mp hy) with ⟨ha,hi⟩
  exact False.elim ((mem_filter.mp ha).2.2.2 hi)
private theorem cQ_zero (Y : Finset (Sq p q r)) (x z : Sq p q r) : cQ Y x z 0 = 0 := by
  apply Finset.sum_eq_zero
  intro y hy
  rcases (mem_filter.mp hy) with ⟨ha,hi⟩
  exact False.elim ((mem_filter.mp ha).2.2.2 hi)

private theorem chartP {X Y : Finset (Sq p q r)} {x z : Sq p q r} (hz : z ∈ X)
    (hp : p.Prime) {s t : ℕ} (hP : x.1-z.1 = ((p*s : ℕ) : ZMod (p^2)))
    (hQ : x.2.1-z.2.1 = ((q*t : ℕ) : ZMod (q^2))) :
    proj X (armP Y) (ind {z}) x = (X.card : ℂ)⁻¹ * row p s (cP Y x z) := by
  classical
  unfold proj
  congr 1
  have hphase (y : Sq p q r) (hy : y ∈ armP Y) :
      productChar x y * star (productChar z y) =
       (ζ p ^ s) ^ lowP y * ZMod.stdAddChar ((x.2.2-z.2.2)*y.2.2) := by
    rw [mul_comm, star_productChar_mul]
    have hyq := (Finset.mem_filter.mp hy).2.1
    unfold productChar
    change ZMod.stdAddChar ((x.1-z.1)*y.1) * ZMod.stdAddChar ((x.2.1-z.2.1)*y.2.1) *
      ZMod.stdAddChar ((x.2.2-z.2.2)*y.2.2) = _
    rw [hP,hQ,stdAddChar_top_mul,stdAddChar_top_mul]
    change ζ p ^ (s * lowP y) * ζ q ^ (t * lowQ y) * _ = _
    simp [hyq,pow_mul]
  rw [Finset.sum_congr rfl (fun y hy => by
    rw [SquareBatch2B.ind_sum (Finset.singleton_subset_iff.mpr hz), Finset.sum_singleton, hphase y hy])]
  unfold row cP
  rw [← sum_fiberwise_of_maps_to (s := armP Y) (t := range p) (g := lowP)
    (f := fun y => (ζ p ^ s) ^ lowP y * ZMod.stdAddChar ((x.2.2-z.2.2)*y.2.2))
    (fun y _ => mem_range.mpr (lowP_lt hp.pos y))]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2])

private theorem chartQ {X Y : Finset (Sq p q r)} {x z : Sq p q r} (hz : z ∈ X)
    (hq : q.Prime) {s t : ℕ} (hP : x.1-z.1 = ((p*s : ℕ) : ZMod (p^2)))
    (hQ : x.2.1-z.2.1 = ((q*t : ℕ) : ZMod (q^2))) :
    proj X (armQ Y) (ind {z}) x = (X.card : ℂ)⁻¹ * row q t (cQ Y x z) := by
  classical
  unfold proj
  congr 1
  have hphase (y : Sq p q r) (hy : y ∈ armQ Y) :
      productChar x y * star (productChar z y) =
       (ζ q ^ t) ^ lowQ y * ZMod.stdAddChar ((x.2.2-z.2.2)*y.2.2) := by
    rw [mul_comm, star_productChar_mul]
    have hyp := (Finset.mem_filter.mp hy).2.1
    unfold productChar
    change ZMod.stdAddChar ((x.1-z.1)*y.1) * ZMod.stdAddChar ((x.2.1-z.2.1)*y.2.1) *
      ZMod.stdAddChar ((x.2.2-z.2.2)*y.2.2) = _
    rw [hP,hQ,stdAddChar_top_mul,stdAddChar_top_mul]
    change ζ p ^ (s * lowP y) * ζ q ^ (t * lowQ y) * _ = _
    simp [hyp,pow_mul]
  rw [Finset.sum_congr rfl (fun y hy => by
    rw [SquareBatch2B.ind_sum (Finset.singleton_subset_iff.mpr hz), Finset.sum_singleton, hphase y hy])]
  unfold row cQ
  rw [← sum_fiberwise_of_maps_to (s := armQ Y) (t := range q) (g := lowQ)
    (f := fun y => (ζ q ^ t) ^ lowQ y * ZMod.stdAddChar ((x.2.2-z.2.2)*y.2.2))
    (fun y _ => mem_range.mpr (lowQ_lt hq.pos y))]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2])

private theorem peel {n H : ℕ} [NeZero n] [NeZero H]
    (hn : n.Prime) (hc : n.Coprime H) (s : ℕ) (hs : ¬ n ∣ s)
    (F : ℕ → ℂ) (F0 : F 0 = 0) (v : ℂ)
    (hm : ∀ i < n, F i ∈ IntermediateField.adjoin ℚ ({ζ H} : Set ℂ))
    (hv : v ∈ IntermediateField.adjoin ℚ ({ζ H} : Set ℂ))
    (he : row n s F + v = 0) :
    ∀ {i}, i < n → i ≠ 0 → F i = v := by
  let G : ℕ → ℂ := fun i => if i=0 then v else F i
  have hz : row n s G = 0 := by
    unfold row at *
    have ht (i : ℕ) : (ζ n ^ s)^i * G i = (ζ n ^ s)^i * F i + if i=0 then v else 0 := by
      by_cases hi : i=0 <;> simp [G,hi,F0]
    rw [sum_congr rfl (fun i _ => ht i),sum_add_distrib,Finset.sum_ite_eq']
    simp [hn.pos,he]
  have hG (i : ℕ) (hi : i<n) : G i ∈ IntermediateField.adjoin ℚ ({ζ H} : Set ℂ) := by
    by_cases ha : i=0 <;> simp [G,ha,hv,hm i hi]
  intro i hi he'
  have hh := coeff_eq_of_prime_sum hn hc G hG s hs hz hi hn.pos
  simpa [G,he'] using hh

/-- Exact relative coefficient separation on the actual inactive-r
comparison. Both active top differences must be real and nonzero.
The arrays are literal original opposite-arm source-bin sums. -/
theorem actual_inactive_R_separation {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hc : (centerCube Y).card=0)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) (hR : lowR x ≠ lowR z)
    (htP : topP x ≠ topP z) (htQ : topQ x ≠ topQ z) :
    (∀ i j, i<p → j<p → i≠0 → j≠0 → cP Y x z i = cP Y x z j) ∧
    (∀ i j, i<q → j<q → i≠0 → j≠0 → cQ Y x z i = cQ Y x z j) := by
  obtain ⟨s,hslt,hs0,hsp⟩ := sub_cast_top (n:=p) (l:=lowP z) hp.pos
    (topP_lt hp.pos x) (topP_lt hp.pos z)
  obtain ⟨t,htlt,ht0,htq⟩ := sub_cast_top (n:=q) (l:=lowQ z) hq.pos
    (topQ_lt hq.pos x) (topQ_lt hq.pos z)
  have pstep : x.1-z.1 = ((p*s : ℕ) : ZMod (p^2)) := by
    rw [coordP_eq_cast x,coordP_eq_cast z,hP]
    exact hsp
  have qstep : x.2.1-z.2.1 = ((q*t : ℕ) : ZMod (q^2)) := by
    rw [coordQ_eq_cast x,coordQ_eq_cast z,hQ]
    exact htq
  have hsnd : ¬p∣s := fun h => htP (hs0.mp (Nat.eq_zero_of_dvd_of_lt h hslt))
  have htnd : ¬q∣t := fun h => htQ (ht0.mp (Nat.eq_zero_of_dvd_of_lt h htlt))
  have hprj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr hqr hs hY
  have hR0 := hprj.2.2.2.1 x hx z hz hR
  have hxz : x≠z := fun h => hR (congrArg lowR h)
  have hsum := SquareBatch11C.proj_arm_sum_of_centerless hs hY hc (ind {z}) hx
  rw [hR0,add_zero,chartP hz hp pstep qstep,chartQ hz hq pstep qstep,←mul_add] at hsum
  have hind : ind {z} x = 0 := by simp [ind,hxz]
  rw [hind] at hsum
  have hN : (X.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨x,hx⟩).ne'
  have he := (mul_eq_zero.mp hsum).resolve_left (inv_ne_zero hN)
  have hCP (H : ℕ) [NeZero H] (hd : r^2 ∣ H) (i : ℕ) :
      cP Y x z i ∈ IntermediateField.adjoin ℚ ({ζ H} : Set ℂ) :=
    sum_mem (fun y _ => CoarseChar.memField hd ((x.2.2-z.2.2)*y.2.2))
  have hCQ (H : ℕ) [NeZero H] (hd : r^2 ∣ H) (i : ℕ) :
      cQ Y x z i ∈ IntermediateField.adjoin ℚ ({ζ H} : Set ℂ) :=
    sum_mem (fun y _ => CoarseChar.memField hd ((x.2.2-z.2.2)*y.2.2))
  have hcp : p.Coprime (q*r^2) := (((Nat.coprime_primes hp hq).mpr hpq).mul_right
    (((Nat.coprime_primes hp hr).mpr hpr).pow_right 2))
  have hcq : q.Coprime (p*r^2) := (((Nat.coprime_primes hq hp).mpr hpq.symm).mul_right
    (((Nat.coprime_primes hq hr).mpr hqr).pow_right 2))
  have hpother : row q t (cQ Y x z) ∈ IntermediateField.adjoin ℚ ({ζ (q*r^2)} : Set ℂ) := by
    unfold row
    exact sum_mem (fun a _ => mul_mem
      (pow_mem (zeta_pow_mem_adjoin (Nat.dvd_mul_right q (r^2)) t) a)
      (hCQ _ (Nat.dvd_mul_left (r^2) q) a))
  have hqother : row p s (cP Y x z) ∈ IntermediateField.adjoin ℚ ({ζ (p*r^2)} : Set ℂ) := by
    unfold row
    exact sum_mem (fun a _ => mul_mem
      (pow_mem (zeta_pow_mem_adjoin (Nat.dvd_mul_right p (r^2)) s) a)
      (hCP _ (Nat.dvd_mul_left (r^2) p) a))
  have a {i : ℕ} (hi : i<p) (hi0 : i≠0) : cP Y x z i = row q t (cQ Y x z) :=
    peel hp hcp s hsnd (cP Y x z) (cP_zero Y x z) _ (fun a _ =>
      hCP _ (Nat.dvd_mul_left (r^2) q) a) hpother he hi hi0
  have b {i : ℕ} (hi : i<q) (hi0 : i≠0) : cQ Y x z i = row p s (cP Y x z) :=
    peel hq hcq t htnd (cQ Y x z) (cQ_zero Y x z) _ (fun a _ =>
      hCQ _ (Nat.dvd_mul_left (r^2) p) a) hqother (by simpa [add_comm] using he) hi hi0
  exact ⟨fun i j hi hj hi0 hj0 => (a hi hi0).trans (a hj hj0).symm,
    fun i j hi hj hi0 hj0 => (b hi hi0).trans (b hj hj0).symm⟩

/-- Actual 235 receiver: two distinct noncentral tags in the Q arm. -/
theorem actual_inactive_R_compare_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hc : (centerCube Y).card=0)
    {x z : Sq 2 3 5} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) (hR : lowR x ≠ lowR z)
    (htP : topP x ≠ topP z) (htQ : topQ x ≠ topQ z) :
    cQ Y x z 1 = cQ Y x z 2 :=
  (actual_inactive_R_separation (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hY hc hx hz hP hQ hR htP htQ).2
    1 2 (by decide) (by decide) (by decide) (by decide)

end PaqBRC.Wave52TerraB219Inactive

namespace PaqBRC.Wave52TerraB219Inactive
open Finset SquareBranches
open SquareBatch2B (proj ind)
open scoped BigOperators

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-- Exactly one active top label changes in an actual retained-R comparison.
The changing axis has identical noncentral coefficients, each equal to the
literal total of the unchanged arm; no constancy of that other arm is asserted. -/
theorem actual_inactive_R_one_top {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hc : (centerCube Y).card=0)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) (hR : lowR x ≠ lowR z) :
    ((topP x ≠ topP z) → (topQ x = topQ z) →
      ∀ i < p, i ≠ 0 → cP Y x z i = ∑ a ∈ range q, cQ Y x z a) ∧
    ((topQ x ≠ topQ z) → (topP x = topP z) →
      ∀ i < q, i ≠ 0 → cQ Y x z i = ∑ a ∈ range p, cP Y x z a) := by
  obtain ⟨s,hslt,hs0,hsp⟩ := sub_cast_top (n:=p) (l:=lowP z) hp.pos
    (topP_lt hp.pos x) (topP_lt hp.pos z)
  obtain ⟨t,htlt,ht0,htq⟩ := sub_cast_top (n:=q) (l:=lowQ z) hq.pos
    (topQ_lt hq.pos x) (topQ_lt hq.pos z)
  have pstep : x.1-z.1 = ((p*s : ℕ) : ZMod (p^2)) := by
    rw [coordP_eq_cast x,coordP_eq_cast z,hP]
    exact hsp
  have qstep : x.2.1-z.2.1 = ((q*t : ℕ) : ZMod (q^2)) := by
    rw [coordQ_eq_cast x,coordQ_eq_cast z,hQ]
    exact htq
  have hprj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr hqr hs hY
  have hR0 := hprj.2.2.2.1 x hx z hz hR
  have hxz : x≠z := fun h => hR (congrArg lowR h)
  have hsum := SquareBatch11C.proj_arm_sum_of_centerless hs hY hc (ind {z}) hx
  rw [hR0,add_zero,chartP hz hp pstep qstep,chartQ hz hq pstep qstep,←mul_add] at hsum
  have hind : ind {z} x = 0 := by simp [ind,hxz]
  rw [hind] at hsum
  have hN : (X.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨x,hx⟩).ne'
  have he := (mul_eq_zero.mp hsum).resolve_left (inv_ne_zero hN)
  have hCP (i : ℕ) : cP Y x z i ∈ IntermediateField.adjoin ℚ ({ζ (r^2)} : Set ℂ) :=
    sum_mem (fun y _ => CoarseChar.memField (dvd_refl (r^2)) ((x.2.2-z.2.2)*y.2.2))
  have hCQ (i : ℕ) : cQ Y x z i ∈ IntermediateField.adjoin ℚ ({ζ (r^2)} : Set ℂ) :=
    sum_mem (fun y _ => CoarseChar.memField (dvd_refl (r^2)) ((x.2.2-z.2.2)*y.2.2))
  constructor
  · intro htP htQ i hi hi0
    have hsnd : ¬p∣s := fun h => htP (hs0.mp (Nat.eq_zero_of_dvd_of_lt h hslt))
    have hcp : p.Coprime (r^2) := ((Nat.coprime_primes hp hr).mpr hpr).pow_right 2
    rw [ht0.mpr htQ] at he
    have hraw : row p s (cP Y x z) + (∑ a ∈ range q, cQ Y x z a) = 0 := by
      simpa [row] using he
    exact peel hp hcp s hsnd (cP Y x z) (cP_zero Y x z) _ (fun a _ => hCP a)
      (sum_mem (fun a _ => hCQ a)) hraw hi hi0
  · intro htQ htP i hi hi0
    have htnd : ¬q∣t := fun h => htQ (ht0.mp (Nat.eq_zero_of_dvd_of_lt h htlt))
    have hcq : q.Coprime (r^2) := ((Nat.coprime_primes hq hr).mpr hqr).pow_right 2
    rw [hs0.mpr htP] at he
    have hraw : row q t (cQ Y x z) + (∑ a ∈ range p, cP Y x z a) = 0 := by
      simpa [row,add_comm] using he
    exact peel hq hcq t htnd (cQ Y x z) (cQ_zero Y x z) _ (fun a _ => hCQ a)
      (sum_mem (fun a _ => hCP a)) hraw hi hi0

/-- Actual comparison receiver: compare both noncentral Q LOW tags when only
the Q TOP label changes. These are literal original arm buckets. -/
theorem actual_inactive_R_one_top_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hc : (centerCube Y).card=0)
    {x z : Sq 2 3 5} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) (hR : lowR x ≠ lowR z)
    (htP : topP x = topP z) (htQ : topQ x ≠ topQ z) :
    cQ Y x z 1 = cQ Y x z 2 := by
  have h := (actual_inactive_R_one_top (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hY hc hx hz hP hQ hR).2 htQ htP
  exact (h 1 (by decide) (by decide)).trans (h 2 (by decide) (by decide)).symm

end PaqBRC.Wave52TerraB219Inactive

namespace PaqBRC.Wave52TerraB219Inactive
open Finset SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-- Actual R phase in either transverse arm depends only on both retained R labels. -/
theorem actual_inactive_R_raw_phase_eq
    {x x' z z' y : Sq p q r}
    (hx : lowR x = lowR x') (hz : lowR z = lowR z') (hy : lowR y = 0) :
    ZMod.stdAddChar ((x.2.2-z.2.2)*y.2.2) =
      ZMod.stdAddChar ((x'.2.2-z'.2.2)*y.2.2) := by
  congr 1
  have hzero : (r : ZMod (r^2)) * r = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  rw [coordR_eq_cast x, coordR_eq_cast x', coordR_eq_cast z, coordR_eq_cast z',
    coordR_eq_cast y, hx, hz, hy]
  push_cast
  linear_combination
    ((topR y : ZMod (r^2)) *
      ((topR x : ZMod (r^2)) - topR z - topR x' + topR z')) * hzero

/-- Cross-comparison equality for the exact original arm-bin sums, not an
assertion about flatness within an arm or about the rest of either cube. -/
theorem actual_inactive_R_raw_coefficients_eq {Y : Finset (Sq p q r)}
    {x x' z z' : Sq p q r}
    (hx : lowR x = lowR x') (hz : lowR z = lowR z') :
    (∀ i, cP Y x z i = cP Y x' z' i) ∧
    (∀ j, cQ Y x z j = cQ Y x' z' j) := by
  constructor
  · intro i
    apply Finset.sum_congr rfl
    intro y hy
    exact actual_inactive_R_raw_phase_eq hx hz
      (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.2.1
  · intro j
    apply Finset.sum_congr rfl
    intro y hy
    exact actual_inactive_R_raw_phase_eq hx hz
      (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.2.1

/-- Literal nonempty P arm, lowR endpoints 1 and 2; both R TOP choices change. -/
theorem actual_inactive_R_raw_coefficients_235 :
    cP ({(1,0,15)} : Finset (Sq 2 3 5)) (0,0,1) (0,0,2) 1 =
      cP ({(1,0,15)} : Finset (Sq 2 3 5)) (0,0,6) (0,0,12) 1 :=
  (actual_inactive_R_raw_coefficients_eq (by decide) (by decide)).1 1


end PaqBRC.Wave52TerraB219Inactive

namespace PaqBRC.Wave52TerraB219Inactive
open Finset SquareBranches
open SquareBatch2B (proj ind)
open scoped BigOperators

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

private theorem flat_row {n : ℕ} [NeZero n] (hn : n.Prime)
    {s : ℕ} (hs : s < n) {F : ℕ → ℂ} {a : ℂ} (h0 : F 0 = 0)
    (hF : ∀ i < n, i ≠ 0 → F i = a) :
    row n s F = (if s = 0 then (n : ℂ)-1 else -1) * a := by
  classical
  have h₁ : row n s F = (∑ i ∈ range n, (ζ n ^ s)^i) * a - a := by
    unfold row
    rw [Finset.sum_mul]
    have ht (i : ℕ) (hi : i ∈ range n) :
        (ζ n ^ s)^i * F i + (if i=0 then a else 0) = (ζ n ^ s)^i * a := by
      by_cases h : i=0
      · simp [h,h0]
      · simp [h,hF i (mem_range.mp hi) h]
    have h := sum_congr rfl ht
    rw [sum_add_distrib, Finset.sum_ite_eq'] at h
    simp only [mem_range.mpr hn.pos, ite_true] at h
    linear_combination h
  rw [h₁]
  split_ifs with h
  · subst s
    simp
    ring
  · have hp : IsPrimitiveRoot (ζ n ^ s) n :=
      (CoarseChar.prim n).pow_of_coprime s
        ((hn.coprime_iff_not_dvd.mpr
          (fun hd => h (Nat.eq_zero_of_dvd_of_lt hd hs))).symm)
    rw [hp.geom_sum_eq_zero hn.one_lt]
    ring

private theorem actual_chart {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime)
    {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) :
    ∃ s < p, ∃ t < q,
      (s=0 ↔ topP x=topP z) ∧ (t=0 ↔ topQ x=topQ z) ∧
      proj X (armP Y) (ind {z}) x = (X.card : ℂ)⁻¹ * row p s (cP Y x z) ∧
      proj X (armQ Y) (ind {z}) x = (X.card : ℂ)⁻¹ * row q t (cQ Y x z) := by
  obtain ⟨s,hs,hs0,hsp⟩ := sub_cast_top (n:=p) (l:=lowP z) hp.pos
    (topP_lt hp.pos x) (topP_lt hp.pos z)
  obtain ⟨t,ht,ht0,htq⟩ := sub_cast_top (n:=q) (l:=lowQ z) hq.pos
    (topQ_lt hq.pos x) (topQ_lt hq.pos z)
  have pstep : x.1-z.1 = ((p*s : ℕ) : ZMod (p^2)) := by
    rw [coordP_eq_cast x,coordP_eq_cast z,hP]; exact hsp
  have qstep : x.2.1-z.2.1 = ((q*t : ℕ) : ZMod (q^2)) := by
    rw [coordQ_eq_cast x,coordQ_eq_cast z,hQ]; exact htq
  exact ⟨s,hs,t,ht,hs0,ht0,chartP hz hp pstep qstep,chartQ hz hq pstep qstep⟩

private theorem centerless_raw_cancel {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hC : (centerCube Y).card = 0)
    (hD : SquareBatch11C.ProjData11 p q r X Y) {x z : Sq p q r}
    (hx : x ∈ X) (hz : z ∈ X) (hR : lowR x ≠ lowR z)
    {A B : ℂ}
    (hA : proj X (armP Y) (ind {z}) x = (X.card : ℂ)⁻¹ * A)
    (hB : proj X (armQ Y) (ind {z}) x = (X.card : ℂ)⁻¹ * B) :
    A+B=0 := by
  have hR0 := hD.2.2.2.1 x hx z hz hR
  have hxz : x≠z := fun h => hR (congrArg lowR h)
  have hsum := SquareBatch11C.proj_arm_sum_of_centerless hs hY hC (ind {z}) hx
  have hi : ind {z} x = 0 := by simp [ind,hxz]
  rw [hR0,add_zero,hA,hB,←mul_add,hi] at hsum
  have hN : (X.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨x,hx⟩).ne'
  exact (mul_eq_zero.mp hsum).resolve_left (inv_ne_zero hN)

private theorem double_to_single_row {p q : ℕ} (hp : p.Prime) (_hq : q.Prime)
    (hpq : p≠q) {a b : ℂ} (h : a+b=0) (P Q : Prop) [Decidable P] [Decidable Q]
    (e : (if P then (p:ℂ)-1 else -1)*a + (if Q then (q:ℂ)-1 else -1)*b = 0) :
    (if P then (p:ℂ)-1 else -1)*a = -a := by
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpq0 : (p:ℂ)-(q:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq)
  by_cases hP : P
  · by_cases hQ : Q
    · simp [hP,hQ] at e ⊢
      have h0 : ((p:ℂ)-(q:ℂ))*a=0 := by linear_combination e - ((q:ℂ)-1)*h
      rw [(mul_eq_zero.mp h0).resolve_left hpq0]; ring
    · simp [hP,hQ] at e ⊢
      have h0 : (p:ℂ)*a=0 := by linear_combination e+h
      rw [(mul_eq_zero.mp h0).resolve_left hp0]; ring
  · simp [hP]

private theorem complementary_nonzero {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : ((p:ℂ)-1)*((q:ℂ)-1)-1 ≠ 0 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hop : 3 ≤ p ∨ 3 ≤ q := by omega
  have hp' : (2:ℤ) ≤ p := by exact_mod_cast hp2
  have hq' : (2:ℤ) ≤ q := by exact_mod_cast hq2
  have hz : (0:ℤ) < ((p:ℤ)-1)*((q:ℤ)-1)-1 := by
    rcases hop with h | h
    · have h' : (3:ℤ) ≤ p := by exact_mod_cast h
      have hn := mul_nonneg (show (0:ℤ) ≤ p-3 by omega) (show (0:ℤ) ≤ q-2 by omega)
      nlinarith
    · have h' : (3:ℤ) ≤ q := by exact_mod_cast h
      have hn := mul_nonneg (show (0:ℤ) ≤ p-2 by omega) (show (0:ℤ) ≤ q-3 by omega)
      nlinarith
  exact_mod_cast hz.ne'

/-- Exact inactive-R exterior equality for two actual original source rows. -/
theorem actual_inactive_R_selected_entries_eq {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hC : (centerCube Y).card=0)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x ≠ lowR u) (hRuv : lowR u = lowR v)
    (hpUV : topP u ≠ topP v) (hqUV : topQ u ≠ topQ v) :
    proj X (armP Y) (ind {u}) x = proj X (armP Y) (ind {v}) x := by
  classical
  let F := cP Y x u
  let G := cQ Y x u
  have hF0 : F 0=0 := cP_zero Y x u
  have hG0 : G 0=0 := cQ_zero Y x u
  have hRv : lowR x ≠ lowR v := hRuv ▸ hRu
  have hf := actual_inactive_R_raw_coefficients_eq (Y:=Y) (x:=x) (x':=x) rfl hRuv
  have hFv : cP Y x v = F := (funext hf.1).symm
  have hGv : cQ Y x v = G := (funext hf.2).symm
  obtain ⟨s,hslt,t,htlt,s0,t0,Pu,Qu⟩ := actual_chart hp hq hu hPu hQu
  obtain ⟨s',hslt',t',htlt',s0',t0',Pv,Qv⟩ := actual_chart hp hq hv hPv hQv
  rw [hFv] at Pv
  rw [hGv] at Qv
  have D := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr hqr hs hY
  have Eu : row p s F + row q t G=0 := centerless_raw_cancel hs hY hC D hx hu hRu Pu Qu
  have Ev : row p s' F + row q t' G=0 := centerless_raw_cancel hs hY hC D hx hv hRv Pv Qv
  have fullu := actual_inactive_R_separation hp hq hr hpq hpr hqr hs hY hC hx hu hPu hQu hRu
  have fullv := actual_inactive_R_separation hp hq hr hpq hpr hqr hs hY hC hx hv hPv hQv hRv
  have oneu := actual_inactive_R_one_top hp hq hr hpq hpr hqr hs hY hC hx hu hPu hQu hRu
  have onev := actual_inactive_R_one_top hp hq hr hpq hpr hqr hs hY hC hx hv hPv hQv hRv
  rw [hFv,hGv] at fullv onev
  let a := F 1
  let b := G 1
  have both (cu : ∀ i j, i<p → j<p → i≠0 → j≠0 → F i = F j)
      (cv : ∀ i j, i<q → j<q → i≠0 → j≠0 → G i = G j)
      (hab : s≠0 ∧ t≠0 ∨ s'≠0 ∧ t'≠0) :
      row p s F = row p s' F := by
    have au i hi h0 : F i = a := cu i 1 hi hp.one_lt h0 (by decide)
    have bu i hi h0 : G i = b := cv i 1 hi hq.one_lt h0 (by decide)
    rw [flat_row hp hslt hF0 au,flat_row hq htlt hG0 bu] at Eu
    rw [flat_row hp hslt' hF0 au,flat_row hq htlt' hG0 bu] at Ev
    have hh : a+b=0 := by
      rcases hab with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · simp [h1,h2] at Eu; linear_combination -Eu
      · simp [h1,h2] at Ev; linear_combination -Ev
    rw [flat_row hp hslt hF0 au,flat_row hp hslt' hF0 au,
      double_to_single_row hp hq hpq hh (s=0) (t=0) Eu,
      double_to_single_row hp hq hpq hh (s'=0) (t'=0) Ev]
  have none (af : ∀ i<p, i≠0 → F i = ∑ j ∈ range q,G j)
      (bg : ∀ i<q, i≠0 → G i = ∑ j ∈ range p,F j) :
      row p s F = row p s' F := by
    have au i hi h0 : F i = a := (af i hi h0).trans (af 1 hp.one_lt (by decide)).symm
    have bu i hi h0 : G i = b := (bg i hi h0).trans (bg 1 hq.one_lt (by decide)).symm
    have ha : a=((q:ℂ)-1)*b := by
      change F 1 = _
      rw [af 1 hp.one_lt (by decide)]
      simpa [row] using flat_row hq (s:=0) hq.pos hG0 bu
    have hb : b=((p:ℂ)-1)*a := by
      change G 1 = _
      rw [bg 1 hq.one_lt (by decide)]
      simpa [row] using flat_row hp (s:=0) hp.pos hF0 au
    have h0 : (((p:ℂ)-1)*((q:ℂ)-1)-1)*a=0 := by linear_combination -ha - ((q:ℂ)-1)*hb
    have az := (mul_eq_zero.mp h0).resolve_left (complementary_nonzero hp hq hpq)
    rw [flat_row hp hslt hF0 au,flat_row hp hslt' hF0 au,az,mul_zero,mul_zero]
  rw [Pu,Pv]
  congr 1
  by_cases hU : topP x≠topP u ∧ topQ x≠topQ u
  · obtain ⟨A,B⟩ := fullu hU.1 hU.2
    exact both A B (Or.inl ⟨fun e => hU.1 (s0.mp e),fun e => hU.2 (t0.mp e)⟩)
  by_cases hV : topP x≠topP v ∧ topQ x≠topQ v
  · obtain ⟨A,B⟩ := fullv hV.1 hV.2
    exact both A B (Or.inr ⟨fun e => hV.1 (s0'.mp e),fun e => hV.2 (t0'.mp e)⟩)
  by_cases hP : topP x=topP u
  · have hpv : topP x≠topP v := hP ▸ hpUV
    have hqv : topQ x=topQ v := not_ne_iff.mp (fun e => hV ⟨hpv,e⟩)
    have hqu : topQ x≠topQ u := hqv ▸ hqUV.symm
    exact none (onev.1 hpv hqv) (oneu.2 hqu hP)
  · have hqu : topQ x=topQ u := not_ne_iff.mp (fun e => hU ⟨hP,e⟩)
    have hqv : topQ x≠topQ v := hqu ▸ hqUV
    have hpv : topP x=topP v := not_ne_iff.mp (fun e => hV ⟨e,hqv⟩)
    exact none (oneu.1 hP hqu) (onev.2 hqv hpv)

end PaqBRC.Wave52TerraB219Inactive

/-! ## batch53M2 消费接线（namespace `PaqBRC.SquareBatch53B`） -/

namespace PaqBRC.SquareBatch53B

open Finset PaqBRC.SquareBranches
open PaqBRC.SquareBatch2B (proj ind)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-- 218 原接口（3B 形）核销：真消费附件 `residual218Supply_proved`。 -/
theorem residual218Supply53_3B : PaqBRC.SquareBatch3B.Residual218Supply :=
  Wave52TerraB218.residual218Supply_proved

/-- 218 原接口（2B 形）核销：真消费附件 `residual218Supply2B_proved`。 -/
theorem residual218Supply53_2B : PaqBRC.SquareBatch2B.Residual218Supply :=
  Wave52TerraB218.residual218Supply2B_proved

/-- 219 singleton 原 core 本体核销：真消费附件
`modal219SingletonCore11_proved`。 -/
theorem modal219SingletonCore11_53 :
    PaqBRC.SquareBatch11C.Modal219SingletonCore11 :=
  PaqBRC.Wave52TerraB219.modal219SingletonCore11_proved

/-- integrated routing 一级：core11 ⇒ core10（11C 缩减真调用）。 -/
theorem modal219SingletonCore10_53 :
    PaqBRC.SquareBatch10C.Modal219SingletonCore10 :=
  PaqBRC.SquareBatch11C.modal219SingletonCore10_of_core11
    modal219SingletonCore11_53

/-- integrated routing：core10 ⇒ core9（10C 缩减真调用）。 -/
theorem modal219SingletonCore9_53 :
    PaqBRC.SquareBatch9C.Modal219SingletonCore9 :=
  PaqBRC.SquareBatch10C.modal219SingletonCore9_of_core10
    modal219SingletonCore10_53

/-- integrated routing：core9 ⇒ core8（9C 缩减真调用）。 -/
theorem modal219SingletonCore8_53 :
    PaqBRC.SquareBatch8C.Modal219SingletonCore8 :=
  PaqBRC.SquareBatch9C.modal219SingletonCore8_of_core9
    modal219SingletonCore9_53

/-- integrated routing：core8 ⇒ core7（8C 缩减真调用）。 -/
theorem modal219SingletonCore7_53 :
    PaqBRC.SquareBatch7C.Modal219SingletonCore7 :=
  PaqBRC.SquareBatch8C.modal219SingletonCore7_of_core8
    modal219SingletonCore8_53

/-- integrated routing 终点一：6C 单点模态核心无条件核销。 -/
theorem modal219SingletonCore53 :
    PaqBRC.SquareBatch6C.Modal219SingletonCore :=
  PaqBRC.SquareBatch7C.modal219SingletonCore_of_core7
    modal219SingletonCore7_53

/-- integrated routing 终点二：5C 平面单点核心无条件核销
（6C `planar219SingletonCore_of_modal` 真调用）。 -/
theorem planar219SingletonCore53 :
    PaqBRC.SquareBatch5C.Planar219SingletonCore :=
  PaqBRC.SquareBatch6C.planar219SingletonCore_of_modal
    modal219SingletonCore53

/-- 219 活跃边原签名登记（附件 CubeEdges 真消费；仅 retained
comparison 改 d 轴、e 轴顶位相同的情形，换轴未核销）。 -/
theorem actual_active_low_step_armEntry_constant_53 {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hcenter : (centerCube Y).card = 0)
    (hproj : PaqBRC.SquareBatch11C.ProjData11 p q r X Y)
    {i d e : Fin 3} (hid : i ≠ d) (hie : i ≠ e) (hde : d ≠ e)
    {x x' z : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X) (hz : z ∈ X)
    (hcube : ∀ j, PaqBRC.Wave52TerraB219CubeEdges.lowAt x j =
      PaqBRC.Wave52TerraB219CubeEdges.lowAt x' j)
    (htop : PaqBRC.Wave52TerraB219CubeEdges.topAt x e =
      PaqBRC.Wave52TerraB219CubeEdges.topAt x' e)
    (hstep : PaqBRC.Wave52TerraB219CubeEdges.lowAt x d ≠
      PaqBRC.Wave52TerraB219CubeEdges.lowAt z d) :
    PaqBRC.Wave52TerraB219CubeEdges.armEntry X Y i x z =
      PaqBRC.Wave52TerraB219CubeEdges.armEntry X Y i x' z :=
  PaqBRC.Wave52TerraB219CubeEdges.actual_active_low_step_armEntry_constant
    hs hY hcenter hproj hid hie hde hx hx' hz hcube htop hstep

/-- inactive 同一轴（R 轴）raw 系数原签名登记（附件 Inactive
合并版真消费；P/Q 轴搬运未核销）。 -/
theorem actual_inactive_R_raw_coefficients_eq_53 {Y : Finset (Sq p q r)}
    {x x' z z' : Sq p q r}
    (hx : lowR x = lowR x') (hz : lowR z = lowR z') :
    (∀ i, PaqBRC.Wave52TerraB219Inactive.cP Y x z i =
      PaqBRC.Wave52TerraB219Inactive.cP Y x' z' i) ∧
    (∀ j, PaqBRC.Wave52TerraB219Inactive.cQ Y x z j =
      PaqBRC.Wave52TerraB219Inactive.cQ Y x' z' j) :=
  PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_raw_coefficients_eq hx hz

/-- inactive 同一轴（R 轴）selected entries 原签名登记
（附件 Inactive 合并版真消费）。 -/
theorem actual_inactive_R_selected_entries_eq_53 {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y) (hC : (centerCube Y).card = 0)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x ≠ lowR u) (hRuv : lowR u = lowR v)
    (hpUV : topP u ≠ topP v) (hqUV : topQ u ≠ topQ v) :
    proj X (armP Y) (ind {u}) x = proj X (armP Y) (ind {v}) x :=
  PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_selected_entries_eq
    hp hq hr hpq hpr hqr hs hY hC hx hu hv hPu hPv hQu hQv hRu hRuv hpUV hqUV

/-- 原模型真调用一：218 附件在 (2,3,5) 真调用 2B 消费端
`exactlyOne_residual218_conditional`（非 `decide` 绕过）。 -/
theorem example_residual_fold_or_div_235_53 {X Y L R : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hY : FullLowStar Y) (hPure : PureTopP X)
    (hL : L ⊆ centerCube Y) (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq 2 3 5), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (htop : topMoment R = 0) (hRne : R.Nonempty) :
    (PeriodP X ∧
      (IsSpectralPair (X.image quotP) ((lowSliceP Y 0).image resetP) ∧
        X.card = (X.image quotP).card * 2 ∧
        Y.card = 2 * (lowSliceP Y 0).card ∧
        (lowSliceP Y 0).card = (X.image quotP).card)) ∨
    (3 ^ 2 ∣ X.card ∧ 5 ^ 2 ∣ X.card) :=
  Wave52TerraB218.example_residual_fold_or_div_235
    hs hX hY hPure hL hR hdisj hunion hline hfree htop hRne

/-- 原模型真调用二：219 singleton 原 core 在原素数 (2,3,5) 的
真实例化（素数/相异前提由 `norm_num` 给出，core 本体为
附件证明项的真调用；其余原前提原样保留在类型中）。 -/
def singletonCore11At235 :=
  @modal219SingletonCore11_53 2 3 5 _ _ _
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- 原模型真调用三：219 活跃边在 (2,3,5) 的附件原模型。 -/
theorem actual_compare_235_53 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    {x x' z : Sq 2 3 5} (hx : x ∈ X) (hx' : x' ∈ X) (hz : z ∈ X)
    (hp : lowP x = lowP x') (hq : lowQ x = lowQ x') (hr : lowR x = lowR x')
    (htop : topR x = topR x') (hstep : lowQ x ≠ lowQ z) :
    proj X (armP Y) (ind {z}) x = proj X (armP Y) (ind {z}) x' :=
  PaqBRC.Wave52TerraB219CubeEdges.actual_compare_235
    hs hY hcenter hx hx' hz hp hq hr htop hstep

/-- 本批核销打包：218 两原接口 + 219 singleton core 本体 +
routing 两终点。顶层仍依赖其余供给，不标过 Lean。 -/
theorem batch53M2_package :
    PaqBRC.SquareBatch3B.Residual218Supply ∧
    PaqBRC.SquareBatch2B.Residual218Supply ∧
    PaqBRC.SquareBatch11C.Modal219SingletonCore11 ∧
    PaqBRC.SquareBatch6C.Modal219SingletonCore ∧
    PaqBRC.SquareBatch5C.Planar219SingletonCore :=
  ⟨residual218Supply53_3B, residual218Supply53_2B,
   modal219SingletonCore11_53, modal219SingletonCore53,
   planar219SingletonCore53⟩

#check @residual218Supply53_3B
#check @residual218Supply53_2B
#check @modal219SingletonCore11_53
#check @modal219SingletonCore53
#check @planar219SingletonCore53
#check @actual_active_low_step_armEntry_constant_53
#check @actual_inactive_R_raw_coefficients_eq_53
#check @actual_inactive_R_selected_entries_eq_53
#check @example_residual_fold_or_div_235_53
#check @singletonCore11At235
#check @batch53M2_package

#print axioms residual218Supply53_3B
#print axioms residual218Supply53_2B
#print axioms modal219SingletonCore11_53
#print axioms modal219SingletonCore10_53
#print axioms modal219SingletonCore53
#print axioms planar219SingletonCore53
#print axioms actual_active_low_step_armEntry_constant_53
#print axioms actual_inactive_R_raw_coefficients_eq_53
#print axioms actual_inactive_R_selected_entries_eq_53
#print axioms example_residual_fold_or_div_235_53
#print axioms singletonCore11At235
#print axioms actual_compare_235_53
#print axioms batch53M2_package

end PaqBRC.SquareBatch53B
