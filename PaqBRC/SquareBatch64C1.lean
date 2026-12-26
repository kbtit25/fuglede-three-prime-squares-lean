module

public import PaqBRC.SquareBatch63B3

@[expose] public section

/-!
# 三平方 batch64 项 64C1：note-220 §§1–3,5 比较点供给与接收器

派单 batch64 C1/C2 节 220 部分，基线 batch63 `0a85a77`。
63B3 机制（annihilation/graph/shear/binary 计数）已证不重做；
本文件补其登记的谱输入侧有限核心，不假设 selected equality
`C > 0`，不假设中心入口为零，无新 supply Prop。

真证内容（逐节）：
1. **§1 generic hole 比较点供给**：残余循环投影孔洞
   （218 §3 / 214 分组，`SquareBatch5C.CyclicHole`）的
   `ZMod k` 形二分——孔洞 `(i,t)` 必有纯 E、纯 F 比较标签，
   且或有混合比较标签，或例外（`k = 2` 且两涉组皆单点）；
   例外孔洞在横向轴 `≥ 3` 时至多一个 exact H 标签。
   混合孔洞 + 残余循环模型 ⇒ 三个真实比较点
   `zP zR zM ∈ R ⊆ Y`，喂 5C `regularGrid220_of_comparators`
   得正则网格。220 constancy：每立方 `< D` ⇒ 每格
   `min_d W_d = 0`（pointwise），与差加性+纯矩行列和
   合成每层恒定（62B3 接收器，不用 median/不交支撑）。
2. **§2 Y_D vs Y_E comparer 接收器**：`F` 个 `E` 阶根之和
   `E ∤ F` 时非零（相对素数分离）；故被 annihilation 的
   已用顶层矩不能是这种根和——Ftop 差为零支排除；
   相位相等 ⇒ 图恒定（63B3）合成 graph 接收器。
3. **§3 product/shear/bundle 上层表比较与无比较质量计数**：
   上层 matching 表差加性 ⇒ 表全同 ⇒ bundle 对齐唯一；
   无比较支的 palette 不交计数 `(E-1)·a ≤ E·F` 型有限界
   与质量预算矛盾算术。
4. **§5 binary mod-2 incidence（scoped residue place）**：
   特征 2 域上原始 `D` 阶根（`D` 奇）DFT 反演：
   非零模全零 ⇒ 计数在该域全等 ⇒ 计数两两同余 mod 2
   ⇒ 63B3 图铺砌。把复零点约化到素理想上方
   （Galois 覆盖 + 整数环约化）仍是残余，见文末；
   本节假设的正是约化后的模消失，不打包结论。

精确残余见文末登记，不冒充五核心闭合。
-/

namespace PaqBRC.SquareBatch64C1

open Finset PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. note-220 §1：generic hole 比较点供给 -/

/-- 残余投影孔洞的 `ZMod k` 形：`γ t + 1 = α i`
（214 分组、218 §3 matched missing block）。 -/
def HoleZ {k m n : ℕ} (α : Fin m → ZMod k) (γ : Fin n → ZMod k)
    (i : Fin m) (t : Fin n) : Prop :=
  γ t + 1 = α i

/-- 与 5C `CyclicHole`（`Fin k` 标签形）等价。 -/
theorem holeZ_iff_cyclicHole {k m n : ℕ} (hk : 2 ≤ k)
    {α : Fin m → Fin k} {γ : Fin n → Fin k} {i : Fin m} {t : Fin n} :
    HoleZ (fun i => ((α i).val : ZMod k))
        (fun t => ((γ t).val : ZMod k)) i t ↔
      SquareBatch5C.CyclicHole α γ i t := by
  unfold HoleZ SquareBatch5C.CyclicHole
  have hα := (α i).isLt
  have hγ := (γ t).isLt
  constructor
  · intro h
    have h2 : (((γ t).val + 1 : ℕ) : ZMod k) =
        ((α i).val : ZMod k) := by
      push_cast
      push_cast at h
      exact h
    rw [ZMod.natCast_eq_natCast_iff] at h2
    unfold Nat.ModEq at h2
    rw [Nat.mod_eq_of_lt hα] at h2
    by_cases hlt : (γ t).val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at h2
      omega
    · have : (γ t).val + 1 = k := by omega
      rw [this, Nat.mod_self] at h2
      omega
  · intro h
    have h2 : (((γ t).val + 1 : ℕ) : ZMod k) =
        ((α i).val : ZMod k) := by
      rw [ZMod.natCast_eq_natCast_iff]
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt hα]
      rcases h with h | ⟨h1, h2⟩
      · rw [Nat.mod_eq_of_lt (by omega : (γ t).val + 1 < k)]
        omega
      · rw [h2, Nat.mod_self]
        omega
    push_cast at h2
    push_cast
    exact h2

private theorem one_ne_zero_zmod {k : ℕ} (hk : 2 ≤ k) :
    (1 : ZMod k) ≠ 0 := by
  intro h
  have h2 := congrArg ZMod.val h
  have hval : (1 : ZMod k).val = 1 := by
    rw [show (1 : ZMod k) = ((1 : ℕ) : ZMod k) by norm_cast,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  simp only [ZMod.val_zero] at h2
  omega

/-- **纯比较标签**（220 §1 / 218 §3）：孔洞 `(i,t)` 有
纯 E 标签 `i' ≠ i` 使 `(i',t)` 非孔洞（固定 F 坐标、
E 取非匹配组），镜像纯 F。 -/
theorem exists_pure_left_of_holeZ {k m n : ℕ} (hk : 2 ≤ k)
    {α : Fin m → ZMod k} {γ : Fin n → ZMod k}
    (hα : Function.Surjective α) {i : Fin m} {t : Fin n}
    (hhole : HoleZ α γ i t) :
    ∃ i', i' ≠ i ∧ ¬ HoleZ α γ i' t := by
  obtain ⟨i', hi'⟩ := hα (α i + 1)
  refine ⟨i', ?_, ?_⟩
  · intro hEq
    rw [hEq] at hi'
    have h1 : (1 : ZMod k) = 0 := by
      have := hi'
      linear_combination -this
    exact one_ne_zero_zmod hk h1
  · intro hhole'
    unfold HoleZ at hhole hhole'
    rw [hi'] at hhole'
    have h1 : (1 : ZMod k) = 0 := by
      linear_combination hhole - hhole'
    exact one_ne_zero_zmod hk h1

theorem exists_pure_right_of_holeZ {k m n : ℕ} (hk : 2 ≤ k)
    {α : Fin m → ZMod k} {γ : Fin n → ZMod k}
    (hγ : Function.Surjective γ) {i : Fin m} {t : Fin n}
    (hhole : HoleZ α γ i t) :
    ∃ t', t' ≠ t ∧ ¬ HoleZ α γ i t' := by
  obtain ⟨t', ht'⟩ := hγ (γ t + 1)
  refine ⟨t', ?_, ?_⟩
  · intro hEq
    rw [hEq] at ht'
    have h1 : (1 : ZMod k) = 0 := by
      linear_combination -ht'
    exact one_ne_zero_zmod hk h1
  · intro hhole'
    unfold HoleZ at hhole hhole'
    rw [ht'] at hhole'
    have h1 : (1 : ZMod k) = 0 := by
      linear_combination hhole' - hhole
    exact one_ne_zero_zmod hk h1

/-- **generic / exceptional 二分**（220 §1 本体有限核心）：
孔洞或有混合比较标签 `(i',t')`（两坐标皆异、非孔洞），
或例外：`k = 2` 且两涉组（`α`-组 of `i`、`γ`-组 of `t`）
皆单点。`k ≥ 3` 时取两不同非偏好组即得混合；
`k = 2` 时一涉组非单点则换该标签配另一组得混合。 -/
theorem mixed_or_exceptional_of_holeZ {k m n : ℕ} (hk : 2 ≤ k)
    {α : Fin m → ZMod k} {γ : Fin n → ZMod k}
    (hα : Function.Surjective α) (hγ : Function.Surjective γ)
    {i : Fin m} {t : Fin n} (hhole : HoleZ α γ i t) :
    (∃ i' t', i' ≠ i ∧ t' ≠ t ∧ ¬ HoleZ α γ i' t') ∨
      (k = 2 ∧ (∀ i', α i' = α i → i' = i) ∧
        ∀ t', γ t' = γ t → t' = t) := by
  by_cases hex : ∃ i' t', i' ≠ i ∧ t' ≠ t ∧ ¬ HoleZ α γ i' t'
  · exact Or.inl hex
  · right
    push_neg at hex
    -- hex : ∀ i' t', i' ≠ i → t' ≠ t → HoleZ α γ i' t'
    have hk2 : k = 2 := by
      by_contra hkne
      have hk3 : 3 ≤ k := by omega
      obtain ⟨i', hi'⟩ := hα (α i + 1)
      obtain ⟨t', ht'⟩ := hγ (γ t + 2)
      have hi'ne : i' ≠ i := by
        intro hEq
        rw [hEq] at hi'
        have h1 : (1 : ZMod k) = 0 := by linear_combination -hi'
        exact one_ne_zero_zmod hk h1
      have ht'ne : t' ≠ t := by
        intro hEq
        rw [hEq] at ht'
        have h2 : (2 : ZMod k) = 0 := by linear_combination -ht'
        have hv := congrArg ZMod.val h2
        simp only [ZMod.val_zero] at hv
        have hval : (2 : ZMod k).val = 2 := by
          rw [show (2 : ZMod k) = ((2 : ℕ) : ZMod k) by norm_cast,
            ZMod.val_natCast, Nat.mod_eq_of_lt hk3]
        omega
      have hhole' := hex i' t' hi'ne ht'ne
      unfold HoleZ at hhole hhole'
      rw [hi', ht'] at hhole'
      have h1 : (1 : ZMod k) = 0 := by
        linear_combination hhole' - hhole
      exact one_ne_zero_zmod hk h1
    refine ⟨hk2, ?_, ?_⟩
    · intro i' hi'α
      by_contra hi'ne
      obtain ⟨t', ht'⟩ := hγ (γ t + 1)
      have ht'ne : t' ≠ t := by
        intro hEq
        rw [hEq] at ht'
        have h1 : (1 : ZMod k) = 0 := by linear_combination -ht'
        exact one_ne_zero_zmod hk h1
      have hhole' := hex i' t' hi'ne ht'ne
      unfold HoleZ at hhole hhole'
      rw [ht', hi'α] at hhole'
      have h1 : (1 : ZMod k) = 0 := by
        linear_combination hhole' - hhole
      exact one_ne_zero_zmod hk h1
    · intro t' ht'γ
      by_contra ht'ne
      obtain ⟨i', hi'⟩ := hα (α i + 1)
      have hi'ne : i' ≠ i := by
        intro hEq
        rw [hEq] at hi'
        have h1 : (1 : ZMod k) = 0 := by linear_combination -hi'
        exact one_ne_zero_zmod hk h1
      have hhole' := hex i' t' hi'ne ht'ne
      unfold HoleZ at hhole hhole'
      rw [hi', ht'γ] at hhole'
      have h1 : (1 : ZMod k) = 0 := by
        linear_combination hhole - hhole'
      exact one_ne_zero_zmod hk h1

/-- **例外孔洞唯一性**（220 §1）：`k = 2`、横向 E 轴
`m ≥ 3`（奇横向素数）时，两个例外孔洞的 exact H 标签
相同——两不同 `α` 值的组皆单点与 `m ≥ 3` 矛盾。
故全例外时两不同非中心 D-low 行给纯 `D²`（下条）。 -/
theorem exceptional_hole_unique {m n : ℕ} (hm : 3 ≤ m)
    {α : Fin m → ZMod 2} {γ : Fin n → ZMod 2}
    {i i' : Fin m} {t t' : Fin n}
    (h1 : HoleZ α γ i t) (h2 : HoleZ α γ i' t')
    (hs1 : ∀ j, α j = α i → j = i)
    (hs1' : ∀ j, α j = α i' → j = i')
    (ht1 : ∀ s, γ s = γ t → s = t) :
    i = i' ∧ t = t' := by
  by_cases hαeq : α i = α i'
  · have hii : i = i' := (hs1 i' hαeq.symm).symm
    refine ⟨hii, ?_⟩
    unfold HoleZ at h1 h2
    have hγeq : γ t' = γ t := by
      have h3 : γ t' + 1 = γ t + 1 := by rw [h2, ← hαeq, ← h1]
      exact add_right_cancel h3
    exact (ht1 t' hγeq).symm
  · exfalso
    obtain ⟨j, hji, hji'⟩ := SquareBatch5C.exists_ne_ne_of_three_le hm i i'
    have hcases : α j = α i ∨ α j = α i' := by
      have hgen : ∀ a b c : ZMod 2, b ≠ c → a = b ∨ a = c := by
        decide
      exact hgen _ _ _ hαeq
    rcases hcases with h | h
    · exact hji (hs1 j h)
    · exact hji' (hs1' j h)

/-- **例外支纯 `D²`**（220 §1，q 轴形）：例外标签唯一后
两不同非中心 D-low 的 Y_D 行同 exact H 标签 ⇒
`q² ∣ N`（5C 纯满比较整除，残余纯顶 q 由 `PureTopQ` 供）。 -/
theorem sq_dvd_of_exceptional_rows (hq : q.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPure : PureTopQ Y) {y z : Sq p q r} (hy : y ∈ Y) (hz : z ∈ Y)
    (h1 : y.1 = z.1) (h2 : y.2.2 = z.2.2)
    (hlow : lowQ y ≠ lowQ z) : q ^ 2 ∣ X.card :=
  SquareBatch5C.sq_dvd_card_of_pureTopQ_fullQ hq hs hPure hy hz h1 h2 hlow

/-- **混合孔洞 ⇒ 三真实比较点**（220 §1 供给本体）：
残余循环模型 `R`（214 区间形）中孔洞 `(i,t)` 有混合
比较标签 ⇒ `R` 中有纯 p / 纯 r / 混合三比较点，
低位皆中心、顶位关系如 `regularGrid220_of_comparators` 所需。 -/
theorem comparators_of_generic_hole (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {R : Finset (Sq p q r)} {k : ℕ} (hk : 2 ≤ k)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hγ : Function.Surjective γ)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      SquareBatch2A.mkTop (p := p) (q := q) (r := r) 0 0 0
          i.val j.val t.val ∈ R ↔
        SquareBatch2A.InCyclicInterval (α i) (β j) (γ t))
    (hRlow : ∀ z ∈ R, lowP z = 0 ∧ lowQ z = 0 ∧ lowR z = 0)
    {i : Fin p} {t : Fin r}
    (hhole : SquareBatch5C.CyclicHole α γ i t)
    (hmixed : ∃ i' t', i' ≠ i ∧ t' ≠ t ∧
      ¬ SquareBatch5C.CyclicHole α γ i' t') :
    ∃ zP zR zM : Sq p q r, zP ∈ R ∧ zR ∈ R ∧ zM ∈ R ∧
      lowP zP = 0 ∧ lowQ zP = 0 ∧ lowR zP = 0 ∧
      lowP zR = 0 ∧ lowQ zR = 0 ∧ lowR zR = 0 ∧
      lowP zM = 0 ∧ lowQ zM = 0 ∧ lowR zM = 0 ∧
      topP zP ≠ i.val ∧ topR zP = t.val ∧
      topP zR = i.val ∧ topR zR ≠ t.val ∧
      topP zM ≠ i.val ∧ topR zM ≠ t.val := by
  obtain ⟨iP, hiP, hnotP⟩ :=
    SquareBatch5C.exists_not_hole_left hk hα hhole
  obtain ⟨tR, htR, hnotR⟩ :=
    SquareBatch5C.exists_not_hole_right hk hγ hhole
  obtain ⟨iM, tM, hiM, htM, hnotM⟩ := hmixed
  obtain ⟨zP, hzP, hzPP, hzPR⟩ :=
    (SquareBatch5C.exists_mem_R_iff_not_hole hp hq hr hk hβ hmem
      hRlow iP t).mpr hnotP
  obtain ⟨zR, hzR, hzRP, hzRR⟩ :=
    (SquareBatch5C.exists_mem_R_iff_not_hole hp hq hr hk hβ hmem
      hRlow i tR).mpr hnotR
  obtain ⟨zM, hzM, hzMP, hzMR⟩ :=
    (SquareBatch5C.exists_mem_R_iff_not_hole hp hq hr hk hβ hmem
      hRlow iM tM).mpr hnotM
  obtain ⟨hzP1, hzP2, hzP3⟩ := hRlow zP hzP
  obtain ⟨hzR1, hzR2, hzR3⟩ := hRlow zR hzR
  obtain ⟨hzM1, hzM2, hzM3⟩ := hRlow zM hzM
  exact ⟨zP, zR, zM, hzP, hzR, hzM, hzP1, hzP2, hzP3,
    hzR1, hzR2, hzR3, hzM1, hzM2, hzM3,
    by rw [hzPP]; exact fun h => hiP (Fin.ext h), hzPR,
    hzRP, by rw [hzRR]; exact fun h => htR (Fin.ext h),
    by rw [hzMP]; exact fun h => hiM (Fin.ext h),
    by rw [hzMR]; exact fun h => htM (Fin.ext h)⟩

/-- **generic hole ⇒ 正则网格**（220 §1 喂入）：上条比较点
+ 每立方 `< q`（`K < D`）+ 纯顶 q ⇒ `RegularGrid220`
（5C 比较点版；constancy 本体在该定理内由
mixed 加性 + 两纯矩 + pointwise `min_d W_d = 0` 完成，
不用 median/不交支撑假设）。 -/
theorem regularGrid220_of_generic_hole (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y R : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPureQY : PureTopQ Y) (hXne : X.Nonempty) (hRY : R ⊆ Y)
    {k : ℕ} (hk : 2 ≤ k)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hγ : Function.Surjective γ)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      SquareBatch2A.mkTop (p := p) (q := q) (r := r) 0 0 0
          i.val j.val t.val ∈ R ↔
        SquareBatch2A.InCyclicInterval (α i) (β j) (γ t))
    (hRlow : ∀ z ∈ R, lowP z = 0 ∧ lowQ z = 0 ∧ lowR z = 0)
    {y : Sq p q r} (hy : y ∈ Y)
    (hyP : lowP y = 0) (hyQ : lowQ y ≠ 0) (hyR : lowR y = 0)
    {i : Fin p} {t : Fin r}
    (hyTopP : topP y = i.val) (hyTopR : topR y = t.val)
    (hhole : SquareBatch5C.CyclicHole α γ i t)
    (hmixed : ∃ i' t', i' ≠ i ∧ t' ≠ t ∧
      ¬ SquareBatch5C.CyclicHole α γ i' t')
    (hcube : ∀ a b c, (cube X a b c).card < q) :
    SquareBatch4C.RegularGrid220 p q r X := by
  obtain ⟨zP, zR, zM, hzP, hzR, hzM, hzP1, hzP2, hzP3,
    hzR1, hzR2, hzR3, hzM1, hzM2, hzM3, hPP, hPR, hRP, hRR,
    hMP, hMR⟩ := comparators_of_generic_hole hp hq hr hk hα hβ hγ
      hmem hRlow hhole hmixed
  exact SquareBatch5C.regularGrid220_of_comparators hp hq hr hpq hpr
    hqr hs hPureQY hXne hy (hRY hzP) (hRY hzR) (hRY hzM)
    hyP hyQ hyR hzP1 hzP2 hzP3 hzR1 hzR2 hzR3 hzM1 hzM2 hzM3
    (by rw [hyTopP]; exact Ne.symm hPP)
    (by rw [hyTopR, hPR])
    (by rw [hyTopR]; exact Ne.symm hRR)
    (by rw [hyTopP, hRP])
    (by rw [hyTopP]; exact Ne.symm hMP)
    (by rw [hyTopR]; exact Ne.symm hMR)
    hcube

/-! ### 220 constancy：每立方 `< D` ⇒ pointwise `min_d W_d = 0` -/

/-- 每立方 `< q` 点 ⇒ 每格有空顶层 `W_j = 0`
（pointwise min 为零的见证形，含空格）。 -/
theorem exists_tableW_eq_zero_of_cube_lt {X : Finset (Sq p q r)}
    {a b c : ℕ} (hcube : (cube X a b c).card < q) :
    ∃ j : Fin q, SquareBatch5C.tableW X b j.val a c = 0 := by
  by_contra hcon
  push_neg at hcon
  have hpos : ∀ j ∈ range q, (1 : ℤ) ≤
      SquareBatch5C.tableW X b j a c := by
    intro j hj
    have hne : SquareBatch5C.tableW X b j a c ≠ 0 :=
      hcon ⟨j, mem_range.mp hj⟩
    have hnn : (0 : ℤ) ≤ SquareBatch5C.tableW X b j a c := by
      unfold SquareBatch5C.tableW
      exact Int.natCast_nonneg _
    omega
  have hsum := SquareBatch5C.cube_card_eq_sum_tableW
    (NeZero.pos q) X a b c
  have hge : (q : ℤ) ≤ ∑ j ∈ range q,
      SquareBatch5C.tableW X b j a c := by
    calc (q : ℤ) = ∑ _j ∈ range q, (1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum hpos
  omega

/-- **`min_d W_d(e,f) = 0` 字面形**：每立方 `< q` ⇒
顶层表值集的最小值恰 0。 -/
theorem min_tableW_eq_zero_of_cube_lt {X : Finset (Sq p q r)}
    {a b c : ℕ} (hcube : (cube X a b c).card < q) :
    (univ.image fun j : Fin q =>
      SquareBatch5C.tableW X b j.val a c).min'
        (by
          obtain ⟨j0⟩ : Nonempty (Fin q) := ⟨⟨0, NeZero.pos q⟩⟩
          exact ⟨_, mem_image.mpr ⟨j0, mem_univ j0, rfl⟩⟩) = 0 := by
  obtain ⟨j, hj⟩ := exists_tableW_eq_zero_of_cube_lt hcube
  apply le_antisymm
  · apply min'_le
    rw [← hj]
    exact mem_image.mpr ⟨j, mem_univ j, rfl⟩
  · apply le_min'
    intro w hw
    obtain ⟨j', -, rfl⟩ := mem_image.mp hw
    unfold SquareBatch5C.tableW
    exact Int.natCast_nonneg _

/-- **220 constancy 合成**：差加性（mixed）+ 纯矩行/列和
+ 每立方 `< q`（pointwise min 零）⇒ 每顶层表整网格恒定
（62B3 `grid_const_of_additive_pure_hole` 消费；
不假设层间不交、不使用 median）。 -/
theorem tableW_const_of_additive_pure_cube_lt {X : Finset (Sq p q r)}
    {b : ℕ}
    (hcube : ∀ a < p, ∀ c < r, (cube X a b c).card < q)
    (hadd : ∀ j j' : Fin q, ∃ u : Fin p → ℤ, ∃ v : Fin r → ℤ,
      ∀ (a : Fin p) (c : Fin r), SquareBatch5C.tableW X b j.val a.val c.val -
          SquareBatch5C.tableW X b j'.val a.val c.val = u a + v c)
    (hrow : ∀ j j' : Fin q, ∀ c c' : Fin r,
      (∑ a : Fin p, (SquareBatch5C.tableW X b j.val a.val c.val -
          SquareBatch5C.tableW X b j'.val a.val c.val)) =
        ∑ a : Fin p, (SquareBatch5C.tableW X b j.val a.val c'.val -
          SquareBatch5C.tableW X b j'.val a.val c'.val))
    (hcol : ∀ j j' : Fin q, ∀ a a' : Fin p,
      (∑ c : Fin r, (SquareBatch5C.tableW X b j.val a.val c.val -
          SquareBatch5C.tableW X b j'.val a.val c.val)) =
        ∑ c : Fin r, (SquareBatch5C.tableW X b j.val a'.val c.val -
          SquareBatch5C.tableW X b j'.val a'.val c.val)) :
    ∀ (j : Fin q) (a a' : Fin p) (c c' : Fin r),
      SquareBatch5C.tableW X b j.val a.val c.val =
        SquareBatch5C.tableW X b j.val a'.val c'.val := by
  intro j a a' c c'
  exact SquareBatch62B3.grid_const_of_additive_pure_hole
    (W := fun j a c => SquareBatch5C.tableW X b j.val a.val c.val)
    (fun j a c => by
      unfold SquareBatch5C.tableW
      exact Int.natCast_nonneg _)
    hadd hrow hcol
    (fun a c => exists_tableW_eq_zero_of_cube_lt
      (hcube a.val a.isLt c.val c.isLt)) j a c a' c'

/-! ## 2. note-220 §2：Y_D vs Y_E comparer / graph 接收器 -/

/-- **`F` 个 `E` 阶根之和非零**（220 §2：Ftop 差为零时
每 F-low 一原始 E 根、和不能消失，因 `E ∤ F`）：
计数向量经相对素数分离全等 ⇒ `E ∣ F`，矛盾。 -/
theorem sum_prime_roots_ne_zero {E F : ℕ} [NeZero E] (hE : E.Prime)
    (hF : ¬ E ∣ F) {g : Fin F → Fin E} :
    (∑ f : Fin F, (ZMod.stdAddChar (1 : ZMod E)) ^ (g f).val) ≠ 0 := by
  classical
  intro hz
  haveI : NeZero E := ⟨hE.pos.ne'⟩
  set C : ℕ → ℂ := fun a =>
    ((univ.filter fun f : Fin F => (g f).val = a).card : ℂ) with hC
  have hz' : ∑ a ∈ range E,
      (ZMod.stdAddChar (1 : ZMod E) ^ 1) ^ a * C a = 0 := by
    have hgroup : ∑ a ∈ range E,
        ∑ f ∈ univ.filter (fun f : Fin F => (g f).val = a),
          (ZMod.stdAddChar (1 : ZMod E)) ^ (g f).val =
        ∑ f : Fin F, (ZMod.stdAddChar (1 : ZMod E)) ^ (g f).val :=
      sum_fiberwise_of_maps_to
        (fun f _ => mem_range.mpr (g f).isLt)
        (fun f => (ZMod.stdAddChar (1 : ZMod E)) ^ (g f).val)
    rw [hz] at hgroup
    rw [← hgroup]
    apply sum_congr rfl
    intro a _
    rw [pow_one, hC]
    simp only []
    rw [Finset.sum_congr rfl (g := fun _ : Fin F =>
      (ZMod.stdAddChar (1 : ZMod E)) ^ a)
      (fun f hf => by rw [(mem_filter.mp hf).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hCeq : ∀ a < E, C a = C 0 := fun a ha =>
    coeff_eq_of_prime_sum hE (Nat.coprime_one_right E) C
      (fun i _ => IntermediateField.natCast_mem _ _) 1
      (fun h => by
        have h1 := Nat.le_of_dvd one_pos h
        have h2 := hE.two_le
        omega) hz' ha hE.pos
  have hcount : ∀ a < E,
      (univ.filter fun f : Fin F => (g f).val = a).card =
        (univ.filter fun f : Fin F => (g f).val = 0).card := by
    intro a ha
    have h := hCeq a ha
    rw [hC] at h
    simp only [] at h
    exact_mod_cast h
  have hsum : F = E *
      (univ.filter fun f : Fin F => (g f).val = 0).card := by
    have h1 : (univ : Finset (Fin F)).card =
        ∑ a ∈ range E,
          (univ.filter fun f : Fin F => (g f).val = a).card :=
      card_eq_sum_card_fiberwise
        (fun f _ => mem_range.mpr (g f).isLt)
    rw [card_univ, Fintype.card_fin] at h1
    calc F = ∑ a ∈ range E,
            (univ.filter fun f : Fin F => (g f).val = a).card := h1
      _ = ∑ _a ∈ range E,
            (univ.filter fun f : Fin F => (g f).val = 0).card :=
          sum_congr rfl (fun a ha => hcount a (mem_range.mp ha))
      _ = E * (univ.filter fun f : Fin F => (g f).val = 0).card := by
          rw [Finset.sum_const, card_range, smul_eq_mul]
  exact hF ⟨_, hsum⟩

/-- **annihilation × 根和排除**（220 §2 comparer 本体形）：
原始 D 关系 + 缺失顶层 ⇒ 已用顶层矩为零（63B3）；
若该矩是 `F` 个原始 E 根之和且 `E ∤ F`，矛盾——
故 comparer 的 Ftop 差不能为零（两 F-low 皆中心支排除），
相对 F 分离随后给相位相等（下条 graph 接收器）。 -/
theorem comparer_absurd_of_annihilated_root_sum {D E F : ℕ}
    [NeZero D] [NeZero E] (hD : D.Prime) (hE : E.Prime) (hDE : D ≠ E)
    (hF : ¬ E ∣ F) {M : ℕ → ℂ}
    (hM : ∀ j < D, M j ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod E)} : Set ℂ))
    {s : ℕ} (hs : ¬ D ∣ s)
    (hz : ∑ j ∈ range D,
      (ZMod.stdAddChar (1 : ZMod D) ^ s) ^ j * M j = 0)
    {j₀ j : ℕ} (hj₀ : j₀ < D) (hmiss : M j₀ = 0) (hj : j < D)
    {g : Fin F → Fin E}
    (hroot : M j = ∑ f : Fin F,
      (ZMod.stdAddChar (1 : ZMod E)) ^ (g f).val) : False := by
  have hzero := SquareBatch63B3.eq_zero_of_prime_moment_eq_zero_of_missing
    (q := D) (H := E) hD ((Nat.coprime_primes hD hE).mpr hDE)
    hM hs hz hj₀ hmiss j hj
  rw [hroot] at hzero
  exact sum_prime_roots_ne_zero hE hF hzero

/-- **graph 接收器**（220 §2 `g_z(e)` 只依赖 `e`）：
相对 F 分离给出的横向相位相等 ⇒ 存在一元图
（63B3 `graph_const_of_phase_eq` 的 comparer 形）。 -/
theorem graph_const_of_comparer_phase {E : ℕ} [NeZero E]
    {A B : Type*} [Nonempty B] {g : A → B → ℕ}
    (hg : ∀ a b, g a b < E)
    (hphase : ∀ a b b',
      (ZMod.stdAddChar (1 : ZMod E)) ^ g a b =
        (ZMod.stdAddChar (1 : ZMod E)) ^ g a b') :
    ∃ g₀ : A → ℕ, ∀ a b, g a b = g₀ a :=
  SquareBatch63B3.graph_const_of_phase_eq (p := E) hg hphase

/-! ## 3. note-220 §3：上层表比较与无比较质量计数 -/

/-- **上层 matching 表比较**（220 §3 Y_E vs Y_F 异 Dtop：
mixed moment 恒等 ⇒ 差加性 ⇒ 表全同，4C 消费；
等基数由 matching 行列界内含）。 -/
theorem upper_table_eq_of_additive_diff {E F : ℕ}
    (hE : E.Prime) (hF : F.Prime) (hEF : E ≠ F)
    {A B : Fin E → Fin F → ℤ}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hArow : ∀ i, ∑ j, A i j ≤ 1) (hAcol : ∀ j, ∑ i, A i j ≤ 1)
    (hBrow : ∀ i, ∑ j, B i j ≤ 1) (hBcol : ∀ j, ∑ i, B i j ≤ 1)
    (hadd : ∃ α : Fin E → ℤ, ∃ β : Fin F → ℤ,
      ∀ i j, B i j - A i j = α i + β j) :
    A = B :=
  SquareBatch4C.eq_of_matching_additive_diff hE hF hEF hA hB
    hArow hAcol hBrow hBcol hadd

/-- **palette 不交计数**（220 §3 无比较支：不同低标签的
exact H palette 两两不交 ⇒ 总量界）。 -/
theorem card_le_of_pairwise_disjoint {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α]
    {S : ι → Finset α} {a : ℕ}
    (hcard : ∀ i, (S i).card = a)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) :
    Fintype.card ι * a ≤ Fintype.card α := by
  classical
  have h1 : (univ.biUnion S).card = ∑ i, (S i).card :=
    card_biUnion (fun i _ j _ hij => hdisj hij)
  have h2 : (univ.biUnion S).card ≤ Fintype.card α := by
    rw [← card_univ]
    exact card_le_card (subset_univ _)
  rw [sum_congr rfl (fun i _ => hcard i), Finset.sum_const,
    card_univ, smul_eq_mul] at h1
  omega

/-- 无比较支质量界字面形：`(E-1)·a_E ≤ E·F`
（`E-1` 个非中心低标签、palette ⊆ `E×F` exact H 槽）。 -/
theorem mass_le_of_disjoint_palettes {E F a : ℕ}
    {S : Fin (E - 1) → Finset (Fin E × Fin F)}
    (hcard : ∀ i, (S i).card = a)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) :
    (E - 1) * a ≤ E * F := by
  have h := card_le_of_pairwise_disjoint hcard hdisj
  rwa [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h

/-- **质量预算矛盾**（220 §3 无比较支算术）：
`N = D·a_D + E·a_E + F·a_F`、三 palette 界
`(D-1)a_D ≤ DEF`、`(E-1)a_E ≤ EF`、`(F-1)a_F ≤ EF`、
`E ≥ 3, F ≥ 5, D ≥ 7` ⇒ `N < 2DEF`，与 `k > 1` 的
`2DEF ≤ N` 矛盾。 -/
theorem mass_budget_absurd {D E F aD aE aF N : ℕ}
    (hE : 3 ≤ E) (hF : 5 ≤ F) (hD : 7 ≤ D)
    (hN : N = D * aD + E * aE + F * aF)
    (hbD : (D - 1) * aD ≤ D * E * F)
    (hbE : (E - 1) * aE ≤ E * F)
    (hbF : (F - 1) * aF ≤ E * F)
    (hNge : 2 * D * E * F ≤ N) : False := by
  have hEF : 0 < E * F := Nat.mul_pos (by omega) (by omega)
  have h1 : 6 * aD ≤ D * E * F :=
    le_trans (Nat.mul_le_mul_right aD (by omega : 6 ≤ D - 1)) hbD
  have h2 : 2 * aE ≤ E * F :=
    le_trans (Nat.mul_le_mul_right aE (by omega : 2 ≤ E - 1)) hbE
  have h3 : 4 * aF ≤ E * F :=
    le_trans (Nat.mul_le_mul_right aF (by omega : 4 ≤ F - 1)) hbF
  have hDa : D * aD ≤ D * E * F + aD := by
    have heq : (D - 1) * aD = D * aD - aD := by
      rw [Nat.sub_mul, Nat.one_mul]
    omega
  have hEa : E * aE ≤ E * F + aE := by
    have heq : (E - 1) * aE = E * aE - aE := by
      rw [Nat.sub_mul, Nat.one_mul]
    omega
  have hFa : F * aF ≤ E * F + aF := by
    have heq : (F - 1) * aF = F * aF - aF := by
      rw [Nat.sub_mul, Nat.one_mul]
    omega
  have hDEF : 7 * (E * F) ≤ D * E * F := by
    have heq : D * E * F = D * (E * F) := by ring
    rw [heq]
    exact Nat.mul_le_mul_right _ hD
  have h2DEF : 2 * D * E * F = 2 * (D * E * F) := by ring
  omega


/-! ## 5. note-220 §5：binary mod-2 incidence（scoped residue place）

合法 residue place 形：特征 2 域 `K`（2 上方素理想剩余域的
抽象形）中原始 `D` 阶根 `ζ`（`D` 奇，约化后阶不变）。
假设的正是约化后的非零模消失；DFT 反演 ⇒ 计数全等
⇒ mod 2 同余 ⇒ 63B3 图铺砌。复零点经 Galois 覆盖与
整数环约化得到模消失一步仍是残余（文末登记）。 -/

/-- **DFT 反演接收器**：原始 `D` 阶根 `ζ`、`(D : K) ≠ 0`、
非零模 `∑_f ζ^(sf) c_f = 0 (s ≠ 0)` ⇒ 每 `c_f` 全等。 -/
theorem eq_of_dft_modes_eq_zero {K : Type*} [Field K] {D : ℕ}
    [NeZero D]
    (hDK : (D : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ D)
    {c : Fin D → K}
    (hmodes : ∀ s : Fin D, s ≠ 0 →
      ∑ f : Fin D, ζ ^ (s.val * f.val) * c f = 0) :
    ∀ f f' : Fin D, c f = c f' := by
  classical
  have hD0 : D ≠ 0 := by
    rintro rfl
    simp at hDK
  haveI : NeZero D := ⟨hD0⟩
  have hζD : ζ ^ D = 1 := hζ.pow_eq_one
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h, zero_pow hD0] at hζD
    exact zero_ne_one hζD
  have hchat : ∀ s : Fin D,
      (∑ f' : Fin D, ζ ^ (s.val * f'.val) * c f') =
        if s = 0 then ∑ f' : Fin D, c f' else 0 := by
    intro s
    by_cases hs : s = 0
    · subst hs
      simp
    · rw [if_neg hs]
      exact hmodes s hs
  have hmain : ∀ f : Fin D,
      ∑ s : Fin D, (ζ ^ (s.val * f.val))⁻¹ *
          (∑ f' : Fin D, ζ ^ (s.val * f'.val) * c f') =
        (D : K) * c f := by
    intro f
    calc ∑ s : Fin D, (ζ ^ (s.val * f.val))⁻¹ *
            (∑ f' : Fin D, ζ ^ (s.val * f'.val) * c f')
        = ∑ s : Fin D, ∑ f' : Fin D,
            (ζ ^ (s.val * f.val))⁻¹ *
              (ζ ^ (s.val * f'.val) * c f') :=
          sum_congr rfl fun s _ => Finset.mul_sum _ _ _
      _ = ∑ f' : Fin D, ∑ s : Fin D,
            (ζ ^ (s.val * f.val))⁻¹ *
              (ζ ^ (s.val * f'.val) * c f') := Finset.sum_comm
      _ = ∑ f' : Fin D,
            (∑ s : Fin D,
              (ζ ^ f'.val * (ζ ^ f.val)⁻¹) ^ s.val) * c f' := by
          apply sum_congr rfl
          intro f' _
          rw [Finset.sum_mul]
          apply sum_congr rfl
          intro s _
          have hexp : (ζ ^ f'.val * (ζ ^ f.val)⁻¹) ^ s.val =
              (ζ ^ (s.val * f.val))⁻¹ * ζ ^ (s.val * f'.val) := by
            rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul,
              Nat.mul_comm f'.val s.val, Nat.mul_comm f.val s.val]
            ring
          rw [hexp]
          ring
      _ = (D : K) * c f := by
          rw [Finset.sum_eq_single f]
          · have h1 : ζ ^ f.val * (ζ ^ f.val)⁻¹ = 1 :=
              mul_inv_cancel₀ (pow_ne_zero _ hζ0)
            rw [h1]
            simp [Finset.sum_const, card_univ]
          · intro f' _ hf'ne
            have hx1 : ζ ^ f'.val * (ζ ^ f.val)⁻¹ ≠ 1 := by
              intro hx
              have hpow : ζ ^ f'.val = ζ ^ f.val := by
                have h2 := congrArg (· * ζ ^ f.val) hx
                simpa [mul_assoc, inv_mul_cancel₀
                  (pow_ne_zero _ hζ0)] using h2
              have hdiff : ∀ a b : ℕ, a ≤ b → ζ ^ b = ζ ^ a →
                  D ∣ b - a := by
                intro a b hab hba
                have h3 : ζ ^ (b - a) = 1 := by
                  have h4 : ζ ^ b = ζ ^ a * ζ ^ (b - a) := by
                    rw [← pow_add, Nat.add_sub_cancel' hab]
                  rw [hba] at h4
                  exact (mul_eq_left₀ (pow_ne_zero _ hζ0)).mp
                    h4.symm
                exact (hζ.pow_eq_one_iff_dvd _).mp h3
              rcases le_total f.val f'.val with hle | hle
              · have hdvd := hdiff f.val f'.val hle hpow
                have hlt : f'.val - f.val < D := by
                  have := f'.isLt
                  omega
                have : f'.val - f.val = 0 :=
                  Nat.eq_zero_of_dvd_of_lt hdvd hlt
                exact hf'ne (Fin.ext (by omega))
              · have hdvd := hdiff f'.val f.val hle hpow.symm
                have hlt : f.val - f'.val < D := by
                  have := f.isLt
                  omega
                have : f.val - f'.val = 0 :=
                  Nat.eq_zero_of_dvd_of_lt hdvd hlt
                exact hf'ne (Fin.ext (by omega))
            have hxD : (ζ ^ f'.val * (ζ ^ f.val)⁻¹) ^ D = 1 := by
              rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul,
                Nat.mul_comm f'.val D, Nat.mul_comm f.val D,
                pow_mul, pow_mul, hζD]
              simp
            have hgeom : ∑ s : Fin D,
                (ζ ^ f'.val * (ζ ^ f.val)⁻¹) ^ s.val = 0 := by
              rw [Fin.sum_univ_eq_sum_range
                (fun s => (ζ ^ f'.val * (ζ ^ f.val)⁻¹) ^ s) D]
              have h := geom_sum_mul
                (ζ ^ f'.val * (ζ ^ f.val)⁻¹) D
              rw [hxD] at h
              simp only [sub_self] at h
              rcases mul_eq_zero.mp h with h0 | h0
              · exact h0
              · exfalso
                exact hx1 (eq_of_sub_eq_zero h0)
            rw [hgeom, zero_mul]
          · intro hfnot
            exact absurd (mem_univ f) hfnot
  have hinv : ∀ f : Fin D, (D : K) * c f = ∑ f' : Fin D, c f' := by
    intro f
    calc (D : K) * c f
        = ∑ s : Fin D, (ζ ^ (s.val * f.val))⁻¹ *
            (∑ f' : Fin D, ζ ^ (s.val * f'.val) * c f') :=
          (hmain f).symm
      _ = ∑ f' : Fin D, c f' := by
          rw [Finset.sum_eq_single 0]
          · rw [hchat 0, if_pos rfl]
            simp
          · intro s _ hs
            rw [hchat s, if_neg hs, mul_zero]
          · intro h0mem
            exact absurd (mem_univ 0) h0mem
  intro f f'
  have hEq : (D : K) * c f = (D : K) * c f' := by
    rw [hinv f, hinv f']
  exact mul_left_cancel₀ hDK hEq

/-- **mod-2 同余导出**（220 §5）：特征 2 域、原始 `D` 阶根
（`D` 奇）、计数非零模消失 ⇒ 计数两两同余 mod 2。 -/
theorem congr_two_of_dft_modes {K : Type*} [Field K] [CharP K 2]
    {D : ℕ} [NeZero D] (hDodd : Odd D) {ζ : K} (hζ : IsPrimitiveRoot ζ D)
    {cnt : Fin D → ℕ}
    (hmodes : ∀ s : Fin D, s ≠ 0 →
      ∑ f : Fin D, ζ ^ (s.val * f.val) * (cnt f : K) = 0) :
    ∀ f f' : Fin D, cnt f ≡ cnt f' [MOD 2] := by
  have hDK : (D : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K 2 D]
    intro hdvd
    obtain ⟨t, ht⟩ := hDodd
    obtain ⟨u, hu⟩ := hdvd
    omega
  have hEq := eq_of_dft_modes_eq_zero hDK hζ
    (c := fun f => (cnt f : K)) hmodes
  intro f f'
  have h := hEq f f'
  rcases le_total (cnt f) (cnt f') with hle | hle
  · have hsub : ((cnt f' - cnt f : ℕ) : K) = 0 := by
      rw [Nat.cast_sub hle, h, sub_self]
    have hdvd : 2 ∣ cnt f' - cnt f :=
      (CharP.cast_eq_zero_iff K 2 _).mp hsub
    exact (Nat.modEq_iff_dvd' hle).mpr hdvd
  · have hsub : ((cnt f - cnt f' : ℕ) : K) = 0 := by
      rw [Nat.cast_sub hle, h, sub_self]
    have hdvd : 2 ∣ cnt f - cnt f' :=
      (CharP.cast_eq_zero_iff K 2 _).mp hsub
    exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm

/-- **binary incidence 图铺砌（residue place 版）**（220 §5）：
上条同余 + 总和 `D`（奇）⇒ 每 exact 坐标恰一点 ⇒ 铺砌
（63B3 计数接收器）。 -/
theorem tilesG_of_mod2_dft {K : Type*} [Field K] [CharP K 2]
    {D : ℕ} [NeZero D] (hDodd : Odd D) {ζ : K}
    (hζ : IsPrimitiveRoot ζ D)
    {Fiber : Type*} [AddCommGroup Fiber]
    {X : Finset (Fin D × Fiber)}
    (hmodes : ∀ s : Fin D, s ≠ 0 →
      ∑ f : Fin D, ζ ^ (s.val * f.val) *
        ((X.filter fun x => x.1 = f).card : K) = 0)
    (hsum : ∑ f : Fin D, (X.filter fun x => x.1 = f).card = D) :
    SquareMissing.TilesG X :=
  SquareBatch63B3.tilesG_of_congr_two_counts hDodd
    (congr_two_of_dft_modes hDodd hζ hmodes) hsum

/-! ## 真调用例与验收 -/

/-- 真例：§1 二分（`k = 3` 混合支，恒等分组）。 -/
example : (∃ i' t' : Fin 3, i' ≠ 0 ∧ t' ≠ 2 ∧
      ¬ HoleZ (fun i : Fin 3 => (i.val : ZMod 3))
        (fun t : Fin 3 => (t.val : ZMod 3)) i' t') ∨
    (3 = 2 ∧ (∀ i' : Fin 3,
      (i'.val : ZMod 3) = ((0 : Fin 3).val : ZMod 3) → i' = 0) ∧
      ∀ t' : Fin 3,
        (t'.val : ZMod 3) = ((2 : Fin 3).val : ZMod 3) → t' = 2) := by
  apply mixed_or_exceptional_of_holeZ (by norm_num)
  · intro a
    exact ⟨⟨a.val, ZMod.val_lt a⟩, by simp⟩
  · intro a
    exact ⟨⟨a.val, ZMod.val_lt a⟩, by simp⟩
  · unfold HoleZ
    decide

/-- 真例：§2 根和非零（`E = 3, F = 2`）。 -/
example : (∑ f : Fin 2,
    (ZMod.stdAddChar (1 : ZMod 3)) ^ (f.val)) ≠ 0 := by
  have h := sum_prime_roots_ne_zero (E := 3) (F := 2) (by norm_num)
    (by decide) (g := fun f : Fin 2 => ⟨f.val, by omega⟩)
  exact h

/-- 真例：§3 palette 界（`E = 3, F = 5`）。 -/
example {S : Fin 2 → Finset (Fin 3 × Fin 5)}
    (hcard : ∀ i, (S i).card = 7)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) :
    (3 - 1) * 7 ≤ 3 * 5 :=
  mass_le_of_disjoint_palettes hcard hdisj

/-- 真例：§5 DFT 同余（`K = ZMod 2` 退化 `D = 1` 形；
非平凡剩余域形由定理签名承载）。 -/
example : ∀ f f' : Fin 1, (5 : ℕ) ≡ 5 [MOD 2] := by
  intro f f'
  exact congr_two_of_dft_modes (K := ZMod 2) (D := 1)
    (ζ := (1 : ZMod 2)) (by decide)
    ⟨by simp, fun l _ => one_dvd l⟩
    (cnt := fun _ => 5)
    (fun s hs => absurd (Subsingleton.elim s 0) hs) f f'

#check @HoleZ
#check @holeZ_iff_cyclicHole
#check @exists_pure_left_of_holeZ
#check @exists_pure_right_of_holeZ
#check @mixed_or_exceptional_of_holeZ
#check @exceptional_hole_unique
#check @sq_dvd_of_exceptional_rows
#check @comparators_of_generic_hole
#check @regularGrid220_of_generic_hole
#check @exists_tableW_eq_zero_of_cube_lt
#check @min_tableW_eq_zero_of_cube_lt
#check @tableW_const_of_additive_pure_cube_lt
#check @sum_prime_roots_ne_zero
#check @comparer_absurd_of_annihilated_root_sum
#check @graph_const_of_comparer_phase
#check @upper_table_eq_of_additive_diff
#check @card_le_of_pairwise_disjoint
#check @mass_le_of_disjoint_palettes
#check @mass_budget_absurd
#check @eq_of_dft_modes_eq_zero
#check @congr_two_of_dft_modes
#check @tilesG_of_mod2_dft

#print axioms holeZ_iff_cyclicHole
#print axioms exists_pure_left_of_holeZ
#print axioms exists_pure_right_of_holeZ
#print axioms mixed_or_exceptional_of_holeZ
#print axioms exceptional_hole_unique
#print axioms sq_dvd_of_exceptional_rows
#print axioms comparators_of_generic_hole
#print axioms regularGrid220_of_generic_hole
#print axioms exists_tableW_eq_zero_of_cube_lt
#print axioms min_tableW_eq_zero_of_cube_lt
#print axioms tableW_const_of_additive_pure_cube_lt
#print axioms sum_prime_roots_ne_zero
#print axioms comparer_absurd_of_annihilated_root_sum
#print axioms graph_const_of_comparer_phase
#print axioms upper_table_eq_of_additive_diff
#print axioms card_le_of_pairwise_disjoint
#print axioms mass_le_of_disjoint_palettes
#print axioms mass_budget_absurd
#print axioms eq_of_dft_modes_eq_zero
#print axioms congr_two_of_dft_modes
#print axioms tilesG_of_mod2_dft

/-! ## 精确残余（不冒充核销）

* §1：残余循环模型本身（214 分组/`hmem` 区间形）与
  `PureTopQ Y`、每立方 `< q`、臂点顶位落在孔洞标签
  仍是输入；本文件证孔洞二分、例外唯一、混合孔洞⇒
  比较点⇒正则网格的供给链。内投影支（`D² ∣ N` 经
  exact 投影点）与全例外支的两行选取在真实 Y_D 臂上
  的组装未做（`sq_dvd_of_exceptional_rows` 为其接收器）。
  二元例外 `N = D²F` 的排除走 §5，不在此。
* §2：Y_D vs Y_E comparer 的相对 `D²,E²` 分离把矩写成
  根和/相位相等一步（真实 X 行上的系数识别）未形式化；
  本文件证根和非零、annihilation 排除、graph 接收器。
* §3：上层表差加性的谱导出（mixed moment 恒等）、
  palette 不交的谱导出、shear 补集差避零逐案验算未
  形式化；本文件证表比较、palette 计数、质量预算算术。
* §5：复零点（`F¹D²/F¹D¹`）经 Galois 覆盖与 2 上方
  素理想约化得到特征 2 模消失一步未形式化（scoped
  residue place 假设的正是其输出）；DFT 反演⇒同余⇒
  图铺砌已闭合。不依赖 64A2 未推送签名。
* 五核心本体仍未闭合；selected equality `C > 0` 全程
  未假设。
-/

end PaqBRC.SquareBatch64C1
