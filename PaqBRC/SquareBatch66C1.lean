module

public import PaqBRC.SquareBatch65C1

@[expose] public section

/-!
# 三平方 batch66 项 66C1：note-220 atlas C1 残余续攻

派单 batch66 C1/C2 节 C1 侧，基线 batch65 集成（`359b70d`）。
65C1 残余五项中本文件处理：p=2 例外唯一对称步、palette 相交
hinter 谱导出、带符号矩真实零点导出、comparer 矩形谱导出；
S3 `AtlasCrossPeriodRow11` 见文末最小缺失命题（未藏假设）。
无新 supply Prop，无 sorry/axiom，不弱化原接口。

真证内容（逐节）：
1. §1 对称例外唯一：例外孔洞两臂点 exact H 标签相同只需
   `3 ≤ p ∨ 3 ≤ r`（65C1 只用了 p 侧）；不同素数自动满足
   （p = r = 2 不可能），故 §1 二分去掉 `3 ≤ p`，p = 2
   二元例外并入二分；原输入形同理，p = 2 支合成
   「正则网格 ∨ N = q²r」（`regularGrid_or_card_eq_of_binary`）。
2. §3 palette hinter 谱导出：真实 q 臂 palette（顶标签像）
   两不同低标签相交 ⇒ 两真实 Y 点同 exact H 标签 ⇒ 纯满
   比较 ⇒ `q² ∣ N`；二分 `q² ∣ N ∨ (q-1)·a ≤ p·r`
   hinter 不再是输入（等基数 a 仍计数输入）。
3. §5 带符号矩真实导出：p = 2 真实谱对两 Y 点差
   (顶 p 一步, q 同, 顶 r s 步) ⇒ Gram 零按 lowR 分组 =
   带符号矩 `∑ (ζ_r^s)^i (a_i - b_i) = 0`（ζ₂ = -1 识别 +
   exact 计数分解在此生成）⇒ lowR 纤维计数两两 ≡ mod 2。
4. §2 comparer 矩形真实导出（图配置形）：X 为 lowQ 真实图
   （lowR = g f）、两 Y 点差 (p 同, 顶 q u 步, 顶 r 一步)
   ⇒ 矩形 `∑_f (ζ_q^u)^f ζ_r^{g f} = 0` ⇒ u ≠ 0 且 g 恒定
   （65C1 本体消费）。图配置供给仍残余，见文末。

精确残余见文末，不冒充五核心闭合。
-/

namespace PaqBRC.SquareBatch66C1

open Finset PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. note-220 §1：例外唯一对称步（p = 2 并入二分） -/

/-- **例外标签唯一（对称形）**：k = 2 例外孔洞两组
（α 单点纤维、γ 单点纤维）下，两孔洞 exact 标签相同，
只需横向一轴 `≥ 3`。65C1 用 p 轴 `≥ 3` 先定 α 再由孔洞
定 γ；r 轴 `≥ 3` 时对称先定 γ 再由孔洞定 α。 -/
theorem exceptional_labels_eq {k : ℕ} (hk2 : k = 2)
    {α : Fin p → Fin k} {γ : Fin r → Fin k}
    {i1 i2 : Fin p} {t1 t2 : Fin r}
    (hs1 : ∀ i', α i' = α i1 → i' = i1)
    (hs1' : ∀ i', α i' = α i2 → i' = i2)
    (hs2 : ∀ t', γ t' = γ t1 → t' = t1)
    (hs2' : ∀ t', γ t' = γ t2 → t' = t2)
    (hhole1 : SquareBatch5C.CyclicHole α γ i1 t1)
    (hhole2 : SquareBatch5C.CyclicHole α γ i2 t2)
    (h3 : 3 ≤ p ∨ 3 ≤ r) :
    i1 = i2 ∧ t1 = t2 := by
  subst hk2
  -- 一侧标签先行相等（≥3 轴的单点纤维论证）
  have hαeq : α i1 = α i2 := by
    rcases h3 with hp3 | hr3
    · by_contra hne
      obtain ⟨j, hj1, hj2⟩ :=
        SquareBatch5C.exists_ne_ne_of_three_le hp3 i1 i2
      have hj : α j = α i1 ∨ α j = α i2 := by
        have h1 := (α j).isLt
        have h2 := (α i1).isLt
        have h3' := (α i2).isLt
        have hne' : (α i1).val ≠ (α i2).val :=
          fun h => hne (Fin.ext h)
        rcases (by omega : (α j).val = (α i1).val ∨
            (α j).val = (α i2).val) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hj with h | h
      · exact hj1 (hs1 j h)
      · exact hj2 (hs1' j h)
    · -- r ≥ 3：先 γ 相等，再孔洞算术定 α
      have hγeq : γ t1 = γ t2 := by
        by_contra hne
        obtain ⟨j, hj1, hj2⟩ :=
          SquareBatch5C.exists_ne_ne_of_three_le hr3 t1 t2
        have hj : γ j = γ t1 ∨ γ j = γ t2 := by
          have h1 := (γ j).isLt
          have h2 := (γ t1).isLt
          have h3' := (γ t2).isLt
          have hne' : (γ t1).val ≠ (γ t2).val :=
            fun h => hne (Fin.ext h)
          rcases (by omega : (γ j).val = (γ t1).val ∨
              (γ j).val = (γ t2).val) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases hj with h | h
        · exact hj1 (hs2 j h)
        · exact hj2 (hs2' j h)
      apply Fin.ext
      have hγv : (γ t1).val = (γ t2).val := by rw [hγeq]
      have h1 := (α i1).isLt
      have h2 := (α i2).isLt
      unfold SquareBatch5C.CyclicHole at hhole1 hhole2
      rcases hhole1 with h | ⟨h, h'⟩ <;>
        rcases hhole2 with h'' | ⟨h'', h'''⟩ <;> omega
  have hii : i1 = i2 := (hs1 i2 hαeq.symm).symm
  have hγeq : γ t1 = γ t2 := by
    apply Fin.ext
    have hαv : (α i1).val = (α i2).val := by rw [hαeq]
    have h1 := (γ t1).isLt
    have h2 := (γ t2).isLt
    unfold SquareBatch5C.CyclicHole at hhole1 hhole2
    rcases hhole1 with h | ⟨h, h'⟩ <;>
      rcases hhole2 with h'' | ⟨h'', h'''⟩ <;> omega
  exact ⟨hii, (hs2 t2 hγeq.symm).symm⟩

/-- **220 §1 主二分（无 `3 ≤ p`）**：65C1 二分的 p = 2
补全——例外唯一只需一横轴 `≥ 3`，不同素数自动满足；
二元例外不再排除在二分外。 -/
theorem sq_dvd_or_regularGrid220_of_residual'
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hq3 : 3 ≤ q)
    {X Y R : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hXne : X.Nonempty) (hRY : R ⊆ Y)
    {k : ℕ} (hk : 2 ≤ k) (hkq : k < q)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hγ : Function.Surjective γ)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      SquareBatch2A.mkTop (p := p) (q := q) (r := r) 0 0 0
          i.val j.val t.val ∈ R ↔
        SquareBatch2A.InCyclicInterval (α i) (β j) (γ t))
    (hRlow : ∀ z ∈ R, lowP z = 0 ∧ lowQ z = 0 ∧ lowR z = 0)
    (hcube : ∀ a b c, (cube X a b c).card < q) :
    q ^ 2 ∣ X.card ∨ SquareBatch4C.RegularGrid220 p q r X := by
  have hPure : PureTopQ Y :=
    SquareBatch2A.pureTopQ_mono hRY
      (SquareBatch2A.pureTopQ_of_cyclicModel hp.pos hq.pos hr.pos
        hk hkq hα hγ hmem)
  have hanalyze : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
      q ^ 2 ∣ X.card ∨ SquareBatch4C.RegularGrid220 p q r X ∨
        (k = 2 ∧
          (∀ i', α i' = α ⟨topP y, topP_lt hp.pos y⟩ →
            i' = ⟨topP y, topP_lt hp.pos y⟩) ∧
          (∀ t', γ t' = γ ⟨topR y, topR_lt hr.pos y⟩ →
            t' = ⟨topR y, topR_lt hr.pos y⟩) ∧
          SquareBatch5C.CyclicHole α γ
            ⟨topP y, topP_lt hp.pos y⟩ ⟨topR y, topR_lt hr.pos y⟩) := by
    intro y hy hyP hyQ hyR
    by_cases hhole : SquareBatch5C.CyclicHole α γ
        ⟨topP y, topP_lt hp.pos y⟩ ⟨topR y, topR_lt hr.pos y⟩
    · by_cases hmixed : ∃ i' t',
          i' ≠ ⟨topP y, topP_lt hp.pos y⟩ ∧
          t' ≠ ⟨topR y, topR_lt hr.pos y⟩ ∧
          ¬ SquareBatch5C.CyclicHole α γ i' t'
      · right; left
        exact SquareBatch64C1.regularGrid220_of_generic_hole hp hq hr
          hpq hpr hqr hs hPure hXne hRY hk hα hβ hγ hmem hRlow hy
          hyP hyQ hyR rfl rfl hhole hmixed hcube
      · right; right
        obtain ⟨hk2, hs1, hs2⟩ :=
          SquareBatch65C1.exceptional_of_hole_no_mixed hk hα hγ
            hhole hmixed
        exact ⟨hk2, hs1, hs2, hhole⟩
    · left
      obtain ⟨z, hzR, hzP, hzR'⟩ :=
        (SquareBatch5C.exists_mem_R_iff_not_hole hp hq hr hk hβ hmem
          hRlow ⟨topP y, topP_lt hp.pos y⟩
          ⟨topR y, topR_lt hr.pos y⟩).mpr hhole
      obtain ⟨hz1, hz2, hz3⟩ := hRlow z hzR
      exact SquareBatch65C1.sq_dvd_of_arm_interior hq hs hPure hRY
        hy hzR hyP hyQ hyR hz1 hz2 hz3 hzP.symm hzR'.symm
  obtain ⟨y1, hy1, hy1P, hy1Q, hy1R⟩ := hY.2.2.1 1 (by omega) one_ne_zero
  obtain ⟨y2, hy2, hy2P, hy2Q, hy2R⟩ := hY.2.2.1 2 (by omega) (by norm_num)
  rcases hanalyze y1 hy1 hy1P (by rw [hy1Q]; norm_num) hy1R with
    h | h | ⟨hk2, hs1, hs2, hhole1⟩
  · exact Or.inl h
  · exact Or.inr h
  rcases hanalyze y2 hy2 hy2P (by rw [hy2Q]; norm_num) hy2R with
    h | h | ⟨-, hs1', hs2', hhole2⟩
  · exact Or.inl h
  · exact Or.inr h
  left
  have h3 : 3 ≤ p ∨ 3 ≤ r := by
    by_contra hcon
    push_neg at hcon
    have hp2 : p = 2 := by have := hp.two_le; omega
    have hr2 : r = 2 := by have := hr.two_le; omega
    exact hpr (by rw [hp2, hr2])
  obtain ⟨hii, htt⟩ := exceptional_labels_eq hk2 hs1 hs1' hs2 hs2'
    hhole1 hhole2 h3
  have htopP : topP y1 = topP y2 := congrArg Fin.val hii
  have htopR : topR y1 = topR y2 := congrArg Fin.val htt
  exact SquareBatch64C1.sq_dvd_of_exceptional_rows hq hs hPure hy1 hy2
    (SquareBatch65C1.fst_eq_of_lowP_topP (by rw [hy1P, hy2P]) htopP)
    (SquareBatch65C1.snd_snd_eq_of_lowR_topR (by rw [hy1R, hy2R]) htopR)
    (by rw [hy1Q, hy2Q]; norm_num)

/-- **§1 二分（原输入形，无 `3 ≤ p`）**：原残余分解 +
`FullLowStar` + 每立方 `< q` + `p < q` ⇒ `q² ∣ N` 或正则
网格，p = 2 含在内（k ≤ p < q 供给 k < q）。 -/
theorem sq_dvd_or_regularGrid220_of_original'
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpq' : p < q)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hXne : X.Nonempty)
    {L R : Finset (Sq p q r)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty)
    (hcube : ∀ a b c, (cube X a b c).card < q) :
    q ^ 2 ∣ X.card ∨ SquareBatch4C.RegularGrid220 p q r X := by
  obtain ⟨k, hk2, hkp, -, -, α, β, γ, hα, hβ, hγ, hmem, hRY, hRlow⟩ :=
    SquareBatch65C1.cyclicModel_of_original_residual hp hq hr hpq
      hpr hqr hs hX hR hdisj hunion hline hfree hRne
  exact sq_dvd_or_regularGrid220_of_residual' hp hq hr hpq hpr hqr
    (by have := hp.two_le; omega) hs hY hXne hRY hk2
    (lt_of_le_of_lt hkp hpq') hα hβ hγ hmem hRlow hcube

/-- **二元支二分（220 §5 入口合成）**：p = 2 时原输入
二分 + 精确基数合成「正则网格 ∨ N = q²r」，§5 入射/shear
只需在 N = q²r 支展开。 -/
theorem regularGrid_or_card_eq_of_binary
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp2 : p = 2)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hXne : X.Nonempty)
    {L R : Finset (Sq p q r)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty)
    (hcube : ∀ a b c, (cube X a b c).card < q) :
    SquareBatch4C.RegularGrid220 p q r X ∨ X.card = q ^ 2 * r := by
  have hr2 : r ≠ 2 := fun h => hpr (by rw [hp2, h])
  have hpq' : p < q := by
    rw [hp2]
    have := hq.two_le
    omega
  rcases sq_dvd_or_regularGrid220_of_original' hp hq hr hpq hpr hqr
      hpq' hs hX hY hXne hR hdisj hunion hline hfree hRne hcube with
    hsq | hgrid
  · exact Or.inr (SquareBatch65C1.card_eq_sq_mul_of_binary hp hq hr
      hpq hpr hqr hp2 hr2 hs hX hXne hR hdisj hunion hline hfree
      hRne hsq hcube)
  · exact Or.inl hgrid

/-! ## 3. note-220 §3：palette 相交 hinter 谱导出 -/

/-- q 臂低标签 `b` 的 exact H palette：真实 Y 点
（lowP = lowR = 0、lowQ = b）的顶标签集 ⊆ Fin p × Fin r。 -/
def armPalette (Y : Finset (Sq p q r)) (b : ℕ) :
    Finset (Fin p × Fin r) :=
  (Y.filter fun y => lowP y = 0 ∧ lowQ y = b ∧ lowR y = 0).image
    fun y => (⟨topP y, topP_lt (NeZero.pos p) y⟩,
      ⟨topR y, topR_lt (NeZero.pos r) y⟩)

/-- **palette 相交 ⇒ 纯满比较 ⇒ q² ∣ N**（220 §3 hinter
谱导出，65C1 残余）：两不同低标签 palette 相交给出两真实
Y 点同 exact H 标签、低 q 不同，纯顶 q 供给下 5C 纯满
比较整除。hinter 不再是输入。 -/
theorem sq_dvd_of_armPalette_inter (hq : q.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPure : PureTopQ Y) {b b' : ℕ} (hbb : b ≠ b')
    (hinter : (armPalette Y b ∩ armPalette Y b').Nonempty) :
    q ^ 2 ∣ X.card := by
  obtain ⟨⟨i, t⟩, hmem⟩ := hinter
  obtain ⟨hmem1, hmem2⟩ := mem_inter.mp hmem
  obtain ⟨y, hy, hyit⟩ := mem_image.mp hmem1
  obtain ⟨z, hz, hzit⟩ := mem_image.mp hmem2
  obtain ⟨hyY, hyP, hyQ, hyR⟩ := mem_filter.mp hy
  obtain ⟨hzY, hzP, hzQ, hzR⟩ := mem_filter.mp hz
  have htopP : topP y = topP z := by
    have h := congrArg Prod.fst (hyit.trans hzit.symm)
    exact congrArg Fin.val h
  have htopR : topR y = topR z := by
    have h := congrArg Prod.snd (hyit.trans hzit.symm)
    exact congrArg Fin.val h
  exact SquareBatch64C1.sq_dvd_of_exceptional_rows hq hs hPure
    hyY hzY
    (SquareBatch65C1.fst_eq_of_lowP_topP (by rw [hyP, hzP]) htopP)
    (SquareBatch65C1.snd_snd_eq_of_lowR_topR (by rw [hyR, hzR]) htopR)
    (by rw [hyQ, hzQ]; exact hbb)

/-- **palette 二分（hinter 已导出）**：q-1 个非中心低标签
palette 等基数 a ⇒ `q² ∣ N ∨ (q-1)·a ≤ p·r`。等基数 a
仍是计数输入（纸稿上层表），相交支不再假设。 -/
theorem sq_dvd_or_mass_le_of_armPalettes (hq : q.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPure : PureTopQ Y) {a : ℕ}
    (hcard : ∀ i : Fin (q - 1), (armPalette Y (i.val + 1)).card = a) :
    q ^ 2 ∣ X.card ∨ (q - 1) * a ≤ p * r := by
  by_cases hdisj : Pairwise fun i j : Fin (q - 1) =>
      Disjoint (armPalette Y (i.val + 1)) (armPalette Y (j.val + 1))
  · right
    have h := SquareBatch64C1.card_le_of_pairwise_disjoint
      hcard hdisj
    rwa [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at h
  · left
    unfold Pairwise at hdisj
    push_neg at hdisj
    obtain ⟨i, j, hij, hnd⟩ := hdisj
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hxi, hxj⟩ := hnd
    exact sq_dvd_of_armPalette_inter hq hs hPure
      (fun h => hij (Fin.ext (by omega : i.val = j.val)))
      ⟨x, mem_inter.mpr ⟨hxi, hxj⟩⟩

/-! ## 5. note-220 §5：带符号矩真实零点导出 -/

/-- 二元相位识别：`ζ₂ = -1`。 -/
theorem stdAddChar_one_zmod_two :
    ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have hprim := CoarseChar.prim 2
  have hsq : (ZMod.stdAddChar (1 : ZMod 2)) ^ 2 = 1 :=
    hprim.pow_eq_one
  have hne : ZMod.stdAddChar (1 : ZMod 2) ≠ 1 :=
    hprim.ne_one (by norm_num)
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact absurd h hne
  · exact h

/-- **带符号矩真实导出**（220 §5，65C1 残余）：二元轴
p = 2，真实谱对中两 Y 点差为顶 p 一步（Δ₁ = 2）、q 坐标
同、r 坐标差为顶 r 的 s 步（Δ₃ = r·s）⇒ Gram 零点按
lowR 分组即带符号矩 `∑_i (ζ_r^s)^i (a_i - b_i) = 0`，
a_i / b_i 为 lowR = i 且 lowP = 0 / 1 的真实 X 点数。
二元相位 ±1 与 exact 坐标计数分解皆在此生成。 -/
theorem signed_moment_eq_zero_of_binary_pair
    {X Y : Finset (Sq 2 q r)} (hs : IsSpectralPair X Y)
    {y y' : Sq 2 q r} (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y ≠ y')
    (hΔ1 : y'.1 - y.1 = ((2 : ℕ) : ZMod (2 ^ 2)))
    (hΔ2 : y'.2.1 = y.2.1)
    {s : ℕ} (hΔ3 : y'.2.2 - y.2.2 = ((r * s : ℕ) : ZMod (r ^ 2))) :
    ∑ i ∈ range r, (ZMod.stdAddChar (1 : ZMod r) ^ s) ^ i *
      (((X.filter fun x => lowR x = i ∧ lowP x = 0).card : ℂ) -
        ((X.filter fun x => lowR x = i ∧ lowP x = 1).card : ℂ)) = 0 := by
  have hz : Selector.gram productChar X y y' = 0 :=
    hs.orthogonal y hy y' hy' hne
  have hterm : ∀ x : Sq 2 q r,
      star (productChar x y) * productChar x y' =
        (ZMod.stdAddChar (1 : ZMod r) ^ s) ^ lowR x *
          (if lowP x = 0 then (1 : ℂ) else -1) := by
    intro x
    have hsymm : ∀ u v : Sq 2 q r, productChar u v = productChar v u := by
      intro u v
      simp only [productChar, mul_comm]
    rw [hsymm x y, hsymm x y', star_productChar_mul]
    simp only [productChar, Prod.fst_sub, Prod.snd_sub, hΔ1, hΔ3]
    have h2 : y'.2.1 - y.2.1 = 0 := by rw [hΔ2]; simp
    rw [h2]
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    have e1 : ZMod.stdAddChar (((2 : ℕ) : ZMod (2 ^ 2)) * x.1) =
        if lowP x = 0 then (1 : ℂ) else -1 := by
      have h := stdAddChar_top_mul 2 1 x.1
      rw [show ((2 * 1 : ℕ) : ZMod (2 ^ 2)) = ((2 : ℕ) : ZMod (2 ^ 2)) by
        norm_num] at h
      rw [h, stdAddChar_one_zmod_two]
      have hlt : x.1.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
      interval_cases h' : x.1.val % 2 <;> simp [lowP, h']
    have e3 : ZMod.stdAddChar (((r * s : ℕ) : ZMod (r ^ 2)) * x.2.2) =
        (ZMod.stdAddChar (1 : ZMod r) ^ s) ^ lowR x := by
      rw [stdAddChar_top_mul, pow_mul]
      rfl
    rw [e1, e3]
    ring
  have hsum : ∑ x ∈ X, (ZMod.stdAddChar (1 : ZMod r) ^ s) ^ lowR x *
        (if lowP x = 0 then (1 : ℂ) else -1) = 0 := by
    rw [← hz]
    unfold Selector.gram
    exact sum_congr rfl fun x _ => (hterm x).symm
  rw [← hsum,
    ← sum_fiberwise_of_maps_to (s := X) (t := range r) (g := lowR)
      (f := fun x => (ZMod.stdAddChar (1 : ZMod r) ^ s) ^ lowR x *
        (if lowP x = 0 then (1 : ℂ) else -1))
      (fun x _ => mem_range.mpr (lowR_lt (NeZero.pos r) x))]
  apply sum_congr rfl
  intro i _
  symm
  have hsplit : ∀ x ∈ X.filter (fun x => lowR x = i),
      (ZMod.stdAddChar (1 : ZMod r) ^ s) ^ i *
          (if lowP x = 0 then (1 : ℂ) else -1) =
        (ZMod.stdAddChar (1 : ZMod r) ^ s) ^ i *
          ((if lowP x = 0 then (1 : ℂ) else 0) -
            (if lowP x = 1 then (1 : ℂ) else 0)) := by
    intro x _
    have hlt : lowP x < 2 := lowP_lt (by norm_num) x
    interval_cases h' : lowP x <;> simp [h']
  rw [sum_congr rfl (fun x hx => by
        rw [(mem_filter.mp hx).2]
        exact hsplit x hx : ∀ x ∈ X.filter (fun x => lowR x = i),
        (ZMod.stdAddChar (1 : ZMod r) ^ s) ^ lowR x *
            (if lowP x = 0 then (1 : ℂ) else -1) =
          (ZMod.stdAddChar (1 : ZMod r) ^ s) ^ i *
            ((if lowP x = 0 then (1 : ℂ) else 0) -
              (if lowP x = 1 then (1 : ℂ) else 0)))]
  rw [← Finset.mul_sum, sum_sub_distrib]
  have hcount : ∀ t : ℕ,
      ((X.filter fun x => lowR x = i ∧ lowP x = t).card : ℂ) =
        ∑ x ∈ X.filter (fun x => lowR x = i),
          (if lowP x = t then (1 : ℂ) else 0) := by
    intro t
    have h := Finset.card_filter (s := X.filter (fun x => lowR x = i))
      (p := fun x => lowP x = t)
    rw [Finset.filter_filter] at h
    rw [h]
    push_cast
    apply sum_congr rfl
    intro x _
    split <;> simp
  rw [hcount 0, hcount 1]

/-- **binary 入射合成（真实零点版）**：上条带符号矩 +
65C1 复数桥 ⇒ lowR 纤维总计数两两同余 mod 2
（`r ∤ s`）。shear 补集 ψ(f) 三案仍残余，见文末。 -/
theorem lowR_fiber_card_congr_two_of_binary_pair (hr : r.Prime)
    {X Y : Finset (Sq 2 q r)} (hs : IsSpectralPair X Y)
    {y y' : Sq 2 q r} (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y ≠ y')
    (hΔ1 : y'.1 - y.1 = ((2 : ℕ) : ZMod (2 ^ 2)))
    (hΔ2 : y'.2.1 = y.2.1)
    {s : ℕ} (hs' : ¬ r ∣ s)
    (hΔ3 : y'.2.2 - y.2.2 = ((r * s : ℕ) : ZMod (r ^ 2))) :
    ∀ i < r, ∀ j < r,
      (X.filter fun x => lowR x = i).card ≡
        (X.filter fun x => lowR x = j).card [MOD 2] := by
  have hz := signed_moment_eq_zero_of_binary_pair hs hy hy' hne
    hΔ1 hΔ2 hΔ3
  have hcong := SquareBatch65C1.congr_two_of_binary_signed_mode hr
    (a := fun i => (X.filter fun x => lowR x = i ∧ lowP x = 0).card)
    (b := fun i => (X.filter fun x => lowR x = i ∧ lowP x = 1).card)
    hs' hz
  intro i hi j hj
  have hfiber : ∀ t : ℕ, (X.filter fun x => lowR x = t).card =
      (X.filter fun x => lowR x = t ∧ lowP x = 0).card +
        (X.filter fun x => lowR x = t ∧ lowP x = 1).card := by
    intro t
    have h := Finset.card_filter_add_card_filter_not
      (s := X.filter fun x => lowR x = t) (p := fun x => lowP x = 0)
    rw [← h, Finset.filter_filter, Finset.filter_filter]
    congr 1
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hxX, hxR, hxP⟩
      have hlt : lowP x < 2 := lowP_lt (by norm_num) x
      exact ⟨hxX, hxR, by omega⟩
    · rintro ⟨hxX, hxR, hxP⟩
      exact ⟨hxX, hxR, by omega⟩
  rw [hfiber i, hfiber j]
  exact hcong i hi j hj

/-! ## 2. note-220 §2：comparer 矩形真实导出（图配置形） -/

/-- **comparer 矩形真实导出**（220 §2，65C1 残余）：
X 是 lowQ 上的真实图（每 f : Fin q 恰一点 φ f，lowR = g f），
真实谱对两 Y 点差为顶 q 的 u 步、顶 r 一步、p 坐标同
⇒ Gram 零点即矩形 `∑_f (ζ_q^u)^f ζ_r^{g f} = 0`。
图配置本身（atlas 中 comparer 行的图性）仍是供给残余，
见文末；矩形不再假设。 -/
theorem comparer_rectangle_eq_zero_of_graph
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {φ : Fin q → Sq p q r} {g : Fin q → Fin r}
    (hφX : ∀ f, φ f ∈ X)
    (hφQ : ∀ f, lowQ (φ f) = f.val)
    (hφR : ∀ f, lowR (φ f) = (g f).val)
    (hXφ : ∀ x ∈ X, ∃ f, x = φ f)
    {y y' : Sq p q r} (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y ≠ y')
    (hΔ1 : y'.1 = y.1)
    {u : ℕ} (hΔ2 : y'.2.1 - y.2.1 = ((q * u : ℕ) : ZMod (q ^ 2)))
    (hΔ3 : y'.2.2 - y.2.2 = ((r * 1 : ℕ) : ZMod (r ^ 2))) :
    ∑ f : Fin q, (ZMod.stdAddChar (1 : ZMod q) ^ u) ^ f.val *
      (ZMod.stdAddChar (1 : ZMod r)) ^ (g f).val = 0 := by
  have hz : Selector.gram productChar X y y' = 0 :=
    hs.orthogonal y hy y' hy' hne
  have hXeq : X = univ.image φ := by
    ext x
    constructor
    · intro hx
      obtain ⟨f, rfl⟩ := hXφ x hx
      exact mem_image.mpr ⟨f, mem_univ f, rfl⟩
    · intro hx
      obtain ⟨f, -, rfl⟩ := mem_image.mp hx
      exact hφX f
  have hφinj : Set.InjOn φ (univ : Finset (Fin q)) := by
    intro f _ f' _ h
    apply Fin.ext
    rw [← hφQ f, ← hφQ f', h]
  have hterm : ∀ f : Fin q,
      star (productChar (φ f) y) * productChar (φ f) y' =
        (ZMod.stdAddChar (1 : ZMod q) ^ u) ^ f.val *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (g f).val := by
    intro f
    have hsymm : ∀ a b : Sq p q r, productChar a b = productChar b a := by
      intro a b
      simp only [productChar, mul_comm]
    rw [hsymm (φ f) y, hsymm (φ f) y', star_productChar_mul]
    simp only [productChar, Prod.fst_sub, Prod.snd_sub, hΔ2, hΔ3]
    have h1 : y'.1 - y.1 = 0 := by rw [hΔ1]; simp
    rw [h1]
    simp only [zero_mul, AddChar.map_zero_eq_one, one_mul]
    have e2 : ZMod.stdAddChar (((q * u : ℕ) : ZMod (q ^ 2)) * (φ f).2.1) =
        (ZMod.stdAddChar (1 : ZMod q) ^ u) ^ f.val := by
      rw [stdAddChar_top_mul, pow_mul]
      have h := hφQ f
      unfold lowQ at h
      rw [h]
    have e3 : ZMod.stdAddChar (((r * 1 : ℕ) : ZMod (r ^ 2)) * (φ f).2.2) =
        (ZMod.stdAddChar (1 : ZMod r)) ^ (g f).val := by
      rw [stdAddChar_top_mul]
      have h := hφR f
      unfold lowR at h
      rw [h]
      simp
    rw [e2, e3]
  rw [← hz]
  unfold Selector.gram
  rw [hXeq, sum_image (fun f hf f' hf' h => hφinj hf hf' h)]
  exact sum_congr rfl fun f _ => (hterm f).symm

/-- **comparer 合成（真实矩形版）**：上条矩形 + 65C1
comparer 本体 ⇒ Ftop 差 u ≠ 0 且图 g 恒定。 -/
theorem comparer_forces_of_graph (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {φ : Fin q → Sq p q r} {g : Fin q → Fin r}
    (hφX : ∀ f, φ f ∈ X)
    (hφQ : ∀ f, lowQ (φ f) = f.val)
    (hφR : ∀ f, lowR (φ f) = (g f).val)
    (hXφ : ∀ x ∈ X, ∃ f, x = φ f)
    {y y' : Sq p q r} (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y ≠ y')
    (hΔ1 : y'.1 = y.1)
    {u : ℕ} (hu : u < q)
    (hΔ2 : y'.2.1 - y.2.1 = ((q * u : ℕ) : ZMod (q ^ 2)))
    (hΔ3 : y'.2.2 - y.2.2 = ((r * 1 : ℕ) : ZMod (r ^ 2))) :
    u ≠ 0 ∧ ∀ f f' : Fin q, g f = g f' :=
  SquareBatch65C1.comparer_moment_forces hr hq (Ne.symm hqr) hu
    (comparer_rectangle_eq_zero_of_graph hs hφX hφQ hφR hXφ hy hy'
      hne hΔ1 hΔ2 hΔ3)

/-! ## 真调用例 -/

/-- 真例：空 palette（armPalette 定义展开）。 -/
example : armPalette (∅ : Finset (Sq 2 3 5)) 1 = ∅ := by
  simp [armPalette]

/-- 真例：palette 二分 hinter 已导出形真调用（p=2,q=3,r=5）。 -/
example {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    (hPure : PureTopQ Y) {a : ℕ}
    (hcard : ∀ i : Fin (3 - 1), (armPalette Y (i.val + 1)).card = a) :
    3 ^ 2 ∣ X.card ∨ (3 - 1) * a ≤ 2 * 5 :=
  sq_dvd_or_mass_le_of_armPalettes (by norm_num) hs hPure hcard

/-- 真例：例外唯一对称形真调用（r 侧 ≥3 支，α/γ 常值
单点纤维在 Fin 1 上平凡）。 -/
example {α : Fin 2 → Fin 2} {γ : Fin 3 → Fin 2}
    (hs1 : ∀ i', α i' = α 0 → i' = 0)
    (hs1' : ∀ i', α i' = α 1 → i' = 1)
    (hs2 : ∀ t', γ t' = γ 0 → t' = 0)
    (hs2' : ∀ t', γ t' = γ 1 → t' = 1)
    (hhole1 : SquareBatch5C.CyclicHole α γ 0 0)
    (hhole2 : SquareBatch5C.CyclicHole α γ 1 1) :
    (0 : Fin 2) = 1 ∧ (0 : Fin 3) = 1 :=
  exceptional_labels_eq rfl hs1 hs1' hs2 hs2' hhole1 hhole2 (Or.inr (by norm_num))

#check @exceptional_labels_eq
#check @comparer_rectangle_eq_zero_of_graph
#check @comparer_forces_of_graph

#print axioms comparer_rectangle_eq_zero_of_graph
#print axioms comparer_forces_of_graph
#check @armPalette
#check @sq_dvd_of_armPalette_inter
#check @sq_dvd_or_mass_le_of_armPalettes
#check @stdAddChar_one_zmod_two
#check @signed_moment_eq_zero_of_binary_pair
#check @lowR_fiber_card_congr_two_of_binary_pair

#print axioms sq_dvd_of_armPalette_inter
#print axioms sq_dvd_or_mass_le_of_armPalettes
#print axioms stdAddChar_one_zmod_two
#print axioms signed_moment_eq_zero_of_binary_pair
#print axioms lowR_fiber_card_congr_two_of_binary_pair
#check @sq_dvd_or_regularGrid220_of_residual'
#check @sq_dvd_or_regularGrid220_of_original'
#check @regularGrid_or_card_eq_of_binary

#print axioms exceptional_labels_eq
#print axioms sq_dvd_or_regularGrid220_of_residual'
#print axioms sq_dvd_or_regularGrid220_of_original'
#print axioms regularGrid_or_card_eq_of_binary

/-! ## 精确残余（不冒充核销）

* §1/§5 shear：p = 2 支已收束为「正则网格 ∨ N = q²r」，
  但 N = q²r 支的入射步与 shear 补集 ψ(f) 三案未做。
  最小缺失命题（纸稿步，未形式化为假设）：N = q²r +
  FullLowStar + 原残余分解下，shear 补集函数 ψ 的三案
  分类及其图铺砌后果。§5 的 Δ 对（顶 p 一步、q 同、
  顶 r s 步的真实 Y 点对）存在性亦未从 binary atlas
  导出——本文件证 Δ 对 ⇒ 带符号矩 ⇒ mod-2 同余。
* §2：comparer 图配置（X 在 lowQ 上为图、lowR = g f）
  与 Δ 对的存在性未从 atlas 导出；原纸稿相对 D²/E²
  分离 + 缺失顶层 annihilation 的系数识别路线未形式化，
  本文件走图配置 Gram 直达矩形。
* §3：palette 等基数 a（上层表计数）与上层表差加性的
  谱导出、shear 补集差避零逐案未形式化；hinter 已导出。
* S3 `AtlasCrossPeriodRow11`（11A）未触碰：其结论四分量
  （PeriodQ X 行非空、PeriodR Y 行非空、CrossAnchor Y/X
  图册切片）在原上下文（LineUnion 立方、纯顶型、
  X.card = p²qr、NoCrossAnchor、周期/交叉析取及四条
  图册输入）下仍无一分量在本文件证明；精确失败蕴含即
  存在满足全部假设而某分量为假的上下文——周期行非空
  与交叉图册供给是纸面缺口，不藏假设、不硬上。
* 原五案（`TilesOfBigCube22011`、`TilesOfSqDvd22011` 等）
  签名未改、未闭合；中心入口零全程未假设。
-/

end PaqBRC.SquareBatch66C1
