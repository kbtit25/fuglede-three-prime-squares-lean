module

public import PaqBRC.SquareBatch64C1
public import PaqBRC.SquareBatch6C

@[expose] public section

/-!
# 三平方 batch65 项 65C1：note-220 原五案 + 214/218 真实输入供给

派单 batch65 C1/C2 节 220 部分，基线 `88016d1`（batch64 集成）。
64C1 已证孔洞二分/比较点/根和/DFT 接收器，本文件补其登记残余中
可闭合的真实组装，不改原五案签名（`SquareBatch11C`），
不假设中心入口 `centerPhase = 0`，无新 supply Prop，无 sorry/axiom。

真证内容：
1. **§1 内投影支 + 全例外支组装**（64C1 残余）：残余循环模型
   （214 分组形 `hmem`）+ 真实 `Y_D` 臂（`FullLowStar`）下，
   臂点顶位标签或内投影（残余中有同 exact H 标签点 ⇒ 纯满
   `D²` 比较 ⇒ `q² ∣ N`，纯顶 q 由残余 `k < q` 经 214 §2 供给）、
   或 generic 孔洞（⇒ `RegularGrid220`，64C1）、或例外孔洞；
   `p, q ≥ 3` 时两不同非中心低位臂点全例外 ⇒ 例外标签唯一
   （64C1）⇒ 同 exact H 标签 ⇒ `q² ∣ N`。合成二分：
   `q² ∣ X.card ∨ RegularGrid220 p q r X`。
   二元例外（`p = 2`）不在此二分内，走 §5。
2. **§2 comparer 本体**：固定 Dtop 上矩
   `∑_f (ζ_F^u)^f ζ_E^{g f} = 0` ⇒ `u ≠ 0`（否则 F 个 E 根和
   非零，64C1）且 `g` 与 `f` 无关（相对 F 分圆系数全等 +
   相位相等 ⇒ 图恒定）。即 Ftop 差非零 + `g_z(e)` 只依赖 `e`
   的矩形输入形。
3. **§5 binary 入射的复数形桥**：二元相位 `±1` 使系数为
   差计数 `a_f - b_f`；全 Galois 模消失 ⇒ 差计数恒定
   （相对分圆）⇒ 总计数 `a_f + b_f` 两两同余 mod 2
   （`a+b ≡ a-b`），无需素理想约化。合成图铺砌。
   从真实谱零点导出该带符号矩形仍是残余（见文末）。

4. **ORIGINAL 214 输入供给**：原残余分解 + 满阶差 ⇒ 残余
   缩放矩零 ⇒ 214 分类本体给循环模型（`hmem` 不再是输入）；
   奇轴纯顶 + 素数整除 `N`。合成原输入二分；全奇最大轴
   `q² ∣ N` 支数值矛盾 ⇒ 正则网格无条件；二元支
   `p = 2, q² ∣ N` + 立方界 ⇒ 精确 `N = q²r`（§5 入口）。

精确残余见文末，不冒充五核心闭合。
-/

namespace PaqBRC.SquareBatch65C1

open Finset PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 坐标恢复小引理 -/

/-- 低位+顶位同 ⇒ p 坐标同。 -/
theorem fst_eq_of_lowP_topP {x y : Sq p q r}
    (h1 : lowP x = lowP y) (h2 : topP x = topP y) : x.1 = y.1 := by
  rw [coordP_eq_cast x, coordP_eq_cast y, h1, h2]

/-- 低位+顶位同 ⇒ r 坐标同。 -/
theorem snd_snd_eq_of_lowR_topR {x y : Sq p q r}
    (h1 : lowR x = lowR y) (h2 : topR x = topR y) : x.2.2 = y.2.2 := by
  rw [coordR_eq_cast x, coordR_eq_cast y, h1, h2]

/-! ## 1. note-220 §1：内投影 / generic / 例外三分支组装 -/

/-- **内投影支**（220 §1 / 218 §3 INSIDE）：臂点 `y` 与残余点
`z ∈ R ⊆ Y` 同 exact H 标签（顶 p、顶 r 同，低 p、r 皆中心）
⇒ 纯满 q 比较 ⇒ `q² ∣ N`（纯顶 q 由调用方供给，
残余 `k < q` 时经 214 §2）。 -/
theorem sq_dvd_of_arm_interior (hq : q.Prime)
    {X Y R : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPure : PureTopQ Y) (hRY : R ⊆ Y)
    {y z : Sq p q r} (hy : y ∈ Y) (hz : z ∈ R)
    (hyP : lowP y = 0) (hyQ : lowQ y ≠ 0) (hyR : lowR y = 0)
    (hzP : lowP z = 0) (hzQ : lowQ z = 0) (hzR : lowR z = 0)
    (htopP : topP y = topP z) (htopR : topR y = topR z) :
    q ^ 2 ∣ X.card :=
  SquareBatch64C1.sq_dvd_of_exceptional_rows hq hs hPure hy (hRY hz)
    (fst_eq_of_lowP_topP (by rw [hyP, hzP]) htopP)
    (snd_snd_eq_of_lowR_topR (by rw [hyR, hzR]) htopR)
    (by rw [hzQ]; exact hyQ)

/-- **例外孔洞 Fin 形转移**：孔洞无混合比较标签 ⇒ `k = 2`
且两涉组皆单点（64C1 `mixed_or_exceptional_of_holeZ` 的
`Fin k` 标签形）。 -/
theorem exceptional_of_hole_no_mixed {k m n : ℕ} (hk : 2 ≤ k)
    {α : Fin m → Fin k} {γ : Fin n → Fin k}
    (hα : Function.Surjective α) (hγ : Function.Surjective γ)
    {i : Fin m} {t : Fin n}
    (hhole : SquareBatch5C.CyclicHole α γ i t)
    (hnomixed : ¬ ∃ i' t', i' ≠ i ∧ t' ≠ t ∧
      ¬ SquareBatch5C.CyclicHole α γ i' t') :
    k = 2 ∧ (∀ i', α i' = α i → i' = i) ∧
      ∀ t', γ t' = γ t → t' = t := by
  haveI : NeZero k := ⟨by omega⟩
  have hα' : Function.Surjective
      (fun i => ((α i).val : ZMod k)) := by
    intro a
    obtain ⟨i, hi⟩ := hα ⟨a.val, ZMod.val_lt a⟩
    refine ⟨i, ?_⟩
    show ((α i).val : ZMod k) = a
    rw [hi]
    exact ZMod.natCast_zmod_val a
  have hγ' : Function.Surjective
      (fun t => ((γ t).val : ZMod k)) := by
    intro a
    obtain ⟨t, ht⟩ := hγ ⟨a.val, ZMod.val_lt a⟩
    refine ⟨t, ?_⟩
    show ((γ t).val : ZMod k) = a
    rw [ht]
    exact ZMod.natCast_zmod_val a
  have hholeZ : SquareBatch64C1.HoleZ
      (fun i => ((α i).val : ZMod k))
      (fun t => ((γ t).val : ZMod k)) i t :=
    (SquareBatch64C1.holeZ_iff_cyclicHole hk).mpr hhole
  rcases SquareBatch64C1.mixed_or_exceptional_of_holeZ hk hα' hγ'
      hholeZ with ⟨i', t', hi', ht', hnot⟩ | ⟨hk2, hs1, hs2⟩
  · exfalso
    apply hnomixed
    refine ⟨i', t', hi', ht', ?_⟩
    intro hhole'
    exact hnot ((SquareBatch64C1.holeZ_iff_cyclicHole hk).mpr hhole')
  · refine ⟨hk2, ?_, ?_⟩
    · intro i' hi'
      apply hs1
      show ((α i').val : ZMod k) = ((α i).val : ZMod k)
      rw [hi']
    · intro t' ht'
      apply hs2
      show ((γ t').val : ZMod k) = ((γ t).val : ZMod k)
      rw [ht']

/-- **220 §1 主二分**（generic hole 正则网格 vs `D² ∣ N`）：
残余循环模型（214 分组，中心低位）+ `FullLowStar` 真实臂 +
每立方 `< q` + `p, q ≥ 3` ⇒ `q² ∣ X.card` 或正则网格。
内投影支与全例外支皆给 `q² ∣ N`（纯顶 q 由残余 `k < q`
经 214 §2 供给，不另假设）；generic 孔洞支给网格（64C1）。
二元例外 `p = 2` 不在此列（§5）。 -/
theorem sq_dvd_or_regularGrid220_of_residual
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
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
  -- 单个臂点三分支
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
          exceptional_of_hole_no_mixed hk hα hγ hhole hmixed
        exact ⟨hk2, hs1, hs2, hhole⟩
    · left
      obtain ⟨z, hzR, hzP, hzR'⟩ :=
        (SquareBatch5C.exists_mem_R_iff_not_hole hp hq hr hk hβ hmem
          hRlow ⟨topP y, topP_lt hp.pos y⟩
          ⟨topR y, topR_lt hr.pos y⟩).mpr hhole
      obtain ⟨hz1, hz2, hz3⟩ := hRlow z hzR
      exact sq_dvd_of_arm_interior hq hs hPure hRY hy hzR hyP hyQ hyR
        hz1 hz2 hz3 hzP.symm hzR'.symm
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
  -- 全例外：两臂点 exact H 标签相同 ⇒ q² ∣ N
  left
  subst hk2
  set i1 : Fin p := ⟨topP y1, topP_lt hp.pos y1⟩ with hi1
  set i2 : Fin p := ⟨topP y2, topP_lt hp.pos y2⟩ with hi2
  set t1 : Fin r := ⟨topR y1, topR_lt hr.pos y1⟩ with ht1
  set t2 : Fin r := ⟨topR y2, topR_lt hr.pos y2⟩ with ht2
  have hαeq : α i1 = α i2 := by
    by_contra hne
    obtain ⟨j, hj1, hj2⟩ :=
      SquareBatch5C.exists_ne_ne_of_three_le hp3 i1 i2
    have hj : α j = α i1 ∨ α j = α i2 := by
      have h1 := (α j).isLt
      have h2 := (α i1).isLt
      have h3 := (α i2).isLt
      have hne' : (α i1).val ≠ (α i2).val :=
        fun h => hne (Fin.ext h)
      rcases (by omega : (α j).val = (α i1).val ∨
          (α j).val = (α i2).val) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hj with h | h
    · exact hj1 (hs1 j h)
    · exact hj2 (hs1' j h)
  have hii : i1 = i2 := (hs1 i2 hαeq.symm).symm
  have hγeq : γ t1 = γ t2 := by
    unfold SquareBatch5C.CyclicHole at hhole1 hhole2
    have h1 := (γ t1).isLt
    have h2 := (γ t2).isLt
    have h3 := (α i1).isLt
    have hαv : (α i1).val = (α i2).val := by rw [hαeq]
    apply Fin.ext
    rcases hhole1 with h | ⟨h, h'⟩ <;>
      rcases hhole2 with h'' | ⟨h'', h'''⟩ <;> omega
  have htt : t1 = t2 := (hs2 t2 hγeq.symm).symm
  have htopP : topP y1 = topP y2 := congrArg Fin.val hii
  have htopR : topR y1 = topR y2 := congrArg Fin.val htt
  exact SquareBatch64C1.sq_dvd_of_exceptional_rows hq hs hPure hy1 hy2
    (fst_eq_of_lowP_topP (by rw [hy1P, hy2P]) htopP)
    (snd_snd_eq_of_lowR_topR (by rw [hy1R, hy2R]) htopR)
    (by rw [hy1Q, hy2Q]; norm_num)

/-! ## 2. note-220 §2：comparer 矩 ⇒ Ftop 差非零 + 图恒定 -/

/-- **comparer 本体**（220 §2）：固定 Dtop 上真实矩
`∑_f (ζ_F^u)^f ζ_E^{g f} = 0`（`u` = Ftop 差，`g f` = Etop 图）
⇒ `u ≠ 0` 且 `g` 与 `f` 无关。`u = 0` 时是 `F` 个原始
`E` 根之和，`E ∤ F` 故非零（64C1）；`u ≠ 0` 时相对 `F`
分圆系数全等给相位相等 ⇒ 图恒定。 -/
theorem comparer_moment_forces {E F : ℕ} [NeZero E] [NeZero F]
    (hE : E.Prime) (hF : F.Prime) (hEF : E ≠ F)
    {g : Fin F → Fin E} {u : ℕ} (hu : u < F)
    (hz : ∑ f : Fin F, (ZMod.stdAddChar (1 : ZMod F) ^ u) ^ f.val *
      (ZMod.stdAddChar (1 : ZMod E)) ^ (g f).val = 0) :
    u ≠ 0 ∧ ∀ f f' : Fin F, g f = g f' := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp only [pow_zero, one_pow, one_mul] at hz
    exact SquareBatch64C1.sum_prime_roots_ne_zero hE
      (fun hdvd => hEF ((Nat.prime_dvd_prime_iff_eq hE hF).mp hdvd))
      hz
  refine ⟨hu0, ?_⟩
  set C : ℕ → ℂ := fun i => if h : i < F then
    (ZMod.stdAddChar (1 : ZMod E)) ^ (g ⟨i, h⟩).val else 0 with hC
  have hCmem : ∀ i < F, C i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod E)} : Set ℂ) := by
    intro i hi
    rw [hC]
    simp only [dif_pos hi]
    exact zeta_pow_mem_adjoin (dvd_refl E) _
  have hz' : ∑ i ∈ range F,
      (ZMod.stdAddChar (1 : ZMod F) ^ u) ^ i * C i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => (ZMod.stdAddChar (1 : ZMod F) ^ u) ^ i * C i) F]
    rw [← hz]
    apply sum_congr rfl
    intro f _
    rw [hC]
    simp only [dif_pos f.isLt]
  have hphase : ∀ f f' : Fin F,
      (ZMod.stdAddChar (1 : ZMod E)) ^ (g f).val =
        (ZMod.stdAddChar (1 : ZMod E)) ^ (g f').val := by
    intro f f'
    have h := coeff_eq_of_prime_sum hF
      ((Nat.coprime_primes hF hE).mpr (Ne.symm hEF)) C hCmem u
      (fun hdvd => hu0 (Nat.eq_zero_of_dvd_of_lt hdvd hu)) hz'
      f.isLt f'.isLt
    rw [hC] at h
    simpa only [dif_pos f.isLt, dif_pos f'.isLt] using h
  obtain ⟨g₀, hg₀⟩ := SquareBatch64C1.graph_const_of_comparer_phase
    (E := E) (A := Unit) (B := Fin F)
    (g := fun _ f => (g f).val)
    (fun _ f => (g f).isLt)
    (fun _ f f' => hphase f f')
  intro f f'
  apply Fin.ext
  rw [hg₀ () f, hg₀ () f']

/-! ## 3. note-220 §3：palette 不交或相交给纯满比较 -/

/-- **palette 二分**（220 §3 无比较支入口）：exact H palette
或两两不交（⇒ 质量界，64C1），或有两 palette 相交；
相交经真实纯满比较给 `q² ∣ N`（谱输入 `hinter`，不在此
冒充导出）时合成 `q² ∣ N ∨ (E-1)·a ≤ E·F`。 -/
theorem sq_dvd_or_mass_le_of_palettes {E F a : ℕ}
    {S : Fin (E - 1) → Finset (Fin E × Fin F)}
    (hcard : ∀ i, (S i).card = a)
    {N q : ℕ}
    (hinter : (∃ i j, i ≠ j ∧ (S i ∩ S j).Nonempty) → q ^ 2 ∣ N) :
    q ^ 2 ∣ N ∨ (E - 1) * a ≤ E * F := by
  by_cases hdisj : Pairwise fun i j => Disjoint (S i) (S j)
  · exact Or.inr (SquareBatch64C1.mass_le_of_disjoint_palettes
      hcard hdisj)
  · left
    apply hinter
    unfold Pairwise at hdisj
    push_neg at hdisj
    obtain ⟨i, j, hij, hnd⟩ := hdisj
    refine ⟨i, j, hij, ?_⟩
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hxi, hxj⟩ := hnd
    exact ⟨x, mem_inter.mpr ⟨hxi, hxj⟩⟩

/-! ## 5. note-220 §5：binary 带符号矩 ⇒ mod-2 同余（复数形） -/

/-- **binary 入射复数桥**（220 §5）：二元相位 `±1` 使每
exact D 坐标系数为差计数 `(a_i : ℂ) - b_i`；一个非零模
消失（Galois 覆盖的任一模，相对分圆给全等）⇒ 差计数恒定
⇒ 总计数 `a_i + b_i` 两两同余 mod 2。无需素理想约化：
`a + b ≡ a - b (mod 2)`。 -/
theorem congr_two_of_binary_signed_mode {D : ℕ} [NeZero D]
    (hD : D.Prime) {a b : ℕ → ℕ} {s : ℕ} (hs : ¬ D ∣ s)
    (hz : ∑ i ∈ range D, (ZMod.stdAddChar (1 : ZMod D) ^ s) ^ i *
      ((a i : ℂ) - (b i : ℂ)) = 0) :
    ∀ i < D, ∀ j < D, a i + b i ≡ a j + b j [MOD 2] := by
  have hCmem : ∀ i < D, ((a i : ℂ) - (b i : ℂ)) ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod 1)} : Set ℂ) := fun i _ =>
    sub_mem (natCast_mem_adjoin _) (natCast_mem_adjoin _)
  intro i hi j hj
  have h := coeff_eq_of_prime_sum hD (Nat.coprime_one_right D)
    (fun i => (a i : ℂ) - (b i : ℂ)) hCmem s hs hz hi hj
  have hInt : (a i : ℤ) - (b i : ℤ) = (a j : ℤ) - (b j : ℤ) := by
    have h2 : ((a i : ℤ) - (b i : ℤ) : ℂ) =
        ((a j : ℤ) - (b j : ℤ) : ℂ) := by
      push_cast
      exact h
    exact_mod_cast h2
  unfold Nat.ModEq
  omega

/-- Bool 纤维计数分解：每 exact 坐标总计数 = 两二元标签
计数之和（§5 的 `a_f + b_f` 真实识别）。 -/
theorem card_filter_fst_eq_add_bool {D : ℕ}
    {X : Finset (Fin D × Bool)} (f : Fin D) :
    (X.filter fun x => x.1 = f).card =
      (X.filter fun x => x.1 = f ∧ x.2 = false).card +
        (X.filter fun x => x.1 = f ∧ x.2 = true).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := X.filter fun x => x.1 = f) (p := fun x => x.2 = false)
  rw [← h]
  congr 1
  · congr 1
    ext x
    simp only [mem_filter]
    tauto
  · congr 1
    ext x
    simp only [mem_filter, Bool.not_eq_false]
    tauto

/-- **binary 图铺砌（带符号矩版）**（220 §5 合成）：带符号
矩消失 + 计数分解 + 总和 `D` 奇 ⇒ 图铺砌（63B3）。
计数分解的 Bool 形由上条供给。 -/
theorem tilesG_of_binary_signed_mode {D : ℕ} [NeZero D]
    (hD : D.Prime) (hDodd : Odd D)
    {Fiber : Type*} [AddCommGroup Fiber]
    {X : Finset (Fin D × Fiber)} {a b : ℕ → ℕ}
    (hcount : ∀ f : Fin D,
      (X.filter fun x => x.1 = f).card = a f.val + b f.val)
    {s : ℕ} (hs : ¬ D ∣ s)
    (hz : ∑ i ∈ range D, (ZMod.stdAddChar (1 : ZMod D) ^ s) ^ i *
      ((a i : ℂ) - (b i : ℂ)) = 0)
    (hsum : ∑ f : Fin D, (X.filter fun x => x.1 = f).card = D) :
    SquareMissing.TilesG X := by
  apply SquareBatch63B3.tilesG_of_congr_two_counts hDodd _ hsum
  intro f f'
  rw [hcount f, hcount f']
  exact congr_two_of_binary_signed_mode hD hs hz f.val f.isLt
    f'.val f'.isLt

/-! ## 214 §2 输入供给：残余模型 ⇒ 两大轴纯顶 -/

/-- **214 §2 合成**：中心残余循环模型 + `k < q`、`k < r`
⇒ `PureTopQ Y ∧ PureTopR Y`（两大轴组重复标签给真纯顶
比较，2A 供给；分类本体 `CyclicClassification214` 仍是
缺口，见文末）。 -/
theorem pureTopQR_of_residual_model
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {Y R : Finset (Sq p q r)} (hRY : R ⊆ Y)
    {k : ℕ} (hk : 2 ≤ k) (hkq : k < q) (hkr : k < r)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hγ : Function.Surjective γ)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      SquareBatch2A.mkTop (p := p) (q := q) (r := r) 0 0 0
          i.val j.val t.val ∈ R ↔
        SquareBatch2A.InCyclicInterval (α i) (β j) (γ t)) :
    PureTopQ Y ∧ PureTopR Y :=
  ⟨SquareBatch2A.pureTopQ_mono hRY
      (SquareBatch2A.pureTopQ_of_cyclicModel hp.pos hq.pos hr.pos
        hk hkq hα hγ hmem),
    SquareBatch2A.pureTopR_mono hRY
      (SquareBatch2A.pureTopR_of_cyclicModel hp.pos hq.pos hr.pos
        hk hkr hα hβ hmem)⟩

/-! ## ORIGINAL 214 输入供给与 §1 数值后果

原五案签名中的残余分解本身供给循环模型：中心立方缩放矩零
（满阶差）减线并缩放矩零 ⇒ 残余一切本原缩放矩零 ⇒ 214
分类本体（3A `cyclicClassification214_proved`，已证）给出
模型。由此 §1 二分不再以 `hmem` 为输入；`q² ∣ N` 支在
全奇最大轴与立方界矛盾（二分只剩网格），二元支给精确
`N = q²r`（§5 入口数值形）。 -/

/-- **残余一切本原缩放矩零**（214 §1 输入，原分解形）。 -/
theorem scaledTopMoment_residual_eq_zero (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X)
    {L R : Finset (Sq p q r)}
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    {u v w : ℕ} (hu : ¬ p ∣ u) (hv : ¬ q ∣ v) (hw : ¬ r ∣ w) :
    SquareBatch2A.scaledTopMoment R u v w = 0 := by
  have hcenter : SquareBatch2A.scaledTopMoment (cube Y 0 0 0) u v w = 0 :=
    SquareBatch2A.scaledTopMoment_cube_eq_zero_of_fullPrim hp hq hr
      hpq hpr hqr hs hX hp.pos hq.pos hr.pos hu hv hw
  have hL0 : SquareBatch2A.scaledTopMoment L u v w = 0 :=
    SquareBatch2A.scaledTopMoment_lineUnion hp hq hr hline hu hv hw
  have hunion' : SquareBatch2A.scaledTopMoment (L ∪ R) u v w = 0 := by
    rw [hunion]; exact hcenter
  rw [SquareBatch2A.scaledTopMoment_union_disjoint hdisj, hL0,
    zero_add] at hunion'
  exact hunion'

/-- **原残余 ⇒ 214 循环模型**（214 §1 本体消费）：
`2 ≤ k ≤ p, q, r`、三轴满射、成员 ⟺ 循环区间、`R ⊆ Y`、
残余低位全中心。 -/
theorem cyclicModel_of_original_residual (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X)
    {L R : Finset (Sq p q r)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ p ∧ k ≤ q ∧ k ≤ r ∧
      ∃ α : Fin p → Fin k, ∃ β : Fin q → Fin k, ∃ γ : Fin r → Fin k,
        Function.Surjective α ∧ Function.Surjective β ∧
          Function.Surjective γ ∧
          (∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
            SquareBatch2A.mkTop (p := p) (q := q) (r := r) 0 0 0
                i.val j.val t.val ∈ R ↔
              SquareBatch2A.InCyclicInterval (α i) (β j) (γ t)) ∧
          R ⊆ Y ∧
          (∀ z ∈ R, lowP z = 0 ∧ lowQ z = 0 ∧ lowR z = 0) := by
  obtain ⟨k, hkp, hkq, hkr, hk2, α, β, γ, hα, hβ, hγ, hmem⟩ :=
    SquareBatch3A.cyclicClassification214_proved hp hq hr hpq hpr hqr
      hp.pos hq.pos hr.pos hR hRne hfree
      (fun u v w hu hv hw =>
        scaledTopMoment_residual_eq_zero hp hq hr hpq hpr hqr hs hX
          hdisj hunion hline hu hv hw)
  exact ⟨k, hk2, hkp, hkq, hkr, α, β, γ, hα, hβ, hγ, hmem,
    fun z hz => (mem_filter.mp (hR hz)).1,
    fun z hz => (mem_filter.mp (hR hz)).2⟩

/-- **奇轴纯顶 + 整除**（214 §2 / 215 / 218 真比较后果）：
每个奇轴在 `Y` 有真纯顶比较且该素数整除 `X.card`。 -/
theorem pureTop_dvd_of_original_residual (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X)
    {L R : Finset (Sq p q r)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty) :
    (p ≠ 2 → PureTopP Y ∧ p ∣ X.card) ∧
      (q ≠ 2 → PureTopQ Y ∧ q ∣ X.card) ∧
      (r ≠ 2 → PureTopR Y ∧ r ∣ X.card) := by
  obtain ⟨k, hk2, hkp, hkq, hkr, α, β, γ, hα, hβ, hγ, hmem, hRY, -⟩ :=
    cyclicModel_of_original_residual hp hq hr hpq hpr hqr hs hX hR
      hdisj hunion hline hfree hRne
  refine ⟨fun hp2 => ?_, fun hq2 => ?_, fun hr2 => ?_⟩
  · have hPure := SquareBatch2A.pureTopP_mono hRY
      (SquareBatch4C.pureTopP_of_cyclicModel_odd hp.pos hq.pos hr.pos
        hk2 hkp (by have := hp.two_le; omega) hα hβ hγ hmem)
    refine ⟨hPure, ?_⟩
    have h := dvd_card_of_pureTopP hp hs.symm hPure
    rwa [← hs.card_eq] at h
  · have hPure := SquareBatch2A.pureTopQ_mono hRY
      (SquareBatch4C.pureTopQ_of_cyclicModel_odd hp.pos hq.pos hr.pos
        hk2 hkq (by have := hq.two_le; omega) hα hβ hγ hmem)
    refine ⟨hPure, ?_⟩
    have h := dvd_card_of_pureTopQ hq hs.symm hPure
    rwa [← hs.card_eq] at h
  · have hPure := SquareBatch2A.pureTopR_mono hRY
      (SquareBatch4C.pureTopR_of_cyclicModel_odd hp.pos hq.pos hr.pos
        hk2 hkr (by have := hr.two_le; omega) hα hβ hγ hmem)
    refine ⟨hPure, ?_⟩
    have h := dvd_card_of_pureTopR hr hs.symm hPure
    rwa [← hs.card_eq] at h

/-- **§1 二分（原输入形）**：原残余分解 + `FullLowStar` +
每立方 `< q` + `3 ≤ p < q` ⇒ `q² ∣ N` 或正则网格
（`k ≤ p < q` 供给二分的 `k < q`）。 -/
theorem sq_dvd_or_regularGrid220_of_original
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp3 : 3 ≤ p) (hpq' : p < q)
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
    cyclicModel_of_original_residual hp hq hr hpq hpr hqr hs hX hR
      hdisj hunion hline hfree hRne
  exact sq_dvd_or_regularGrid220_of_residual hp hq hr hpq hpr hqr
    hp3 (by omega) hs hY hXne hRY hk2 (lt_of_le_of_lt hkp hpq')
    hα hβ hγ hmem hRlow hcube

/-- 每立方 `< q` ⇒ `N ≤ (q-1)·pqr`（立方计数）。 -/
theorem card_le_of_cube_lt {X : Finset (Sq p q r)}
    (hcube : ∀ a b c, (cube X a b c).card < q) :
    X.card ≤ (q - 1) * (p * q * r) :=
  SquareBatch6C.card_le_of_cube_le
    (fun a _ b _ c _ => Nat.le_pred_of_lt (hcube a b c))

/-- **全奇最大轴：网格无条件**（220 §1）：`p, r` 奇、`p < q`、
每立方 `< q` 时 `q² ∣ N` 支与纯标记整除 `p, r ∣ N` 及
立方计数矛盾（`q²pr ∣ N` 但 `N ≤ (q-1)pqr < q²pr`），
二分只剩正则网格。 -/
theorem regularGrid220_of_original_all_odd
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp2 : p ≠ 2) (hr2 : r ≠ 2) (hpq' : p < q)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hXne : X.Nonempty)
    {L R : Finset (Sq p q r)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty)
    (hcube : ∀ a b c, (cube X a b c).card < q) :
    SquareBatch4C.RegularGrid220 p q r X := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rcases sq_dvd_or_regularGrid220_of_original hp hq hr hpq hpr hqr
      hp3 hpq' hs hX hY hXne hR hdisj hunion hline hfree hRne hcube with
    hsq | hgrid
  · exfalso
    obtain ⟨hP, -, hR'⟩ := pureTop_dvd_of_original_residual hp hq hr
      hpq hpr hqr hs hX hR hdisj hunion hline hfree hRne
    have hpD : p ∣ X.card := (hP hp2).2
    have hrD : r ∣ X.card := (hR' hr2).2
    have hcop1 : Nat.Coprime (q ^ 2) p :=
      Nat.Coprime.pow_left 2 ((Nat.coprime_primes hq hp).mpr
        (Ne.symm hpq))
    have h1 : q ^ 2 * p ∣ X.card :=
      hcop1.mul_dvd_of_dvd_of_dvd hsq hpD
    have hcop2 : Nat.Coprime (q ^ 2 * p) r :=
      Nat.Coprime.mul_left
        (((Nat.coprime_primes hq hr).mpr hqr).pow_left 2)
        ((Nat.coprime_primes hp hr).mpr hpr)
    have h2 : q ^ 2 * p * r ∣ X.card :=
      hcop2.mul_dvd_of_dvd_of_dvd h1 hrD
    have hNpos : 0 < X.card := card_pos.mpr hXne
    have hge : q ^ 2 * p * r ≤ X.card := Nat.le_of_dvd hNpos h2
    have hle := card_le_of_cube_lt hcube
    have hspos : 0 < q * (p * r) :=
      Nat.mul_pos hq.pos (Nat.mul_pos hp.pos hr.pos)
    have hlt : (q - 1) * (p * q * r) < q ^ 2 * p * r := by
      have e1 : p * q * r = q * (p * r) := by ring
      have e2 : q ^ 2 * p * r = q * (q * (p * r)) := by ring
      rw [e1, e2]
      exact (Nat.mul_lt_mul_right hspos).mpr (by have := hq.two_le; omega)
    omega
  · exact hgrid

/-- **二元例外精确基数**（220 §5 入口）：`p = 2`、`r` 奇、
`q² ∣ N`、每立方 `< q` ⇒ `N = q²·r`（`q²r ∣ N` 且
`N ≤ (q-1)·2qr < 2q²r`）。§5 入射/shear 在此基数上展开。 -/
theorem card_eq_sq_mul_of_binary
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp2 : p = 2) (hr2 : r ≠ 2)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hXne : X.Nonempty)
    {L R : Finset (Sq p q r)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty)
    (hsq : q ^ 2 ∣ X.card)
    (hcube : ∀ a b c, (cube X a b c).card < q) :
    X.card = q ^ 2 * r := by
  obtain ⟨-, -, hR'⟩ := pureTop_dvd_of_original_residual hp hq hr
    hpq hpr hqr hs hX hR hdisj hunion hline hfree hRne
  have hrD : r ∣ X.card := (hR' hr2).2
  have hcop : Nat.Coprime (q ^ 2) r :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hq hr).mpr hqr)
  have hdvd : q ^ 2 * r ∣ X.card :=
    hcop.mul_dvd_of_dvd_of_dvd hsq hrD
  obtain ⟨t, ht⟩ := hdvd
  have hNpos : 0 < X.card := card_pos.mpr hXne
  have hle := card_le_of_cube_lt hcube
  have hq2 : 2 ≤ q := hq.two_le
  have htpos : 0 < t := by
    by_contra h
    push_neg at h
    interval_cases t
    rw [ht] at hNpos
    simp at hNpos
  have ht1 : t = 1 := by
    by_contra h
    have ht2 : 2 ≤ t := by omega
    rw [ht, hp2] at hle
    have hspos : 0 < q * r := Nat.mul_pos hq.pos hr.pos
    have hlt : (q - 1) * (2 * q * r) < 2 * (q ^ 2 * r) := by
      have e1 : 2 * q * r = 2 * (q * r) := by ring
      have e2 : q ^ 2 * r = q * (q * r) := by ring
      rw [e1, e2]
      have h1 : (q - 1) * (2 * (q * r)) = 2 * ((q - 1) * (q * r)) := by
        ring
      rw [h1]
      exact (Nat.mul_lt_mul_left (by norm_num : 0 < 2)).mpr
        ((Nat.mul_lt_mul_right hspos).mpr (by have := hq.two_le; omega))
    have hge2 : 2 * (q ^ 2 * r) ≤ q ^ 2 * r * t := by
      have h := Nat.mul_le_mul_left (q ^ 2 * r) ht2
      calc 2 * (q ^ 2 * r) = q ^ 2 * r * 2 := by ring
        _ ≤ q ^ 2 * r * t := h
    omega
  rw [ht, ht1, mul_one]

/-! ## 真调用例与验收 -/

/-- 真例：§5 带符号矩（`D = 3`，`a = b ≡ 1` 差计数零）。 -/
example : ∀ i < 3, ∀ j < 3, 1 + 1 ≡ 1 + 1 [MOD 2] := by
  intro i hi j hj
  have h := congr_two_of_binary_signed_mode (D := 3) (by norm_num)
    (a := fun _ => 1) (b := fun _ => 1) (s := 1) (by norm_num)
    (by simp)
  exact h i hi j hj

/-- 真例：§3 palette 二分（`E = 3, F = 5`，相交支给整除）。 -/
example {S : Fin 2 → Finset (Fin 3 × Fin 5)}
    (hcard : ∀ i, (S i).card = 7)
    (hinter : (∃ i j, i ≠ j ∧ (S i ∩ S j).Nonempty) → 11 ^ 2 ∣ 121) :
    11 ^ 2 ∣ 121 ∨ (3 - 1) * 7 ≤ 3 * 5 :=
  sq_dvd_or_mass_le_of_palettes hcard hinter

/-- 真例：Bool 计数分解（单坐标两标签各一点）。 -/
example : (({(0, false), (0, true)} : Finset (Fin 1 × Bool)).filter
      fun x => x.1 = 0).card = 2 := by
  have h := card_filter_fst_eq_add_bool
    (X := ({(0, false), (0, true)} : Finset (Fin 1 × Bool))) 0
  rw [h]
  decide

/-- 真例：立方计数界（`p=2,q=5,r=3`，每立方 `< 5`）。 -/
example {X : Finset (Sq 2 5 3)}
    (hcube : ∀ a b c, (cube X a b c).card < 5) :
    X.card ≤ (5 - 1) * (2 * 5 * 3) :=
  card_le_of_cube_lt hcube

#check @fst_eq_of_lowP_topP
#check @snd_snd_eq_of_lowR_topR
#check @sq_dvd_of_arm_interior
#check @exceptional_of_hole_no_mixed
#check @sq_dvd_or_regularGrid220_of_residual
#check @comparer_moment_forces
#check @sq_dvd_or_mass_le_of_palettes
#check @congr_two_of_binary_signed_mode
#check @card_filter_fst_eq_add_bool
#check @tilesG_of_binary_signed_mode
#check @pureTopQR_of_residual_model
#check @scaledTopMoment_residual_eq_zero
#check @cyclicModel_of_original_residual
#check @pureTop_dvd_of_original_residual
#check @sq_dvd_or_regularGrid220_of_original
#check @card_le_of_cube_lt
#check @regularGrid220_of_original_all_odd
#check @card_eq_sq_mul_of_binary

#print axioms fst_eq_of_lowP_topP
#print axioms snd_snd_eq_of_lowR_topR
#print axioms sq_dvd_of_arm_interior
#print axioms exceptional_of_hole_no_mixed
#print axioms sq_dvd_or_regularGrid220_of_residual
#print axioms comparer_moment_forces
#print axioms sq_dvd_or_mass_le_of_palettes
#print axioms congr_two_of_binary_signed_mode
#print axioms card_filter_fst_eq_add_bool
#print axioms tilesG_of_binary_signed_mode
#print axioms pureTopQR_of_residual_model
#print axioms scaledTopMoment_residual_eq_zero
#print axioms cyclicModel_of_original_residual
#print axioms pureTop_dvd_of_original_residual
#print axioms sq_dvd_or_regularGrid220_of_original
#print axioms card_le_of_cube_lt
#print axioms regularGrid220_of_original_all_odd
#print axioms card_eq_sq_mul_of_binary

/-! ## 精确残余（不冒充核销）

* §1：残余循环模型已由原分解供给（214 分类本体 3A 已证，
  本文件 `cyclicModel_of_original_residual`）；每立方 `< q`
  在 `q` 非最大轴时仍是输入（`q` 最大且 `≥ 5` 时 6C 立方界
  供给），`FullLowStar` 是原签名输入。二分覆盖 `p, q ≥ 3`；
  二元例外 `p = 2` 不在二分内（例外唯一需 `r ≥ 3` 对称步），
  但 `q² ∣ N` 时精确基数 `N = q²r` 已证；其入射步见 §5、
  shear 补集逐案未做。S3 `AtlasCrossPeriodRow11` 若 B1 不能
  绕开仍是 actual crossing 纸面问题：精确失败蕴含为周期行
  非空 + 交叉图册供给，本文件未藏假设、未触碰。
* §2：comparer 矩形 `∑_f (ζ_F^u)^f ζ_E^{g f} = 0` 从真实
  谱零点经相对 `D², E²` 分离与缺失顶层 annihilation 的
  系数识别未形式化；本文件证矩形 ⇒ `u ≠ 0` + 图恒定。
* §3：palette 相交 ⇒ 纯满比较（`hinter`）的谱导出、
  上层表差加性的谱导出、shear 补集差避零逐案未形式化。
* §5：带符号矩从真实 `F¹D²/F¹D¹` 零点（Galois 覆盖 +
  二元相位 `±1` 识别 + exact D 坐标计数分解）导出未
  形式化；本文件证带符号矩 ⇒ mod-2 同余 ⇒ 图铺砌，
  绕开素理想约化。shear 补集 `ψ(f)` 三案未做。
* 原五案（`TilesOfBigCube22011` 等）签名未改、未闭合；
  中心入口零全程未假设。
-/

end PaqBRC.SquareBatch65C1
