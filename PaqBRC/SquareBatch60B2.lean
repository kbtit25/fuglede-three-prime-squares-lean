module

public import PaqBRC.SquareBatch59B2

@[expose] public section

/-!
# 三平方 batch60 项 60B2：note-219 立方 `≥3` 原硬核

派单：batch60 60B2（基线 batch59 `741f0d2`）。目标原核心
`SquareBatch11C.Modal219CubeCore11`（note-219 §2）。59B2 已两点/
半值真排，残余登记为立方 `≥3` 时 sum-zero 子空间维数 `≥2`、
`P_A` 真投影分裂。本批用原比较的均匀臂入口把分裂定死：

1. **均匀臂立方内 off-diagonal 入口恒定（rank-one 压缩）**：
   同低位两点 `x ≠ z`、本轴顶位不同、本轴臂均匀时，
   `entry X (arm_i Y) x z = -aCount_i / |X|`。经 `ePt` 桥到
   Pt 模型 `charPi_sameLow`：臂内其余两轴低位为零，相位只剩
   本轴 `(ωroot ℓ_i ^ e) ^ low_i y`，和即 `armPhaseSum`，
   均匀给出 `-aCount_i`（`armPhaseSum_uniform` 真消费）。
   对角入口 `|arm_i|/|X| = (ℓ_i-1)·aCount_i/|X|`，故压缩矩阵
   在立方 sum-zero 子空间上是标量 `λ_i = ℓ_i·aCount_i/|X|`，
   不是任意投影分裂——`≥3` 立方不需要第二立方排除分裂。
2. **pair 差向量是真特征向量（任意立方大小 `≥2`，含 `≥3`）**：
   常顶轴 `B`、selected 臂 `A`、另一活跃臂 `C`（59B2 三种
   常顶轴的同一排列）：立方外 `A` 列恒定（own 消失 + selected
   entries + 分拆和，与 59B2 `pair_dichotomy` 同一论证，但
   立方内其余点由 1 的 off-diagonal 恒定处理，不再要求立方
   恰二点）；立方内 `P_A (e_c - e_m) = λ_A (e_c - e_m)`，
   立方外为零。mask 方程 `|X| = ℓ_A·aCount_A + ℓ_C·aCount_C`
   （同低位对顶差型恰 `{A,C}`）+ `aCount > 0` 给
   `λ_A ∈ (0,1)`，即原核心结论形特征向量。
3. **`Modal219CubeCore11` 本体闭合**：公共轴数据给见证立方
   的常顶轴，2 直接给出结论；核心的其余数据假设（mask 分支、
   均匀/不等式分支、Extra11）不需消费——均匀与 mask 方程由
   立方内真实同低位对经 `mask_sq` 现场导出，分支自动对齐。
   这同时核销 59B2 登记的恰二点 off-pair 残余（同一证明
   对 `≥2` 成立，`≥3` 为推论，不把二点接收器误算供给：
   立方内第三点起的入口由 1 真算）。

不改原命题/定义、不加假设、无新造 supply。顶层正反仍条件，
不标三平方过 Lean；219 单点核心（全立方 `≤1`）不在本项。
-/

namespace PaqBRC.SquareBatch60B2

open Finset PaqBRC.SquareBranches
open PaqBRC.SquareBatch2B (proj ind)
open PaqBRC.SquareBatch58B2 (entry)
open PaqBRC.SquareBatch59B2 (pairVec)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 臂像与均匀臂 off-diagonal 入口 -/

/-- P 臂经 `ePt` 的像是 Pt 模型 0 轴臂格。 -/
theorem armP_image_ePt {Y : Finset (Sq p q r)} :
    (armP Y).image SquareStar.ePt =
      SquareStar.armCell (Y.image SquareStar.ePt) 0 := by
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hyY, hQ, hR, hP⟩ := mem_filter.mp hy
    refine SquareStar.mem_armCell.mpr ⟨mem_image_of_mem _ hyY, ?_, ?_⟩
    · rw [ne_eq, SquareBatch2B.lowZ_ePt_eq_zero_iff]
      simpa using hP
    · intro j hj
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
      fin_cases j
      · exact absurd rfl hj
      · simpa using hQ
      · simpa using hR
  · intro hz
    obtain ⟨hzY, hz0, hzother⟩ := SquareStar.mem_armCell.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hzY
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hy, ?_, ?_, ?_⟩)
    · have h := hzother 1 (by decide)
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff] at h
      simpa using h
    · have h := hzother 2 (by decide)
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff] at h
      simpa using h
    · intro h0
      apply hz0
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
      simpa using h0

/-- Q 臂经 `ePt` 的像是 Pt 模型 1 轴臂格。 -/
theorem armQ_image_ePt {Y : Finset (Sq p q r)} :
    (armQ Y).image SquareStar.ePt =
      SquareStar.armCell (Y.image SquareStar.ePt) 1 := by
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hyY, hP, hR, hQ⟩ := mem_filter.mp hy
    refine SquareStar.mem_armCell.mpr ⟨mem_image_of_mem _ hyY, ?_, ?_⟩
    · rw [ne_eq, SquareBatch2B.lowZ_ePt_eq_zero_iff]
      simpa using hQ
    · intro j hj
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
      fin_cases j
      · simpa using hP
      · exact absurd rfl hj
      · simpa using hR
  · intro hz
    obtain ⟨hzY, hz0, hzother⟩ := SquareStar.mem_armCell.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hzY
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hy, ?_, ?_, ?_⟩)
    · have h := hzother 0 (by decide)
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff] at h
      simpa using h
    · have h := hzother 2 (by decide)
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff] at h
      simpa using h
    · intro h0
      apply hz0
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
      simpa using h0

/-- R 臂经 `ePt` 的像是 Pt 模型 2 轴臂格。 -/
theorem armR_image_ePt {Y : Finset (Sq p q r)} :
    (armR Y).image SquareStar.ePt =
      SquareStar.armCell (Y.image SquareStar.ePt) 2 := by
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hyY, hP, hQ, hR⟩ := mem_filter.mp hy
    refine SquareStar.mem_armCell.mpr ⟨mem_image_of_mem _ hyY, ?_, ?_⟩
    · rw [ne_eq, SquareBatch2B.lowZ_ePt_eq_zero_iff]
      simpa using hR
    · intro j hj
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
      fin_cases j
      · simpa using hP
      · simpa using hQ
      · exact absurd rfl hj
  · intro hz
    obtain ⟨hzY, hz0, hzother⟩ := SquareStar.mem_armCell.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hzY
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hy, ?_, ?_, ?_⟩)
    · have h := hzother 0 (by decide)
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff] at h
      simpa using h
    · have h := hzother 1 (by decide)
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff] at h
      simpa using h
    · intro h0
      apply hz0
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
      simpa using h0

/-- **均匀臂 off-diagonal 入口（轴对称版）**：同低位、本轴顶位
不同、本轴臂均匀 ⇒ 入口恒为 `-aCount_i / |X|`。相位和经
`charPi_sameLow` 化为 `armPhaseSum`，均匀给出 `-aCount_i`。 -/
theorem entry_arm_of_uniform {i : Fin 3} {X Y A : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hAimage : A.image SquareStar.ePt =
      SquareStar.armCell (Y.image SquareStar.ePt) i)
    (hAother : ∀ y ∈ A, ∀ j : Fin 3, j ≠ i →
      SquareStar.lowZ j (SquareStar.ePt y) = 0)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) i)
    {x z : Sq p q r} (hz : z ∈ X)
    (hlowP : lowP x = lowP z) (hlowQ : lowQ x = lowQ z)
    (hlowR : lowR x = lowR z)
    (htop : ![topP x, topQ x, topR x] i ≠
      ![topP z, topQ z, topR z] i) :
    entry X A x z = (X.card : ℂ)⁻¹ *
      (-(SquareStar.aCount (Y.image SquareStar.ePt) i : ℂ)) := by
  have hℓpos : 0 < ![p, q, r] i := by
    fin_cases i <;> simp [hp.pos, hq.pos, hr.pos]
  set e : ℕ := SquareStar.topDiffNat (![p, q, r] i)
    (SquareStar.topF i (SquareStar.ePt z))
    (SquareStar.topF i (SquareStar.ePt x)) with hedef
  have he_ne : e ≠ 0 := by
    rw [hedef, Ne,
      SquareStar.topDiffNat_eq_zero_iff hℓpos]
    intro h
    apply htop
    have hval := congrArg Fin.val h
    rw [SquareBatch2B.topF_ePt_val, SquareBatch2B.topF_ePt_val]
      at hval
    exact hval.symm
  have he_lt : e < ![p, q, r] i :=
    SquareStar.topDiffNat_lt hℓpos _ _
  have hsum : ∑ y ∈ A, productChar x y * star (productChar z y) =
      -(SquareStar.aCount (Y.image SquareStar.ePt) i : ℂ) := by
    have hterm : ∀ y ∈ A,
        productChar x y * star (productChar z y) =
          (SquareStar.ωroot (![p, q, r] i) ^ e) ^
            (SquareStar.lowZ i (SquareStar.ePt y)).val := by
      intro y hy
      have h1 : productChar x y * star (productChar z y) =
          SquareStar.charPi
            (SquareStar.ePt x - SquareStar.ePt z)
            (SquareStar.ePt y) := by
        rw [← SquareStar.ePt_sub, SquareStar.charPi_ePt,
          SquareStar.productChar_sub_left]
        ring
      have hlow : ∀ j : Fin 3,
          SquareStar.lowZ j (SquareStar.ePt z) =
            SquareStar.lowZ j (SquareStar.ePt x) := by
        intro j
        apply ZMod.val_injective
        rw [SquareBatch2B.lowZ_ePt_val',
          SquareBatch2B.lowZ_ePt_val']
        fin_cases j <;> simp [hlowP, hlowQ, hlowR]
      rw [h1, SquareStar.charPi_sameLow hlow]
      apply Finset.prod_eq_single i
      · intro j _ hji
        rw [hAother y hy j hji]
        simp
      · intro hi
        simp at hi
    rw [sum_congr rfl hterm]
    have hphase : ∑ y ∈ A, (SquareStar.ωroot (![p, q, r] i) ^ e) ^
          (SquareStar.lowZ i (SquareStar.ePt y)).val =
        SquareStar.armPhaseSum (Y.image SquareStar.ePt) i e := by
      unfold SquareStar.armPhaseSum
      rw [← hAimage,
        Finset.sum_image
          (fun a _ b _ h => SquareStar.ePt_injective h)]
    rw [hphase,
      SquareStar.armPhaseSum_uniform
        (SquareBatch2B.primes_vec hp hq hr) he_ne he_lt huni]
  rw [SquareBatch58B2.entry_formula hz, hsum]

/-- P 臂 off-diagonal 入口：同低位、`topP` 不同、0 轴均匀。 -/
theorem entry_armP_of_uniform {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    {x z : Sq p q r} (hz : z ∈ X)
    (hlowP : lowP x = lowP z) (hlowQ : lowQ x = lowQ z)
    (hlowR : lowR x = lowR z) (htop : topP x ≠ topP z) :
    entry X (armP Y) x z = (X.card : ℂ)⁻¹ *
      (-(SquareStar.aCount (Y.image SquareStar.ePt) 0 : ℂ)) := by
  apply entry_arm_of_uniform hp hq hr armP_image_ePt _ huni hz
    hlowP hlowQ hlowR (by simpa using htop)
  intro y hy j hj
  obtain ⟨-, hQ, hR, -⟩ := mem_filter.mp hy
  rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
  fin_cases j
  · exact absurd rfl hj
  · simpa using hQ
  · simpa using hR

/-- Q 臂 off-diagonal 入口：同低位、`topQ` 不同、1 轴均匀。 -/
theorem entry_armQ_of_uniform {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    {x z : Sq p q r} (hz : z ∈ X)
    (hlowP : lowP x = lowP z) (hlowQ : lowQ x = lowQ z)
    (hlowR : lowR x = lowR z) (htop : topQ x ≠ topQ z) :
    entry X (armQ Y) x z = (X.card : ℂ)⁻¹ *
      (-(SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℂ)) := by
  apply entry_arm_of_uniform hp hq hr armQ_image_ePt _ huni hz
    hlowP hlowQ hlowR (by simpa using htop)
  intro y hy j hj
  obtain ⟨-, hP, hR, -⟩ := mem_filter.mp hy
  rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
  fin_cases j
  · simpa using hP
  · exact absurd rfl hj
  · simpa using hR

/-- R 臂 off-diagonal 入口：同低位、`topR` 不同、2 轴均匀。 -/
theorem entry_armR_of_uniform {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    {x z : Sq p q r} (hz : z ∈ X)
    (hlowP : lowP x = lowP z) (hlowQ : lowQ x = lowQ z)
    (hlowR : lowR x = lowR z) (htop : topR x ≠ topR z) :
    entry X (armR Y) x z = (X.card : ℂ)⁻¹ *
      (-(SquareStar.aCount (Y.image SquareStar.ePt) 2 : ℂ)) := by
  apply entry_arm_of_uniform hp hq hr armR_image_ePt _ huni hz
    hlowP hlowQ hlowR (by simpa using htop)
  intro y hy j hj
  obtain ⟨-, hP, hQ, -⟩ := mem_filter.mp hy
  rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
  fin_cases j
  · simpa using hP
  · simpa using hQ
  · exact absurd rfl hj

/-! ## 2. 抽象立方 pair 特征向量（任意立方大小） -/

/-- **立方 pair 特征向量（抽象三臂）**：`B` 常顶臂、`A` selected
臂、`C` 另一活跃臂；`A` 入口在立方内对角恒 `δ`、off-diagonal
恒 `β`（含立方第三点起），`λ = δ - β ∈ (0,1)`。则
`pairVec c m` 是 `P_A` 的特征向量——原核心结论形。立方外
`A` 列恒定与 59B2 `pair_dichotomy` 同一论证（own/selected/
分拆），立方内点由 off-diagonal 恒定处理，不要求恰二点。 -/
theorem modal_conclusion_of_cube_pair {X Y A B C : Finset (Sq p q r)}
    (lA lB lC : Sq p q r → ℕ)
    (_hs : IsSpectralPair X Y) (hAY : A ⊆ Y)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hpart : ∀ w : Sq p q r → ℂ, ∀ x ∈ X,
      proj X A w x + proj X B w x + proj X C w x = w x)
    (hownA : ∀ x ∈ X, ∀ z ∈ X, lA x ≠ lA z → entry X A x z = 0)
    (hownB : ∀ x ∈ X, ∀ z ∈ X, lB x ≠ lB z → entry X B x z = 0)
    (hownC : ∀ x ∈ X, ∀ z ∈ X, lC x ≠ lC z → entry X C x z = 0)
    (hlowA : lA c = lA m) (hlowB : lB c = lB m)
    (hlowC : lC c = lC m)
    (hrowB : ∀ x : Sq p q r, entry X B c x = entry X B m x)
    (hselected : ∀ x ∈ X, lA x = lA c → lC x = lC c →
      lB x ≠ lB c → entry X A x c = entry X A x m)
    {β δ : ℂ} {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlam : (lam : ℂ) = δ - β)
    (hdiagc : entry X A c c = δ) (hdiagm : entry X A m m = δ)
    (hoffcm : entry X A c m = β) (hoffmc : entry X A m c = β)
    (hoffcube : ∀ t ∈ X, lA t = lA c → lB t = lB c → lC t = lC c →
      t ≠ c → t ≠ m → entry X A t c = β ∧ entry X A t m = β) :
    ∃ A' : Finset (Sq p q r), A' ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, proj X A' w x = (α : ℂ) * w x := by
  classical
  -- 常顶臂列恒定（Hermitian + 行常数）
  have hBcol : ∀ x ∈ X, entry X B x c = entry X B x m := by
    intro x hx
    rw [← SquareBatch58B2.entry_hermitian hc hx, hrowB x,
      SquareBatch58B2.entry_hermitian hm hx]
  -- 分拆入口和为零（x ≠ z）
  have hsum0 : ∀ x ∈ X, ∀ z ∈ X, x ≠ z →
      entry X A x z + entry X B x z + entry X C x z = 0 := by
    intro x hx z hz hxz
    have h := hpart (ind {z}) x hx
    simpa [entry, ind, hxz] using h
  -- 立方外 A 列恒定
  have hAcol_out : ∀ x ∈ X, x ≠ c → x ≠ m →
      ¬ (lA x = lA c ∧ lB x = lB c ∧ lC x = lC c) →
      entry X A x c = entry X A x m := by
    intro x hx hxc hxm hnot
    by_cases hAe : lA x = lA c
    · by_cases hBe : lB x = lB c
      · by_cases hCe : lC x = lC c
        · exact absurd ⟨hAe, hBe, hCe⟩ hnot
        · have hC1 : entry X C x c = 0 := hownC x hx c hc hCe
          have hC2 : entry X C x m = 0 :=
            hownC x hx m hm (by rw [← hlowC]; exact hCe)
          have h1 := hsum0 x hx c hc hxc
          have h2 := hsum0 x hx m hm hxm
          rw [hC1, add_zero] at h1
          rw [hC2, add_zero] at h2
          linear_combination h1 - h2 - hBcol x hx
      · by_cases hCe : lC x = lC c
        · exact hselected x hx hAe hCe hBe
        · have hB1 : entry X B x c = 0 := hownB x hx c hc hBe
          have hB2 : entry X B x m = 0 :=
            hownB x hx m hm (by rw [← hlowB]; exact hBe)
          have hC1 : entry X C x c = 0 := hownC x hx c hc hCe
          have hC2 : entry X C x m = 0 :=
            hownC x hx m hm (by rw [← hlowC]; exact hCe)
          have h1 := hsum0 x hx c hc hxc
          have h2 := hsum0 x hx m hm hxm
          rw [hB1, hC1, add_zero, add_zero] at h1
          rw [hB2, hC2, add_zero, add_zero] at h2
          rw [h1, h2]
    · have h1 : entry X A x c = 0 := hownA x hx c hc hAe
      have h2 : entry X A x m = 0 :=
        hownA x hx m hm (by rw [← hlowA]; exact hAe)
      rw [h1, h2]
  refine ⟨A, hAY, pairVec c m, lam, hlam0, hlam1, ⟨c, hc, ?_⟩, ?_⟩
  · simp [pairVec, ind, hcm]
  · intro x hx
    have hproj : proj X A (pairVec c m) x =
        entry X A x c - entry X A x m :=
      SquareBatch59B2.proj_sub_vec (ind {c}) (ind {m}) x
    rw [hproj]
    by_cases hxc : x = c
    · subst x
      rw [hdiagc, hoffcm]
      simp [pairVec, ind, hcm]
      exact hlam.symm
    · by_cases hxm : x = m
      · subst x
        rw [hoffmc, hdiagm]
        simp [pairVec, ind, Ne.symm hcm]
        rw [hlam]
        ring
      · by_cases hcube : lA x = lA c ∧ lB x = lB c ∧ lC x = lC c
        · obtain ⟨h1, h2⟩ := hoffcube x hx hcube.1 hcube.2.1
            hcube.2.2 hxc hxm
          rw [h1, h2, sub_self]
          simp [pairVec, ind, hxc, hxm]
        · rw [hAcol_out x hx hxc hxm hcube, sub_self]
          simp [pairVec, ind, hxc, hxm]

/-! ## 3. 三常顶轴实例化（mask 现场导出均匀与方程） -/

/-- **Q 常顶立方 ⇒ 219 结论形**：selected 臂 P，特征值
`p·aCount_0/|X| ∈ (0,1)`（mask 顶差型 `{0,2}`）。 -/
theorem modal_conclusion_of_topQ_const_cube {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoR : ¬ PureTopR X)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m)
    (hconstQ : ∀ t ∈ X, lowP t = lowP c → lowQ t = lowQ c →
      lowR t = lowR c → topQ t = topQ c) :
    ∃ A' : Finset (Sq p q r), A' ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, proj X A' w x = (α : ℂ) * w x := by
  have htopQ : topQ c = topQ m := by
    rw [← hconstQ c hc rfl rfl rfl,
      hconstQ m hm hlowP.symm hlowQ.symm hlowR.symm]
  have htopP : topP c ≠ topP m :=
    SquareBatch59B2.topP_ne_of_topQ_const hnoR hc hm hcm
      hlowP hlowQ hlowR htopQ
  have htopR : topR c ≠ topR m :=
    SquareBatch59B2.topR_ne_of_topQ_const hnoP hc hm hcm
      hlowP hlowQ hlowR htopQ
  obtain ⟨-, huni, hcardY⟩ := SquareBatch2B.mask_sq hp hq hr
    hpq hpr hqr hs hY hc hm hcm hlowP hlowQ hlowR
  have hS : SquareBatch2B.topDiffSet c m = {0, 2} := by
    ext i
    fin_cases i <;>
      simp [SquareBatch2B.mem_topDiffSet, htopP, htopQ, htopR]
  rw [hS] at huni hcardY
  have huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0 :=
    huni 0 (by simp)
  have ha0pos : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha2pos : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  have hN : X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    have hsum : ∑ i ∈ ({0, 2} : Finset (Fin 3)),
        ![p, q, r] i * SquareStar.aCount (Y.image SquareStar.ePt) i =
        p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
          r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
      simp
    have hcard := hs.card_eq
    omega
  have hXpos : (0 : ℝ) < X.card :=
    by exact_mod_cast card_pos.mpr ⟨c, hc⟩
  have hlam0 : 0 < (p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :
      ℝ) / X.card :=
    div_pos (by exact_mod_cast Nat.mul_pos hp.pos ha0pos) hXpos
  have hlam1 : (p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :
      ℝ) / X.card < 1 := by
    rw [div_lt_one hXpos]
    exact_mod_cast (by
      have h := Nat.mul_pos hr.pos ha2pos
      omega : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 <
        X.card)
  have harmcard : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    have h := SquareStar.armTot_uniform huni0
    rw [SquareBatch2B.armTot_image_ePt_zero] at h
    simpa using h
  have hlam : (((p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :
        ℝ) / X.card : ℝ) : ℂ) =
      ((armP Y).card : ℂ) / (X.card : ℂ) -
        (X.card : ℂ)⁻¹ *
          (-(SquareStar.aCount (Y.image SquareStar.ePt) 0 : ℂ)) := by
    rw [harmcard]
    have hXne : (X.card : ℂ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨c, hc⟩).ne'
    push_cast [Nat.cast_sub (show 1 ≤ p from hp.pos)]
    field_simp
    ring
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY.1
  exact modal_conclusion_of_cube_pair (A := armP Y) (B := armQ Y)
    (C := armR Y) lowP lowQ lowR hs
    (Finset.filter_subset _ _) hc hm hcm
    (fun w x hx => SquareBatch11C.proj_arm_sum_of_centerless hs
      hY.1 hcenter w hx)
    (fun x hx z hz h => hproj.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.2.1 x hx z hz h)
    hlowP hlowQ hlowR
    (fun x => hproj.2.2.2.2.2.1 (ind {x}) c m hlowP hlowQ hlowR
      htopQ)
    (fun x hx hPx hRx hQx =>
      SquareBatch54B.actual_inactive_Q_selected_entries_eq
        hp hq hr hpq hpr hqr hs hY.1 hcenter hx hc hm
        hPx (by rw [hPx, hlowP]) hRx (by rw [hRx, hlowR]) hQx
        hlowQ htopP htopR)
    hlam0 hlam1 hlam
    (SquareBatch58B2.entry_diag hc)
    (SquareBatch58B2.entry_diag hm)
    (entry_armP_of_uniform hp hq hr huni0 hm hlowP hlowQ hlowR
      htopP)
    (entry_armP_of_uniform hp hq hr huni0 hc hlowP.symm hlowQ.symm
      hlowR.symm (Ne.symm htopP))
    (fun t ht htP htQ htR htc htm => by
      have htopQt : topQ t = topQ c := hconstQ t ht htP htQ htR
      have htopPt_c : topP t ≠ topP c :=
        SquareBatch59B2.topP_ne_of_topQ_const hnoR ht hc htc
          htP htQ htR htopQt
      have htopPt_m : topP t ≠ topP m :=
        SquareBatch59B2.topP_ne_of_topQ_const hnoR ht hm htm
          (by rw [htP, hlowP]) (by rw [htQ, hlowQ])
          (by rw [htR, hlowR]) (by rw [htopQt, htopQ])
      exact ⟨entry_armP_of_uniform hp hq hr huni0 hc htP htQ htR
          htopPt_c,
        entry_armP_of_uniform hp hq hr huni0 hm
          (by rw [htP, hlowP]) (by rw [htQ, hlowQ])
          (by rw [htR, hlowR]) htopPt_m⟩)

/-- **R 常顶立方 ⇒ 219 结论形**：selected 臂 P，特征值
`p·aCount_0/|X| ∈ (0,1)`（mask 顶差型 `{0,1}`）。 -/
theorem modal_conclusion_of_topR_const_cube {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m)
    (hconstR : ∀ t ∈ X, lowP t = lowP c → lowQ t = lowQ c →
      lowR t = lowR c → topR t = topR c) :
    ∃ A' : Finset (Sq p q r), A' ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, proj X A' w x = (α : ℂ) * w x := by
  have htopR : topR c = topR m := by
    rw [← hconstR c hc rfl rfl rfl,
      hconstR m hm hlowP.symm hlowQ.symm hlowR.symm]
  have htopP : topP c ≠ topP m :=
    SquareBatch59B2.topP_ne_of_topR_const hnoQ hc hm hcm
      hlowP hlowQ hlowR htopR
  have htopQ : topQ c ≠ topQ m :=
    SquareBatch59B2.topQ_ne_of_topR_const hnoP hc hm hcm
      hlowP hlowQ hlowR htopR
  obtain ⟨-, huni, hcardY⟩ := SquareBatch2B.mask_sq hp hq hr
    hpq hpr hqr hs hY hc hm hcm hlowP hlowQ hlowR
  have hS : SquareBatch2B.topDiffSet c m = {0, 1} := by
    ext i
    fin_cases i <;>
      simp [SquareBatch2B.mem_topDiffSet, htopP, htopQ, htopR]
  rw [hS] at huni hcardY
  have huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0 :=
    huni 0 (by simp)
  have ha0pos : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1pos : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have hN : X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    have hsum : ∑ i ∈ ({0, 1} : Finset (Fin 3)),
        ![p, q, r] i * SquareStar.aCount (Y.image SquareStar.ePt) i =
        p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
          q * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
      simp
    have hcard := hs.card_eq
    omega
  have hXpos : (0 : ℝ) < X.card :=
    by exact_mod_cast card_pos.mpr ⟨c, hc⟩
  have hlam0 : 0 < (p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :
      ℝ) / X.card :=
    div_pos (by exact_mod_cast Nat.mul_pos hp.pos ha0pos) hXpos
  have hlam1 : (p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :
      ℝ) / X.card < 1 := by
    rw [div_lt_one hXpos]
    exact_mod_cast (by
      have h := Nat.mul_pos hq.pos ha1pos
      omega : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 <
        X.card)
  have harmcard : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    have h := SquareStar.armTot_uniform huni0
    rw [SquareBatch2B.armTot_image_ePt_zero] at h
    simpa using h
  have hlam : (((p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :
        ℝ) / X.card : ℝ) : ℂ) =
      ((armP Y).card : ℂ) / (X.card : ℂ) -
        (X.card : ℂ)⁻¹ *
          (-(SquareStar.aCount (Y.image SquareStar.ePt) 0 : ℂ)) := by
    rw [harmcard]
    have hXne : (X.card : ℂ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨c, hc⟩).ne'
    push_cast [Nat.cast_sub (show 1 ≤ p from hp.pos)]
    field_simp
    ring
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY.1
  exact modal_conclusion_of_cube_pair (A := armP Y) (B := armR Y)
    (C := armQ Y) lowP lowR lowQ hs
    (Finset.filter_subset _ _) hc hm hcm
    (fun w x hx => by
      have h := SquareBatch11C.proj_arm_sum_of_centerless hs hY.1
        hcenter w hx
      linear_combination h)
    (fun x hx z hz h => hproj.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.1 x hx z hz h)
    hlowP hlowR hlowQ
    (fun x => hproj.2.2.2.2.2.2.1 (ind {x}) c m hlowP hlowQ hlowR
      htopR)
    (fun x hx hPx hQx hRx =>
      PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_selected_entries_eq
        hp hq hr hpq hpr hqr hs hY.1 hcenter hx hc hm
        hPx (by rw [hPx, hlowP]) hQx (by rw [hQx, hlowQ]) hRx
        hlowR htopP htopQ)
    hlam0 hlam1 hlam
    (SquareBatch58B2.entry_diag hc)
    (SquareBatch58B2.entry_diag hm)
    (entry_armP_of_uniform hp hq hr huni0 hm hlowP hlowQ hlowR
      htopP)
    (entry_armP_of_uniform hp hq hr huni0 hc hlowP.symm hlowQ.symm
      hlowR.symm (Ne.symm htopP))
    (fun t ht htP htR htQ htc htm => by
      have htopRt : topR t = topR c :=
        hconstR t ht htP htQ htR
      have htopPt_c : topP t ≠ topP c :=
        SquareBatch59B2.topP_ne_of_topR_const hnoQ ht hc htc
          htP htQ htR htopRt
      have htopPt_m : topP t ≠ topP m :=
        SquareBatch59B2.topP_ne_of_topR_const hnoQ ht hm htm
          (by rw [htP, hlowP]) (by rw [htQ, hlowQ])
          (by rw [htR, hlowR]) (by rw [htopRt, htopR])
      exact ⟨entry_armP_of_uniform hp hq hr huni0 hc htP htQ htR
          htopPt_c,
        entry_armP_of_uniform hp hq hr huni0 hm
          (by rw [htP, hlowP]) (by rw [htQ, hlowQ])
          (by rw [htR, hlowR]) htopPt_m⟩)

/-- **P 常顶立方 ⇒ 219 结论形**：selected 臂 Q，特征值
`q·aCount_1/|X| ∈ (0,1)`（mask 顶差型 `{1,2}`）。 -/
theorem modal_conclusion_of_topP_const_cube {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m)
    (hconstP : ∀ t ∈ X, lowP t = lowP c → lowQ t = lowQ c →
      lowR t = lowR c → topP t = topP c) :
    ∃ A' : Finset (Sq p q r), A' ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, proj X A' w x = (α : ℂ) * w x := by
  have htopP : topP c = topP m := by
    rw [← hconstP c hc rfl rfl rfl,
      hconstP m hm hlowP.symm hlowQ.symm hlowR.symm]
  have htopQ : topQ c ≠ topQ m :=
    SquareBatch59B2.topQ_ne_of_topP_const hnoR hc hm hcm
      hlowP hlowQ hlowR htopP
  have htopR : topR c ≠ topR m :=
    SquareBatch59B2.topR_ne_of_topP_const hnoQ hc hm hcm
      hlowP hlowQ hlowR htopP
  obtain ⟨-, huni, hcardY⟩ := SquareBatch2B.mask_sq hp hq hr
    hpq hpr hqr hs hY hc hm hcm hlowP hlowQ hlowR
  have hS : SquareBatch2B.topDiffSet c m = {1, 2} := by
    ext i
    fin_cases i <;>
      simp [SquareBatch2B.mem_topDiffSet, htopP, htopQ, htopR]
  rw [hS] at huni hcardY
  have huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1 :=
    huni 1 (by simp)
  have ha1pos : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have ha2pos : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  have hN : X.card = q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    have hsum : ∑ i ∈ ({1, 2} : Finset (Fin 3)),
        ![p, q, r] i * SquareStar.aCount (Y.image SquareStar.ePt) i =
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
          r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
      simp
    have hcard := hs.card_eq
    omega
  have hXpos : (0 : ℝ) < X.card :=
    by exact_mod_cast card_pos.mpr ⟨c, hc⟩
  have hlam0 : 0 < (q * SquareStar.aCount (Y.image SquareStar.ePt) 1 :
      ℝ) / X.card :=
    div_pos (by exact_mod_cast Nat.mul_pos hq.pos ha1pos) hXpos
  have hlam1 : (q * SquareStar.aCount (Y.image SquareStar.ePt) 1 :
      ℝ) / X.card < 1 := by
    rw [div_lt_one hXpos]
    exact_mod_cast (by
      have h := Nat.mul_pos hr.pos ha2pos
      omega : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 <
        X.card)
  have harmcard : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    have h := SquareStar.armTot_uniform huni1
    rw [SquareBatch2B.armTot_image_ePt_one] at h
    simpa using h
  have hlam : (((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 :
        ℝ) / X.card : ℝ) : ℂ) =
      ((armQ Y).card : ℂ) / (X.card : ℂ) -
        (X.card : ℂ)⁻¹ *
          (-(SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℂ)) := by
    rw [harmcard]
    have hXne : (X.card : ℂ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨c, hc⟩).ne'
    push_cast [Nat.cast_sub (show 1 ≤ q from hq.pos)]
    field_simp
    ring
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY.1
  exact modal_conclusion_of_cube_pair (A := armQ Y) (B := armP Y)
    (C := armR Y) lowQ lowP lowR hs
    (Finset.filter_subset _ _) hc hm hcm
    (fun w x hx => by
      have h := SquareBatch11C.proj_arm_sum_of_centerless hs hY.1
        hcenter w hx
      linear_combination h)
    (fun x hx z hz h => hproj.2.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.2.1 x hx z hz h)
    hlowQ hlowP hlowR
    (fun x => hproj.2.2.2.2.1 (ind {x}) c m hlowP hlowQ hlowR
      htopP)
    (fun x hx hQx hRx hPx =>
      SquareBatch54B.actual_inactive_P_selected_entries_eq
        hp hq hr hpq hpr hqr hs hY.1 hcenter hx hc hm
        hQx (by rw [hQx, hlowQ]) hRx (by rw [hRx, hlowR]) hPx
        hlowP htopQ htopR)
    hlam0 hlam1 hlam
    (SquareBatch58B2.entry_diag hc)
    (SquareBatch58B2.entry_diag hm)
    (entry_armQ_of_uniform hp hq hr huni1 hm hlowP hlowQ hlowR
      htopQ)
    (entry_armQ_of_uniform hp hq hr huni1 hc hlowP.symm hlowQ.symm
      hlowR.symm (Ne.symm htopQ))
    (fun t ht htQ htP htR htc htm => by
      have htopPt : topP t = topP c :=
        hconstP t ht htP htQ htR
      have htopQt_c : topQ t ≠ topQ c :=
        SquareBatch59B2.topQ_ne_of_topP_const hnoR ht hc htc
          htP htQ htR htopPt
      have htopQt_m : topQ t ≠ topQ m :=
        SquareBatch59B2.topQ_ne_of_topP_const hnoR ht hm htm
          (by rw [htP, hlowP]) (by rw [htQ, hlowQ])
          (by rw [htR, hlowR]) (by rw [htopPt, htopP])
      exact ⟨entry_armQ_of_uniform hp hq hr huni1 hc htP htQ htR
          htopQt_c,
        entry_armQ_of_uniform hp hq hr huni1 hm
          (by rw [htP, hlowP]) (by rw [htQ, hlowQ])
          (by rw [htR, hlowR]) htopQt_m⟩)

/-! ## 4. 立方 `≥2` / `≥3` 与原核心闭合 -/

/-- **常顶立方 `≥2` ⇒ 219 结论形**（`≥3` 同理，见推论）。
常顶轴三选一为原平面立方数据。 -/
theorem modal_conclusion_of_cube_card_ge_two
    {X Y : Finset (Sq p q r)} {a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hcard : 2 ≤ (cube X a b c).card)
    (hconst : (∀ x ∈ cube X a b c, ∀ z ∈ cube X a b c,
        topQ x = topQ z) ∨
      (∀ x ∈ cube X a b c, ∀ z ∈ cube X a b c,
        topR x = topR z) ∨
      (∀ x ∈ cube X a b c, ∀ z ∈ cube X a b c,
        topP x = topP z)) :
    ∃ A' : Finset (Sq p q r), A' ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, proj X A' w x = (α : ℂ) * w x := by
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (cube X a b c).card)
  obtain ⟨huX, huP, huQ, huR⟩ :=
    SquareBatch59B2.lows_of_mem_cube hu
  obtain ⟨hvX, hvP, hvQ, hvR⟩ :=
    SquareBatch59B2.lows_of_mem_cube hv
  have hlowP : lowP u = lowP v := by rw [huP, hvP]
  have hlowQ : lowQ u = lowQ v := by rw [huQ, hvQ]
  have hlowR : lowR u = lowR v := by rw [huR, hvR]
  have hmem_cube : ∀ t ∈ X, lowP t = lowP u → lowQ t = lowQ u →
      lowR t = lowR u → t ∈ cube X a b c := by
    intro t ht htP htQ htR
    exact mem_filter.mpr ⟨ht, by rw [htP, huP], by rw [htQ, huQ],
      by rw [htR, huR]⟩
  rcases hconst with hconst | hconst | hconst
  · exact modal_conclusion_of_topQ_const_cube hp hq hr hpq hpr hqr
      hs hY hcenter hnoP hnoR huX hvX huv hlowP hlowQ hlowR
      (fun t ht htP htQ htR =>
        hconst t (hmem_cube t ht htP htQ htR) u hu)
  · exact modal_conclusion_of_topR_const_cube hp hq hr hpq hpr hqr
      hs hY hcenter hnoP hnoQ huX hvX huv hlowP hlowQ hlowR
      (fun t ht htP htQ htR =>
        hconst t (hmem_cube t ht htP htQ htR) u hu)
  · exact modal_conclusion_of_topP_const_cube hp hq hr hpq hpr hqr
      hs hY hcenter hnoQ hnoR huX hvX huv hlowP hlowQ hlowR
      (fun t ht htP htQ htR =>
        hconst t (hmem_cube t ht htP htQ htR) u hu)

/-- **60B2 本项：立方 `≥3` ⇒ 219 结论形**（平面常顶数据下）。
立方内第三点起的入口由均匀臂 off-diagonal 恒定真算，
sum-zero 子空间上压缩为标量，无投影分裂残余。 -/
theorem modal_conclusion_of_cube_card_ge_three
    {X Y : Finset (Sq p q r)} {a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hcard : 3 ≤ (cube X a b c).card)
    (hconst : (∀ x ∈ cube X a b c, ∀ z ∈ cube X a b c,
        topQ x = topQ z) ∨
      (∀ x ∈ cube X a b c, ∀ z ∈ cube X a b c,
        topR x = topR z) ∨
      (∀ x ∈ cube X a b c, ∀ z ∈ cube X a b c,
        topP x = topP z)) :
    ∃ A' : Finset (Sq p q r), A' ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, proj X A' w x = (α : ℂ) * w x :=
  modal_conclusion_of_cube_card_ge_two hp hq hr hpq hpr hqr hs hY
    hcenter hnoP hnoQ hnoR (by omega) hconst

/-- **`Modal219CubeCore11` 本体闭合**：公共轴数据给见证立方
常顶轴，立方 `≥2`（含 `≥3`）特征向量论证直接给出原结论。
原签名逐字消费，未改定义、未加假设；其余数据分支不需消费
（均匀/mask 方程由立方内同低位对现场导出）。 -/
theorem modal219CubeCore11 : SquareBatch11C.Modal219CubeCore11 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs _hX hY hcenter
    hnoP hnoQ hnoR _hplanar hcube _hpair _hdata hcommon _hdata9
    _hextra
  obtain ⟨a, b, c, hcard⟩ := hcube
  apply modal_conclusion_of_cube_card_ge_two hp hq hr hpq hpr hqr
    hs hY hcenter hnoP hnoQ hnoR hcard
  rcases hcommon with ⟨-, hcom⟩ | ⟨-, hcom⟩ | ⟨-, hcom⟩
  · rcases (hcom a b c).2.1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases (hcom a b c).2.1 with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rcases (hcom a b c).2.1 with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h

/-! ## 5. 真调用例（含 `2`）与验收 -/

/-- 例（含 `p = 2, q = 3, r = 5`）：立方 `≥3` 特征向量
在具体素数真调用。 -/
theorem example_cube_ge_three_235 {X Y : Finset (Sq 2 3 5)}
    {a b c : ℕ}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hcard : 3 ≤ (cube X a b c).card)
    (hconst : (∀ x ∈ cube X a b c, ∀ z ∈ cube X a b c,
        topQ x = topQ z) ∨
      (∀ x ∈ cube X a b c, ∀ z ∈ cube X a b c,
        topR x = topR z) ∨
      (∀ x ∈ cube X a b c, ∀ z ∈ cube X a b c,
        topP x = topP z)) :
    ∃ A' : Finset (Sq 2 3 5), A' ⊆ Y ∧
      ∃ w : Sq 2 3 5 → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, proj X A' w x = (α : ℂ) * w x :=
  modal_conclusion_of_cube_card_ge_three (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs hY hcenter hnoP hnoQ hnoR hcard hconst

#check @entry_arm_of_uniform
#check @entry_armP_of_uniform
#check @entry_armQ_of_uniform
#check @entry_armR_of_uniform
#check @modal_conclusion_of_cube_pair
#check @modal_conclusion_of_topQ_const_cube
#check @modal_conclusion_of_topR_const_cube
#check @modal_conclusion_of_topP_const_cube
#check @modal_conclusion_of_cube_card_ge_two
#check @modal_conclusion_of_cube_card_ge_three
#check @modal219CubeCore11
#check @example_cube_ge_three_235

#print axioms entry_arm_of_uniform
#print axioms entry_armP_of_uniform
#print axioms modal_conclusion_of_cube_pair
#print axioms modal_conclusion_of_topQ_const_cube
#print axioms modal_conclusion_of_topR_const_cube
#print axioms modal_conclusion_of_topP_const_cube
#print axioms modal_conclusion_of_cube_card_ge_two
#print axioms modal_conclusion_of_cube_card_ge_three
#print axioms modal219CubeCore11
#print axioms example_cube_ge_three_235

end PaqBRC.SquareBatch60B2
