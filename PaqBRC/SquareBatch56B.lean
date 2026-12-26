module

public import PaqBRC.SquareBatch55B
public import PaqBRC.SquareBatch54B

@[expose] public section

/-!
# 三平方 batch56 项 56B：S3 碰撞预算 + 匹配注入

派单：batch56（对方 commit `c909df7`，基线 batch55
`445d836`）56B。目标原签名
`ParallelS3.GraphAtlasUnitlessRow11` 与
`SquareBatch11A.AtlasCrossPeriodRow11`（note-215 §6），
及 note-219/220/221 核心。

## 本批实际结果

决定性的碰撞预算真证闭合（55B 登记的「匹配注入」
卡点）：

1. `sq_dvd_card_of_pureZeroQ`：`Y` 同时有 Q¹ 纯零
   （`PureZero Y 1 1`）与 Q² 纯零（`PureZero Y 1 2`）
   ⇒ `q^2 ∣ Y.card`。机制即派单所述：不同分圆因子
   `Φ_q`、`Φ_{q^2}` 互素、乘积整除 mask、在 1 处
   求值各给一个 `q`（经 `SupportTiling.marks_dvd`
   的 marks 乘积整除，与 3B `sq_dvd_card_of_marks`
   的 p 轴版同机制，轴 1 版）。
2. `pureZeroQ2_of_pureQDiff`：`X` 内纯 Q 轴满阶差
   点对（同 `A`、同 `C` 坐标、`B` 顶同、`B` 低异，
   即 55B `exists_pureQDiff_of_label_collision` 的
   碰撞形状）⇒ 谱对称给 `Y` 的 Q² 纯零
   （正交和化为 `∑ ζ_{q^2}^{Δ·y_q} = 0`，`q ∤ Δ`，
   分圆整除去缩放；与 3B `markP2_of_lowP_ne` 同机制）。
3. `no_label_collision`：在 S3 上下文（谱对、
   `PureTopQ X` 给 `Y` 的 Q¹ 纯零、`X.card = p^2*q*r`
   故 `v_q(|Y|) = 1`）下，unitless 行同 `C` 顶标签
   异 `B` 低碰撞不可能——碰撞经 2 给 Q² 纯零，
   与 Q¹ 合流经 1 给 `q^2 ∣ p^2*q*r`，与 `q` 不同
   于 `p, r` 矛盾。纸稿 §6「true pure full B²
   comparison in X (impossible since Y already has
   B¹ and v_B(N)=1)」由此真证。
4. `rowTopRLabel_injOn_presentB`：匹配注入——行内
   出现 `B` 低的 `C` 顶标签映射单射。55B 的匹配
   结构由「标签集基数 ≤ q」加强为「标签互不相同」。
5. 真消费例（含 `2`）：`(p,q,r) = (2,3,5)` 上
   `q^2 ∤ p^2*q*r` 数值核与路由例。

## 精确卡点（未核销，不冒充）

* **异 A 低比较系数方程导出**（note-215 §6 第 2 段）：
  仍未形式化。55B `row_nonempty_of_coeff_eqs` 的
  方程假设（相对 A 方程 + 匹配根展开 + 缺失标签
  处系数零）须从异 `A` 低比较 `y'-y` 的正交和经
  双重相对分离导出；库内无此引理。本批的匹配注入
  排除了碰撞支，但方程导出本身未做。全局 `C` 低
  一元时 coindex 出口（_207 §A）与原签名行非空
  结论的接回亦未做。
* **`Y` 侧行与交叉周期图册**：`GraphAtlasUnitlessRow11`
  的 `Y` 岸行（§6 后两段计数 + 图册收尾）与
  `AtlasCrossPeriodRow11` 周期行未形式化；`r<q`
  镜像同理。两原签名本体仍未全证。
* **219/220/221**：`Modal219CubeCore11`（note-219 §2
  offblock 消失 + 局部压缩特征向量）、220 五核心、
  221 五案核心本体未证（54B 登记不变）；本批未以
  通用假设兜底。

顶层正反仍条件，不标过 Lean。
-/

namespace PaqBRC.SquareBatch56B

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch55B

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. Q 轴双纯零预算（Φ_q · Φ_{q²} 合流） -/

/-- **同时素数幂乘积预算（Q 轴）**：`Y` 有 Q¹ 与
Q² 两层纯零 ⇒ `q^2 ∣ Y.card`。不同分圆因子互素、
乘积整除 mask、1 处求值各贡献一个 `q`。 -/
theorem sq_dvd_card_of_pureZeroQ (hq : q.Prime)
    {Y : Finset (Sq p q r)}
    (h1 : CRTBox.PureZero (p := p) (q := q) (r := r)
      (A := 2) (B := 2) (C := 2) Y 1 1)
    (h2 : CRTBox.PureZero (p := p) (q := q) (r := r)
      (A := 2) (B := 2) (C := 2) Y 1 2) :
    q ^ 2 ∣ Y.card := by
  have hd := SupportTiling.marks_dvd (CRTBox.axes p q r)
    (CRTBox.axes 2 2 2) (CRTBox.boxImage Y) 1
    (by simpa [CRTBox.axes] using hq)
  rw [show CRTBox.axes p q r 1 = q from rfl,
    Finset.card_map] at hd
  have hcard : (SupportTiling.marks (CRTBox.axes p q r)
      (CRTBox.axes 2 2 2) (CRTBox.boxImage Y) 1).card
      = 2 := by
    have huniv : SupportTiling.marks (CRTBox.axes p q r)
        (CRTBox.axes 2 2 2) (CRTBox.boxImage Y) 1
        = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j
      classical
      simp only [SupportTiling.marks, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hj : j.val < 2 := by
        have h := j.isLt
        simpa [CRTBox.axes] using h
      interval_cases hval : j.val
      · exact h2
      · exact h1
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    rfl
  rwa [hcard] at hd

/-! ## 2. 纯 Q 满阶差 ⇒ 对面 Q² 纯零 -/

/-- **纯 Q² 差强制 Q² 零**：`X` 内两点同 `A`、同
`C` 坐标、`B` 顶同、`B` 低异（满阶 Q 差）⇒
`Y` 有 Q² 纯零。谱对称正交和化为一维
`∑ ζ_{q^2}^{Δ·y_q} = 0`（`q ∤ Δ`），分圆整除
去缩放。 -/
theorem pureZeroQ2_of_pureQDiff (hq : q.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {z z' : Sq p q r} (hz : z ∈ X) (hz' : z' ∈ X)
    (h1 : z.1 = z'.1) (h3 : z.2.2 = z'.2.2)
    (htop : topQ z = topQ z') (hlow : lowQ z ≠ lowQ z') :
    CRTBox.PureZero (p := p) (q := q) (r := r)
      (A := 2) (B := 2) (C := 2) Y 1 2 := by
  classical
  have hne : z ≠ z' := fun h => hlow (by rw [h])
  have hsum : ∑ y ∈ Y, productChar (z' - z) y = 0 := by
    have h := hs.symm.orthogonal z hz z' hz' hne
    unfold Selector.gram at h
    rw [← h]
    apply sum_congr rfl
    intro y _
    rw [SquareStar.productChar_sub_left,
      SquareStar.productChar_comm y z,
      SquareStar.productChar_comm y z']
  have hsum1 : ∑ y ∈ Y,
      (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^
        ((z' - z).2.1.val * y.2.1.val) = 0 := by
    rw [← hsum]
    apply sum_congr rfl
    intro y _
    unfold productChar
    have e1 : (z' - z).1 = 0 := by
      show z'.1 - z.1 = 0
      rw [← h1, sub_self]
    have e3 : (z' - z).2.2 = 0 := by
      show z'.2.2 - z.2.2 = 0
      rw [← h3, sub_self]
    rw [e1, e3]
    simp only [zero_mul, AddChar.map_zero_eq_one,
      mul_one, one_mul]
    have hcast : (z' - z).2.1 * y.2.1 =
        (((z' - z).2.1.val * y.2.1.val : ℕ) :
          ZMod (q ^ 2)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    rw [hcast, stdAddChar_natCast_pow]
  -- 化为 ∑ ζ^{y_q} = 0
  have hgoal : ∑ y ∈ Y,
      (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^ y.2.1.val
      = 0 := by
    set M : Polynomial ℤ :=
      ∑ y ∈ Y, Polynomial.X ^ y.2.1.val with hMdef
    set ζ : ℂ := ZMod.stdAddChar (1 : ZMod (q ^ 2))
      with hζdef
    have hprim : IsPrimitiveRoot ζ (q ^ 2) :=
      CoarseChar.prim (q ^ 2)
    have hΔ : ¬ q ∣ (z' - z).2.1.val := by
      have hmod : (z' - z).2.1.val % q ≠ 0 :=
        sub_val_mod_ne_zero hlow
      intro hdvd
      exact hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)
    have hprimΔ :
        IsPrimitiveRoot (ζ ^ (z' - z).2.1.val) (q ^ 2) :=
      hprim.pow_of_coprime _
        (Nat.Coprime.pow_right 2
          (hq.coprime_iff_not_dvd.mpr hΔ).symm)
    have hevalΔ :
        Polynomial.aeval (ζ ^ (z' - z).2.1.val) M = 0 := by
      rw [hMdef]
      simp only [map_sum, map_pow, Polynomial.aeval_X]
      rw [← hsum1]
      apply sum_congr rfl
      intro y _
      rw [← pow_mul]
    have hdvd : Polynomial.cyclotomic (q ^ 2) ℤ ∣ M := by
      rw [Polynomial.cyclotomic_eq_minpoly hprimΔ
          (pow_pos hq.pos 2),
        ← minpoly.isIntegrallyClosed_dvd_iff
          (hprimΔ.isIntegral (pow_pos hq.pos 2))]
      exact hevalΔ
    obtain ⟨F, hF⟩ := hdvd
    have heval : Polynomial.aeval ζ M = 0 := by
      rw [hF]
      simp only [map_mul]
      rw [show Polynomial.aeval ζ
          (Polynomial.cyclotomic (q ^ 2) ℤ) = 0 from by
        rw [Polynomial.cyclotomic_eq_minpoly hprim
          (pow_pos hq.pos 2)]
        exact minpoly.aeval _ _]
      simp
    rw [hMdef] at heval
    simpa only [map_sum, map_pow, Polynomial.aeval_X]
      using heval
  rw [CRTBox.pureZero_iff]
  rw [← hgoal]
  apply sum_congr rfl
  intro y _
  have key : ∀ n : ℕ, n = q ^ 2 → ∀ [NeZero n],
      ZMod.stdAddChar ((y.2.1.val : ℕ) : ZMod n) =
        (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^ y.2.1.val := by
    intro n hn _
    subst hn
    rw [stdAddChar_natCast_pow]
  exact key _ (by simp [CRTBox.axes])

/-! ## 3. 碰撞排除与匹配注入（§6 预算合流） -/

/-- **碰撞不可能**：S3 上下文（谱对、`PureTopQ X`、
`X.card = p^2 * q * r`，`p q r` 两两不同素数）下，
unitless 行 `(u,i,δ)` 内同 `C` 顶标签异 `B` 低的
两真点不存在。 -/
theorem no_label_collision (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hcard : X.card = p ^ 2 * q * r)
    {u i δ : ℕ}
    (hnR : ¬ PureTopR X)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hxu : lowP x = u) (hx'u : lowP x' = u)
    (hxi : topP x = i) (hx'i : topP x' = i)
    (hxδ : lowR x = δ) (hx'δ : lowR x' = δ)
    (htop : topR x = topR x') (hlow : lowQ x ≠ lowQ x') :
    False := by
  obtain ⟨z, hz, z', hz', hz1, hz3, hztop, hzlow⟩ :=
    exists_pureQDiff_of_label_collision hq.pos hshift
      hx hx' hxu hx'u hxi hx'i hxδ hx'δ htop hlow
  have hQ2 := pureZeroQ2_of_pureQDiff hq hs hz hz'
    hz1 hz3 hztop hzlow
  have hQ1 := pureZeroQ_of_pureTopQ hq hs hQX
  have hdvd : q ^ 2 ∣ Y.card :=
    sq_dvd_card_of_pureZeroQ hq hQ1 hQ2
  rw [← hs.card_eq, hcard] at hdvd
  -- q^2 ∣ p^2*q*r 与 q 不同于 p,r 矛盾
  have hq2 : q ∣ p ^ 2 * r := by
    have h : q * q ∣ q * (p ^ 2 * r) := by
      convert hdvd using 1 <;> ring
    exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h
  rcases (Nat.Prime.dvd_mul hq).mp hq2 with h | h
  · have := (Nat.Prime.dvd_of_dvd_pow hq h)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      this).symm
  · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)

/-- **匹配注入**：S3 上下文下，unitless 行出现
`B` 低的 `C` 顶标签映射单射。 -/
theorem rowTopRLabel_injOn_presentB (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hcard : X.card = p ^ 2 * q * r)
    {u i δ : ℕ}
    (hnR : ¬ PureTopR X)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X) :
    Set.InjOn (rowTopRLabel X u i δ)
      (presentB X u i δ) := by
  intro b hb b' hb' hlab
  by_contra hne
  obtain ⟨-, x, hx, hxu, hxi, hxδ, hxb⟩ :=
    mem_filter.mp hb
  obtain ⟨-, x', hx', hx'u, hx'i, hx'δ, hxb'⟩ :=
    mem_filter.mp hb'
  have htop : topR x = topR x' := by
    have e1 := rowTopRLabel_eq_topR hq.pos hnR hshift
      hx hxu hxi hxδ
    have e2 := rowTopRLabel_eq_topR hq.pos hnR hshift
      hx' hx'u hx'i hx'δ
    rw [hxb] at e1
    rw [hxb'] at e2
    rw [← e1, ← e2]
    exact hlab
  exact no_label_collision hp hq hr hpq hqr hs hQX
    hcard hnR hshift hx hx' hxu hx'u hxi hx'i hxδ hx'δ
    htop (by rw [hxb, hxb']; exact hne)

/-! ## 4. 真调用例（含 `2`）与验收 -/

/-- 例（含 `p = 2`）：预算算术核 `3^2 ∤ 2^2*3*5`。 -/
theorem example_budget_235 : ¬ (3 : ℕ) ^ 2 ∣ 2 ^ 2 * 3 * 5 := by
  decide

/-- 例：54A 路由真消费（原签名形状不改，
顶层仍条件）。 -/
theorem example_routing56
    (hS3 : ParallelS3.GraphAtlasUnitlessRow11)
    (hCross : SquareBatch11A.AtlasCrossPeriodRow11) :
    SquareBatch5A.AtlasSupply215 :=
  SquareBatch54A.atlasSupply215_of_rows54 hS3 hCross

#check @sq_dvd_card_of_pureZeroQ
#check @pureZeroQ2_of_pureQDiff
#check @no_label_collision
#check @rowTopRLabel_injOn_presentB
#check @example_budget_235
#check @example_routing56

#print axioms sq_dvd_card_of_pureZeroQ
#print axioms pureZeroQ2_of_pureQDiff
#print axioms no_label_collision
#print axioms rowTopRLabel_injOn_presentB
#print axioms example_budget_235
#print axioms example_routing56

end PaqBRC.SquareBatch56B
