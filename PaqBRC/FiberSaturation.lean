module

public import PaqBRC.ThresholdBranchCover
public import PaqBRC.PrefixRankNorm

@[expose] public section

/-!
# F3 待接端点 (3)：旁观者轴置换/整轴迭代/carry 与 a=1/b=1 纤维饱和

纸稿：note-172 §4（旁观者分支、a=1/b=1 纤维上界与饱和、自由位补集）、
threshold.tex §4；旁观者删位本体是 note-168 §6 / `DeleteSupply` 的奇素数
单 digit 删除，纤维 cap 的谱侧输入是 `PrefixRankNorm.alias_bound`
（同 H 标签的点只能在对岸纯阶标记处分叉的 trie 界）。

原始输入：三轴 CRT 谱对 `IsSpectralPair X Y`（`CRTBox.Crt p q r a b c`），
素数与整除/奇偶条件逐定理写明；不预设点数整除群阶、纤维均匀或补集已知。

证明产物：
* 轴置换 `axisSwap23` / `axisRotate` 及谱对、铺砌的搬运（把被删/被饱和的
  轴搬到第三轴位置，`DeleteSupply` 与 `alias_bound` 的原生位置）；
* 奇旁观者整轴迭代删除 `spectator_delete_third`（逐 digit 删到指数 0，
  投影单射、保点数、删后仍普通谱对）与 carry 提回
  `tiles_of_tiles_proj`；在此之上，分支 (i) 在两素数端点
  `BranchCover.SongWangTwoPrime` 为输入时**完全闭合**
  （`branch_spectator_tiles_of_songWang`）；
* 第三轴纤维 cap `fiber_card_le`（≤ ℓ^min(v_ℓ(N),B)）、全局 cap 与
  a=1/b=1/二元 a=1 的谱侧 cap 供给（`fibre_cap_a_eq_one` 等，直接喂
  `BranchCover.branch_pq_fibre_a_eq_one` 的 cap 输入）；
* 纤维饱和铺砌 `tiles_of_saturated_third`：点数饱和时自由位 digit-zero
  补集（对岸纯阶标记位取 0、其余坐标取 0）给出唯一表示；组装出
  分支 (iii) a=1 / b=1 两岸铺砌（裁剪后 c=f 的形式）与二元 a=1、v=b
  的图形分支（奇坐标投影双射的谱侧供给 `odd_proj_injective`）。

下一站：分支 (i) 只剩两素数端点本体（`TwoPrimeEndpoint.lean`）；
分支 (iii) 与二元 a=1 在裁剪到 c=f 之后闭合，裁剪本身是 F1/F2 的
inactive 删除迭代；共同补集强形式（同一补集服务固定 mate 的所有谱）
不在本文件内——饱和补集由对岸纯阶表决定，两岸补集分别构造。
-/

namespace PaqBRC.FiberSaturation

open Finset PaqBRC.PrefixRankNorm

/-! ## 轴置换 -/

/-- 交换第二、三轴：`Crt p q r a b c ≃+ Crt p r q a c b`。
把 q 轴搬到第三轴位置（删位/alias 界的原生位置）。 -/
def axisSwap23 (p q r a b c : ℕ) :
    CRTBox.Crt p q r a b c ≃+ CRTBox.Crt p r q a c b where
  toFun x := (x.1, x.2.2, x.2.1)
  invFun x := (x.1, x.2.2, x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- 轮换三轴：`Crt p q r a b c ≃+ Crt q r p b c a`。
把 p 轴搬到第三轴位置。 -/
def axisRotate (p q r a b c : ℕ) :
    CRTBox.Crt p q r a b c ≃+ CRTBox.Crt q r p b c a where
  toFun x := (x.2.1, x.2.2, x.1)
  invFun x := (x.2.2, x.1, x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem axisSwap23_apply {p q r a b c : ℕ} (x : CRTBox.Crt p q r a b c) :
    axisSwap23 p q r a b c x = (x.1, x.2.2, x.2.1) := rfl

theorem axisRotate_apply {p q r a b c : ℕ} (x : CRTBox.Crt p q r a b c) :
    axisRotate p q r a b c x = (x.2.1, x.2.2, x.1) := rfl

/-- 谱对沿轴置换搬运：核 `productChar` 在置换下逐项相同（乘法交换）。 -/
theorem spectralPair_swap23 {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (CRTBox.Crt p q r a b c)} (hs : IsSpectralPair X Y) :
    IsSpectralPair (X.image (axisSwap23 p q r a b c))
      (Y.image (axisSwap23 p q r a b c)) := by
  refine hs.image _ _ (axisSwap23 p q r a b c).injective.injOn
    (axisSwap23 p q r a b c).injective.injOn ?_
  intro x _ y _
  simp only [axisSwap23_apply, productChar]
  ring

theorem spectralPair_rotate {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (CRTBox.Crt p q r a b c)} (hs : IsSpectralPair X Y) :
    IsSpectralPair (X.image (axisRotate p q r a b c))
      (Y.image (axisRotate p q r a b c)) := by
  refine hs.image _ _ (axisRotate p q r a b c).injective.injOn
    (axisRotate p q r a b c).injective.injOn ?_
  intro x _ y _
  simp only [axisRotate_apply, productChar]
  ring

/-- 铺砌沿轴置换搬运（`CRTBox.Tiles` 与 `ReflectDigit.Tiles` 同形）。 -/
theorem tiles_swap23_iff {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X : Finset (CRTBox.Crt p q r a b c)} :
    CRTBox.Tiles X ↔
      CRTBox.Tiles (X.image (axisSwap23 p q r a b c)) :=
  CRTBridge.tiles_image_addEquiv_iff (axisSwap23 p q r a b c)

theorem tiles_rotate_iff {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X : Finset (CRTBox.Crt p q r a b c)} :
    CRTBox.Tiles X ↔
      CRTBox.Tiles (X.image (axisRotate p q r a b c)) :=
  CRTBridge.tiles_image_addEquiv_iff (axisRotate p q r a b c)

#print axioms spectralPair_swap23
#print axioms spectralPair_rotate
#print axioms tiles_swap23_iff
#print axioms tiles_rotate_iff

/-! ## 奇旁观者整轴迭代删除与 carry

单 digit 删除是 `DeleteSupply.delete_spectral_pair_of_not_dvd`
（奇素数 ℓ∤N 时判据空真，无条件）。整轴删除逐 digit 迭代：
每轮在数据侧删顶位、频率侧删反射位（第 0 位），两岸第一、二坐标
全程不变，第三坐标最终落入 `ZMod (r^0)`。故迭代像恰是忘掉第三
坐标的投影像，投影在两岸单射——这正是 carry 提回需要的输入：
下层补集乘整个被删因子（同态提回）即得原集铺砌。 -/

/-- 忘掉第三坐标的投影（落入指数 0 的三轴群）。 -/
def projThird {p q r a b c : ℕ} (x : CRTBox.Crt p q r a b c) :
    CRTBox.Crt p q r a b 0 :=
  (x.1, x.2.1, 0)

/-- 投影到前两轴（两素数端点的群）。 -/
def projTwo {p q r a b c : ℕ} (x : CRTBox.Crt p q r a b c) :
    ZMod (p ^ a) × ZMod (q ^ b) :=
  (x.1, x.2.1)

/-- **奇旁观者整轴删除**（note-172 §4 分支 (i) 的 r 轴版；note-168 §6）。
`r` 奇素数、`r∤|X|`、与横向模数互素时，逐 digit 反射删除迭代到
指数 0：投影像仍是普通谱对、保点数、投影在两岸单射。
奇性第一次用在单 digit 删除的消块恒等式 `r(B²)_off=(r-2)B`；
`r∤N` 使整除判据空真，迭代中点数不变故每轮可用。 -/
theorem spectator_delete_third {p q r a b : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hr : r.Prime) (hr2 : r ≠ 2) (hcop : Nat.Coprime r (p ^ a * q ^ b)) :
    ∀ (c : ℕ) {X Y : Finset (CRTBox.Crt p q r a b c)},
      IsSpectralPair X Y → ¬ r ∣ X.card →
      IsSpectralPair (X.image projThird) (Y.image projThird) ∧
        (X.image projThird).card = X.card ∧
        (Y.image projThird).card = Y.card ∧
        Set.InjOn projThird (↑X : Set (CRTBox.Crt p q r a b c)) ∧
        Set.InjOn projThird (↑Y : Set (CRTBox.Crt p q r a b c)) := by
  intro c
  induction c with
  | zero =>
    intro X Y hs _
    have himg : ∀ Z : Finset (CRTBox.Crt p q r a b 0),
        Z.image projThird = Z := by
      intro Z
      have hcongr : Z.image projThird = Z.image id := by
        apply Finset.image_congr
        intro x _
        have : Subsingleton (ZMod (r ^ 0)) := by
          rw [pow_zero]; infer_instance
        exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
      rw [hcongr, Finset.image_id]
    have hinj : ∀ Z : Finset (CRTBox.Crt p q r a b 0),
        Set.InjOn projThird (↑Z : Set (CRTBox.Crt p q r a b 0)) := by
      intro Z x _ z _ h
      change (x.1, x.2.1, (0 : ZMod (r ^ 0))) = (z.1, z.2.1, 0) at h
      have : Subsingleton (ZMod (r ^ 0)) := by
        rw [pow_zero]; infer_instance
      injection h with h1 h2
      injection h2 with h2 _
      exact Prod.ext h1 (Prod.ext h2 (Subsingleton.elim _ _))
    rw [himg X, himg Y]
    exact ⟨hs, rfl, rfl, hinj X, hinj Y⟩
  | succ c ih =>
    intro X Y hs hN
    -- 一轮反射删除：数据侧删顶位 c，频率侧删反射位 0。
    obtain ⟨hs1, hcardX1, hcardY1, hinjX1, hinjY1⟩ :=
      DeleteSupply.delete_spectral_pair_of_not_dvd (p := r) (m := p ^ a)
        (k := q ^ b) (B := c) (d := c) hr hr2 hcop le_rfl hs hN
    have hN1 : ¬ r ∣ (X.image (ReflectDigit.deleteAxis c)).card := by
      rw [hcardX1]; exact hN
    obtain ⟨hs0, hcardX0, hcardY0, hinjX0, hinjY0⟩ :=
      ih hs1 hN1
    -- 投影与删位复合 = 投影（前两坐标不变，第三坐标落入平凡群）。
    have hcomp : ∀ (d : ℕ) (Z : Finset (CRTBox.Crt p q r a b (c + 1))),
        (Z.image (ReflectDigit.deleteAxis d)).image projThird
          = Z.image projThird := by
      intro d Z
      rw [Finset.image_image]
      apply Finset.image_congr
      intro x _
      rfl
    rw [hcomp c X] at hs0 hcardX0
    rw [hcomp (c - c) Y] at hs0 hcardY0
    refine ⟨hs0, by rw [hcardX0, hcardX1], by rw [hcardY0, hcardY1], ?_, ?_⟩
    · intro x hx z hz h
      apply hinjX1 hx hz
      apply hinjX0 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
      show projThird (ReflectDigit.deleteAxis c x)
          = projThird (ReflectDigit.deleteAxis c z)
      exact h
    · intro y hy z hz h
      apply hinjY1 hy hz
      apply hinjY0 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
      show projThird (ReflectDigit.deleteAxis (c - c) y)
          = projThird (ReflectDigit.deleteAxis (c - c) z)
      exact h

/-- **carry 提回**：投影单射 + 投影像（两轴）铺砌 ⇒ 原集铺砌。
补集是下层补集沿投影的原像，即下层补集乘整个被删轴因子
（同态提回 `ReflectDigit.tiles_of_tiles_image_addMonoidHom`）。 -/
theorem tiles_of_tiles_projTwo {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X : Finset (CRTBox.Crt p q r a b c)}
    (hinj : Set.InjOn projTwo (↑X : Set (CRTBox.Crt p q r a b c)))
    (ht : BranchCover.Tiles₂ (X.image projTwo)) :
    CRTBox.Tiles X := by
  classical
  let φ : CRTBox.Crt p q r a b c →+ ZMod (p ^ a) × ZMod (q ^ b) :=
    { toFun := projTwo
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hinj' : Set.InjOn φ (↑X : Set (CRTBox.Crt p q r a b c)) := hinj
  have ht' : ReflectDigit.Tiles (X.image φ) := ht
  exact ReflectDigit.tiles_of_tiles_image_addMonoidHom φ hinj' ht'

/-- 投影单射在 `projThird` 与 `projTwo` 两种写法下等价。 -/
theorem injOn_projTwo_of_injOn_projThird {p q r a b c : ℕ}
    {X : Finset (CRTBox.Crt p q r a b c)}
    (h : Set.InjOn projThird (↑X : Set (CRTBox.Crt p q r a b c))) :
    Set.InjOn projTwo (↑X : Set (CRTBox.Crt p q r a b c)) := by
  intro x hx z hz he
  change (x.1, x.2.1) = (z.1, z.2.1) at he
  apply h hx hz
  show (x.1, x.2.1, (0 : ZMod (r ^ 0))) = (z.1, z.2.1, 0)
  rw [Prod.mk.injEq]
  exact ⟨congrArg (fun w : ZMod (p ^ a) × ZMod (q ^ b) => w.1) he,
    Prod.ext (congrArg (fun w : ZMod (p ^ a) × ZMod (q ^ b) => w.2) he) rfl⟩

/-- 删后谱对转两轴谱对：指数 0 的三轴对忘掉平凡第三坐标，
核多出的因子是 `stdAddChar 0 = 1`。 -/
theorem spectralPair₂_of_projThird {p q r a b : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (CRTBox.Crt p q r a b 0)} (hs : IsSpectralPair X Y) :
    BranchCover.IsSpectralPair₂ (X.image projTwo) (Y.image projTwo) := by
  refine hs.image _ _ ?_ ?_ ?_
  · intro x _ z _ he
    change (x.1, x.2.1) = (z.1, z.2.1) at he
    have : Subsingleton (ZMod (r ^ 0)) := by
      rw [pow_zero]; infer_instance
    exact Prod.ext (congrArg (fun w : ZMod (p ^ a) × ZMod (q ^ b) => w.1) he)
      (Prod.ext (congrArg (fun w : ZMod (p ^ a) × ZMod (q ^ b) => w.2) he)
        (Subsingleton.elim _ _))
  · intro x _ z _ he
    change (x.1, x.2.1) = (z.1, z.2.1) at he
    have : Subsingleton (ZMod (r ^ 0)) := by
      rw [pow_zero]; infer_instance
    exact Prod.ext (congrArg (fun w : ZMod (p ^ a) × ZMod (q ^ b) => w.1) he)
      (Prod.ext (congrArg (fun w : ZMod (p ^ a) × ZMod (q ^ b) => w.2) he)
        (Subsingleton.elim _ _))
  · intro x _ y _
    have : Subsingleton (ZMod (r ^ 0)) := by
      rw [pow_zero]; infer_instance
    have hx3 : x.2.2 = 0 := Subsingleton.elim _ _
    have hy3 : y.2.2 = 0 := Subsingleton.elim _ _
    simp only [projTwo, productChar, CRTBridge.productChar₂, hx3, hy3, mul_zero,
      AddChar.map_zero_eq_one, mul_one]

#print axioms spectator_delete_third
#print axioms tiles_of_tiles_projTwo
#print axioms spectralPair₂_of_projThird

/-! ## 分支 (i) 旁观者：以两素数端点为输入的闭合

删掉奇旁观者整轴后剩下两素数群；下层两岸铺砌由
`BranchCover.SongWangTwoPrime`（Song–Wang arXiv:2611.38476，本体未证，
见 `TwoPrimeEndpoint.lean`）供给，carry 提回已在上面证完。
三条子情形（删 r / 删 q / 删 p）靠轴置换统一到第三轴版。 -/

/-- 删 r 旁观者 + 两素数端点 ⇒ 两岸铺砌。 -/
theorem spectator_r_tiles_of_songWang
    (hSW : BranchCover.SongWangTwoPrime)
    {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (hr2 : r ≠ 2) (ha : 0 < a) (hb : 0 < b)
    {X Y : Finset (CRTBox.Crt p q r a b c)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hs : IsSpectralPair X Y)
    (hN : ¬ r ∣ X.card) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  have hcop : Nat.Coprime r (p ^ a * q ^ b) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)).pow_right a)
      (((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)).pow_right b)
  obtain ⟨hs0, -, -, hinjX, hinjY⟩ :=
    spectator_delete_third hr hr2 hcop c hs hN
  have hs2 : BranchCover.IsSpectralPair₂
      ((X.image projThird).image projTwo)
      ((Y.image projThird).image projTwo) :=
    spectralPair₂_of_projThird hs0
  have himg : ∀ Z : Finset (CRTBox.Crt p q r a b c),
      (Z.image projThird).image projTwo = Z.image projTwo := by
    intro Z
    rw [Finset.image_image]
    rfl
  rw [himg X, himg Y] at hs2
  obtain ⟨htX, htY⟩ := hSW p q a b hp hq hpq ha hb _ _
    (hX.image _) (hY.image _) hs2
  exact ⟨tiles_of_tiles_projTwo (injOn_projTwo_of_injOn_projThird hinjX) htX,
    tiles_of_tiles_projTwo (injOn_projTwo_of_injOn_projThird hinjY) htY⟩

/-- 删 q 旁观者（q 奇）：先交换第二、三轴，再用 r 版。 -/
theorem spectator_q_tiles_of_songWang
    (hSW : BranchCover.SongWangTwoPrime)
    {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hpq : p ≠ q) (hqr : q ≠ r)
    (hq2 : q ≠ 2) (ha : 0 < a) (hc : 0 < c)
    {X Y : Finset (CRTBox.Crt p q r a b c)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hs : IsSpectralPair X Y)
    (hN : ¬ q ∣ X.card) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  have hcard : (X.image (axisSwap23 p q r a b c)).card = X.card :=
    Finset.card_image_of_injective _ (axisSwap23 p q r a b c).injective
  obtain ⟨htX, htY⟩ := spectator_r_tiles_of_songWang hSW hp hr hq hpr hpq
    (Ne.symm hqr) hq2
    ha hc (hX.image _) (hY.image _) (spectralPair_swap23 hs)
    (by rw [hcard]; exact hN)
  exact ⟨tiles_swap23_iff.mpr htX, tiles_swap23_iff.mpr htY⟩

/-- 删 p 旁观者（p 奇）：先轮换三轴，再用 r 版。 -/
theorem spectator_p_tiles_of_songWang
    (hSW : BranchCover.SongWangTwoPrime)
    {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hpq : p ≠ q) (hpr : p ≠ r)
    (hp2 : p ≠ 2) (hb : 0 < b) (hc : 0 < c)
    {X Y : Finset (CRTBox.Crt p q r a b c)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hs : IsSpectralPair X Y)
    (hN : ¬ p ∣ X.card) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  have hcard : (X.image (axisRotate p q r a b c)).card = X.card :=
    Finset.card_image_of_injective _ (axisRotate p q r a b c).injective
  obtain ⟨htX, htY⟩ := spectator_r_tiles_of_songWang hSW hq hr hp hqr
    (Ne.symm hpq) (Ne.symm hpr) hp2
    hb hc (hX.image _) (hY.image _) (spectralPair_rotate hs)
    (by rw [hcard]; exact hN)
  exact ⟨tiles_rotate_iff.mpr htX, tiles_rotate_iff.mpr htY⟩

/-- **分支 (i) 条件闭合**：`BranchCover.BranchSpectator` 的任一子情形，
在两素数端点为输入时两岸铺砌。子情形到奇素数不整除点数的翻译是
`BranchCover.branch_spectator_not_dvd`（已证）。 -/
theorem branch_spectator_tiles_of_songWang
    (hSW : BranchCover.SongWangTwoPrime)
    {p q r a b c f M : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {X Y : Finset (CRTBox.Crt p q r a b c)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hs : IsSpectralPair X Y)
    (hM : 0 < M) (hrM : ¬ r ∣ M) (hN : X.card = r ^ f * M)
    (hbranch : BranchCover.BranchSpectator p q f M) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  obtain h | h | h := BranchCover.branch_spectator_not_dvd hp hq hr hpq hqr
    hM hrM hN hbranch
  · exact spectator_r_tiles_of_songWang hSW hp hq hr (ne_of_lt hpq)
      (ne_of_lt (lt_trans hpq hqr)) (ne_of_lt hqr)
      (fun h2 => by subst h2; exact absurd h.1 (by decide))
      ha hb hX hY hs h.2
  · exact spectator_q_tiles_of_songWang hSW hp hq hr
      (ne_of_lt (lt_trans hpq hqr)) (ne_of_lt hpq) (ne_of_lt hqr)
      (fun h2 => by subst h2; exact absurd h.1 (by decide))
      ha hc hX hY hs h.2
  · exact spectator_p_tiles_of_songWang hSW hp hq hr (ne_of_lt hqr)
      (ne_of_lt hpq) (ne_of_lt (lt_trans hpq hqr))
      (fun h2 => by subst h2; exact absurd h.1 (by decide))
      hb hc hX hY hs h.2

#print axioms spectator_r_tiles_of_songWang
#print axioms spectator_q_tiles_of_songWang
#print axioms spectator_p_tiles_of_songWang
#print axioms branch_spectator_tiles_of_songWang

/-! ## 纤维 cap（note-172 §4 a=1/b=1 的谱侧输入）

固定其余坐标的 ℓ 纤维：同 H 标签的点两两之差是纯 ℓ 阶，
阶指数必是对岸的纯 ℓ 标记（`pureMark_of_same_H`），故纤维点数
≤ ℓ^(对岸纯标记数)（`alias_bound`，d=0）。纯标记数又 ≤ v_ℓ(N)
（`pureCount_add_le_padicValNat`）且 ≤ 环境指数 B。
这正是纸稿「allowed branching levels belong to the pure q orders
of the opposite shore」一句的 Lean 本体，不假定纤维先谱或先规则。 -/

/-- 第三轴纤维：固定 H 标签 `ξ` 的点集。 -/
def thirdFiber {m n ℓ B : ℕ} [NeZero m] [NeZero n] [NeZero ℓ]
    (X : Finset (G m n ℓ B)) (ξ : ZMod m × ZMod n) : Finset (G m n ℓ B) :=
  X.filter fun x => (x.1, x.2.1) = ξ

theorem pureCount_le {m n ℓ B : ℕ} [NeZero m] [NeZero n] [NeZero ℓ]
    (Z : Finset (G m n ℓ B)) : pureCount Z B ≤ B := by
  classical
  unfold pureCount pureMarks
  calc ((Finset.Icc 1 B).filter (PureMark Z)).card
      ≤ (Finset.Icc 1 B).card := Finset.card_filter_le _ _
    _ = B := by simp

/-- 纤维 cap 的标记数版：纤维 ≤ ℓ^(对岸纯标记数)。 -/
theorem thirdFiber_card_le_pureCount {m n ℓ B : ℕ}
    [NeZero m] [NeZero n] [NeZero ℓ] (hℓ : ℓ.Prime)
    {X Y : Finset (G m n ℓ B)} (hs : IsSpectralPair X Y)
    (ξ : ZMod m × ZMod n) :
    (thirdFiber X ξ).card ≤ ℓ ^ pureCount Y B := by
  have h := alias_bound hℓ hs (d := 0) (Nat.zero_le B) 0 ξ
  have hbin : lowBin X 0 0 = X := by
    ext x
    simp [lowBin, Nat.mod_one]
  rw [hbin, Nat.sub_zero] at h
  exact h

/-- 对岸纯标记数 ≤ v_ℓ(N)：`S(B)≤f` 的端点形式。 -/
theorem pureCount_le_padicVal {m n ℓ B : ℕ}
    [NeZero m] [NeZero n] [NeZero ℓ] (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ (m * n))
    {X Y : Finset (G m n ℓ B)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) :
    pureCount Y B ≤ padicValNat ℓ X.card := by
  have hY : Y.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX
  have h := PureListReflection.pureCount_add_le_padicValNat hℓ hcop hs.symm
    hY (d := B) le_rfl
  rw [Nat.sub_self, PureListReflection.pureCount_zero, add_zero, ← hs.card_eq] at h
  exact h

/-- **纤维 cap**：每条 ℓ 纤维至多 `ℓ^min(v_ℓ(N),B)` 点。 -/
theorem thirdFiber_card_le {m n ℓ B : ℕ}
    [NeZero m] [NeZero n] [NeZero ℓ] (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ (m * n))
    {X Y : Finset (G m n ℓ B)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (ξ : ZMod m × ZMod n) :
    (thirdFiber X ξ).card
      ≤ ℓ ^ min (padicValNat ℓ X.card) B := by
  refine le_trans (thirdFiber_card_le_pureCount hℓ hs ξ) ?_
  apply Nat.pow_le_pow_right hℓ.pos
  exact le_min (pureCount_le_padicVal hℓ hcop hs hX) (pureCount_le Y)

/-- 全局 cap 的标记数版：`N ≤ m·n·ℓ^(对岸纯标记数)`。 -/
theorem card_le_of_pureCount {m n ℓ B : ℕ}
    [NeZero m] [NeZero n] [NeZero ℓ] (hℓ : ℓ.Prime)
    {X Y : Finset (G m n ℓ B)} (hs : IsSpectralPair X Y) :
    X.card ≤ m * n * ℓ ^ pureCount Y B := by
  classical
  have hsum : X.card = ∑ ξ : ZMod m × ZMod n, (thirdFiber X ξ).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := X) (t := Finset.univ) (f := fun x => (x.1, x.2.1))
      (fun x _ => Finset.mem_univ _)]
    rfl
  calc X.card = ∑ ξ : ZMod m × ZMod n, (thirdFiber X ξ).card := hsum
    _ ≤ ∑ _ξ : ZMod m × ZMod n, ℓ ^ pureCount Y B :=
        Finset.sum_le_sum fun ξ _ => thirdFiber_card_le_pureCount hℓ hs ξ
    _ = m * n * ℓ ^ pureCount Y B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          ZMod.card m, ZMod.card n, smul_eq_mul, mul_assoc]

/-- 全局 cap：`N ≤ m·n·ℓ^min(v_ℓ(N),B)`。 -/
theorem card_le_fiber_cap {m n ℓ B : ℕ}
    [NeZero m] [NeZero n] [NeZero ℓ] (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ (m * n))
    {X Y : Finset (G m n ℓ B)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) :
    X.card ≤ m * n * ℓ ^ min (padicValNat ℓ X.card) B := by
  refine le_trans (card_le_of_pureCount hℓ hs) ?_
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right hℓ.pos
  exact le_min (pureCount_le_padicVal hℓ hcop hs hX) (pureCount_le Y)

#print axioms thirdFiber_card_le
#print axioms card_le_of_pureCount
#print axioms card_le_fiber_cap

/-! ## 纤维饱和与自由位补集（note-172 §4）

饱和时每条纤维恰达 cap、对岸纯标记数恰为 v_ℓ(N)，自由位补集
（标记位 digit 取 0、H 坐标取 0）与 X 的和映射单射：
和相等先迫使两点同纤维，再由同 H 差的纯阶标记位 digit 分离
（`digit_ne_of_order`）迫使两点相同；计数相等给出满射。
这就是纸稿「product of free omitted q digits tiles them all by
least-different-digit uniqueness」的本体。 -/

/-- 对岸纯标记的反射 digit 位置集：`j` 在其中 iff `PureMark Y (B-j)`。 -/
noncomputable def markedPositions {m n ℓ B : ℕ} [NeZero m] [NeZero n] [NeZero ℓ]
    (Y : Finset (G m n ℓ B)) : Finset (Fin B) := by
  classical
  exact Finset.univ.filter fun j => PureMark Y (B - j.val)

theorem mem_markedPositions {m n ℓ B : ℕ} [NeZero m] [NeZero n] [NeZero ℓ]
    {Y : Finset (G m n ℓ B)} {j : Fin B} :
    j ∈ markedPositions Y ↔ PureMark Y (B - j.val) := by
  classical
  simp [markedPositions]

theorem card_markedPositions {m n ℓ B : ℕ} [NeZero m] [NeZero n] [NeZero ℓ]
    (Y : Finset (G m n ℓ B)) :
    (markedPositions Y).card = pureCount Y B := by
  classical
  apply Finset.card_bij (fun j _ => B - j.val)
  · intro j hj
    rw [mem_pureMarks]
    have hj' : PureMark Y (B - j.val) := mem_markedPositions.mp hj
    refine ⟨⟨?_, Nat.sub_le B j.val⟩, hj'⟩
    have := j.isLt
    omega
  · intro j₁ _ j₂ _ h
    apply Fin.ext
    have h1 := j₁.isLt
    have h2 := j₂.isLt
    omega
  · intro k hk
    rw [mem_pureMarks] at hk
    obtain ⟨⟨hk1, hkB⟩, hkmark⟩ := hk
    refine ⟨⟨B - k, by omega⟩, ?_, by show B - (B - k) = k; omega⟩
    rw [mem_markedPositions]
    have : B - (B - k) = k := by omega
    rw [this]
    exact hkmark

/-- digit-zero 集的计数：标记位取 0 的 ℓ 轴元素恰 `ℓ^(B-|S|)` 个。 -/
theorem card_digitZero {ℓ B : ℕ} [NeZero ℓ] (S : Finset (Fin B)) :
    (Finset.univ.filter (fun u : ZMod (ℓ ^ B) =>
      ∀ j ∈ S, SupportTiling.digit u j = 0)).card = ℓ ^ (B - S.card) := by
  classical
  have hbij : Function.Bijective (SupportTiling.digit (p := ℓ) (D := B)) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨SupportTiling.digit_injective, ?_⟩
    simp [ZMod.card]
  let e : ZMod (ℓ ^ B) ≃ (Fin B → Fin ℓ) := Equiv.ofBijective _ hbij
  have key : ∀ (w : Fin B → Fin ℓ) (j : Fin B),
      SupportTiling.digit (e.symm w) j = w j :=
    fun w j => congrFun (Equiv.apply_symm_apply e w) j
  let w : {u : ZMod (ℓ ^ B) // ∀ j ∈ S, SupportTiling.digit u j = 0}
      ≃ (↥Sᶜ → Fin ℓ) :=
    { toFun := fun u j => SupportTiling.digit u.val j.val
      invFun := fun f => ⟨e.symm (fun j => if h : j ∈ S then 0
          else f ⟨j, Finset.mem_compl.mpr h⟩), by
        intro j hj
        rw [key, dite_eq_left hj]⟩
      left_inv := fun u => by
        apply Subtype.ext
        apply SupportTiling.digit_injective
        funext j
        rw [key]
        by_cases hj : j ∈ S
        · rw [dite_eq_left hj, u.property j hj]
        · rw [dite_eq_right hj]
      right_inv := fun f => by
        funext j
        show SupportTiling.digit (e.symm (fun j => if h : j ∈ S then 0
          else f ⟨j, Finset.mem_compl.mpr h⟩)) j.val = f j
        rw [key, dite_eq_right (Finset.mem_compl.mp j.property)] }
  calc (Finset.univ.filter (fun u : ZMod (ℓ ^ B) =>
          ∀ j ∈ S, SupportTiling.digit u j = 0)).card
      = Fintype.card {u : ZMod (ℓ ^ B) //
          ∀ j ∈ S, SupportTiling.digit u j = 0} := by
        rw [Fintype.card_subtype]
    _ = Fintype.card (↥Sᶜ → Fin ℓ) := Fintype.card_congr w
    _ = ℓ ^ (B - S.card) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          Finset.card_compl, Fintype.card_fin]

/-- 自由位补集：H 坐标取 0，ℓ 轴标记位 digit 取 0。 -/
noncomputable def freeComplement {m n ℓ B : ℕ} [NeZero m] [NeZero n] [NeZero ℓ]
    (Y : Finset (G m n ℓ B)) : Finset (G m n ℓ B) := by
  classical
  exact {0} ×ˢ {0} ×ˢ (Finset.univ.filter fun u : ZMod (ℓ ^ B) =>
    ∀ j ∈ markedPositions Y, SupportTiling.digit u j = 0)

theorem card_freeComplement {m n ℓ B : ℕ} [NeZero m] [NeZero n] [NeZero ℓ]
    (Y : Finset (G m n ℓ B)) :
    (freeComplement Y).card = ℓ ^ (B - pureCount Y B) := by
  classical
  unfold freeComplement
  rw [Finset.card_product, Finset.card_product, Finset.card_singleton,
    Finset.card_singleton, one_mul, one_mul, card_digitZero,
    card_markedPositions]

theorem mem_freeComplement {m n ℓ B : ℕ} [NeZero m] [NeZero n] [NeZero ℓ]
    {Y : Finset (G m n ℓ B)} {t : G m n ℓ B} :
    t ∈ freeComplement Y ↔ t.1 = 0 ∧ t.2.1 = 0 ∧
      ∀ j ∈ markedPositions Y, SupportTiling.digit t.2.2 j = 0 := by
  classical
  constructor
  · intro ht
    simp only [freeComplement, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨ht1, ht2, ht3⟩ := ht
    exact ⟨ht1, ht2, ht3⟩
  · intro ht
    simp only [freeComplement, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ht.1, ht.2.1, ht.2.2⟩

/-- **饱和铺砌（第三轴版）**：`N=m·n·ℓ^v`、`v=v_ℓ(N)≤B` 时，
每条纤维恰 `ℓ^v` 点、对岸纯标记数恰 `v`，且 X 以自由位补集铺砌。
注意补集由对岸 Y 的纯阶表决定；两岸分别应用得两岸铺砌，
共同补集强形式不在此列。 -/
theorem tiles_of_saturated_third {m n ℓ B v : ℕ}
    [NeZero m] [NeZero n] [NeZero ℓ] (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ (m * n))
    {X Y : Finset (G m n ℓ B)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hvB : v ≤ B)
    (hcard : X.card = m * n * ℓ ^ v)
    (hval : padicValNat ℓ X.card = v) :
    ReflectDigit.Tiles X ∧ pureCount Y B = v ∧
      ∀ ξ : ZMod m × ZMod n, (thirdFiber X ξ).card = ℓ ^ v := by
  classical
  have hmn : 0 < m * n := Nat.mul_pos (NeZero.pos m) (NeZero.pos n)
  have hpc_le : pureCount Y B ≤ v := by
    have h := pureCount_le_padicVal hℓ hcop hs hX
    rwa [hval] at h
  have hpc_ge : v ≤ pureCount Y B := by
    have h := card_le_of_pureCount hℓ hs
    rw [hcard] at h
    have h2 : ℓ ^ v ≤ ℓ ^ pureCount Y B :=
      Nat.le_of_mul_le_mul_left h hmn
    exact (Nat.pow_le_pow_iff_right hℓ.one_lt).mp h2
  have hpc : pureCount Y B = v := le_antisymm hpc_le hpc_ge
  have hfiber : ∀ ξ : ZMod m × ZMod n, (thirdFiber X ξ).card = ℓ ^ v := by
    intro ξ
    have hle : ∀ η : ZMod m × ZMod n, (thirdFiber X η).card ≤ ℓ ^ v := by
      intro η
      have h := thirdFiber_card_le_pureCount hℓ hs η
      rwa [hpc] at h
    by_contra hne
    have hlt : (thirdFiber X ξ).card < ℓ ^ v :=
      lt_of_le_of_ne (hle ξ) hne
    have hsum : X.card = ∑ η : ZMod m × ZMod n, (thirdFiber X η).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (s := X) (t := Finset.univ) (f := fun x => (x.1, x.2.1))
        (fun x _ => Finset.mem_univ _)]
      rfl
    have hsumlt : (∑ η : ZMod m × ZMod n, (thirdFiber X η).card)
        < ∑ _η : ZMod m × ZMod n, ℓ ^ v :=
      Finset.sum_lt_sum (fun η _ => hle η) ⟨ξ, Finset.mem_univ ξ, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      ZMod.card m, ZMod.card n, smul_eq_mul] at hsumlt
    rw [hcard] at hsum
    omega
  refine ⟨?_, hpc, hfiber⟩
  apply ReflectDigit.tiles_of_bijective_sum (T := freeComplement Y)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨x, t⟩ ⟨z, u⟩ h
    have ht := mem_freeComplement.mp t.property
    have hu := mem_freeComplement.mp u.property
    have hH1 : x.val.1 = z.val.1 := by
      have h1 := congrArg (fun w : G m n ℓ B => w.1) h
      simp only [Prod.fst_add, ht.1, hu.1, add_zero] at h1
      exact h1
    have hH2 : x.val.2.1 = z.val.2.1 := by
      have h2 := congrArg (fun w : G m n ℓ B => w.2.1) h
      simp only [Prod.snd_add, Prod.fst_add, ht.2.1, hu.2.1, add_zero] at h2
      exact h2
    have hxz : x.val = z.val := by
      by_contra hne
      have hδne : x.val.2.2 - z.val.2.2 ≠ 0 := by
        intro he
        apply hne
        exact Prod.ext hH1 (Prod.ext hH2 (sub_eq_zero.mp he))
      have hdvd : addOrderOf (x.val.2.2 - z.val.2.2) ∣ ℓ ^ B := by
        have h1 : addOrderOf (x.val.2.2 - z.val.2.2)
            ∣ Fintype.card (ZMod (ℓ ^ B)) := addOrderOf_dvd_card
        rwa [ZMod.card] at h1
      obtain ⟨k, hkB, hk⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp only [pow_zero] at hk
          have h1 : (1 : ℕ) • (x.val.2.2 - z.val.2.2) = 0 :=
            addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hk])
          simp at h1
          exact absurd h1 hδne
        · exact hpos
      have hmark : PureMark Y k :=
        pureMark_of_same_H hℓ hs x.property z.property hne hH1 hH2 hk1 hkB hk
      let j : Fin B := ⟨B - k, by omega⟩
      have hj : j ∈ markedPositions Y := by
        rw [mem_markedPositions]
        have : B - j.val = k := by simp [j]; omega
        rw [this]
        exact hmark
      have h3 := congrArg (fun w : G m n ℓ B => w.2.2) h
      simp only [Prod.snd_add] at h3
      have hord : addOrderOf (u.val.2.2 - t.val.2.2) = ℓ ^ (B - j.val) := by
        have heq : u.val.2.2 - t.val.2.2 = x.val.2.2 - z.val.2.2 := by
          rw [sub_eq_sub_iff_add_eq_add]
          exact (add_comm u.val.2.2 z.val.2.2).trans h3.symm
        rw [heq, hk]
        congr 1
        simp [j]
        omega
      exact SupportTiling.digit_ne_of_order hℓ.one_lt u.val.2.2 t.val.2.2 j
        hord (by rw [hu.2.2 j hj, ht.2.2 j hj])
    exact Prod.ext (Subtype.ext hxz) (Subtype.ext (by
      have h' : x.val + t.val = z.val + u.val := h
      rw [hxz] at h'
      exact add_left_cancel h'))
  · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hcard,
      card_freeComplement, hpc]
    have hG : Fintype.card (G m n ℓ B) = m * (n * ℓ ^ B) := by
      simp [G, Fintype.card_prod, ZMod.card]
    have hpow : ℓ ^ v * ℓ ^ (B - v) = ℓ ^ B := by
      rw [← pow_add, Nat.add_sub_cancel' hvB]
    rw [hG]
    calc m * n * ℓ ^ v * ℓ ^ (B - v)
        = m * n * (ℓ ^ v * ℓ ^ (B - v)) := by ring
      _ = m * (n * ℓ ^ B) := by rw [hpow]; ring

#print axioms card_markedPositions
#print axioms card_digitZero
#print axioms tiles_of_saturated_third

/-! ## a=1 / b=1 cap 供给与分支 (iii) 组装（裁剪后 c=f）

纸稿顺序：先 inactive 裁剪到 r 轴指数 f（F1/F2），再用纤维 cap。
本节定理以裁剪后形式为输入（`c=f`、`N=r^f·M`），cap 由谱对本身
供给，不再是显式假设；算术部分复用 `BranchCover` 已证结论。 -/

theorem padicValNat_mul_pow_of_ne {q r f M : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (hM : 0 < M) :
    padicValNat q (r ^ f * M) = padicValNat q M := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hnot : ¬ q ∣ r ^ f := by
    intro h
    have h1 : q ∣ r := hq.dvd_of_dvd_pow h
    rcases (Nat.dvd_prime hr).mp h1 with h2 | h2
    · exact hq.ne_one h2
    · exact hqr h2
  rw [padicValNat.mul (pow_ne_zero f hr.ne_zero) hM.ne',
    padicValNat.eq_zero_of_not_dvd hnot, zero_add]

/-- **a=1 谱侧 cap**（note-172 §4）：裁剪后 `N=r^f·M` 蕴含
`M ≤ p·q^min(v_q(M),b)`。p=2 时即二元 a=1 的 cap `M≤2q^min(v,b)`。 -/
theorem fibre_cap_a_eq_one {p q r b f M : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (_hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (CRTBox.Crt p q r 1 b f)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hM : 0 < M) (hN : X.card = r ^ f * M) :
    M ≤ p * q ^ min (padicValNat q M) b := by
  have hcop : Nat.Coprime q (p ^ 1 * r ^ f) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hq hp).mpr (Ne.symm hpq)).pow_right 1)
      (((Nat.coprime_primes hq hr).mpr hqr).pow_right f)
  have h := card_le_fiber_cap (m := p ^ 1) (n := r ^ f) (ℓ := q) (B := b)
    hq hcop (spectralPair_swap23 hs) (hX.image _)
  rw [Finset.card_image_of_injective _ (axisSwap23 p q r 1 b f).injective,
    hN, padicValNat_mul_pow_of_ne hq hr hqr hM] at h
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hr.pos f)
  calc r ^ f * M ≤ p ^ 1 * r ^ f * q ^ min (padicValNat q M) b := h
    _ = r ^ f * (p * q ^ min (padicValNat q M) b) := by ring

#print axioms fibre_cap_a_eq_one

/-- **b=1 谱侧 cap**（镜像）：裁剪后 `M ≤ q·p^min(v_p(M),a)`。 -/
theorem fibre_cap_b_eq_one {p q r a f M : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (_hqr : q ≠ r)
    {X Y : Finset (CRTBox.Crt p q r a 1 f)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hM : 0 < M) (hN : X.card = r ^ f * M) :
    M ≤ q * p ^ min (padicValNat p M) a := by
  have hcop : Nat.Coprime p (q ^ 1 * r ^ f) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hp hq).mpr hpq).pow_right 1)
      (((Nat.coprime_primes hp hr).mpr hpr).pow_right f)
  have h := card_le_fiber_cap (m := q ^ 1) (n := r ^ f) (ℓ := p) (B := a)
    hp hcop (spectralPair_rotate hs) (hX.image _)
  rw [Finset.card_image_of_injective _ (axisRotate p q r a 1 f).injective,
    hN, padicValNat_mul_pow_of_ne hp hr hpr hM] at h
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hr.pos f)
  calc r ^ f * M ≤ q ^ 1 * r ^ f * p ^ min (padicValNat p M) a := h
    _ = r ^ f * (q * p ^ min (padicValNat p M) a) := by ring

/-- q 轴饱和铺砌（交换第二、三轴后用第三轴版）。 -/
theorem tiles_q_of_saturated {p q r a b c v : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hq : q.Prime) (hpq : p ≠ q) (hqr : q ≠ r)
    (hp : p.Prime) (hr : r.Prime)
    {X Y : Finset (CRTBox.Crt p q r a b c)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hvB : v ≤ b)
    (hcard : X.card = p ^ a * r ^ c * q ^ v)
    (hval : padicValNat q X.card = v) :
    CRTBox.Tiles X ∧
      pureCount (Y.image (axisSwap23 p q r a b c)) b = v := by
  have hcop : Nat.Coprime q (p ^ a * r ^ c) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hq hp).mpr (Ne.symm hpq)).pow_right a)
      (((Nat.coprime_primes hq hr).mpr hqr).pow_right c)
  have hcard' : (X.image (axisSwap23 p q r a b c)).card
      = p ^ a * r ^ c * q ^ v := by
    rw [Finset.card_image_of_injective _ (axisSwap23 p q r a b c).injective]
    exact hcard
  have hval' : padicValNat q (X.image (axisSwap23 p q r a b c)).card = v := by
    rw [Finset.card_image_of_injective _ (axisSwap23 p q r a b c).injective]
    exact hval
  obtain ⟨ht, hpc, -⟩ := tiles_of_saturated_third hq hcop
    (spectralPair_swap23 hs) (hX.image _) hvB hcard' hval'
  exact ⟨tiles_swap23_iff.mpr ht, hpc⟩

/-- p 轴饱和铺砌（轮换三轴后用第三轴版）。 -/
theorem tiles_p_of_saturated {p q r a b c v : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hq : q.Prime) (hr : r.Prime)
    {X Y : Finset (CRTBox.Crt p q r a b c)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hvB : v ≤ a)
    (hcard : X.card = q ^ b * r ^ c * p ^ v)
    (hval : padicValNat p X.card = v) :
    CRTBox.Tiles X ∧
      pureCount (Y.image (axisRotate p q r a b c)) a = v := by
  have hcop : Nat.Coprime p (q ^ b * r ^ c) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hp hq).mpr hpq).pow_right b)
      (((Nat.coprime_primes hp hr).mpr hpr).pow_right c)
  have hcard' : (X.image (axisRotate p q r a b c)).card
      = q ^ b * r ^ c * p ^ v := by
    rw [Finset.card_image_of_injective _ (axisRotate p q r a b c).injective]
    exact hcard
  have hval' : padicValNat p (X.image (axisRotate p q r a b c)).card = v := by
    rw [Finset.card_image_of_injective _ (axisRotate p q r a b c).injective]
    exact hval
  obtain ⟨ht, hpc, -⟩ := tiles_of_saturated_third hp hcop
    (spectralPair_rotate hs) (hX.image _) hvB hcard' hval'
  exact ⟨tiles_rotate_iff.mpr ht, hpc⟩

/-- **分支 (iii) a=1 闭合（裁剪后）**：cap 供给 + 算术
（`branch_pq_fibre_a_eq_one`）+ 饱和铺砌，两岸都铺砌。
输入是裁剪后的环境（r 轴指数 f）与分支谓词；裁剪本身不在此。 -/
theorem branch_pq_fibre_a_eq_one_tiles {p q r b f M : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    {X Y : Finset (CRTBox.Crt p q r 1 b f)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hM : 0 < M) (hN : X.card = r ^ f * M)
    (hbranch : BranchCover.BranchPqFibre p q 1 b f M) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y ∧
      padicValNat q M ≤ b ∧ M = p * q ^ padicValNat q M := by
  have hcap := fibre_cap_a_eq_one hp hq hr (ne_of_lt hpq)
    (ne_of_lt (lt_trans hpq hqr)) (ne_of_lt hqr) hs hX hM hN
  obtain ⟨-, -, hcap'⟩ := BranchCover.branch_pq_fibre_a_eq_one hp hq hpq hM
    hbranch rfl
  obtain ⟨hvb, hMeq⟩ := hcap' hcap
  have hval : padicValNat q X.card = padicValNat q M := by
    rw [hN]
    exact padicValNat_mul_pow_of_ne hq hr (ne_of_lt hqr) hM
  have hcard : X.card = p ^ 1 * r ^ f * q ^ padicValNat q M := by
    calc X.card = r ^ f * M := hN
      _ = r ^ f * (p * q ^ padicValNat q M) := by
          conv_lhs => rw [hMeq]
      _ = p ^ 1 * r ^ f * q ^ padicValNat q M := by ring
  have hcardY : Y.card = p ^ 1 * r ^ f * q ^ padicValNat q M := by
    rw [← hs.card_eq]; exact hcard
  have hvalY : padicValNat q Y.card = padicValNat q M := by
    rw [← hs.card_eq]; exact hval
  exact ⟨(tiles_q_of_saturated hq (ne_of_lt hpq) (ne_of_lt hqr) hp hr
      hs hX hvb hcard hval).1,
    (tiles_q_of_saturated hq (ne_of_lt hpq) (ne_of_lt hqr) hp hr
      hs.symm hY hvb hcardY hvalY).1,
    hvb, hMeq⟩

/-- **分支 (iii) b=1 闭合（裁剪后，镜像）**。 -/
theorem branch_pq_fibre_b_eq_one_tiles {p q r a f M : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    {X Y : Finset (CRTBox.Crt p q r a 1 f)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hM : 0 < M) (hN : X.card = r ^ f * M)
    (hbranch : BranchCover.BranchPqFibre p q a 1 f M) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y ∧
      padicValNat p M ≤ a ∧ M = q * p ^ padicValNat p M := by
  have hcap := fibre_cap_b_eq_one hp hq hr (ne_of_lt hpq)
    (ne_of_lt (lt_trans hpq hqr)) (ne_of_lt hqr) hs hX hM hN
  obtain ⟨-, -, hcap'⟩ := BranchCover.branch_pq_fibre_b_eq_one hp hq hpq hM
    hbranch rfl
  obtain ⟨hua, hMeq⟩ := hcap' hcap
  have hval : padicValNat p X.card = padicValNat p M := by
    rw [hN]
    exact padicValNat_mul_pow_of_ne hp hr
      (ne_of_lt (lt_trans hpq hqr)) hM
  have hcard : X.card = q ^ 1 * r ^ f * p ^ padicValNat p M := by
    calc X.card = r ^ f * M := hN
      _ = r ^ f * (q * p ^ padicValNat p M) := by
          conv_lhs => rw [hMeq]
      _ = q ^ 1 * r ^ f * p ^ padicValNat p M := by ring
  have hcardY : Y.card = q ^ 1 * r ^ f * p ^ padicValNat p M := by
    rw [← hs.card_eq]; exact hcard
  have hvalY : padicValNat p Y.card = padicValNat p M := by
    rw [← hs.card_eq]; exact hval
  exact ⟨(tiles_p_of_saturated hp (ne_of_lt hpq)
      (ne_of_lt (lt_trans hpq hqr)) hq hr hs hX hua hcard hval).1,
    (tiles_p_of_saturated hp (ne_of_lt hpq)
      (ne_of_lt (lt_trans hpq hqr)) hq hr hs.symm hY hua hcardY hvalY).1,
    hua, hMeq⟩

/-! ## 奇点数：奇坐标投影单射与二元图形分支 -/

/-- **奇点数 ⇒ 奇坐标投影单射**（note-172 §3/§4 反复用）：
同奇坐标的两点之差是纯二元阶，迫使对岸纯二元标记，
进而 2∣N，与 N 奇矛盾。二元纯阶表为空是同一事实。 -/
theorem odd_snd_injective {q r a b c : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    {X Y : Finset (CRTBox.Crt 2 q r a b c)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hodd : Odd X.card) :
    Set.InjOn Prod.snd (↑X : Set (CRTBox.Crt 2 q r a b c)) := by
  intro x hx z hz he
  by_contra hne
  -- 轮换到 (q,r,2)，同 H 标签的纯二元差给出对岸纯标记。
  have hs' := spectralPair_rotate hs
  have hx' : axisRotate 2 q r a b c x
      ∈ X.image (axisRotate 2 q r a b c) :=
    Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hz' : axisRotate 2 q r a b c z
      ∈ X.image (axisRotate 2 q r a b c) :=
    Finset.mem_image.mpr ⟨z, hz, rfl⟩
  have hne' : axisRotate 2 q r a b c x ≠ axisRotate 2 q r a b c z :=
    fun h => hne ((axisRotate 2 q r a b c).injective h)
  have hH1 : (axisRotate 2 q r a b c x).1
      = (axisRotate 2 q r a b c z).1 := by
    show x.2.1 = z.2.1
    exact congrArg (fun w : ZMod (q ^ b) × ZMod (r ^ c) => w.1) he
  have hH2 : (axisRotate 2 q r a b c x).2.1
      = (axisRotate 2 q r a b c z).2.1 := by
    show x.2.2 = z.2.2
    exact congrArg (fun w : ZMod (q ^ b) × ZMod (r ^ c) => w.2) he
  have hδne : (axisRotate 2 q r a b c x).2.2
      - (axisRotate 2 q r a b c z).2.2 ≠ 0 := by
    intro hδ
    apply hne'
    exact Prod.ext hH1 (Prod.ext hH2 (sub_eq_zero.mp hδ))
  have hdvd : addOrderOf ((axisRotate 2 q r a b c x).2.2
      - (axisRotate 2 q r a b c z).2.2) ∣ 2 ^ a := by
    have h1 : addOrderOf ((axisRotate 2 q r a b c x).2.2
        - (axisRotate 2 q r a b c z).2.2)
        ∣ Fintype.card (ZMod (2 ^ a)) := addOrderOf_dvd_card
    rwa [ZMod.card] at h1
  obtain ⟨k, hka, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp only [pow_zero] at hk
      have h1 : (1 : ℕ) • ((axisRotate 2 q r a b c x).2.2
          - (axisRotate 2 q r a b c z).2.2) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hk])
      simp at h1
      exact absurd h1 hδne
    · exact hpos
  have hmark : PureMark (Y.image (axisRotate 2 q r a b c)) k :=
    pureMark_of_same_H Nat.prime_two hs' hx' hz' hne' hH1 hH2 hk1 hka hk
  have hpc1 : 1 ≤ pureCount (Y.image (axisRotate 2 q r a b c)) a := by
    classical
    unfold pureCount
    apply Finset.card_pos.mpr
    exact ⟨k, mem_pureMarks.mpr ⟨⟨hk1, hka⟩, hmark⟩⟩
  have hcop : Nat.Coprime 2 (q ^ b * r ^ c) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes Nat.prime_two hq).mpr
        (Ne.symm hq2)).pow_right b)
      (((Nat.coprime_primes Nat.prime_two hr).mpr
        (Ne.symm hr2)).pow_right c)
  have hle := pureCount_le_padicVal (m := q ^ b) (n := r ^ c) (ℓ := 2)
    (B := a) Nat.prime_two hcop hs' (hX.image _)
  rw [Finset.card_image_of_injective _ (axisRotate 2 q r a b c).injective]
    at hle
  have h2dvd : 2 ∣ X.card := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hpos : X.card ≠ 0 := (Finset.card_pos.mpr hX).ne'
    have h1 : 2 ^ 1 ∣ X.card :=
      (padicValNat_dvd_iff_le hpos).mpr (le_trans hpc1 hle)
    simpa using h1
  exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2dvd)

/-- **二元 a=1、v=b 图形分支**（note-172 §4 (v) 终端）：
裁剪后 `N=q^b·r^f` 且 N 奇时，奇坐标投影双射，
以整个二元因子为补集铺砌（`GraphTiling.crt_tiles_of_bijective_odd`）。 -/
theorem binary_graph_tiles {q r b f : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    {X Y : Finset (CRTBox.Crt 2 q r 1 b f)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hodd : Odd X.card) (hcard : X.card = q ^ b * r ^ f) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  have hbij : ∀ Z : Finset (CRTBox.Crt 2 q r 1 b f),
      Z.Nonempty → Z.card = q ^ b * r ^ f →
      (∃ W, IsSpectralPair Z W) →
      Function.Bijective (fun z : Z => z.val.2) := by
    intro Z hZ hZcard hZW
    obtain ⟨W, hZW'⟩ := hZW
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro u v huv
      apply Subtype.ext
      exact odd_snd_injective hq hr hq2 hr2 hZW' hZ
        (by rw [hZcard, ← hcard]; exact hodd)
        (Finset.mem_coe.mpr u.property) (Finset.mem_coe.mpr v.property) huv
    · rw [Fintype.card_coe, hZcard, Fintype.card_prod, ZMod.card, ZMod.card]
  refine ⟨GraphTiling.crt_tiles_of_bijective_odd
      (hbij X hX hcard ⟨Y, hs⟩),
    GraphTiling.crt_tiles_of_bijective_odd
      (hbij Y hY (by rw [← hs.card_eq]; exact hcard) ⟨X, hs.symm⟩)⟩

#print axioms fibre_cap_b_eq_one
#print axioms tiles_q_of_saturated
#print axioms tiles_p_of_saturated
#print axioms branch_pq_fibre_a_eq_one_tiles
#print axioms branch_pq_fibre_b_eq_one_tiles
#print axioms odd_snd_injective
#print axioms binary_graph_tiles

end PaqBRC.FiberSaturation
