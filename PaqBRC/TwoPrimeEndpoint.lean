module

public import PaqBRC.FiberSaturation

@[expose] public section

/-!
# F3 待接端点 (2)：Song–Wang 两素数谱⇒铺砌本体

纸稿/文献：Song–Wang, *Fuglede's conjecture holds on Z_{p^a q^b}*,
arXiv:2611.38476v1（2026-11-28，34 页）。摘要要点（已核 arXiv 页）：
不同素数 p,q、正指数 a,b，非空谱子集必铺砌；路线是 Malikiosis 的
极大谱对/极小反例模数约化，带权特征投影给出剩余类比例的分母限制，
分圆零点给出其差的第二限制，两者迫使模 q 在初始 p 层均匀，
与无吸收性矛盾。本文件**不**把该定理当公理：项目内终端步
`BranchCover.tiles₂_of_support₂` 已证，缺的恰是「谱对 ⇒ 双向纯阶
支撑 `Support₂`」，下面把它写成精确待接签名 `SongWangSupportGap`，
并证明它一旦供给即得 `BranchCover.SongWangTwoPrime` 与循环群形式。

原始输入：两轴谱对 `BranchCover.IsSpectralPair₂ X Y`
（`ZMod (p^a) × ZMod (q^b)`，核 `CRTBridge.productChar₂`），非空显式。

证明产物（无条件子结论）：
* 一轴端点（a=0 或 b=0）：纤维 cap 迫使点数是素数幂，饱和铺砌；
* 奇旁观者：q 奇且 q∤N（或 p 奇且 p∤N）时整轴删除 + 一轴端点 + carry；
* a=b=1 全证（旁观者 / 满群 / 奇点数图形三种情形）；
* 饱和点数 N=p^a·q^v、N=p^u·q^b 两岸铺砌；
* 剩余情形的精确签名 `SongWangRemainingGap`：除上述子情形外，
  只剩「两奇轴都整除 N」或「一轴为 2 且奇轴整除 N」、且非 a=b=1
  的情形；它一旦供给即得完整两素数端点。

下一站：Song–Wang 本体（极大谱对约化 + 带权投影分母限制 +
分圆差限制 + 无吸收矛盾）或等价地谱对⇒`Support₂` 的证明；
在此之前分支 (i) 旁观者只能条件闭合（见 `FiberSaturation`）。
-/

namespace PaqBRC.TwoPrime

open Finset PaqBRC.PrefixRankNorm PaqBRC.FiberSaturation

/-! ## 精确待接签名：谱对 ⇒ 双向纯阶支撑 -/

/-- **Song–Wang 本体的项目内等价缺口（未证明）**：两素数谱对的
双向纯阶支撑。终端步 `tiles₂_both_of_support₂` 已证，故此签名
一旦供给，两素数端点即闭合。它是 Song–Wang 证明在项目接口上
需要交付的精确子结论，不冒充已证。 -/
def SongWangSupportGap : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q],
    p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ∀ X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → Y.Nonempty → BranchCover.IsSpectralPair₂ X Y →
      ∃ r : ℕ, ∃ _ : NeZero r, r.Prime ∧ r ≠ p ∧ r ≠ q ∧
        BranchCover.Support₂ r X Y ∧ BranchCover.Support₂ r Y X

/-- 支撑缺口 ⇒ 两素数端点（终端步已证）。 -/
theorem songWangTwoPrime_of_supportGap (h : SongWangSupportGap) :
    BranchCover.SongWangTwoPrime := by
  intro p q a b _ _ hp hq hpq ha hb X Y hX hY hs
  obtain ⟨r, hr0, hr, hrp, hrq, hsXY, hsYX⟩ :=
    h p q a b hp hq hpq ha hb X Y hX hY hs
  haveI : NeZero r := hr0
  exact BranchCover.tiles₂_both_of_support₂ hp hq hr hpq
    (Ne.symm hrp) (Ne.symm hrq) hX hY hs.card_eq hsXY hsYX

/-- 支撑缺口 ⇒ 字面循环群形式（经已证等价 `songWangTwoPrime_iff_cyclic`）。 -/
theorem songWangCyclic_of_supportGap (h : SongWangSupportGap) :
    BranchCover.SongWangCyclic :=
  BranchCover.songWangTwoPrime_iff_cyclic.mp
    (songWangTwoPrime_of_supportGap h)

#print axioms songWangTwoPrime_of_supportGap
#print axioms songWangCyclic_of_supportGap

/-! ## 两轴嵌入第三轴位置 -/

/-- 把 q 轴搬到第三轴：`(x₁,x₂) ↦ (x₁,0,x₂) ∈ Crt p p q a 0 b`
（即 `G (p^a) (p^0) q b`，写成 Crt 形以便整轴删除直接接）。 -/
def embedSndAxis {p q a b : ℕ} (x : ZMod (p ^ a) × ZMod (q ^ b)) :
    CRTBox.Crt p p q a 0 b :=
  (x.1, 0, x.2)

/-- 把 p 轴搬到第三轴：`(x₁,x₂) ↦ (x₂,0,x₁) ∈ Crt q q p b 0 a`。 -/
def embedFstAxis {p q a b : ℕ} (x : ZMod (p ^ a) × ZMod (q ^ b)) :
    CRTBox.Crt q q p b 0 a :=
  (x.2, 0, x.1)

theorem embedSndAxis_injective {p q a b : ℕ} :
    Function.Injective (embedSndAxis (p := p) (q := q) (a := a) (b := b)) := by
  intro x z h
  injection h with h1 h2
  injection h2 with _ h3
  exact Prod.ext h1 h3

theorem embedFstAxis_injective {p q a b : ℕ} :
    Function.Injective (embedFstAxis (p := p) (q := q) (a := a) (b := b)) := by
  intro x z h
  injection h with h1 h2
  injection h2 with _ h3
  exact Prod.ext h3 h1

theorem spectralPair_embedSndAxis {p q a b : ℕ} [NeZero p] [NeZero q]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hs : BranchCover.IsSpectralPair₂ X Y) :
    IsSpectralPair (X.image embedSndAxis) (Y.image embedSndAxis) := by
  refine hs.image _ _ embedSndAxis_injective.injOn
    embedSndAxis_injective.injOn ?_
  intro x _ y _
  simp only [embedSndAxis, productChar, CRTBridge.productChar₂, mul_zero,
    AddChar.map_zero_eq_one, mul_one]

theorem spectralPair_embedFstAxis {p q a b : ℕ} [NeZero p] [NeZero q]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hs : BranchCover.IsSpectralPair₂ X Y) :
    IsSpectralPair (X.image embedFstAxis) (Y.image embedFstAxis) := by
  refine hs.image _ _ embedFstAxis_injective.injOn
    embedFstAxis_injective.injOn ?_
  intro x _ y _
  simp only [embedFstAxis, productChar, CRTBridge.productChar₂, mul_zero,
    AddChar.map_zero_eq_one, mul_one]
  ring

/-- 嵌入像铺砌 ⇒ 原两轴集铺砌（同态提回，嵌入单射）。 -/
theorem tiles₂_of_tiles_embedSndAxis {p q a b : ℕ}
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (ht : ReflectDigit.Tiles (X.image embedSndAxis)) :
    BranchCover.Tiles₂ X := by
  classical
  let φ : (ZMod (p ^ a) × ZMod (q ^ b)) →+ CRTBox.Crt p p q a 0 b :=
    { toFun := embedSndAxis
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ReflectDigit.tiles_of_tiles_image_addMonoidHom φ
    embedSndAxis_injective.injOn ht

theorem tiles₂_of_tiles_embedFstAxis {p q a b : ℕ}
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (ht : ReflectDigit.Tiles (X.image embedFstAxis)) :
    BranchCover.Tiles₂ X := by
  classical
  let φ : (ZMod (p ^ a) × ZMod (q ^ b)) →+ CRTBox.Crt q q p b 0 a :=
    { toFun := embedFstAxis
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ReflectDigit.tiles_of_tiles_image_addMonoidHom φ
    embedFstAxis_injective.injOn ht

/-- 两轴谱对对称性（transpose + 核对称）。 -/
theorem spectralPair₂_symm {p q a b : ℕ} [NeZero p] [NeZero q]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hs : BranchCover.IsSpectralPair₂ X Y) :
    BranchCover.IsSpectralPair₂ Y X := by
  have ht := hs.transpose (fun x _ y _ => by
    simp [CRTBridge.productChar₂, ZMod.stdAddChar_apply, Circle.norm_coe])
  have he : (fun y x : ZMod (p ^ a) × ZMod (q ^ b) =>
      CRTBridge.productChar₂ x y) = CRTBridge.productChar₂ := by
    funext y x
    simp only [CRTBridge.productChar₂, mul_comm]
  rw [he] at ht
  exact ht

/-! ## 饱和点数与一轴端点 -/

/-- q 轴饱和：`N=p^a·q^v`、`v=v_q(N)≤b` ⇒ 两岸铺砌。 -/
theorem tiles₂_of_saturated_snd {p q a b v : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hs : BranchCover.IsSpectralPair₂ X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hvB : v ≤ b)
    (hcard : X.card = p ^ a * q ^ v)
    (hval : padicValNat q X.card = v) :
    BranchCover.Tiles₂ X ∧ BranchCover.Tiles₂ Y := by
  have hcop : Nat.Coprime q (p ^ a * p ^ 0) := by
    simpa using ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq)).pow_right a
  have hone : ∀ Z : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Z.Nonempty → Z.card = p ^ a * q ^ v → padicValNat q Z.card = v →
      (∃ W, BranchCover.IsSpectralPair₂ Z W) → BranchCover.Tiles₂ Z := by
    intro Z hZ hZcard hZval ⟨W, hZW⟩
    have hcard' : (Z.image embedSndAxis).card = p ^ a * p ^ 0 * q ^ v := by
      rw [Finset.card_image_of_injective _ embedSndAxis_injective, hZcard]
      ring
    have hval' : padicValNat q (Z.image embedSndAxis).card = v := by
      rw [Finset.card_image_of_injective _ embedSndAxis_injective]
      exact hZval
    obtain ⟨ht, -, -⟩ := tiles_of_saturated_third hq hcop
      (spectralPair_embedSndAxis hZW) (hZ.image _) hvB hcard' hval'
    exact tiles₂_of_tiles_embedSndAxis ht
  exact ⟨hone X hX hcard hval ⟨Y, hs⟩,
    hone Y hY (by rw [← hs.card_eq]; exact hcard)
      (by rw [← hs.card_eq]; exact hval) ⟨X, spectralPair₂_symm hs⟩⟩

/-- p 轴饱和（镜像）：`N=q^b·p^u`、`u=v_p(N)≤a` ⇒ 两岸铺砌。 -/
theorem tiles₂_of_saturated_fst {p q a b u : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hs : BranchCover.IsSpectralPair₂ X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) (huA : u ≤ a)
    (hcard : X.card = q ^ b * p ^ u)
    (hval : padicValNat p X.card = u) :
    BranchCover.Tiles₂ X ∧ BranchCover.Tiles₂ Y := by
  have hcop : Nat.Coprime p (q ^ b * q ^ 0) := by
    simpa using ((Nat.coprime_primes hp hq).mpr hpq).pow_right b
  have hone : ∀ Z : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Z.Nonempty → Z.card = q ^ b * p ^ u → padicValNat p Z.card = u →
      (∃ W, BranchCover.IsSpectralPair₂ Z W) → BranchCover.Tiles₂ Z := by
    intro Z hZ hZcard hZval ⟨W, hZW⟩
    have hcard' : (Z.image embedFstAxis).card = q ^ b * q ^ 0 * p ^ u := by
      rw [Finset.card_image_of_injective _ embedFstAxis_injective, hZcard]
      ring
    have hval' : padicValNat p (Z.image embedFstAxis).card = u := by
      rw [Finset.card_image_of_injective _ embedFstAxis_injective]
      exact hZval
    obtain ⟨ht, -, -⟩ := tiles_of_saturated_third hp hcop
      (spectralPair_embedFstAxis hZW) (hZ.image _) huA hcard' hval'
    exact tiles₂_of_tiles_embedFstAxis ht
  exact ⟨hone X hX hcard hval ⟨Y, hs⟩,
    hone Y hY (by rw [← hs.card_eq]; exact hcard)
      (by rw [← hs.card_eq]; exact hval) ⟨X, spectralPair₂_symm hs⟩⟩

/-- **一轴端点**：b=0 时两素数端点无条件成立。
纤维 cap 迫使 `N=p^{v_p(N)}` 且 `v_p(N)≤a`，再饱和铺砌。 -/
theorem tiles₂_of_b_eq_zero {p q a : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (_hq : q.Prime)
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ 0))}
    (hs : BranchCover.IsSpectralPair₂ X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    BranchCover.Tiles₂ X ∧ BranchCover.Tiles₂ Y := by
  set v := padicValNat p X.card with hv
  have hpos : 0 < X.card := Finset.card_pos.mpr hX
  have hpdvd : p ^ v ∣ X.card := pow_padicValNat_dvd
  have hple : p ^ v ≤ X.card := Nat.le_of_dvd hpos hpdvd
  have hcap : X.card ≤ p ^ min v a := by
    have h := card_le_fiber_cap (m := q ^ 0) (n := q ^ 0) (ℓ := p) (B := a)
      hp (by simp) (spectralPair_embedFstAxis hs) (hX.image _)
    rw [Finset.card_image_of_injective _ embedFstAxis_injective, ← hv] at h
    simpa using h
  have hva : v ≤ a := by
    by_contra h
    push Not at h
    have hmin : min v a = a := min_eq_right h.le
    rw [hmin] at hcap
    have hlt : p ^ a < p ^ v := Nat.pow_lt_pow_right hp.one_lt h
    omega
  have hcard : X.card = q ^ 0 * p ^ v := by
    have hmin : min v a = v := min_eq_left hva
    rw [hmin] at hcap
    simp only [pow_zero, one_mul]
    exact le_antisymm hcap hple
  have hone : ∀ Z : Finset (ZMod (p ^ a) × ZMod (q ^ 0)),
      Z.Nonempty → Z.card = q ^ 0 * p ^ v →
      (∃ W, BranchCover.IsSpectralPair₂ Z W) → BranchCover.Tiles₂ Z := by
    intro Z hZ hZcard ⟨W, hZW⟩
    have hcard' : (Z.image embedFstAxis).card = q ^ 0 * q ^ 0 * p ^ v := by
      rw [Finset.card_image_of_injective _ embedFstAxis_injective, hZcard]
      ring
    have hval' : padicValNat p (Z.image embedFstAxis).card = v := by
      rw [Finset.card_image_of_injective _ embedFstAxis_injective, hZcard]
      have : Fact p.Prime := ⟨hp⟩
      simp
    obtain ⟨ht, -, -⟩ := tiles_of_saturated_third hp (by simp)
      (spectralPair_embedFstAxis hZW) (hZ.image _) hva hcard' hval'
    exact tiles₂_of_tiles_embedFstAxis ht
  exact ⟨hone X hX hcard ⟨Y, hs⟩,
    hone Y hY (by rw [← hs.card_eq]; exact hcard)
      ⟨X, spectralPair₂_symm hs⟩⟩

/-- 一轴端点镜像：a=0。 -/
theorem tiles₂_of_a_eq_zero {p q b : ℕ} [NeZero p] [NeZero q]
    (_hp : p.Prime) (hq : q.Prime)
    {X Y : Finset (ZMod (p ^ 0) × ZMod (q ^ b))}
    (hs : BranchCover.IsSpectralPair₂ X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    BranchCover.Tiles₂ X ∧ BranchCover.Tiles₂ Y := by
  set v := padicValNat q X.card with hv
  have hpos : 0 < X.card := Finset.card_pos.mpr hX
  have hqdvd : q ^ v ∣ X.card := pow_padicValNat_dvd
  have hqle : q ^ v ≤ X.card := Nat.le_of_dvd hpos hqdvd
  have hcap : X.card ≤ q ^ min v b := by
    have h := card_le_fiber_cap (m := p ^ 0) (n := p ^ 0) (ℓ := q) (B := b)
      hq (by simp) (spectralPair_embedSndAxis hs) (hX.image _)
    rw [Finset.card_image_of_injective _ embedSndAxis_injective, ← hv] at h
    simpa using h
  have hvb : v ≤ b := by
    by_contra h
    push Not at h
    have hmin : min v b = b := min_eq_right h.le
    rw [hmin] at hcap
    have hlt : q ^ b < q ^ v := Nat.pow_lt_pow_right hq.one_lt h
    omega
  have hcard : X.card = p ^ 0 * q ^ v := by
    have hmin : min v b = v := min_eq_left hvb
    rw [hmin] at hcap
    simp only [pow_zero, one_mul]
    exact le_antisymm hcap hqle
  have hone : ∀ Z : Finset (ZMod (p ^ 0) × ZMod (q ^ b)),
      Z.Nonempty → Z.card = p ^ 0 * q ^ v →
      (∃ W, BranchCover.IsSpectralPair₂ Z W) → BranchCover.Tiles₂ Z := by
    intro Z hZ hZcard ⟨W, hZW⟩
    have hcard' : (Z.image embedSndAxis).card = p ^ 0 * p ^ 0 * q ^ v := by
      rw [Finset.card_image_of_injective _ embedSndAxis_injective, hZcard]
      ring
    have hval' : padicValNat q (Z.image embedSndAxis).card = v := by
      rw [Finset.card_image_of_injective _ embedSndAxis_injective, hZcard]
      have : Fact q.Prime := ⟨hq⟩
      simp
    obtain ⟨ht, -, -⟩ := tiles_of_saturated_third hq (by simp)
      (spectralPair_embedSndAxis hZW) (hZ.image _) hvb hcard' hval'
    exact tiles₂_of_tiles_embedSndAxis ht
  exact ⟨hone X hX hcard ⟨Y, hs⟩,
    hone Y hY (by rw [← hs.card_eq]; exact hcard)
      ⟨X, spectralPair₂_symm hs⟩⟩

#print axioms tiles₂_of_saturated_snd
#print axioms tiles₂_of_saturated_fst
#print axioms tiles₂_of_b_eq_zero
#print axioms tiles₂_of_a_eq_zero

/-! ## 两轴奇旁观者 -/

/-- q 奇且 q∤N：整轴删除 q 后剩一轴端点，carry 提回。 -/
theorem tiles₂_of_spectator_snd {p q a b : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hq2 : q ≠ 2)
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hs : BranchCover.IsSpectralPair₂ X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hN : ¬ q ∣ X.card) :
    BranchCover.Tiles₂ X ∧ BranchCover.Tiles₂ Y := by
  classical
  have hcop : Nat.Coprime q (p ^ a * p ^ 0) := by
    simpa using ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq)).pow_right a
  have hN' : ¬ q ∣ (X.image embedSndAxis).card := by
    rw [Finset.card_image_of_injective _ embedSndAxis_injective]
    exact hN
  obtain ⟨hs0, -, -, hinjX, hinjY⟩ := spectator_delete_third
    (p := p) (q := p) (r := q) (a := a) (b := 0) (c := b)
    hq hq2 hcop (spectralPair_embedSndAxis hs) hN'
  have hs2 := spectralPair₂_of_projThird hs0
  have himg : ∀ Z : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      ((Z.image embedSndAxis).image
          (projThird (p := p) (q := p) (r := q) (a := a) (b := 0) (c := b))).image
          (projTwo (p := p) (q := p) (r := q) (a := a) (b := 0) (c := 0))
        = (Z.image embedSndAxis).image
          (projTwo (p := p) (q := p) (r := q) (a := a) (b := 0) (c := b)) := by
    intro Z
    rw [Finset.image_image, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro z _
    rfl
  rw [himg X, himg Y] at hs2
  obtain ⟨htX, htY⟩ := tiles₂_of_b_eq_zero hp hp hs2
    ((hX.image _).image _) ((hY.image _).image _)
  exact ⟨tiles₂_of_tiles_embedSndAxis
      (tiles_of_tiles_projTwo
        (injOn_projTwo_of_injOn_projThird hinjX) htX),
    tiles₂_of_tiles_embedSndAxis
      (tiles_of_tiles_projTwo
        (injOn_projTwo_of_injOn_projThird hinjY) htY)⟩

/-- p 奇且 p∤N（镜像）。 -/
theorem tiles₂_of_spectator_fst {p q a b : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2)
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hs : BranchCover.IsSpectralPair₂ X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hN : ¬ p ∣ X.card) :
    BranchCover.Tiles₂ X ∧ BranchCover.Tiles₂ Y := by
  classical
  have hcop : Nat.Coprime p (q ^ b * q ^ 0) := by
    simpa using ((Nat.coprime_primes hp hq).mpr hpq).pow_right b
  have hN' : ¬ p ∣ (X.image embedFstAxis).card := by
    rw [Finset.card_image_of_injective _ embedFstAxis_injective]
    exact hN
  obtain ⟨hs0, -, -, hinjX, hinjY⟩ := spectator_delete_third
    (p := q) (q := q) (r := p) (a := b) (b := 0) (c := a)
    hp hp2 hcop (spectralPair_embedFstAxis hs) hN'
  have hs2 := spectralPair₂_of_projThird hs0
  have himg : ∀ Z : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      ((Z.image embedFstAxis).image
          (projThird (p := q) (q := q) (r := p) (a := b) (b := 0) (c := a))).image
          (projTwo (p := q) (q := q) (r := p) (a := b) (b := 0) (c := 0))
        = (Z.image embedFstAxis).image
          (projTwo (p := q) (q := q) (r := p) (a := b) (b := 0) (c := a)) := by
    intro Z
    rw [Finset.image_image, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro z _
    rfl
  rw [himg X, himg Y] at hs2
  obtain ⟨htX, htY⟩ := tiles₂_of_b_eq_zero hq hq hs2
    ((hX.image _).image _) ((hY.image _).image _)
  exact ⟨tiles₂_of_tiles_embedFstAxis
      (tiles_of_tiles_projTwo
        (injOn_projTwo_of_injOn_projThird hinjX) htX),
    tiles₂_of_tiles_embedFstAxis
      (tiles_of_tiles_projTwo
        (injOn_projTwo_of_injOn_projThird hinjY) htY)⟩

/-- 嵌入三轴（第三坐标 0）单射。 -/
theorem embed_zero_injective {m n c : ℕ} :
    Function.Injective
      (fun x : ZMod m × ZMod n => (x.1, x.2, (0 : ZMod c))) := by
  intro u v he
  injection he with h1 h2
  injection h2 with h2 _
  exact Prod.ext h1 h2

/-! ## a=b=1 全证 -/

/-- 两轴交换的加法等价。 -/
def swap₂ (p q a b : ℕ) :
    (ZMod (p ^ a) × ZMod (q ^ b)) ≃+ (ZMod (q ^ b) × ZMod (p ^ a)) where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem spectralPair₂_swap {p q a b : ℕ} [NeZero p] [NeZero q]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hs : BranchCover.IsSpectralPair₂ X Y) :
    BranchCover.IsSpectralPair₂ (X.image (swap₂ p q a b))
      (Y.image (swap₂ p q a b)) := by
  refine hs.image _ _ (swap₂ p q a b).injective.injOn
    (swap₂ p q a b).injective.injOn ?_
  intro x _ y _
  simp [swap₂, CRTBridge.productChar₂, mul_comm]

theorem tiles₂_swap_iff {p q a b : ℕ}
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    BranchCover.Tiles₂ X ↔
      BranchCover.Tiles₂ (X.image (swap₂ p q a b)) :=
  CRTBridge.tiles_image_addEquiv_iff (swap₂ p q a b)

/-- a=b=1 且 q 奇：旁观者 / 满群 / 奇点数图形。 -/
theorem tiles₂_a_b_eq_one_of_q_odd {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hq2 : q ≠ 2)
    {X Y : Finset (ZMod (p ^ 1) × ZMod (q ^ 1))}
    (hs : BranchCover.IsSpectralPair₂ X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    BranchCover.Tiles₂ X ∧ BranchCover.Tiles₂ Y := by
  by_cases hqN : q ∣ X.card
  · have hle : X.card ≤ p * q := by
      have h := Finset.card_le_univ X
      simpa [Fintype.card_prod, ZMod.card] using h
    by_cases hp2 : p = 2
    · subst hp2
      -- N=q（图形）或 N=2q（满群）。
      obtain ⟨t, ht⟩ := hqN
      have htpos : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h | h
        · rw [h, mul_zero] at ht
          exact absurd ht (Finset.card_pos.mpr hX).ne'
        · exact h
      have ht2 : t ≤ 2 := by
        rw [ht] at hle
        have hqpos : 0 < q := hq.pos
        nlinarith
      rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
      · -- N=q 奇，snd 投影单射 + 计数 ⇒ 双射，图形铺砌。
        have hcard : X.card = q := by rw [ht, mul_one]
        have hodd : Odd X.card := by
          rw [hcard]; exact hq.odd_of_ne_two hq2
        have hbij : ∀ Z : Finset (ZMod (2 ^ 1) × ZMod (q ^ 1)),
            Z.Nonempty → Z.card = q →
            (∃ W, BranchCover.IsSpectralPair₂ Z W) →
            Function.Bijective (fun z : Z => z.val.2) := by
          intro Z hZ hZcard ⟨W, hZW⟩
          -- 嵌入三轴用奇投影单射（r:=q 亦可，互素只用奇性）。
          have hs3 : IsSpectralPair
              (Z.image (fun z => (z.1, z.2, (0 : ZMod (q ^ 0)))))
              (W.image (fun z => (z.1, z.2, (0 : ZMod (q ^ 0))))) := by
            refine hZW.image _ _ embed_zero_injective.injOn
              embed_zero_injective.injOn (fun u _ v _ => ?_)
            simp only [productChar, CRTBridge.productChar₂, mul_zero,
              AddChar.map_zero_eq_one, mul_one]
          have hoddZ : Odd (Z.image
              (fun z => (z.1, z.2, (0 : ZMod (q ^ 0))))).card := by
            rw [Finset.card_image_of_injective _ embed_zero_injective,
              hZcard]
            exact hq.odd_of_ne_two hq2
          have hinj3 : Set.InjOn Prod.snd
              (↑(Z.image (fun z => (z.1, z.2, (0 : ZMod (q ^ 0))))) :
                Set (CRTBox.Crt 2 q q 1 1 0)) :=
            odd_snd_injective hq hq hq2 hq2 hs3
              (hZ.image (fun z => (z.1, z.2, (0 : ZMod (q ^ 0))))) hoddZ
          apply (Fintype.bijective_iff_injective_and_card _).mpr
          constructor
          · intro u v huv
            apply Subtype.ext
            have h1 : (u.val.1, u.val.2, (0 : ZMod (q ^ 0)))
                = (v.val.1, v.val.2, (0 : ZMod (q ^ 0))) := by
              apply hinj3
                (Finset.mem_coe.mpr (Finset.mem_image.mpr
                  ⟨u.val, u.property, rfl⟩))
                (Finset.mem_coe.mpr (Finset.mem_image.mpr
                  ⟨v.val, v.property, rfl⟩))
              show (u.val.2, (0 : ZMod (q ^ 0))) = (v.val.2, 0)
              exact Prod.ext huv rfl
            injection h1 with h1 h2
            injection h2 with h2 _
            exact Prod.ext h1 h2
          · rw [Fintype.card_coe, hZcard, ZMod.card, pow_one]
        have htX : BranchCover.Tiles₂ X :=
          ⟨Set.univ ×ˢ {0},
            GraphTiling.tilesWith_univ_prod_zero_of_bijective_snd
              (hbij X hX hcard ⟨Y, hs⟩)⟩
        have htY : BranchCover.Tiles₂ Y :=
          ⟨Set.univ ×ˢ {0},
            GraphTiling.tilesWith_univ_prod_zero_of_bijective_snd
              (hbij Y hY (by rw [← hs.card_eq]; exact hcard)
                ⟨X, spectralPair₂_symm hs⟩)⟩
        exact ⟨htX, htY⟩
      · -- N=2q=pq，满群。
        have hcard : X.card = 2 * q := by rw [ht]; ring
        have hXuniv : X = Finset.univ := by
          apply Finset.eq_univ_of_card
          simp [hcard, Fintype.card_prod, ZMod.card]
        have hYuniv : Y = Finset.univ := by
          apply Finset.eq_univ_of_card
          simp [← hs.card_eq, hcard, Fintype.card_prod, ZMod.card]
        exact ⟨by rw [hXuniv]; exact ReflectDigit.tiles_univ,
          by rw [hYuniv]; exact ReflectDigit.tiles_univ⟩
    · by_cases hpN : p ∣ X.card
      · -- pq∣N 且 N≤pq ⇒ 满群。
        have hpqN : p * q ∣ X.card :=
          ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpN hqN
        have hcard : X.card = p * q :=
          le_antisymm hle (Nat.le_of_dvd (Finset.card_pos.mpr hX) hpqN)
        have hXuniv : X = Finset.univ := by
          apply Finset.eq_univ_of_card
          simp [hcard, Fintype.card_prod, ZMod.card]
        have hYuniv : Y = Finset.univ := by
          apply Finset.eq_univ_of_card
          simp [← hs.card_eq, hcard, Fintype.card_prod, ZMod.card]
        exact ⟨by rw [hXuniv]; exact ReflectDigit.tiles_univ,
          by rw [hYuniv]; exact ReflectDigit.tiles_univ⟩
      · exact tiles₂_of_spectator_fst hp hq hpq hp2 hs hX hY hpN
  · exact tiles₂_of_spectator_snd hp hq hpq hq2 hs hX hY hqN

/-- **a=b=1 两素数端点全证**（q=2 时交换两轴）。 -/
theorem tiles₂_a_b_eq_one {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {X Y : Finset (ZMod (p ^ 1) × ZMod (q ^ 1))}
    (hs : BranchCover.IsSpectralPair₂ X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    BranchCover.Tiles₂ X ∧ BranchCover.Tiles₂ Y := by
  by_cases hq2 : q = 2
  · have hp2 : p ≠ 2 := fun h => hpq (by rw [h, hq2])
    obtain ⟨htX, htY⟩ := tiles₂_a_b_eq_one_of_q_odd hq hp (Ne.symm hpq) hp2
      (spectralPair₂_swap hs) (hX.image _) (hY.image _)
    exact ⟨tiles₂_swap_iff.mpr htX, tiles₂_swap_iff.mpr htY⟩
  · exact tiles₂_a_b_eq_one_of_q_odd hp hq hpq hq2 hs hX hY

/-! ## 剩余情形的精确签名 -/

/-- **Song–Wang 剩余缺口（未证明）**：本文件子结论之外只剩的情形——
非 a=b=1，且（两奇轴都整除 N）或（一轴为 2 且奇轴整除 N）。
这是 Song–Wang 本体在项目内需要补的最小剩余陈述。 -/
def SongWangRemainingGap : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q],
    p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ∀ X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → Y.Nonempty → BranchCover.IsSpectralPair₂ X Y →
      ¬ (a = 1 ∧ b = 1) →
      ((p ≠ 2 ∧ q ≠ 2 ∧ p ∣ X.card ∧ q ∣ X.card) ∨
        (p = 2 ∧ q ∣ X.card) ∨ (q = 2 ∧ p ∣ X.card)) →
      BranchCover.Tiles₂ X ∧ BranchCover.Tiles₂ Y

/-- 剩余缺口 ⇒ 完整两素数端点（其余情形本文件已证）。 -/
theorem songWangTwoPrime_of_remainingGap (h : SongWangRemainingGap) :
    BranchCover.SongWangTwoPrime := by
  intro p q a b _ _ hp hq hpq ha hb X Y hX hY hs
  by_cases hab : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := hab
    exact tiles₂_a_b_eq_one hp hq hpq hs hX hY
  · by_cases hq2 : q = 2
    · have hp2 : p ≠ 2 := fun hh => hpq (by rw [hh, hq2])
      by_cases hpN : p ∣ X.card
      · exact h p q a b hp hq hpq ha hb X Y hX hY hs hab
          (Or.inr (Or.inr ⟨hq2, hpN⟩))
      · exact tiles₂_of_spectator_fst hp hq hpq hp2 hs hX hY hpN
    · by_cases hqN : q ∣ X.card
      · by_cases hp2 : p = 2
        · exact h p q a b hp hq hpq ha hb X Y hX hY hs hab
            (Or.inr (Or.inl ⟨hp2, hqN⟩))
        · by_cases hpN : p ∣ X.card
          · exact h p q a b hp hq hpq ha hb X Y hX hY hs hab
              (Or.inl ⟨hp2, hq2, hpN, hqN⟩)
          · exact tiles₂_of_spectator_fst hp hq hpq hp2 hs hX hY hpN
      · exact tiles₂_of_spectator_snd hp hq hpq hq2 hs hX hY hqN

/-- 剩余缺口 ⇒ 字面循环群形式。 -/
theorem songWangCyclic_of_remainingGap (h : SongWangRemainingGap) :
    BranchCover.SongWangCyclic :=
  BranchCover.songWangTwoPrime_iff_cyclic.mp
    (songWangTwoPrime_of_remainingGap h)

#print axioms tiles₂_of_spectator_snd
#print axioms tiles₂_of_spectator_fst
#print axioms tiles₂_a_b_eq_one
#print axioms songWangTwoPrime_of_remainingGap
#print axioms songWangCyclic_of_remainingGap

end PaqBRC.TwoPrime
