module

public import PaqBRC.SquareBatch78B2
public import PaqBRC.TwoPrimeEndpoint

@[expose] public section

/-!
# 三平方 batch79 线 B1：full `m=r` 真 `S` 饱和槽与 `X` 精确补集

派单 `coordination/BATCH79.md` B1 + root 纸稿
`papers/batch79-root-hpq-final-packing.md` §3。`p<q` 支
（78C2 `hPQ_iff_pq_lt78` 等价归约），`E=p,F=q,D=r`
（`r` 任意序、含 2）。全 full 分支**不假设**
`S.card=q` 或 snd 单射——只在 `L=q` 子支由初等
squarefree 端点推出。

内容：
1. 通用正交列基数界、digit 坐标加法（carry 显式）。
2. 初等 squarefree 端点：`C_p×C_q` 真谱对 `S,T`
   ⇒ `L=|S|∈{1,p,q,pq}`、每情形显式补集 `C_S`
   （`TilesWith S C_S`）、`L=q` 时 snd 单射 + 图形
   `S={(e f,f)}`、`L=p` 时 fst 单射 + 图形。
   铺砌本体消费已有 `TwoPrime.tiles₂_a_b_eq_one`
   （a=b=1 全证）；图形单射由纯比较整除
   （`coeff_eq_of_prime_sum` 均匀边际）推出。
3. actual full 几何：真 `S`（`X` 低位 `(lowP,lowQ)`
   像）、全线满 ⇒ 低支撑 `S×C_r`、`N=p*r*L`；
   common mode trace（77B1 `oneType_pq_mode_all`）
   ⇒ `a₀=d*L`；`armP₁` 按 `topR=τ` 分槽，槽内异点
   顶 `(topP,topQ)` 不同行且 Gram `=p*r·` 普通
   `C_p×C_q` 矩（直接因子，不造 chart），槽大小
   `≤L`，总和饱和 ⇒ 每槽恰 `L`、槽顶集 `T_τ` 与
   `S` 构成普通两素数真谱对。
4. 精确 `X` 补集（所有 `L`）：`C_S` 抬低位、
   `topP` 补 0、`lowR` 补 0、`topQ/topR` 自由；
   满射构造 + 基数填满 ⇒ `TilesWith X C_X`，
   故 `TilesG X` 无条件（full 内）。小 `L=1,p`
   的 `X` 侧由此直接闭合，不依赖 A2。
5. full 分流组装：`L∈{1,p}` 的 `Y` 侧走 A2 接口、
   `L=pq` 走 B2、`L=q` 走 B3——三者都是显式参数
   （实际配置 + `L` 情形 ⇒ `TilesG Y`），不打包
   supply Prop，C2 可直接代入 A2/B2/B3 定理。

无 sorry/自定义公理/新 supply Prop；不改旧签名、
不改根导入、不碰仓库。边写边编（Modal）。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch79B1

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §0 通用核：正交界与 digit 加法 -/

/-- **正交列基数界**：`u a`（`a∈ι`）在 `κ` 上两两
正交、范数² `=L>0` ⇒ `|ι|≤|κ|`（线性无关）。 -/
theorem card_le_of_orthogonal79 {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (u : ι → κ → ℂ) {L : ℕ}
    (hL : 0 < L)
    (hu : ∀ a b, ∑ i, star (u a i) * u b i =
      if a = b then (L : ℂ) else 0) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  have hli : LinearIndependent ℂ u := by
    rw [linearIndependent_iff']
    intro s g hg a ha
    have key : (∑ i, star (u a i) *
        (∑ b ∈ s, g b * u b i)) = (L : ℂ) * g a := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ b : ι, (∑ i, star (u a i) *
          (g b * u b i)) =
          (if a = b then (L : ℂ) else 0) * g b := by
        intro b
        rw [← hu a b, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [Finset.sum_congr rfl (fun b _ => hterm b),
        Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        rw [ite_eq_right (fun h => hba h.symm)]
        simp
      · intro hmem
        exact absurd ha hmem
    have hzero : (∑ i, star (u a i) *
        (∑ b ∈ s, g b * u b i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi : (∑ b ∈ s, g b * u b i) = 0 := by
        have h := congrFun hg i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at h
        exact h
      rw [hi, mul_zero]
    rw [hzero] at key
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    exact (mul_eq_zero.mp key.symm).resolve_left hLc
  calc Fintype.card ι ≤ Module.finrank ℂ (κ → ℂ) :=
        hli.fintype_card_le_finrank
    _ = Fintype.card κ := by
        rw [Module.finrank_pi]

/-- **digit 坐标加法**：低位和模 `d`、顶位和加 carry
模 `d` 给定 ⇒ 平方坐标 cast 和相等。 -/
theorem coord_add_cast79 {d a a' A t t' T : ℕ} (hd : 0 < d)
    (hA : A < d) (hT : T < d)
    (hlow : (a + a') % d = A)
    (htop : (t + t' + (a + a') / d) % d = T) :
    ((a + d * t : ℕ) : ZMod (d ^ 2)) +
      ((a' + d * t' : ℕ) : ZMod (d ^ 2)) =
    ((A + d * T : ℕ) : ZMod (d ^ 2)) := by
  haveI : NeZero (d ^ 2) := ⟨pow_ne_zero 2 hd.ne'⟩
  have h1 : a + a' = d * ((a + a') / d) + A := by
    rw [← hlow]
    exact (Nat.div_add_mod (a + a') d).symm
  have h2 : t + t' + (a + a') / d =
      d * ((t + t' + (a + a') / d) / d) + T := by
    rw [← htop]
    exact (Nat.div_add_mod _ d).symm
  have hsum : (a + d * t) + (a' + d * t') =
      (A + d * T) + d ^ 2 * ((t + t' + (a + a') / d) / d) := by
    linear_combination h1 + d * h2
  rw [← Nat.cast_add, hsum, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero]

/-! ## §1 初等 squarefree 端点（纸稿 §3 后段） -/

/-- 两轴核范数 1。 -/
theorem productChar₂_norm79 (x y : ZMod p × ZMod q) :
    ‖CRTBridge.productChar₂ x y‖ = 1 := by
  simp [CRTBridge.productChar₂, ZMod.stdAddChar_apply,
    Circle.norm_coe]

/-- 两轴谱表对称（transpose + 核对称）。 -/
theorem spectral₂_symm79 {S T : Finset (ZMod p × ZMod q)}
    (hs : IsSpectralTable CRTBridge.productChar₂ S T) :
    IsSpectralTable CRTBridge.productChar₂ T S := by
  have ht := hs.transpose (fun x _ y _ => productChar₂_norm79 x y)
  have he : (fun y x : ZMod p × ZMod q =>
      CRTBridge.productChar₂ x y) = CRTBridge.productChar₂ := by
    funext y x
    simp only [CRTBridge.productChar₂, mul_comm]
  rw [he] at ht
  exact ht

set_option maxHeartbeats 800000 in
/-- **纯 fst 比较 ⇒ `p ∣ |T|`**：`S` 两点同 snd、
异 fst ⇒ 对面 `T` 的 fst 边际均匀（相对分圆系数
相等），故 `p` 整除 `|T|`。 -/
theorem prime_dvd_card_of_pure_fst79 {d e : ℕ} [NeZero d]
    [NeZero e] {S T : Finset (ZMod d × ZMod e)}
    (hd : d.Prime)
    (hs : IsSpectralTable CRTBridge.productChar₂ S T)
    {s s' : ZMod d × ZMod e} (hsS : s ∈ S) (hs'S : s' ∈ S)
    (h2 : s.2 = s'.2) (h1 : s.1 ≠ s'.1) : d ∣ T.card := by
  classical
  -- 对称化：正交在 T 上、差为 s-s'
  have hsymm : IsSpectralTable CRTBridge.productChar₂ T S := by
    have ht := hs.transpose (fun x _ y _ => by
      simp [CRTBridge.productChar₂, ZMod.stdAddChar_apply,
        Circle.norm_coe])
    have he : (fun y x : ZMod d × ZMod e =>
        CRTBridge.productChar₂ x y) = CRTBridge.productChar₂ := by
      funext y x
      simp only [CRTBridge.productChar₂, mul_comm]
    rw [he] at ht
    exact ht
  have horth := hsymm.orthogonal s hsS s' hs'S
    (fun h => h1 (congrArg Prod.fst h))
  unfold Selector.gram at horth
  -- 每项化为 ζ_d^{t.1.val * Δ.val}，Δ = s'.1 - s.1 ≠ 0
  set Δ : ZMod d := s'.1 - s.1 with hΔ
  have hΔne : Δ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hterm : ∀ t : ZMod d × ZMod e,
      star (CRTBridge.productChar₂ t s) *
        CRTBridge.productChar₂ t s' =
      (ZMod.stdAddChar (1 : ZMod d) ^ Δ.val) ^ t.1.val := by
    intro t
    unfold CRTBridge.productChar₂
    rw [star_mul]
    have e1 : star (ZMod.stdAddChar (t.1 * s.1)) *
        ZMod.stdAddChar (t.1 * s'.1) =
        ZMod.stdAddChar (t.1 * Δ) := by
      rw [star_stdAddChar_mul]
      congr 1
      rw [hΔ, mul_sub]
    have e2 : star (ZMod.stdAddChar (t.2 * s.2)) *
        ZMod.stdAddChar (t.2 * s'.2) = 1 := by
      rw [← h2]
      exact star_stdAddChar_mul_self _
    calc star (ZMod.stdAddChar (t.2 * s.2)) *
          star (ZMod.stdAddChar (t.1 * s.1)) *
          (ZMod.stdAddChar (t.1 * s'.1) *
            ZMod.stdAddChar (t.2 * s'.2))
        = (star (ZMod.stdAddChar (t.1 * s.1)) *
            ZMod.stdAddChar (t.1 * s'.1)) *
          (star (ZMod.stdAddChar (t.2 * s.2)) *
            ZMod.stdAddChar (t.2 * s'.2)) := by ring
      _ = ZMod.stdAddChar (t.1 * Δ) := by rw [e1, e2, mul_one]
      _ = (ZMod.stdAddChar (1 : ZMod d) ^ Δ.val) ^ t.1.val := by
          conv_lhs => rw [← ZMod.natCast_zmod_val t.1,
            ← ZMod.natCast_zmod_val Δ]
          rw [← Nat.cast_mul, stdAddChar_natCast_pow,
            mul_comm t.1.val Δ.val, pow_mul]
  rw [Finset.sum_congr rfl (fun t _ => hterm t)] at horth
  -- 按 t.1.val 分组
  have hgroup : ∑ a ∈ Finset.range d,
      (ZMod.stdAddChar (1 : ZMod d) ^ Δ.val) ^ a *
        ((T.filter fun t => t.1.val = a).card : ℂ) = 0 := by
    rw [← horth, ← Finset.sum_fiberwise_of_maps_to
      (g := fun t : ZMod d × ZMod e => t.1.val)
      (f := fun t : ZMod d × ZMod e =>
        (ZMod.stdAddChar (1 : ZMod d) ^ Δ.val) ^ t.1.val)
      (fun t _ => Finset.mem_range.mpr (ZMod.val_lt t.1))]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_congr rfl (g := fun _ =>
      (ZMod.stdAddChar (1 : ZMod d) ^ Δ.val) ^ a)
      (fun t ht => by
        rw [(Finset.mem_filter.mp ht).2])]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hΔdvd : ¬ d ∣ Δ.val := by
    intro hdvd
    have hpos : 0 < Δ.val := ZMod.val_pos.mpr hΔne
    have hle := Nat.le_of_dvd hpos hdvd
    have hlt : Δ.val < d := ZMod.val_lt Δ
    omega
  have huni : ∀ a < d, ∀ b < d,
      (T.filter fun t => t.1.val = a).card =
        (T.filter fun t => t.1.val = b).card := by
    intro a ha b hb
    have h : ((T.filter fun t => t.1.val = a).card : ℂ) =
        ((T.filter fun t => t.1.val = b).card : ℂ) := by
      apply coeff_eq_of_prime_sum (p := d) (H := 1) hd
        (Nat.coprime_one_right d)
        (fun i => ((T.filter fun t => t.1.val = i).card : ℂ))
        (fun i _ => natCast_mem_adjoin (H := 1) _) Δ.val hΔdvd
        _ ha hb
      exact hgroup
    exact_mod_cast h
  exact dvd_card_of_uniform T (fun t => t.1.val) hd.pos
    (fun t _ => ZMod.val_lt t.1) huni

/-- **纯 snd 比较 ⇒ `q ∣ |T|`**（swap 两轴用 fst 版）。 -/
theorem prime_dvd_card_of_pure_snd79 {S T : Finset (ZMod p × ZMod q)}
    (hq : q.Prime)
    (hs : IsSpectralTable CRTBridge.productChar₂ S T)
    {s s' : ZMod p × ZMod q} (hsS : s ∈ S) (hs'S : s' ∈ S)
    (h1 : s.1 = s'.1) (h2 : s.2 ≠ s'.2) : q ∣ T.card := by
  classical
  have hswap : IsSpectralTable CRTBridge.productChar₂
      (S.image Prod.swap) (T.image Prod.swap) := by
    refine hs.image _ _ Prod.swap_injective.injOn
      Prod.swap_injective.injOn (fun x _ y _ => ?_)
    show CRTBridge.productChar₂ (x.2, x.1) (y.2, y.1) =
      CRTBridge.productChar₂ x y
    simp only [CRTBridge.productChar₂]
    ring
  have hdvd := prime_dvd_card_of_pure_fst79 (d := q) (e := p) hq
    hswap (Finset.mem_image.mpr ⟨s, hsS, rfl⟩)
    (Finset.mem_image.mpr ⟨s', hs'S, rfl⟩) h1 h2
  rwa [Finset.card_image_of_injective _ Prod.swap_injective] at hdvd

/-- `stdAddChar` 沿 `ZMod d ≃+* ZMod (d^1)` 不变。 -/
theorem stdAddChar_ringEquivCongr_pow_one79 {d : ℕ} [NeZero d]
    (u : ZMod d) :
    ZMod.stdAddChar (ZMod.ringEquivCongr (pow_one d).symm u) =
      ZMod.stdAddChar u := by
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    ZMod.ringEquivCongr_val, pow_one]

/-- `TilesWith` 形转换：GraphTiling 版 ⇒ SquareMissing 版
（同形定义）。 -/
theorem tilesWith_of_graph79 {S : Finset (ZMod p × ZMod q)}
    {C : Set (ZMod p × ZMod q)}
    (h : GraphTiling.TilesWith S C) :
    SquareMissing.TilesWith S C := fun z => h z

/-- **初等 squarefree 端点**（纸稿 §3）：`C_p×C_q`
（`p<q` 不同素数）真谱对 `S,T` ⇒ `L=|S|∈{1,p,q,pq}`；
每情形显式补集 `C_S` 使 `TilesWith S C_S` 且
`|C_S|·L=pq`；`L=q` 时 snd 单射 + 图形
`S={(e f,f)}`，`L=p` 时 fst 单射 + 图形
`S={(a,e a)}`。铺砌本体消费已有 a=b=1 两素数端点
`TwoPrime.tiles₂_a_b_eq_one`；`L∣pq` 由铺砌计数；
图形单射由纯比较整除（同 snd 异 fst ⇒ `p∣|T|`，
`L=q` 时不可能；镜像同理）。全程不预设 `L=q`/单射。 -/
theorem squarefree_endpoint79 {S T : Finset (ZMod p × ZMod q)}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpq_lt : p < q)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hs : IsSpectralTable CRTBridge.productChar₂ S T) :
    (S.card = 1 ∨ S.card = p ∨ S.card = q ∨ S.card = p * q) ∧
    ∃ C : Finset (ZMod p × ZMod q),
      SquareMissing.TilesWith S ↑C ∧ C.card * S.card = p * q ∧
      ((S.card = 1 ∧ C = Finset.univ) ∨
        (S.card = p ∧ C = {0} ×ˢ Finset.univ) ∨
        (S.card = q ∧ C = Finset.univ ×ˢ {0}) ∨
        (S.card = p * q ∧ C = {0})) ∧
      (S.card = q → Set.InjOn Prod.snd (↑S : Set (ZMod p × ZMod q)) ∧
        ∃ e : ZMod q → ZMod p,
          S = Finset.univ.image (fun f => (e f, f))) ∧
      (S.card = p → Set.InjOn Prod.fst (↑S : Set (ZMod p × ZMod q)) ∧
        ∃ e : ZMod p → ZMod q,
          S = Finset.univ.image (fun a => (a, e a))) := by
  classical
  have hLpos : 0 < S.card := Finset.card_pos.mpr hS
  have hLle : S.card ≤ p * q := by
    have h := Finset.card_le_univ S
    simpa [Fintype.card_prod, ZMod.card] using h
  -- a=b=1 端点 ⇒ S 铺砌（ringEquivCongr 搬到 p^1/q^1 型）
  have htiles : ReflectDigit.Tiles S := by
    set φ : ZMod p ≃+* ZMod (p ^ 1) :=
      ZMod.ringEquivCongr (pow_one p).symm with hφ
    set ψ : ZMod q ≃+* ZMod (q ^ 1) :=
      ZMod.ringEquivCongr (pow_one q).symm with hψ
    set e : (ZMod p × ZMod q) → (ZMod (p ^ 1) × ZMod (q ^ 1)) :=
      fun s => (φ s.1, ψ s.2) with he
    have heinj : Function.Injective e := by
      intro a b hab
      simp only [he, Prod.mk.injEq] at hab
      exact Prod.ext (φ.injective hab.1) (ψ.injective hab.2)
    have hs1 : BranchCover.IsSpectralPair₂ (p := p) (q := q)
        (a := 1) (b := 1) (S.image e) (T.image e) := by
      refine hs.image _ _ heinj.injOn heinj.injOn
        (fun x _ y _ => ?_)
      show CRTBridge.productChar₂ (φ x.1, ψ x.2)
          (φ y.1, ψ y.2) = CRTBridge.productChar₂ x y
      simp only [CRTBridge.productChar₂, ← map_mul]
      rw [stdAddChar_ringEquivCongr_pow_one79,
        stdAddChar_ringEquivCongr_pow_one79]
    have h1 := (TwoPrime.tiles₂_a_b_eq_one hp hq hpq hs1
      (hS.image e) (hT.image e)).1
    set hhom : (ZMod p × ZMod q) →+
        (ZMod (p ^ 1) × ZMod (q ^ 1)) :=
      AddMonoidHom.prodMap φ.toAddMonoidHom ψ.toAddMonoidHom
      with hhhom
    have heq : ∀ s : ZMod p × ZMod q, hhom s = e s := by
      intro s
      rw [hhhom, he]
      rfl
    have himg : S.image hhom = S.image e :=
      Finset.image_congr (fun s _ => heq s)
    exact ReflectDigit.tiles_of_tiles_image_addMonoidHom hhom
      (fun a _ b _ hab => heinj (by
        rw [← heq a, ← heq b]; exact hab)) (himg.symm ▸ h1)
  -- 铺砌计数 ⇒ L ∣ pq
  obtain ⟨Cset, hCset⟩ := htiles
  have hbij : Function.Bijective
      (fun a : S × Cset => a.1.val + a.2.val) := by
    constructor
    · intro a b hab
      obtain ⟨w, -, huniq⟩ := hCset (a.1.val + a.2.val)
      have ha : a = w := huniq a rfl
      have hb : b = w := huniq b
        (show b.1.val + b.2.val = a.1.val + a.2.val from hab.symm)
      rw [ha, hb]
    · intro z
      obtain ⟨w, hw, -⟩ := hCset z
      exact ⟨w, hw⟩
  have hdvd : S.card ∣ p * q := by
    have hcard : S.card * Nat.card Cset = p * q := by
      have h1 : Nat.card (S × Cset) =
          Nat.card (ZMod p × ZMod q) :=
        Nat.card_congr (Equiv.ofBijective _ hbij)
      have hG : Nat.card (ZMod p × ZMod q) = p * q := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod,
          ZMod.card, ZMod.card]
      have hS' : Nat.card S = S.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [Nat.card_prod, hS', hG] at h1
      exact h1
    exact ⟨Nat.card Cset, hcard.symm⟩
  -- L 四情形
  have hcases : S.card = 1 ∨ S.card = p ∨ S.card = q ∨
      S.card = p * q := by
    by_cases hpL : p ∣ S.card
    · by_cases hqL : q ∣ S.card
      · right; right; right
        have hpqL : p * q ∣ S.card :=
          ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd
            hpL hqL
        exact le_antisymm hLle (Nat.le_of_dvd hLpos hpqL)
      · right; left
        obtain ⟨t, ht⟩ := hpL
        have htq : t ∣ q := by
          apply Nat.dvd_of_mul_dvd_mul_left hp.pos
          rw [← ht]
          exact hdvd
        rcases (Nat.dvd_prime hq).mp htq with h1 | hq'
        · rw [ht, h1, mul_one]
        · exact absurd (by rw [ht, hq']; exact dvd_mul_left q p) hqL
    · by_cases hqL : q ∣ S.card
      · right; right; left
        obtain ⟨t, ht⟩ := hqL
        have htp : t ∣ p := by
          apply Nat.dvd_of_mul_dvd_mul_left hq.pos
          rw [← ht, mul_comm q p]
          exact hdvd
        rcases (Nat.dvd_prime hp).mp htp with h1 | hp'
        · rw [ht, h1, mul_one]
        · exact absurd (by rw [ht, hp']; exact dvd_mul_left p q) hpL
      · left
        have hcop : Nat.Coprime S.card (p * q) := by
          apply Nat.Coprime.mul_right
          · exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpL).symm
          · exact ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqL).symm
        exact Nat.eq_one_of_dvd_coprimes hcop (dvd_refl _) hdvd
  -- 图形单射（仅 L=q / L=p 子支推出，不预设）
  have hinj_snd : S.card = q →
      Set.InjOn Prod.snd (↑S : Set (ZMod p × ZMod q)) := by
    intro hL s hsS s' hs'S hEq
    by_contra hne
    have h1 : s.1 ≠ s'.1 := fun h => hne (Prod.ext h hEq)
    have hdvdT := prime_dvd_card_of_pure_fst79 hp hs
      (Finset.mem_coe.mp hsS) (Finset.mem_coe.mp hs'S) hEq h1
    rw [← hs.card_eq, hL] at hdvdT
    rcases (Nat.dvd_prime hq).mp hdvdT with h1' | hEq'
    · exact hp.ne_one h1'
    · exact hpq hEq'
  have hinj_fst : S.card = p →
      Set.InjOn Prod.fst (↑S : Set (ZMod p × ZMod q)) := by
    intro hL s hsS s' hs'S hEq
    by_contra hne
    have h2 : s.2 ≠ s'.2 := fun h => hne (Prod.ext hEq h)
    have hdvdT := prime_dvd_card_of_pure_snd79 hq hs
      (Finset.mem_coe.mp hsS) (Finset.mem_coe.mp hs'S) hEq h2
    rw [← hs.card_eq, hL] at hdvdT
    rcases (Nat.dvd_prime hp).mp hdvdT with h1' | hEq'
    · exact hq.ne_one h1'
    · exact hpq hEq'.symm
  have hgraph_q : S.card = q →
      ∃ e : ZMod q → ZMod p,
        S = Finset.univ.image (fun f => (e f, f)) := by
    intro hL
    have hbij : Function.Bijective (fun s : S => s.val.2) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      constructor
      · intro a b hab
        apply Subtype.ext
        exact hinj_snd hL a.property b.property hab
      · rw [Fintype.card_coe, hL, ZMod.card]
    choose g hg using hbij.surjective
    refine ⟨fun f => (g f).val.1, ?_⟩
    ext s
    constructor
    · intro hsS
      refine Finset.mem_image.mpr ⟨s.2, Finset.mem_univ _, ?_⟩
      have hgs : g s.2 = ⟨s, hsS⟩ := by
        apply hbij.injective
        rw [hg s.2]
      change ((g s.2).val.1, s.2) = s
      rw [hgs]
    · intro hsS
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hsS
      change ((g f).val.1, f) ∈ S
      rw [show ((g f).val.1, f) = (g f).val from
        Prod.ext rfl (hg f).symm]
      exact (g f).property
  have hgraph_p : S.card = p →
      ∃ e : ZMod p → ZMod q,
        S = Finset.univ.image (fun a => (a, e a)) := by
    intro hL
    have hbij : Function.Bijective (fun s : S => s.val.1) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      constructor
      · intro a b hab
        apply Subtype.ext
        exact hinj_fst hL a.property b.property hab
      · rw [Fintype.card_coe, hL, ZMod.card]
    choose g hg using hbij.surjective
    refine ⟨fun a => (g a).val.2, ?_⟩
    ext s
    constructor
    · intro hsS
      refine Finset.mem_image.mpr ⟨s.1, Finset.mem_univ _, ?_⟩
      have hgs : g s.1 = ⟨s, hsS⟩ := by
        apply hbij.injective
        rw [hg s.1]
      change (s.1, (g s.1).val.2) = s
      rw [hgs]
    · intro hsS
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hsS
      change (a, (g a).val.2) ∈ S
      rw [show (a, (g a).val.2) = (g a).val from
        Prod.ext (hg a).symm rfl]
      exact (g a).property
  refine ⟨hcases, ?_⟩
  rcases hcases with hL | hL | hL | hL
  · -- L=1：C_S = univ
    obtain ⟨s0, hs0⟩ := hS
    have hSeq : S = {s0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hs0, fun s hsS => ?_⟩
      by_contra hne
      have h2 : 2 ≤ S.card :=
        Finset.one_lt_card.mpr ⟨s, hsS, s0, hs0, hne⟩
      omega
    refine ⟨Finset.univ, ?_, ?_, Or.inl ⟨hL, rfl⟩,
      fun h => absurd (hL.symm.trans h) (by
        have := hq.two_le; omega),
      fun h => absurd (hL.symm.trans h) (by
        have := hp.two_le; omega)⟩
    · intro z
      refine ⟨(⟨s0, hs0⟩, ⟨z - s0, Finset.mem_coe.mpr
        (Finset.mem_univ _)⟩), by simp, ?_⟩
      intro b hb
      have hsum : b.1.val + b.2.val = z := hb
      have hs_eq : b.1.val = s0 :=
        Finset.mem_singleton.mp (hSeq.subset b.1.property)
      have hc_eq : b.2.val = z - s0 := by
        rw [hs_eq] at hsum
        exact eq_sub_of_add_eq' hsum
      exact Prod.ext (Subtype.ext hs_eq) (Subtype.ext hc_eq)
    · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card,
        hL, mul_one]
  · -- L=p：C_S = {0}×univ，fst 图形
    have hbij : Function.Bijective (fun s : S => s.val.1) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      constructor
      · intro a b hab
        apply Subtype.ext
        exact hinj_fst hL a.property b.property hab
      · rw [Fintype.card_coe, hL, ZMod.card]
    refine ⟨{0} ×ˢ Finset.univ, ?_, ?_,
      Or.inr (Or.inl ⟨hL, rfl⟩),
      fun h => absurd (hL.symm.trans h) hpq,
      fun _ => ⟨hinj_fst hL, hgraph_p hL⟩⟩
    · have h := GraphTiling.tilesWith_zero_prod_univ_of_bijective_fst
        hbij
      have hC : (↑({0} ×ˢ Finset.univ :
          Finset (ZMod p × ZMod q)) : Set (ZMod p × ZMod q)) =
          {0} ×ˢ Set.univ := by
        ext z
        simp only [Finset.coe_product, Finset.coe_singleton,
          Finset.coe_univ, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_univ, and_true]
      rw [hC]
      exact tilesWith_of_graph79 h
    · rw [Finset.card_product, Finset.card_singleton,
        Finset.card_univ, ZMod.card, hL]
      ring
  · -- L=q：C_S = univ×{0}，snd 图形
    have hbij : Function.Bijective (fun s : S => s.val.2) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      constructor
      · intro a b hab
        apply Subtype.ext
        exact hinj_snd hL a.property b.property hab
      · rw [Fintype.card_coe, hL, ZMod.card]
    refine ⟨Finset.univ ×ˢ {0}, ?_, ?_,
      Or.inr (Or.inr (Or.inl ⟨hL, rfl⟩)),
      fun _ => ⟨hinj_snd hL, hgraph_q hL⟩,
      fun h => absurd (hL.symm.trans h) (Ne.symm hpq)⟩
    · have h := GraphTiling.tilesWith_univ_prod_zero_of_bijective_snd
        hbij
      have hC : (↑(Finset.univ ×ˢ {0} :
          Finset (ZMod p × ZMod q)) : Set (ZMod p × ZMod q)) =
          Set.univ ×ˢ {0} := by
        ext z
        simp only [Finset.coe_product, Finset.coe_singleton,
          Finset.coe_univ, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_univ, true_and]
      rw [hC]
      exact tilesWith_of_graph79 h
    · rw [Finset.card_product, Finset.card_singleton,
        Finset.card_univ, ZMod.card, hL, mul_one]
  · -- L=pq：S=univ，C_S={0}
    have hSeq : S = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hL, Fintype.card_prod, ZMod.card, ZMod.card]
    refine ⟨{0}, ?_, ?_,
      Or.inr (Or.inr (Or.inr ⟨hL, rfl⟩)),
      fun h => absurd (hL.symm.trans h) (by
        have h1 := hp.two_le
        have h2 := hq.two_le
        nlinarith),
      fun h => absurd (hL.symm.trans h) (by
        have h1 := hp.two_le
        have h2 := hq.two_le
        nlinarith)⟩
    · intro z
      refine ⟨(⟨z, by rw [hSeq]; exact Finset.mem_univ z⟩,
        ⟨0, by simp⟩), by simp, ?_⟩
      intro b hb
      have hsum : b.1.val + b.2.val = z := hb
      have hc0 : b.2.val = 0 := by
        have h := b.2.property
        simpa using h
      have hs_eq : b.1.val = z := by
        rw [hc0, add_zero] at hsum
        exact hsum
      exact Prod.ext (Subtype.ext hs_eq) (Subtype.ext hc0)
    · rw [Finset.card_singleton, hL, one_mul]


/-! ## §2 actual full 几何：真 `S`、全线满、迹 -/

/-- 真低位对 `(lowP, lowQ)` 落在 `C_p×C_q`。 -/
def lowPair79 (x : Sq p q r) : ZMod p × ZMod q :=
  (((lowP x : ℕ) : ZMod p), ((lowQ x : ℕ) : ZMod q))

/-- **真 `S`**：`X` 低位 `(lowP,lowQ)` 的字面像。 -/
def S79 (X : Finset (Sq p q r)) : Finset (ZMod p × ZMod q) :=
  X.image lowPair79

/-- 源顶对 `(topP, topQ)` 落在 `C_p×C_q`。 -/
def topPair79 (y : Sq p q r) : ZMod p × ZMod q :=
  (((topP y : ℕ) : ZMod p), ((topQ y : ℕ) : ZMod q))

/-- `armP₁` 的 `topR=τ` 槽。 -/
def slot79 (Y : Finset (Sq p q r)) (τ : ℕ) :
    Finset (Sq p q r) :=
  (SquareBatch77B1.armPs Y 1).filter fun y => topR y = τ

/-- 槽顶集 `T_τ`（普通两素数谱候选）。 -/
def T79 (Y : Finset (Sq p q r)) (τ : ℕ) :
    Finset (ZMod p × ZMod q) :=
  (slot79 Y τ).image topPair79

theorem lowPair79_fst_val (hp : 0 < p) (x : Sq p q r) :
    (lowPair79 x).1.val = lowP x :=
  ZMod.val_natCast_of_lt (lowP_lt hp x)

theorem lowPair79_snd_val (hq : 0 < q) (x : Sq p q r) :
    (lowPair79 x).2.val = lowQ x :=
  ZMod.val_natCast_of_lt (lowQ_lt hq x)

theorem mem_S79 {X : Finset (Sq p q r)} {s : ZMod p × ZMod q} :
    s ∈ S79 X ↔ ∃ x ∈ X, lowP x = s.1.val ∧ lowQ x = s.2.val := by
  constructor
  · intro hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨x, hx, by
      rw [lowPair79_fst_val (Nat.pos_of_neZero p)],
      by rw [lowPair79_snd_val (Nat.pos_of_neZero q)]⟩
  · rintro ⟨x, hx, h1, h2⟩
    refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
    apply Prod.ext
    · apply ZMod.val_injective
      rw [lowPair79_fst_val (Nat.pos_of_neZero p), h1]
    · apply ZMod.val_injective
      rw [lowPair79_snd_val (Nat.pos_of_neZero q), h2]

/-- full 线长假设形（selector `m=r` 的等价展开：
所有真线长 `=r`）。 -/
def FullLines79 (X : Finset (Sq p q r)) : Prop :=
  ∀ a b : ℕ, (SquareBatch77B1.lineLabels X a b).Nonempty →
    (SquareBatch77B1.lineLabels X a b).card = r

/-- **低支撑全线**：`(a,b)` 是真低位对 ⇒ 每条
`cube X a b c`（`c<r`）非空。 -/
theorem cube_nonempty_of_low_mem79 {X : Finset (Sq p q r)}
    (hr : 0 < r) (hfull : FullLines79 X)
    {a b : ℕ} (h : ∃ x ∈ X, lowP x = a ∧ lowQ x = b)
    {c : ℕ} (hc : c < r) : (cube X a b c).Nonempty := by
  obtain ⟨x, hx, h1, h2⟩ := h
  have hline : (SquareBatch77B1.lineLabels X a b).Nonempty := by
    refine ⟨lowR x, ?_⟩
    simp only [SquareBatch77B1.lineLabels, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨lowR_lt hr x, ⟨x, by simp [cube, hx, h1, h2]⟩⟩
  have hcard := hfull a b hline
  have hsub : SquareBatch77B1.lineLabels X a b ⊆
      Finset.range r := by
    intro c' hc'
    simp only [SquareBatch77B1.lineLabels, Finset.mem_filter] at hc'
    exact hc'.1
  have heq : SquareBatch77B1.lineLabels X a b =
      Finset.range r := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard, Finset.card_range]
  have hc' : c ∈ SquareBatch77B1.lineLabels X a b := by
    rw [heq]
    exact Finset.mem_range.mpr hc
  simp only [SquareBatch77B1.lineLabels, Finset.mem_filter] at hc'
  exact hc'.2

/-- 立方数据包（78B2 `pq_cube_full_image78` 真消费）：
每非空立方 card `=p`、`topP` 像满、`topR` 常数。 -/
theorem cube_data79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∀ a b c : ℕ, (cube X a b c).Nonempty →
      (cube X a b c).card = p ∧
      (cube X a b c).image topP = Finset.range p ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) := by
  obtain ⟨cP, cQ, cR, -, -, hdata⟩ :=
    SquareBatch78B2.pq_cube_full_image78 hhyps h01 hstruct hpq_lt
  exact hdata

/-- `X` 非空（中心正 + 谱对等势）。 -/
theorem X_nonempty79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y) :
    X.Nonempty := by
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, -, -, -, -, -,
    hcenter⟩ := hhyps
  have hYpos : 0 < Y.card :=
    lt_of_lt_of_le hcenter
      (Finset.card_le_card (Finset.filter_subset _ _))
  have hXpos : 0 < X.card := by rw [hs.card_eq]; exact hYpos
  exact Finset.card_pos.mp hXpos

/-- **`N = p*r*L`**：`x↦(lowPair, lowR, topP)` 是
`X ≃ S×C_r×C_p`（同立方 `topP` 单射、全线满、
立方 `topP` 像满）。 -/
theorem card_X_eq79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) (hfull : FullLines79 X) :
    X.card = p * r * (S79 X).card := by
  classical
  have hcubedata := cube_data79 hhyps h01 hstruct hpq_lt
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, -, -, -, -, -,
    -⟩ := hhyps
  set θ : Sq p q r → (ZMod p × ZMod q) × ℕ × ℕ :=
    fun x => (lowPair79 x, lowR x, topP x) with hθ
  have hinj : Set.InjOn θ (↑X : Set (Sq p q r)) := by
    intro x hx y hy hEq
    simp only [hθ, Prod.mk.injEq] at hEq
    obtain ⟨hpair, hlowR, htopP⟩ := hEq
    have hlowP : lowP x = lowP y := by
      have h := congrArg (fun s : ZMod p × ZMod q => s.1.val)
        hpair
      rwa [lowPair79_fst_val hp.pos, lowPair79_fst_val hp.pos]
        at h
    have hlowQ : lowQ x = lowQ y := by
      have h := congrArg (fun s : ZMod p × ZMod q => s.2.val)
        hpair
      rwa [lowPair79_snd_val hq.pos, lowPair79_snd_val hq.pos]
        at h
    by_contra hne
    have hx' : x ∈ cube X (lowP x) (lowQ x) (lowR x) := by
      simp [cube, Finset.mem_coe.mp hx]
    have hy' : y ∈ cube X (lowP x) (lowQ x) (lowR x) := by
      simp [cube, Finset.mem_coe.mp hy, ← hlowP, ← hlowQ,
        ← hlowR]
    exact ((hstruct (lowP x) (lowQ x) (lowR x)).1 x hx' y hy'
      hne).1 htopP
  have himage : X.image θ =
      S79 X ×ˢ Finset.range r ×ˢ Finset.range p := by
    ext z
    obtain ⟨s, c, t⟩ := z
    constructor
    · intro hz
      obtain ⟨x, hx, hθx⟩ := Finset.mem_image.mp hz
      rw [← hθx]
      change (lowPair79 x, lowR x, topP x) ∈
        S79 X ×ˢ Finset.range r ×ˢ Finset.range p
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        lowR_lt hr.pos x, topP_lt hp.pos x⟩
    · intro hz
      simp only [Finset.mem_product, Finset.mem_range] at hz
      obtain ⟨hsS, hc, ht⟩ := hz
      obtain ⟨x0, hx0, h1, h2⟩ := mem_S79.mp hsS
      have hcube := cube_nonempty_of_low_mem79 hr.pos hfull
        ⟨x0, hx0, h1, h2⟩ hc
      obtain ⟨-, himg, -⟩ := hcubedata s.1.val s.2.val c hcube
      have ht' : t ∈ (cube X s.1.val s.2.val c).image topP := by
        rw [himg]
        exact Finset.mem_range.mpr ht
      obtain ⟨x, hxcube, htop⟩ := Finset.mem_image.mp ht'
      refine Finset.mem_image.mpr ⟨x, ?_, ?_⟩
      · exact (SquareBatch62B4.lows_of_mem_cube hxcube).1
      · have hlows := SquareBatch62B4.lows_of_mem_cube hxcube
        obtain ⟨-, hlowP, hlowQ, hlowR⟩ := hlows
        show θ x = (s, c, t)
        simp only [hθ, Prod.mk.injEq]
        refine ⟨?_, hlowR, htop⟩
        apply Prod.ext
        · apply ZMod.val_injective
          rw [lowPair79_fst_val hp.pos, hlowP]
        · apply ZMod.val_injective
          rw [lowPair79_snd_val hq.pos, hlowQ]
  calc X.card = (X.image θ).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = (S79 X).card * r * p := by
        rw [himage, Finset.card_product, Finset.card_product,
          Finset.card_range, Finset.card_range]
        ring
    _ = p * r * (S79 X).card := by ring

/-- **common mode trace**：full 时 `a₀ = d*L`
（`d=dOf Y 1`，`a₀=aCount 0`；77B1 迹方程
`r*(p*a₀/N)=d` + `N=p*r*L` 消去）。 -/
theorem aCount_eq_d_mul_L79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) (hfull : FullLines79 X) :
    SquareStar.aCount (Y.image SquareStar.ePt) 0 =
      SquareBatch77B1.dOf Y 1 * (S79 X).card := by
  have hhyps0 := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, -, -, -, -, -,
    -⟩ := hhyps
  obtain ⟨x, hx⟩ := X_nonempty79 hhyps0
  have hline : (SquareBatch77B1.lineLabels X (lowP x)
      (lowQ x)).Nonempty := by
    refine ⟨lowR x, ?_⟩
    simp only [SquareBatch77B1.lineLabels, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨lowR_lt hr.pos x, ⟨x, by simp [cube, hx]⟩⟩
  have htrace := (SquareBatch77B1.oneType_pq_mode_all hhyps0 h01
    hstruct hpq_lt 1 (by norm_num) hp.one_lt (lowP x) (lowQ x)
    hline).1
  rw [hfull (lowP x) (lowQ x) hline,
    card_X_eq79 hhyps0 h01 hstruct hpq_lt hfull] at htrace
  have hLpos : 0 < (S79 X).card := by
    apply Finset.card_pos.mpr
    exact ⟨lowPair79 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hprL : ((p * r * (S79 X).card : ℕ) : ℚ) ≠ 0 := by
    have : 0 < p * r * (S79 X).card :=
      Nat.mul_pos (Nat.mul_pos hp.pos hr.pos) hLpos
    exact_mod_cast this.ne'
  have hq_eq : (SquareStar.aCount (Y.image SquareStar.ePt) 0 :
      ℚ) = SquareBatch77B1.dOf Y 1 * (S79 X).card := by
    field_simp at htrace
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast hr.pos.ne'
    apply mul_left_cancel₀ (mul_ne_zero hpQ hrQ)
    push_cast at htrace ⊢
    linear_combination htrace
  exact_mod_cast hq_eq

/-- `|armP₁| = a₀`（均匀源标签质量真消费）。 -/
theorem armPs_card79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X) :
    (SquareBatch77B1.armPs Y 1).card =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    -, -⟩ := hhyps
  obtain ⟨huni0, -, -, -, -⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  exact SquareBatch77B1.armPs_card_eq_aCount huni0
    (by norm_num) hp.one_lt


/-! ## §3 饱和槽：普通两素数正交是直接 `p*r` 因子 -/

theorem mem_armPs_one79 {Y : Finset (Sq p q r)} {y : Sq p q r}
    (hy : y ∈ SquareBatch77B1.armPs Y 1) :
    y ∈ Y ∧ lowP y = 1 ∧ lowQ y = 0 ∧ lowR y = 0 := by
  simp only [SquareBatch77B1.armPs, armP, Finset.mem_filter] at hy
  obtain ⟨⟨hyY, hQ, hR, -⟩, hP⟩ := hy
  exact ⟨hyY, hP, hQ, hR⟩

theorem mem_slot79 {Y : Finset (Sq p q r)} {τ : ℕ}
    {y : Sq p q r} (hy : y ∈ slot79 Y τ) :
    y ∈ Y ∧ lowP y = 1 ∧ lowQ y = 0 ∧ lowR y = 0 ∧
      topR y = τ := by
  have h := Finset.mem_filter.mp hy
  exact ⟨(mem_armPs_one79 h.1).1, (mem_armPs_one79 h.1).2.1,
    (mem_armPs_one79 h.1).2.2.1, (mem_armPs_one79 h.1).2.2.2,
    h.2⟩

/-- 低位纤维基数 `p*r`（`s∈S`：`r` 条满线 ×
立方 `p` 点，`topP` 像满）。 -/
theorem fiber_lowPair_card79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) (hfull : FullLines79 X)
    {s : ZMod p × ZMod q} (hsS : s ∈ S79 X) :
    (X.filter fun x => lowPair79 x = s).card = p * r := by
  classical
  have hcubedata := cube_data79 hhyps h01 hstruct hpq_lt
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, -, -, -, -, -,
    -⟩ := hhyps
  set F := X.filter fun x => lowPair79 x = s with hF
  have hinj : Set.InjOn (fun x : Sq p q r => (topP x, lowR x))
      (↑F : Set (Sq p q r)) := by
    intro x hx y hy hEq
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨htopP, hlowR⟩ := hEq
    have hxF := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hyF := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    have hlowP : lowP x = lowP y := by
      have h := congrArg (fun t : ZMod p × ZMod q => t.1.val)
        (hxF.2.trans hyF.2.symm)
      rwa [lowPair79_fst_val hp.pos, lowPair79_fst_val hp.pos]
        at h
    have hlowQ : lowQ x = lowQ y := by
      have h := congrArg (fun t : ZMod p × ZMod q => t.2.val)
        (hxF.2.trans hyF.2.symm)
      rwa [lowPair79_snd_val hq.pos, lowPair79_snd_val hq.pos]
        at h
    by_contra hne
    have hx' : x ∈ cube X (lowP x) (lowQ x) (lowR x) := by
      simp [cube, hxF.1]
    have hy' : y ∈ cube X (lowP x) (lowQ x) (lowR x) := by
      simp [cube, hyF.1, ← hlowP, ← hlowQ, ← hlowR]
    exact ((hstruct (lowP x) (lowQ x) (lowR x)).1 x hx' y hy'
      hne).1 htopP
  have himage : F.image (fun x : Sq p q r => (topP x, lowR x)) =
      Finset.range p ×ˢ Finset.range r := by
    ext z
    obtain ⟨t, c⟩ := z
    constructor
    · intro hz
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hz
      rw [← hEq]
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨topP_lt hp.pos x, lowR_lt hr.pos x⟩
    · intro hz
      simp only [Finset.mem_product, Finset.mem_range] at hz
      obtain ⟨ht, hc⟩ := hz
      obtain ⟨x0, hx0, h1, h2⟩ := mem_S79.mp hsS
      have hcube := cube_nonempty_of_low_mem79 hr.pos hfull
        ⟨x0, hx0, h1, h2⟩ hc
      obtain ⟨-, himg, -⟩ := hcubedata s.1.val s.2.val c hcube
      have ht' : t ∈ (cube X s.1.val s.2.val c).image topP := by
        rw [himg]
        exact Finset.mem_range.mpr ht
      obtain ⟨x, hxcube, htop⟩ := Finset.mem_image.mp ht'
      have hlows := SquareBatch62B4.lows_of_mem_cube hxcube
      obtain ⟨hxX, hlowP, hlowQ, hlowR⟩ := hlows
      refine Finset.mem_image.mpr ⟨x, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨hxX, ?_⟩
        apply Prod.ext
        · apply ZMod.val_injective
          rw [lowPair79_fst_val hp.pos, hlowP]
        · apply ZMod.val_injective
          rw [lowPair79_snd_val hq.pos, hlowQ]
      · show (topP x, lowR x) = (t, c)
        rw [htop, hlowR]
  calc F.card = (F.image
        (fun x : Sq p q r => (topP x, lowR x))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = p * r := by
        rw [himage, Finset.card_product, Finset.card_range,
          Finset.card_range]

theorem star_pow_stdAddChar_one_mul_self79 {d : ℕ} [NeZero d]
    (k : ℕ) :
    star ((ZMod.stdAddChar (1 : ZMod d)) ^ k) *
      (ZMod.stdAddChar (1 : ZMod d)) ^ k = 1 := by
  rw [← stdAddChar_natCast_pow d k]
  exact star_stdAddChar_mul_self _

/-- **槽源因子分解**：`y∈armP₁`、`topR y=τ` 时
`productChar x y = K(x,τ) · χ₂(lowPair x, topPair y)`，
`K` 与 `y` 的顶 `(topP,topQ)` 无关。 -/
theorem productChar_slot_factor79 {x y : Sq p q r} {τ : ℕ}
    (hy : lowP y = 1 ∧ lowQ y = 0 ∧ lowR y = 0)
    (hτ : topR y = τ) :
    productChar x y =
      (ZMod.stdAddChar (((lowP x : ℕ) : ZMod (p ^ 2))) *
        (ZMod.stdAddChar (1 : ZMod p)) ^ topP x *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (lowR x * τ)) *
      CRTBridge.productChar₂ (lowPair79 x) (topPair79 y) := by
  obtain ⟨hP, hQ, hR⟩ := hy
  have eP := SquareBatch77B1.stdAddChar_mul_digits x.1 y.1
  have eQ := SquareBatch77B1.stdAddChar_mul_digits x.2.1 y.2.1
  have eR := SquareBatch77B1.stdAddChar_mul_digits x.2.2 y.2.2
  simp only [lowP, topP] at hP ⊢
  simp only [lowQ] at hQ
  simp only [lowR, topR] at hR hτ
  rw [hP] at eP
  rw [hQ] at eQ
  rw [hR, hτ] at eR
  unfold productChar CRTBridge.productChar₂ lowPair79 topPair79
  rw [eP, eQ, eR]
  simp only [mul_one, mul_zero, add_zero, Nat.cast_zero,
    AddChar.map_zero_eq_one, one_mul, pow_add,
    ← Nat.cast_mul, stdAddChar_natCast_pow]
  simp only [lowP, topP, lowQ, topQ, lowR]
  ring

/-- 槽内 Gram 项 = 普通两素数 Gram 项（`K` 消去）。 -/
theorem star_productChar_slot_term79 {x y y' : Sq p q r}
    {τ : ℕ}
    (hy : lowP y = 1 ∧ lowQ y = 0 ∧ lowR y = 0)
    (hy' : lowP y' = 1 ∧ lowQ y' = 0 ∧ lowR y' = 0)
    (hτ : topR y = τ) (hτ' : topR y' = τ) :
    star (productChar x y) * productChar x y' =
      star (CRTBridge.productChar₂ (lowPair79 x)
        (topPair79 y)) *
      CRTBridge.productChar₂ (lowPair79 x) (topPair79 y') := by
  rw [productChar_slot_factor79 hy hτ,
    productChar_slot_factor79 hy' hτ', star_mul]
  have hK : star (ZMod.stdAddChar (((lowP x : ℕ) :
        ZMod (p ^ 2))) *
      (ZMod.stdAddChar (1 : ZMod p)) ^ topP x *
      (ZMod.stdAddChar (1 : ZMod r)) ^ (lowR x * τ)) *
      (ZMod.stdAddChar (((lowP x : ℕ) : ZMod (p ^ 2))) *
      (ZMod.stdAddChar (1 : ZMod p)) ^ topP x *
      (ZMod.stdAddChar (1 : ZMod r)) ^ (lowR x * τ)) = 1 := by
    rw [star_mul, star_mul]
    calc star ((ZMod.stdAddChar (1 : ZMod r)) ^ (lowR x * τ)) *
          (star ((ZMod.stdAddChar (1 : ZMod p)) ^ topP x) *
          star (ZMod.stdAddChar (((lowP x : ℕ) :
            ZMod (p ^ 2))))) *
          (ZMod.stdAddChar (((lowP x : ℕ) : ZMod (p ^ 2))) *
          (ZMod.stdAddChar (1 : ZMod p)) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (lowR x * τ))
        = (star (ZMod.stdAddChar (((lowP x : ℕ) :
              ZMod (p ^ 2)))) *
            ZMod.stdAddChar (((lowP x : ℕ) : ZMod (p ^ 2)))) *
          (star ((ZMod.stdAddChar (1 : ZMod p)) ^ topP x) *
            (ZMod.stdAddChar (1 : ZMod p)) ^ topP x) *
          (star ((ZMod.stdAddChar (1 : ZMod r)) ^
              (lowR x * τ)) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (lowR x * τ)) := by
          ring
      _ = 1 := by
          rw [star_stdAddChar_mul_self,
            star_pow_stdAddChar_one_mul_self79,
            star_pow_stdAddChar_one_mul_self79, mul_one, mul_one]
  calc star (CRTBridge.productChar₂ (lowPair79 x)
          (topPair79 y)) *
        star (ZMod.stdAddChar (((lowP x : ℕ) : ZMod (p ^ 2))) *
          (ZMod.stdAddChar (1 : ZMod p)) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (lowR x * τ)) *
        ((ZMod.stdAddChar (((lowP x : ℕ) : ZMod (p ^ 2))) *
          (ZMod.stdAddChar (1 : ZMod p)) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (lowR x * τ)) *
        CRTBridge.productChar₂ (lowPair79 x) (topPair79 y'))
      = (star (ZMod.stdAddChar (((lowP x : ℕ) :
            ZMod (p ^ 2))) *
          (ZMod.stdAddChar (1 : ZMod p)) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (lowR x * τ)) *
        (ZMod.stdAddChar (((lowP x : ℕ) : ZMod (p ^ 2))) *
          (ZMod.stdAddChar (1 : ZMod p)) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (lowR x * τ))) *
        (star (CRTBridge.productChar₂ (lowPair79 x)
            (topPair79 y)) *
        CRTBridge.productChar₂ (lowPair79 x)
          (topPair79 y')) := by ring
    _ = star (CRTBridge.productChar₂ (lowPair79 x)
          (topPair79 y)) *
        CRTBridge.productChar₂ (lowPair79 x)
          (topPair79 y') := by rw [hK, one_mul]

/-- **槽 Gram 公式**：同槽异源顶不同行，
`Gram_X(y,y') = p*r · Gram_{C_p×C_q}(S; topPair y,
topPair y')`（普通两素数正交的直接 `p*m` 因子，
`m=r`；不造 selected chart）。 -/
theorem gram_slot79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) (hfull : FullLines79 X)
    {τ : ℕ} {y y' : Sq p q r}
    (hy : y ∈ slot79 Y τ) (hy' : y' ∈ slot79 Y τ) :
    Selector.gram productChar X y y' =
      ((p * r : ℕ) : ℂ) * Selector.gram
        CRTBridge.productChar₂ (S79 X) (topPair79 y)
        (topPair79 y') := by
  classical
  obtain ⟨-, hyP, hyQ, hyR, hyτ⟩ := mem_slot79 hy
  obtain ⟨-, hy'P, hy'Q, hy'R, hy'τ⟩ := mem_slot79 hy'
  unfold Selector.gram
  rw [Finset.sum_congr rfl (fun x _ =>
    star_productChar_slot_term79 ⟨hyP, hyQ, hyR⟩
      ⟨hy'P, hy'Q, hy'R⟩ hyτ hy'τ)]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := lowPair79)
    (f := fun x : Sq p q r =>
      star (CRTBridge.productChar₂ (lowPair79 x)
        (topPair79 y)) *
      CRTBridge.productChar₂ (lowPair79 x) (topPair79 y'))
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hsS
  rw [Finset.sum_congr rfl (g := fun _ : Sq p q r =>
    star (CRTBridge.productChar₂ s (topPair79 y)) *
      CRTBridge.productChar₂ s (topPair79 y'))
    (fun x hx => by
      rw [(Finset.mem_filter.mp hx).2])]
  rw [Finset.sum_const,
    fiber_lowPair_card79 hhyps h01 hstruct hpq_lt hfull hsS,
    nsmul_eq_mul]

/-- 槽顶对单射（同低位、同 `topR`、顶对同 ⇒ 同点）。 -/
theorem topPair79_injOn_slot {Y : Finset (Sq p q r)} {τ : ℕ} :
    Set.InjOn topPair79 (↑(slot79 Y τ) : Set (Sq p q r)) := by
  intro y hy y' hy' hEq
  obtain ⟨-, hyP, hyQ, hyR, hyτ⟩ :=
    mem_slot79 (Finset.mem_coe.mp hy)
  obtain ⟨-, hy'P, hy'Q, hy'R, hy'τ⟩ :=
    mem_slot79 (Finset.mem_coe.mp hy')
  have htopP : topP y = topP y' := by
    have h := congrArg (fun t : ZMod p × ZMod q => t.1.val) hEq
    simp only [topPair79] at h
    rwa [ZMod.val_natCast_of_lt (topP_lt (Nat.pos_of_neZero p) y),
      ZMod.val_natCast_of_lt (topP_lt (Nat.pos_of_neZero p) y')]
      at h
  have htopQ : topQ y = topQ y' := by
    have h := congrArg (fun t : ZMod p × ZMod q => t.2.val) hEq
    simp only [topPair79] at h
    rwa [ZMod.val_natCast_of_lt (topQ_lt (Nat.pos_of_neZero q) y),
      ZMod.val_natCast_of_lt (topQ_lt (Nat.pos_of_neZero q) y')]
      at h
  exact eq_of_low_top (by rw [hyP, hy'P]) htopP
    (by rw [hyQ, hy'Q]) htopQ (by rw [hyR, hy'R])
    (by rw [hyτ, hy'τ])

/-- 槽普通 Gram 消失（异顶对）。 -/
theorem gram₂_slot_eq_zero79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) (hfull : FullLines79 X)
    {τ : ℕ} {t t' : ZMod p × ZMod q}
    (ht : t ∈ T79 Y τ) (ht' : t' ∈ T79 Y τ) (hne : t ≠ t') :
    Selector.gram CRTBridge.productChar₂ (S79 X) t t' = 0 := by
  have hhyps0 := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, -, -, -, -, -,
    -⟩ := hhyps
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp ht'
  have hyY := (mem_slot79 hy).1
  have hy'Y := (mem_slot79 hy').1
  have hyne : y ≠ y' := fun h => hne (by rw [h])
  have horth := hs.orthogonal y hyY y' hy'Y hyne
  rw [gram_slot79 hhyps0 h01 hstruct hpq_lt hfull hy hy']
    at horth
  have hpr_ne : ((p * r : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hp.pos hr.pos).ne'
  exact (mul_eq_zero.mp horth).resolve_left hpr_ne

/-- **槽大小 `≤ L`**（普通正交列界）。 -/
theorem slot_card_le79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) (hfull : FullLines79 X) {τ : ℕ} :
    (slot79 Y τ).card ≤ (S79 X).card := by
  classical
  have hLpos : 0 < (S79 X).card := by
    obtain ⟨x, hx⟩ := X_nonempty79 hhyps
    apply Finset.card_pos.mpr
    exact ⟨lowPair79 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hbound : (T79 Y τ).card ≤ (S79 X).card := by
    have hu : ∀ t t' : T79 Y τ,
        ∑ s : S79 X, star (CRTBridge.productChar₂ s.val t.val) *
            CRTBridge.productChar₂ s.val t'.val =
          if t = t' then ((S79 X).card : ℂ) else 0 := by
      intro t t'
      rw [Finset.sum_coe_sort (S79 X)
        (fun s => star (CRTBridge.productChar₂ s t.val) *
          CRTBridge.productChar₂ s t'.val)]
      by_cases h : t = t'
      · subst h
        simp only [eq_self_iff_true, if_true]
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
          (fun s _ => by
            unfold CRTBridge.productChar₂
            rw [star_mul]
            calc star (ZMod.stdAddChar (s.2 * t.val.2)) *
                  star (ZMod.stdAddChar (s.1 * t.val.1)) *
                  (ZMod.stdAddChar (s.1 * t.val.1) *
                    ZMod.stdAddChar (s.2 * t.val.2))
                = (star (ZMod.stdAddChar (s.1 * t.val.1)) *
                    ZMod.stdAddChar (s.1 * t.val.1)) *
                  (star (ZMod.stdAddChar (s.2 * t.val.2)) *
                    ZMod.stdAddChar (s.2 * t.val.2)) := by ring
              _ = 1 := by
                  rw [star_stdAddChar_mul_self,
                    star_stdAddChar_mul_self, mul_one])]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      · simp only [h, if_false]
        have hval : t.val ≠ t'.val :=
          fun hv => h (Subtype.ext hv)
        exact gram₂_slot_eq_zero79 hhyps h01 hstruct hpq_lt
          hfull t.property t'.property hval
    have h := card_le_of_orthogonal79
      (fun t : T79 Y τ => fun s : S79 X =>
        CRTBridge.productChar₂ s.val t.val) hLpos hu
    rwa [Fintype.card_coe, Fintype.card_coe] at h
  calc (slot79 Y τ).card = (T79 Y τ).card :=
        (Finset.card_image_of_injOn topPair79_injOn_slot).symm
    _ ≤ (S79 X).card := hbound

/-- **饱和槽**：每实际槽恰 `L` 点，且槽顶集 `T_τ`
与真 `S` 构成普通两素数真谱对（actual source top
`(p,q)` 不同行）。 -/
theorem slot_saturated79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) (hfull : FullLines79 X)
    {τ : ℕ}
    (hτ : τ ∈ (SquareBatch77B1.armPs Y 1).image topR) :
    (slot79 Y τ).card = (S79 X).card ∧
    IsSpectralTable CRTBridge.productChar₂ (S79 X) (T79 Y τ) := by
  classical
  have hsum : ∑ τ' ∈ (SquareBatch77B1.armPs Y 1).image topR,
        (slot79 Y τ').card =
      ∑ _τ' ∈ (SquareBatch77B1.armPs Y 1).image topR,
        (S79 X).card := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hpart : (SquareBatch77B1.armPs Y 1).card =
        ∑ τ' ∈ (SquareBatch77B1.armPs Y 1).image topR,
          (slot79 Y τ').card :=
      Finset.card_eq_sum_card_fiberwise
        (fun y hy => Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    rw [← hpart, armPs_card79 hhyps h01,
      aCount_eq_d_mul_L79 hhyps h01 hstruct hpq_lt hfull]
    rfl
  have hslot : (slot79 Y τ).card = (S79 X).card :=
    (Finset.sum_eq_sum_iff_of_le
      (fun τ' _ => slot_card_le79 hhyps h01 hstruct hpq_lt
        hfull)).mp hsum τ hτ
  refine ⟨hslot, ?_, ?_⟩
  · calc (S79 X).card = (slot79 Y τ).card := hslot.symm
      _ = (T79 Y τ).card :=
          (Finset.card_image_of_injOn topPair79_injOn_slot).symm
  · intro t ht t' ht' hne
    exact gram₂_slot_eq_zero79 hhyps h01 hstruct hpq_lt hfull
      ht ht' hne


/-! ## §4 精确 `X` 补集（所有 `L`，纸稿 §3） -/

/-- 补集元：低位抬 `c∈C_S`、`topP=0`、`lowR=0`、
`topQ=β`、`topR=γ` 自由。 -/
def mkCoord79 (c : ZMod p × ZMod q) (β : ZMod q)
    (γ : ZMod r) : Sq p q r :=
  (((c.1.val : ℕ) : ZMod (p ^ 2)),
    ((c.2.val + q * β.val : ℕ) : ZMod (q ^ 2)),
    ((r * γ.val : ℕ) : ZMod (r ^ 2)))

/-- **精确 `X` 补集** `C_X`：`C_S` 抬低位 × 自由
`topQ` × 自由 `topR`。 -/
def compX79 (C : Finset (ZMod p × ZMod q)) :
    Finset (Sq p q r) :=
  (C ×ˢ Finset.univ ×ˢ Finset.univ).image
    fun z : (ZMod p × ZMod q) × ZMod q × ZMod r =>
      mkCoord79 z.1 z.2.1 z.2.2

theorem mkCoord79_digits (c : ZMod p × ZMod q) (β : ZMod q)
    (γ : ZMod r) :
    lowP (mkCoord79 c β γ) = c.1.val ∧
    topP (mkCoord79 c β γ) = 0 ∧
    lowQ (mkCoord79 c β γ) = c.2.val ∧
    topQ (mkCoord79 c β γ) = β.val ∧
    lowR (mkCoord79 c β γ) = 0 ∧
    topR (mkCoord79 c β γ) = γ.val := by
  have hp : 0 < p := Nat.pos_of_neZero p
  have hq : 0 < q := Nat.pos_of_neZero q
  have hr : 0 < r := Nat.pos_of_neZero r
  have hv1 : (mkCoord79 c β γ).1.val = c.1.val := by
    show (((c.1.val : ℕ) : ZMod (p ^ 2))).val = c.1.val
    have h := val_mkCoord (p := p) (a := c.1.val) (i := 0)
      (ZMod.val_lt c.1) hp
    simpa using h
  have hv2 : (mkCoord79 c β γ).2.1.val =
      c.2.val + q * β.val :=
    val_mkCoord (p := q) (ZMod.val_lt c.2) (ZMod.val_lt β)
  have hv3 : (mkCoord79 c β γ).2.2.val = r * γ.val := by
    show (((r * γ.val : ℕ) : ZMod (r ^ 2))).val = r * γ.val
    have h := val_mkCoord (p := r) (a := 0) (i := γ.val)
      hr (ZMod.val_lt γ)
    simpa using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [lowP, topP, lowQ, topQ, lowR, topR, hv1, hv2, hv3]
  · exact Nat.mod_eq_of_lt (ZMod.val_lt c.1)
  · exact Nat.div_eq_of_lt (ZMod.val_lt c.1)
  · rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (ZMod.val_lt c.2)
  · rw [Nat.add_mul_div_left _ _ hq]
    simp [Nat.div_eq_of_lt (ZMod.val_lt c.2)]
  · simp
  · rw [Nat.mul_div_cancel_left _ hr]

theorem compX79_card (C : Finset (ZMod p × ZMod q)) :
    (compX79 (r := r) C).card = C.card * q * r := by
  classical
  have hinj : Set.InjOn
      (fun z : (ZMod p × ZMod q) × ZMod q × ZMod r =>
        mkCoord79 z.1 z.2.1 z.2.2)
      (↑(C ×ˢ (Finset.univ : Finset (ZMod q)) ×ˢ
          (Finset.univ : Finset (ZMod r))) :
        Set ((ZMod p × ZMod q) × ZMod q × ZMod r)) := by
    intro a _ b _ hEq
    change mkCoord79 a.1 a.2.1 a.2.2 =
      mkCoord79 b.1 b.2.1 b.2.2 at hEq
    have da := mkCoord79_digits a.1 a.2.1 a.2.2
    have db := mkCoord79_digits b.1 b.2.1 b.2.2
    have hc1 : a.1.1 = b.1.1 := by
      apply ZMod.val_injective
      rw [← da.1, ← db.1, hEq]
    have hc2 : a.1.2 = b.1.2 := by
      apply ZMod.val_injective
      rw [← da.2.2.1, ← db.2.2.1, hEq]
    have hβ : a.2.1 = b.2.1 := by
      apply ZMod.val_injective
      rw [← da.2.2.2.1, ← db.2.2.2.1, hEq]
    have hγ : a.2.2 = b.2.2 := by
      apply ZMod.val_injective
      rw [← da.2.2.2.2.2, ← db.2.2.2.2.2, hEq]
    exact Prod.ext (Prod.ext hc1 hc2) (Prod.ext hβ hγ)
  calc (compX79 (r := r) C).card =
        (C ×ˢ Finset.univ ×ˢ Finset.univ).card :=
        Finset.card_image_of_injOn hinj
    _ = C.card * q * r := by
        rw [Finset.card_product, Finset.card_product,
          Finset.card_univ, Finset.card_univ, ZMod.card,
          ZMod.card]
        ring

/-- **`X` 精确补集铺砌（所有 `L`）**：给定 `S` 补集
`C_S` 的分解存在性与基数，`C_X` 使
`TilesWith X C_X`。满射构造：低位 `H` 分解定
`S` 对与 `C_S` 元，`lowR` 定立方，`topP` 目标
（扣 carry）定立方内唯一行，`topQ/topR` 补集
自由位唯一修正；基数填满 ⇒ 双射。含小
`L=1,p` 的 `X` 侧直接闭合。 -/
theorem tilesWith_X79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) (hfull : FullLines79 X)
    {C : Finset (ZMod p × ZMod q)}
    (hCdecomp : ∀ z : ZMod p × ZMod q,
      ∃ s ∈ S79 X, ∃ c ∈ C, s + c = z)
    (hCcard : C.card * (S79 X).card = p * q) :
    SquareMissing.TilesWith X ↑(compX79 (r := r) C) ∧
    (compX79 (r := r) C).card = C.card * q * r := by
  classical
  have hcubedata := cube_data79 hhyps h01 hstruct hpq_lt
  have hcardX := card_X_eq79 hhyps h01 hstruct hpq_lt hfull
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, -, -, -, -, -,
    -⟩ := hhyps
  -- 满射构造
  have hsurj : Function.Surjective
      (fun a : X × compX79 (r := r) C => a.1.val + a.2.val) := by
    intro z
    obtain ⟨s, hsS, c, hcC, hsum⟩ := hCdecomp
      (((lowP z : ℕ) : ZMod p), ((lowQ z : ℕ) : ZMod q))
    have hlowP : (s.1.val + c.1.val) % p = lowP z := by
      have h := congrArg Prod.fst hsum
      simp only [Prod.fst_add] at h
      rw [← ZMod.natCast_zmod_val s.1,
        ← ZMod.natCast_zmod_val c.1, ← Nat.cast_add] at h
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ p).mp h
      unfold Nat.ModEq at h2
      rwa [Nat.mod_eq_of_lt (lowP_lt hp.pos z)] at h2
    have hlowQ : (s.2.val + c.2.val) % q = lowQ z := by
      have h := congrArg Prod.snd hsum
      simp only [Prod.snd_add] at h
      rw [← ZMod.natCast_zmod_val s.2,
        ← ZMod.natCast_zmod_val c.2, ← Nat.cast_add] at h
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ q).mp h
      unfold Nat.ModEq at h2
      rwa [Nat.mod_eq_of_lt (lowQ_lt hq.pos z)] at h2
    have hcube := cube_nonempty_of_low_mem79 hr.pos hfull
      (mem_S79.mp hsS) (lowR_lt hr.pos z)
    obtain ⟨-, himg, -⟩ := hcubedata s.1.val s.2.val
      (lowR z) hcube
    set carryP := (s.1.val + c.1.val) / p with hcarryP
    have hcarryP_le : carryP ≤ 1 := by
      rw [hcarryP, Nat.div_le_iff_le_mul_add_pred hp.pos]
      have h1 := ZMod.val_lt s.1
      have h2 := ZMod.val_lt c.1
      omega
    set t := (((topP z : ℕ) : ZMod p) -
      ((carryP : ℕ) : ZMod p)).val with ht
    have ht_lt : t < p := ZMod.val_lt _
    have htopP : (t + 0 + carryP) % p = topP z := by
      have hcast : ((t + 0 + carryP : ℕ) : ZMod p) =
          ((topP z : ℕ) : ZMod p) := by
        push_cast
        rw [ht, ZMod.natCast_zmod_val]
        abel
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ p).mp hcast
      unfold Nat.ModEq at h2
      rwa [Nat.mod_eq_of_lt (topP_lt hp.pos z)] at h2
    have ht' : t ∈ (cube X s.1.val s.2.val (lowR z)).image
        topP := by
      rw [himg]
      exact Finset.mem_range.mpr ht_lt
    obtain ⟨x, hxcube, htopx⟩ := Finset.mem_image.mp ht'
    have hlows := SquareBatch62B4.lows_of_mem_cube hxcube
    obtain ⟨hxX, hlowPx, hlowQx, hlowRx⟩ := hlows
    set β : ZMod q := ((topQ z : ℕ) : ZMod q) -
      ((topQ x : ℕ) : ZMod q) -
      (((s.2.val + c.2.val) / q : ℕ) : ZMod q) with hβ
    have htopQ : (topQ x + β.val +
        (s.2.val + c.2.val) / q) % q = topQ z := by
      have hcast : ((topQ x + β.val +
          (s.2.val + c.2.val) / q : ℕ) : ZMod q) =
          ((topQ z : ℕ) : ZMod q) := by
        push_cast
        rw [ZMod.natCast_zmod_val, hβ]
        abel
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ q).mp hcast
      unfold Nat.ModEq at h2
      rwa [Nat.mod_eq_of_lt (topQ_lt hq.pos z)] at h2
    set γ : ZMod r := ((topR z : ℕ) : ZMod r) -
      ((topR x : ℕ) : ZMod r) with hγ
    have htopR : (topR x + γ.val + (lowR z + 0) / r) % r =
        topR z := by
      have hdiv : (lowR z + 0) / r = 0 := by
        simp [Nat.div_eq_of_lt (lowR_lt hr.pos z)]
      rw [hdiv, add_zero]
      have hcast : ((topR x + γ.val : ℕ) : ZMod r) =
          ((topR z : ℕ) : ZMod r) := by
        push_cast
        rw [ZMod.natCast_zmod_val, hγ]
        abel
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ r).mp hcast
      unfold Nat.ModEq at h2
      rwa [Nat.mod_eq_of_lt (topR_lt hr.pos z)] at h2
    refine ⟨(⟨x, hxX⟩, ⟨mkCoord79 c β γ, ?_⟩), ?_⟩
    · refine Finset.mem_image.mpr ⟨(c, β, γ), ?_, rfl⟩
      exact Finset.mem_product.mpr ⟨hcC,
        Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩⟩
    · show x + mkCoord79 c β γ = z
      have e1 : x.1 + (mkCoord79 c β γ).1 = z.1 := by
        have h1 : x.1 = ((s.1.val + p * t : ℕ) :
            ZMod (p ^ 2)) := by
          rw [coordP_eq_cast x, hlowPx, htopx]
        have h2 : (mkCoord79 c β γ).1 =
            ((c.1.val + p * 0 : ℕ) : ZMod (p ^ 2)) := by
          simp [mkCoord79]
        rw [h1, h2, coord_add_cast79 hp.pos
          (lowP_lt hp.pos z) (topP_lt hp.pos z) hlowP htopP,
          ← coordP_eq_cast z]
      have e2 : x.2.1 + (mkCoord79 c β γ).2.1 = z.2.1 := by
        have h1 : x.2.1 = ((s.2.val + q * topQ x : ℕ) :
            ZMod (q ^ 2)) := by
          rw [coordQ_eq_cast x, hlowQx]
        have h2 : (mkCoord79 c β γ).2.1 =
            ((c.2.val + q * β.val : ℕ) : ZMod (q ^ 2)) := rfl
        rw [h1, h2, coord_add_cast79 hq.pos
          (lowQ_lt hq.pos z) (topQ_lt hq.pos z) hlowQ htopQ,
          ← coordQ_eq_cast z]
      have e3 : x.2.2 + (mkCoord79 c β γ).2.2 = z.2.2 := by
        have h1 : x.2.2 = ((lowR z + r * topR x : ℕ) :
            ZMod (r ^ 2)) := by
          rw [coordR_eq_cast x, hlowRx]
        have h2 : (mkCoord79 c β γ).2.2 =
            ((0 + r * γ.val : ℕ) : ZMod (r ^ 2)) := by
          simp [mkCoord79]
        have hlowR : (lowR z + 0) % r = lowR z := by
          simp [Nat.mod_eq_of_lt (lowR_lt hr.pos z)]
        rw [h1, h2, coord_add_cast79 hr.pos
          (lowR_lt hr.pos z) (topR_lt hr.pos z) hlowR htopR,
          ← coordR_eq_cast z]
      exact Prod.ext e1 (Prod.ext e2 e3)
  -- 基数填满 ⇒ 双射 ⇒ TilesWith
  have hcardprod : X.card * (compX79 (r := r) C).card =
      p ^ 2 * q ^ 2 * r ^ 2 := by
    rw [hcardX, compX79_card]
    linear_combination (p * q * r ^ 2) * hCcard
  have hbij : Function.Bijective
      (fun a : X × compX79 (r := r) C => a.1.val + a.2.val) := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨hsurj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      hcardprod, Fintype.card_prod, Fintype.card_prod,
      ZMod.card, ZMod.card, ZMod.card]
    ring
  refine ⟨fun z => ?_, compX79_card C⟩
  obtain ⟨a, ha⟩ := hsurj z
  exact ⟨a, ha, fun b hb => hbij.injective (hb.trans ha.symm)⟩


/-! ## §5 full 组装与分流接口 -/

/-- **full `m=r` 组装包**（`p<q` 支）：真 `S`、
饱和槽谱对、`L∈{1,p,q,pq}`、显式 `C_S`、精确
`C_X` 使 `TilesWith X C_X`（所有 `L`，含小
`L=1,p` 的 `X` 侧）、`L=q/p` 图形、`N=p*r*L`、
迹 `a₀=d*L`。全程不假设 `S.card=q`/snd 单射，
图形只在对应 `L` 子支推出。 -/
theorem full79_package {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) (hfull : FullLines79 X) :
    ((S79 X).card = 1 ∨ (S79 X).card = p ∨
      (S79 X).card = q ∨ (S79 X).card = p * q) ∧
    ∃ C : Finset (ZMod p × ZMod q),
      SquareMissing.TilesWith (S79 X) ↑C ∧
      C.card * (S79 X).card = p * q ∧
      (((S79 X).card = 1 ∧ C = Finset.univ) ∨
        ((S79 X).card = p ∧ C = {0} ×ˢ Finset.univ) ∨
        ((S79 X).card = q ∧ C = Finset.univ ×ˢ {0}) ∨
        ((S79 X).card = p * q ∧ C = {0})) ∧
      SquareMissing.TilesWith X ↑(compX79 (r := r) C) ∧
      ((S79 X).card = q →
        Set.InjOn Prod.snd (↑(S79 X) : Set (ZMod p × ZMod q)) ∧
        ∃ e : ZMod q → ZMod p,
          S79 X = Finset.univ.image (fun f => (e f, f))) ∧
      ((S79 X).card = p →
        Set.InjOn Prod.fst (↑(S79 X) : Set (ZMod p × ZMod q)) ∧
        ∃ e : ZMod p → ZMod q,
          S79 X = Finset.univ.image (fun a => (a, e a))) ∧
      (∃ τ : ℕ, τ ∈ (SquareBatch77B1.armPs Y 1).image topR ∧
        (slot79 Y τ).card = (S79 X).card ∧
        IsSpectralTable CRTBridge.productChar₂ (S79 X)
          (T79 Y τ)) ∧
      X.card = p * r * (S79 X).card ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 0 =
        SquareBatch77B1.dOf Y 1 * (S79 X).card := by
  classical
  have hhyps0 := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    -, -⟩ := hhyps
  -- 取一实际槽
  have ha0pos : 0 <
      SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have harm_ne : (SquareBatch77B1.armPs Y 1).Nonempty := by
    rw [← Finset.card_pos, armPs_card79 hhyps0 h01]
    exact ha0pos
  obtain ⟨y0, hy0⟩ := harm_ne
  set τ0 := topR y0 with hτ0
  have hτ0mem : τ0 ∈ (SquareBatch77B1.armPs Y 1).image topR :=
    Finset.mem_image.mpr ⟨y0, hy0, rfl⟩
  obtain ⟨hslotcard, hspec⟩ := slot_saturated79 hhyps0 h01
    hstruct hpq_lt hfull hτ0mem
  have hSne : (S79 X).Nonempty := by
    obtain ⟨x, hx⟩ := X_nonempty79 hhyps0
    exact ⟨lowPair79 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hTne : (T79 Y τ0).Nonempty := by
    rw [← Finset.card_pos, ← hspec.card_eq]
    exact Finset.card_pos.mpr hSne
  obtain ⟨hcases, C, hCtiles, hCcard, hCform, hgraph_q,
    hgraph_p⟩ := squarefree_endpoint79 hp hq hpq hpq_lt
    hSne hTne hspec
  have hCdecomp : ∀ z : ZMod p × ZMod q,
      ∃ s ∈ S79 X, ∃ c ∈ C, s + c = z := by
    intro z
    obtain ⟨⟨⟨s, hsS⟩, ⟨c, hcC⟩⟩, hsum, -⟩ := hCtiles z
    exact ⟨s, hsS, c, Finset.mem_coe.mp hcC, hsum⟩
  obtain ⟨hTilesX, -⟩ := tilesWith_X79 hhyps0 h01 hstruct
    hpq_lt hfull hCdecomp hCcard
  exact ⟨hcases, C, hCtiles, hCcard, hCform, hTilesX,
    hgraph_q, hgraph_p,
    ⟨τ0, hτ0mem, hslotcard, hspec⟩,
    card_X_eq79 hhyps0 h01 hstruct hpq_lt hfull,
    aCount_eq_d_mul_L79 hhyps0 h01 hstruct hpq_lt hfull⟩

/-- **`TilesG X`（full 内无条件，所有 `L`）**。 -/
theorem full79_tilesG_X {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) (hfull : FullLines79 X) :
    SquareMissing.TilesG X := by
  obtain ⟨-, C, -, -, -, hTilesX, -⟩ :=
    full79_package hhyps h01 hstruct hpq_lt hfull
  exact ⟨↑(compX79 (r := r) C), hTilesX⟩

/-- selector 公共线长 `m=r` ⇒ `FullLines79`
（78B2 `selector_pq_actual` 的全线同长输出代入）。 -/
theorem fullLines79_of_m_eq_r {X : Finset (Sq p q r)} {m : ℕ}
    (hm : ∀ a b : ℕ,
      (SquareBatch77B1.lineLabels X a b).Nonempty →
      (SquareBatch77B1.lineLabels X a b).card = m)
    (hmr : m = r) : FullLines79 X :=
  fun a b h => (hm a b h).trans hmr

/-- **full 分流组装**：`X` 侧无条件（精确补集）；
`Y` 侧按 `L∈{1,p}`（A2 小 `L` 删除路由）、
`L=pq`（B2）、`L=q`（B3 shear）三显式接口参数
分流。接口均为「实际配置 + `L` 情形 ⇒ `TilesG Y`」
的显式参数，不打包 supply Prop；C2 可直接代入
A2/B2/B3 的实际定理（A2 若证双岸取 `Y` 半边；
B2/B3 所需 `S` 图形/`S=univ` 由 `full79_package`
的 `L` 情形与图形结论供给）。 -/
theorem full79_tiles_of_interfaces
    (hSmallY : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      p < q → FullLines79 X →
      ((S79 X).card = 1 ∨ (S79 X).card = p) →
      SquareMissing.TilesG Y)
    (hPQY : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      p < q → FullLines79 X →
      (S79 X).card = p * q →
      SquareMissing.TilesG Y)
    (hQY : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      p < q → FullLines79 X →
      (S79 X).card = q →
      SquareMissing.TilesG Y)
    {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) (hfull : FullLines79 X) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  obtain ⟨hcases, -⟩ :=
    full79_package hhyps h01 hstruct hpq_lt hfull
  refine ⟨full79_tilesG_X hhyps h01 hstruct hpq_lt hfull, ?_⟩
  rcases hcases with hL | hL | hL | hL
  · exact hSmallY hhyps h01 hstruct hpq_lt hfull (Or.inl hL)
  · exact hSmallY hhyps h01 hstruct hpq_lt hfull (Or.inr hL)
  · exact hQY hhyps h01 hstruct hpq_lt hfull hL
  · exact hPQY hhyps h01 hstruct hpq_lt hfull hL

/-! ## 回归真调用（`(2,3,5)` 型 ascription） -/

/-- 回归：squarefree 端点在 `(p,q)=(2,3)` 真调用。 -/
theorem example79b1_endpoint_23
    {S T : Finset (ZMod 2 × ZMod 3)}
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hs : IsSpectralTable CRTBridge.productChar₂ S T) :
    S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 2 * 3 :=
  (squarefree_endpoint79 Nat.prime_two (by decide)
    (by norm_num) (by norm_num) hS hT hs).1

/-- 回归：full 组装包在 `(2,3,5)` 真调用
（`TilesG X` 半边抽取）。 -/
theorem example79b1_tilesG_X_235
    {X Y : Finset (Sq 2 3 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 2 3 5 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min 2 3)
    (hfull : FullLines79 X) :
    SquareMissing.TilesG X :=
  full79_tilesG_X hhyps h01 hstruct (by norm_num) hfull

/-- 回归：full 分流在 `(2,3,5)` 真调用
（三接口显式保留，不冒充已证）。 -/
theorem example79b1_dispatch_235
    (hSmallY : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      p < q → FullLines79 X →
      ((S79 X).card = 1 ∨ (S79 X).card = p) →
      SquareMissing.TilesG Y)
    (hPQY : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      p < q → FullLines79 X →
      (S79 X).card = p * q →
      SquareMissing.TilesG Y)
    (hQY : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      p < q → FullLines79 X →
      (S79 X).card = q →
      SquareMissing.TilesG Y)
    {X Y : Finset (Sq 2 3 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 2 3 5 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min 2 3)
    (hfull : FullLines79 X) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  full79_tiles_of_interfaces hSmallY hPQY hQY hhyps h01
    hstruct (by norm_num) hfull

#check @card_le_of_orthogonal79
#check @coord_add_cast79
#check @squarefree_endpoint79
#check @prime_dvd_card_of_pure_fst79
#check @prime_dvd_card_of_pure_snd79
#check @card_X_eq79
#check @aCount_eq_d_mul_L79
#check @gram_slot79
#check @slot_saturated79
#check @tilesWith_X79
#check @full79_package
#check @full79_tilesG_X
#check @full79_tiles_of_interfaces

#print axioms card_le_of_orthogonal79
#print axioms coord_add_cast79
#print axioms squarefree_endpoint79
#print axioms prime_dvd_card_of_pure_fst79
#print axioms prime_dvd_card_of_pure_snd79
#print axioms card_X_eq79
#print axioms aCount_eq_d_mul_L79
#print axioms gram_slot79
#print axioms slot_card_le79
#print axioms slot_saturated79
#print axioms tilesWith_X79
#print axioms full79_package
#print axioms full79_tilesG_X
#print axioms full79_tiles_of_interfaces
#print axioms example79b1_endpoint_23
#print axioms example79b1_tilesG_X_235
#print axioms example79b1_dispatch_235

/-! ## 残余登记（batch79 B1，2026-12-26）

full `m=r`（`p<q` 支）`X` 侧已无条件闭合：
真 `S`/饱和槽/普通两素数谱对、`L` 四情形与显式
`C_S`、精确 `C_X`、`TilesG X`。`Y` 侧不在 B1：
`L=1,p` 归 A2（小 `L` 删除路由）、`L=pq` 归 B2、
`L=q` 归 B3；`full79_tiles_of_interfaces` 三接口
为显式参数（实际配置 + `L` 情形 ⇒ `TilesG Y`），
未证、不打包 supply Prop，C2 代入 A2/B2/B3 实际
定理即可。nonfull 支归 A1/A2；`q<p` 支经 78B5
swap 镜像在 C2 归约（`hPQ_iff_pq_lt78`），本文件
只做 `p<q`。根 `PaqBRC.lean` 未改、仓库未改
（集成/根导入由协调线处理）。 -/


end PaqBRC.SquareBatch79B1
