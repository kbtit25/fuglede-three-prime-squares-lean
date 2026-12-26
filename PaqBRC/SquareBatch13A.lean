module

public import PaqBRC.SquareBatch12B
public import PaqBRC.CRTBridge
public import PaqBRC.SmallPackV2.Solution

@[expose] public section

/-!
# 三平方 batch13 A 路：小包 v2 实际桥接

小包 v2（Hexagon 2612.00680v2，源码 commit
`cc2c0e52be7c6267ab31e3e3b14333274007d5e0`，Lean v4.35.0，
mathlib rev `56a005855ea17e0b0958f73ec801ae140b0a1679`，与本仓锁定
一致）已以增量模块并入 `PaqBRC/SmallPackV2/`（216 个模块，即原包
除 `Challenge.lean` 外全部；`Challenge.lean` 的占位 `sorry` 未并入，
`Solution.lean` 不 import 它）。仅把 import 路径加前缀
`PaqBRC.SmallPackV2.`，源码内容与命名空间（`FugledeP2Q2R` 等）
未改。顶层定理 `FugledeP2Q2R.fuglede_p2q2r : FullClaim` 无未证
Prop 参数、不依赖通用 FKMS 接口（闭包内无 FKMS 引用、无
`sorry`/`admit`/`axiom`）。

本文件把该顶层定理接到 batch12B 的外部输入接口
`SquareBatch12B.SmallPackV2Ordinary`，无条件证明之：

`Red a b c = ZMod (a²) × ZMod (b²) × ZMod c`（`a b c` 两两不同
素数，含 2 任意序位）中非空真谱对 `X' Y'`（真实 `productChar`
Fourier 谱对）→ 经 `redEquivCrt`（第三轴 `ZMod c ≃+ ZMod (c^1)`
cast）与 CRT 桥（点侧 `crtPhi₃`、频率侧单位缩放 `crtPsi₃`，
真实字符恒等式 `productChar_crtPhi₃_crtPsi₃`）拉回字面循环群
`ZMod (a²*b²*c)` 的谱对 → 小包 `Spectral`（字符
`FugledeP2Q2R.character` 与 `ZMod.stdAddChar` 逐点相等）→
小包顶层定理给出 `Tiles`（Finset 补集、唯一分解）→ 转
`TilesG` 并沿 CRT 加法等价搬回 `Red a b c`。第二岸由谱对
对称性 `IsSpectralPair.symm` 同法得到。非空性、基数、唯一表示
全程保留，不用 `decide` 绕过桥接入口。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch13A

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch12B

/-! ## 1. 小包字符 = 标准加性字符 -/

/-- 小包的循环字符核逐点等于 Mathlib 标准加性字符：
`character n x b = stdAddChar (x * b)`（真实 Fourier 字符，
非形式替换）。 -/
theorem character_eq_stdAddChar {n : ℕ} [NeZero n] (x b : ZMod n) :
    FugledeP2Q2R.character n x b = ZMod.stdAddChar (x * b) := by
  calc FugledeP2Q2R.character n x b
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((x * b).val : ℂ) / (n : ℂ)) := rfl
    _ = ZMod.stdAddChar (((x * b).val : ℤ) : ZMod n) := by
        rw [ZMod.stdAddChar_coe]
        congr 1
    _ = ZMod.stdAddChar (x * b) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- `stdAddChar` 的共轭即负频率字符。 -/
theorem star_stdAddChar {n : ℕ} [NeZero n] (t : ZMod n) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, Complex.star_def,
    ← Complex.inv_eq_conj]
  simp [ZMod.stdAddChar_apply]

/-- 字面循环群谱对（`CRTBridge.IsCyclicSpectralPair`，Gram 形）
给出小包 `Spectral`（差频率正交形）：同一谱集 `B`、同一基数，
正交和逐项由字符恒等式对齐。 -/
theorem spectral_of_isCyclicSpectralPair {n : ℕ} [NeZero n]
    {A B : Finset (ZMod n)}
    (h : CRTBridge.IsCyclicSpectralPair A B) :
    FugledeP2Q2R.Spectral n A := by
  refine ⟨B, h.card_eq.symm, fun b hb b' hb' hne => ?_⟩
  have hgram := h.orthogonal b' hb' b hb (fun e => hne e.symm)
  rw [← hgram]
  show (∑ x ∈ A, FugledeP2Q2R.character n x (b - b')) =
    ∑ x ∈ A, star (ZMod.stdAddChar (x * b')) *
      ZMod.stdAddChar (x * b)
  apply Finset.sum_congr rfl
  intro x _
  rw [character_eq_stdAddChar, show x * (b - b') = x * b + (-(x * b')) by ring,
    AddChar.map_add_eq_mul, ← star_stdAddChar, mul_comm]

/-! ## 2. 小包铺砌 → `TilesG`；`TilesG` 沿加法等价搬运 -/

/-- 小包 `Tiles`（Finset 补集、每点唯一分解）给出本仓 `TilesG`
（Set 补集、唯一分解），补集取同一集合的像。 -/
theorem tilesG_of_fugledeTiles {n : ℕ} {A : Finset (ZMod n)}
    (h : FugledeP2Q2R.Tiles n A) : TilesG A := by
  obtain ⟨T, hT⟩ := h
  refine ⟨↑T, fun z => ?_⟩
  obtain ⟨p, hp, hu⟩ := hT z
  refine ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2.1⟩), hp.2.2, ?_⟩
  rintro ⟨⟨u, huA⟩, ⟨v, hvT⟩⟩ huv
  have hpair := hu (u, v) ⟨huA, hvT, huv⟩
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair))
    (Subtype.ext (congrArg Prod.snd hpair))

/-- `TilesG` 与 `ReflectDigit.Tiles` 是同一唯一分解铺砌定义。 -/
theorem tilesG_iff_reflectTiles {G : Type*} [AddCommGroup G]
    {X : Finset G} : TilesG X ↔ ReflectDigit.Tiles X :=
  Iff.rfl

/-- `TilesG` 沿加法等价双向搬运（补集取像，唯一表示保留）。 -/
theorem tilesG_image_addEquiv {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [DecidableEq G] [DecidableEq H] (e : G ≃+ H)
    {X : Finset G} : TilesG (X.image e) ↔ TilesG X := by
  rw [tilesG_iff_reflectTiles, tilesG_iff_reflectTiles,
    ← CRTBridge.tiles_image_addEquiv_iff e]

/-! ## 3. `Red a b c` 与 CRT 三轴环境的 cast 对齐 -/

/-- `Red a b c = ZMod (a²) × ZMod (b²) × ZMod c` 到 CRT 环境
`Crt a b c 2 2 1 = ZMod (a²) × ZMod (b²) × ZMod (c^1)` 的加法
等价：前两轴恒等，第三轴为 `c = c^1` 的真实 cast。 -/
def redEquivCrt (a b c : ℕ) :
    Red a b c ≃+ CRTBox.Crt a b c 2 2 1 :=
  (AddEquiv.refl _).prodCongr
    ((AddEquiv.refl _).prodCongr
      (ZMod.ringEquivCongr (pow_one c).symm).toAddEquiv)

theorem redEquivCrt_apply (a b c : ℕ) (x : Red a b c) :
    redEquivCrt a b c x =
      (x.1, x.2.1, ZMod.ringEquivCongr (pow_one c).symm x.2.2) :=
  rfl

/-- cast 不改变标准字符值（模数相等、代表元 `val` 不变）。 -/
theorem stdAddChar_ringEquivCongr {m n : ℕ} [NeZero m] [NeZero n]
    (h : m = n) (t : ZMod m) :
    ZMod.stdAddChar (ZMod.ringEquivCongr h t) = ZMod.stdAddChar t := by
  subst h
  simp

/-- `redEquivCrt` 保持真实乘积字符：三轴逐轴相等，第三轴 cast
后字符值不变。 -/
theorem productChar_redEquivCrt (a b c : ℕ) [NeZero a] [NeZero b]
    [NeZero c] (x y : Red a b c) :
    productChar (redEquivCrt a b c x) (redEquivCrt a b c y) =
      productChar x y := by
  haveI : NeZero (c ^ 1) := ⟨by simp [NeZero.ne c]⟩
  have h3 : ZMod.stdAddChar
        (ZMod.ringEquivCongr (pow_one c).symm x.2.2 *
          ZMod.ringEquivCongr (pow_one c).symm y.2.2) =
      ZMod.stdAddChar (x.2.2 * y.2.2) := by
    rw [← map_mul, stdAddChar_ringEquivCongr]
  rw [redEquivCrt_apply, redEquivCrt_apply]
  unfold productChar
  rw [h3]

/-- 谱对沿 `redEquivCrt` 搬运（双岸同搬，字符逐项相等）。 -/
theorem isSpectralPair_redEquivCrt {a b c : ℕ} [NeZero a] [NeZero b]
    [NeZero c] {X' Y' : Finset (Red a b c)}
    (hs : IsSpectralPair X' Y') :
    IsSpectralPair (X'.image (redEquivCrt a b c))
      (Y'.image (redEquivCrt a b c)) :=
  hs.image _ _ (redEquivCrt a b c).injective.injOn
    (redEquivCrt a b c).injective.injOn
    (fun x _ y _ => productChar_redEquivCrt a b c x y)

/-! ## 4. 主桥接：小包顶层定理 ⇒ `SmallPackV2Ordinary` -/

/-- 单岸桥接：`Red a b c` 中非空真谱对的第一岸普通铺砌。
链：`redEquivCrt` → CRT 拉回（点 `crtPhi₃⁻¹`、频率
`crtPsi₃⁻¹`，字符恒等式保证谱对）→ 模数 cast
`a²*b²*c^1 = a²*b²*c` → 小包 `Spectral` → 小包顶层定理
（谱 ⇒ 铺砌方向）→ `TilesG` 沿等价搬回。 -/
theorem tilesG_fst_of_isSpectralPair {a b c : ℕ} [NeZero a]
    [NeZero b] [NeZero c] (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    {X' Y' : Finset (Red a b c)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y') : TilesG X' := by
  classical
  -- 两两互素（素数互异 ⇒ 素数幂互素，含 2 任意序位）
  have hcop_ab : Nat.Coprime a b := (Nat.coprime_primes ha hb).mpr hab
  have hcop_ac : Nat.Coprime a c :=
    (Nat.coprime_primes ha hc).mpr (fun e => hca e.symm)
  have hcop_bc : Nat.Coprime b c :=
    (Nat.coprime_primes hb hc).mpr (fun e => hcb e.symm)
  have hpq : Nat.Coprime (a ^ 2) (b ^ 2) :=
    (hcop_ab.pow_left 2).pow_right 2
  have hpr : Nat.Coprime (a ^ 2) (c ^ 1) := by
    rw [pow_one]; exact hcop_ac.pow_left 2
  have hqr : Nat.Coprime (b ^ 2) (c ^ 1) := by
    rw [pow_one]; exact hcop_bc.pow_left 2
  -- CRT 拉回的字面循环群谱对（模数 a²*b²*c^1）
  set A₁ := X'.image ((CRTBridge.crtPhi₃ hpq hpr hqr).symm ∘
    redEquivCrt a b c) with hA₁
  set B₁ := Y'.image ((CRTBridge.crtPsi₃ hpq hpr hqr).symm ∘
    redEquivCrt a b c) with hB₁
  have hA₁img : A₁.image (CRTBridge.crtPhi₃ hpq hpr hqr) =
      X'.image (redEquivCrt a b c) := by
    rw [hA₁, Finset.image_image]
    apply Finset.image_congr
    intro x _
    simp [Function.comp_apply]
  have hB₁img : B₁.image (CRTBridge.crtPsi₃ hpq hpr hqr) =
      Y'.image (redEquivCrt a b c) := by
    rw [hB₁, Finset.image_image]
    apply Finset.image_congr
    intro x _
    simp [Function.comp_apply]
  have hcyc₁ : CRTBridge.IsCyclicSpectralPair A₁ B₁ := by
    rw [CRTBridge.isCyclicSpectralPair_crt₃_iff hpq hpr hqr,
      hA₁img, hB₁img]
    exact isSpectralPair_redEquivCrt hs
  -- 模数 cast 到小包的字面模数 a²*b²*c
  set eN : ZMod (a ^ 2 * b ^ 2 * c ^ 1) ≃+* ZMod (a ^ 2 * b ^ 2 * c) :=
    ZMod.ringEquivCongr (by rw [pow_one]) with heN
  have hAne : (A₁.image eN).Nonempty :=
    (hX'.image _).image _
  have hcyc : CRTBridge.IsCyclicSpectralPair (A₁.image eN)
      (B₁.image eN) := by
    refine hcyc₁.image eN eN eN.injective.injOn
      eN.injective.injOn (fun x _ y _ => ?_)
    show ZMod.stdAddChar (eN x * eN y) = ZMod.stdAddChar (x * y)
    rw [← map_mul, heN, stdAddChar_ringEquivCongr]
  -- 小包顶层定理（无未证参数）：谱 ⇒ 铺砌
  have hspec : FugledeP2Q2R.Spectral (a ^ 2 * b ^ 2 * c)
      (A₁.image eN) :=
    spectral_of_isCyclicSpectralPair hcyc
  have htiles : FugledeP2Q2R.Tiles (a ^ 2 * b ^ 2 * c)
      (A₁.image eN) :=
    (FugledeP2Q2R.fuglede_p2q2r a b c ha hb hc hab
      (fun e => hca e.symm) (fun e => hcb e.symm) _ hAne).mp hspec
  -- 铺砌沿等价搬回 Red a b c
  have hG₁ : TilesG A₁ :=
    (tilesG_image_addEquiv (X := A₁) eN.toAddEquiv).mp
      (tilesG_of_fugledeTiles htiles)
  have hGimg : TilesG (X'.image (redEquivCrt a b c)) := by
    rw [← hA₁img]
    exact (tilesG_image_addEquiv (X := A₁)
      (CRTBridge.crtPhi₃ hpq hpr hqr)).mpr hG₁
  exact (tilesG_image_addEquiv (X := X')
    (redEquivCrt a b c)).mp hGimg

/-- **小包 v2 普通端点已证**：`SquareBatch12B.SmallPackV2Ordinary`
无条件成立（`a b c` 两两不同素数全序位、含 2 所有放置，
非空真谱对双岸普通铺砌；第二岸经谱对对称性同法）。由此
batch12B 中一切以 `SmallPackV2Ordinary` 为输入的短路结论
只剩 `CommonSpectrumComplement`（FKMS）一个外部输入。 -/
theorem smallPackV2Ordinary_proved : SmallPackV2Ordinary := by
  intro a b c _ _ _ ha hb hc hab hca hcb X' Y' hX' hs
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  exact ⟨tilesG_fst_of_isSpectralPair ha hb hc hab hca hcb hX' hs,
    tilesG_fst_of_isSpectralPair ha hb hc hab hca hcb hY' hs.symm⟩

/-! ## 5. 含 2 真调用例（非空、真经桥接入口） -/

/-- 单点集与自身成真谱对（基数相等、正交真空），用作非空
真实调用的输入；结论经完整桥接（含小包顶层定理）得到，
非 `decide` 绕过。 -/
theorem isSpectralPair_singleton_zero {a b c : ℕ} [NeZero a]
    [NeZero b] [NeZero c] :
    IsSpectralPair ({0} : Finset (Red a b c)) {0} := by
  refine ⟨rfl, fun y hy z hz hne => ?_⟩
  simp only [Finset.mem_singleton] at hy hz
  exact absurd (hy.trans hz.symm) hne

/-- 例一（2 在一次轴，`(a,b,c)=(3,5,2)`，`Red 3 5 2 =
ZMod 9 × ZMod 25 × ZMod 2`）：非空单点谱对双岸普通铺砌，
真经 `smallPackV2Ordinary_proved`。 -/
theorem example_smallpack_352 :
    TilesG ({0} : Finset (Red 3 5 2)) ∧
      TilesG ({0} : Finset (Red 3 5 2)) :=
  smallPackV2Ordinary_proved (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) {0} {0}
    (by simp) isSpectralPair_singleton_zero

/-- 例二（2 在平方轴，`(a,b,c)=(2,3,5)`，`Red 2 3 5 =
ZMod 4 × ZMod 9 × ZMod 5`）：非空单点谱对双岸普通铺砌，
真经 `smallPackV2Ordinary_proved`。 -/
theorem example_smallpack_235 :
    TilesG ({0} : Finset (Red 2 3 5)) ∧
      TilesG ({0} : Finset (Red 2 3 5)) :=
  smallPackV2Ordinary_proved (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) {0} {0}
    (by simp) isSpectralPair_singleton_zero

/-- 例三（2 在第二平方轴，`(a,b,c)=(3,2,5)`）：全序位覆盖的
第三个含 2 放置，同样真经桥接入口。 -/
theorem example_smallpack_325 :
    TilesG ({0} : Finset (Red 3 2 5)) ∧
      TilesG ({0} : Finset (Red 3 2 5)) :=
  smallPackV2Ordinary_proved (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) {0} {0}
    (by simp) isSpectralPair_singleton_zero

/-! ## 验收：签名与公理 -/

#check @FugledeP2Q2R.fuglede_p2q2r
#check @character_eq_stdAddChar
#check @spectral_of_isCyclicSpectralPair
#check @tilesG_of_fugledeTiles
#check @tilesG_fst_of_isSpectralPair
#check @smallPackV2Ordinary_proved
#check @example_smallpack_352
#check @example_smallpack_235
#check @example_smallpack_325

#print axioms FugledeP2Q2R.fuglede_p2q2r
#print axioms smallPackV2Ordinary_proved
#print axioms example_smallpack_352
#print axioms example_smallpack_235
#print axioms example_smallpack_325

end PaqBRC.SquareBatch13A
