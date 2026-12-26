module

public import PaqBRC.SquareBatch53C
public import PaqBRC.SquareBatch13A
public import PaqBRC.SquareBatch13B
public import PaqBRC.UyarCyclic.TheoremsAB

@[expose] public section

/-!
# 三平方 batch54 项 54M3：FKMS 受限共补集的真实范围 + Reverse 缺口隔离

派单：batch54（对方 commit `ce8a6d2`，基线 batch53 `11a6ea5`）54M3。
与 54M1（S3）/54M2（219/220/221）不重叠。

## 结论先行（诚实登记）

**两族本体仍未无条件闭合**：`Odd23ResidualSupply52` /
`BinaryCloseResidualSupply52` 仍未证，三平方顶层正反均条件，
不标过 Lean。本文件真证的是派单修补后的真实范围内的可核闭包：

1. **过强 Prop 的形式化反例**（§1）：53C 的
   `CertificateSupplyOdd23` / `CertificateSupplyBinaryClose`
   字面「所有非空 `S`」为假——`Red 2 3 5`（阶 180）与
   `Red 3 5 2`（阶 450）中任取 7 点，`7 ∤ 180`、`7 ∤ 450`，
   基数条件 `|S|·|C'| = |G|` 不可能，故无打包证书。
   两 Prop 不是最小剩余，不得再当供给目标。
2. **Uyar pinned `theoremB_common_complement` 的准确消费桥**
   （§2）：外部源 Ali Uyar
   `github.com/aliuyar1234/fuglede-cyclic-pnm-lean4`
   commit `f37d1a414b28823c9a151c5403edd9ced82377ba`，
   Apache-2.0（LICENSE 随附于 `PaqBRC/UyarCyclic/`），
   Lean/Mathlib v4.35.0 与本工程一致；依赖闭包已 vendored
   （13B 登记，仅改 import 前缀），本文件 import
   `PaqBRC.UyarCyclic.TheoremsAB` 并真实调用
   `FugledeCyclic.theoremB_common_complement`——是实编消费，
   不是网页读过冒充。注意 pinned `Solution.lean` 的
   `Results.theoremB_common_complement` 参数序为
   `(hp) (hst) (hm) (hlt)`，vendored 本体为
   `(hp) (hm) (hst) (hlt)`，本桥按 vendored 签名消费。
   桥接要点（派单要求）：互换一对真谱伙伴后，点侧用
   `phiRed`、频率侧用单位缩放的 `psiRed`（双对偶 CRT
   映射不同，不默认为同一映射），因子分解
   `ℓ^n·s·w = u²v²t` 经 `ZMod.ringEquivCongr` 识别，
   补集 `commonComplementB ℓ n s w B` 只依赖固定岸的
   频率侧像 `B`，故同一补集服务一切真伙伴——保留真实
   跨层比较，不要求补集差避开全部 `Ŝ` 零点。
3. **估值分流的非残余基数全部核销**（§4/§5）：
   * Odd23（`Red 2 3 p` / `Red 3 2 p`，`p` 异于 2,3 的
     素数）：固定岸非空且有真伙伴时（小包 v2 普通端点给
     固定岸铺砌 ⇒ `|S| ∣ 36p`），`|S| ∉ {3, 6, 3p, 6p}`
     的一切基数都有同一共用补集。分流与派单一致：
     `ν₃(|S|) ∈ {0,2}` 时变化素数取 2（`9,p` 按基数入
     used/unused 互素部分）；`ν₃ = 1` 且 `ν₂ = 2` 时变化
     素数取 3、`4` included。残余基数恰 `3, 6, 3p, 6p`。
   * BinaryClose（`Red q r 2`，`q r` 不同奇素数、
     `max(q,r) ≤ 2·min(q,r)`）：同理 `|S| ∣ 2q²r²` 时
     `|S| ∉ {qr, 2qr}` 的一切基数核销；一奇素数估值
     `0/2` 时另一奇素数 varying、2 按 used/unused
     （2-part `≤ 2 <` 奇 varying 素数）。残余恰 `qr, 2qr`。
   残余基数本体未证（见文末清单），不冒充全残支。
4. **`p = 5` primitive aperiodic 重例的真实局部接口**（§6）：
   `C₄×C₉×C₅` 中源 `points (b(z,t), f(z)+3t, z)`，
   `f = (0,1,2,2,2)`，`b = 1 ↔ z ≥ 2 ∧ t = z-2`
   （`|S| = 15 = 3p`，恰残余基数）。真证：与 mate
   `{0}×{0,1,2}×C₅` 成真谱对；同一补集
   `C₄×{0,3,6}×{0}` 铺砌该 mate；且该补集**不是**
   打包证书（`Ŝ(2,3,0) = 0` 而 `(2,3,0)` 是补集两元之差）
   ——证书充分非必要在此例字面成立，unrealized zero
   不是真实伙伴差。不声称全部 `3p` 危险族已解决，
   也不声称该补集已证铺砌一切伙伴。
5. **Reverse 隔离**（§7 登记）：`SquareCyclicT2Spec52`
   （全三平方 `p²q²r²`、层级 `≤ 2`、仅 A 侧）本体仍未证；
   53A 折叠 `(2,1,2)` 的 `switchPeriodSmall11_proved53A`
   是不同命题，不得冒充三平方反向本体。外部
   Prajapati `actual_cyclic_tiling_T2` 的许可（formal 源码
   无授权）/版本（Lean 4.23 vs 本工程 4.35）/未重放三阻碍
   不变（`coordination/BATCH51_REVERSE_AUDIT.md`）；
   Hu–Li et al. arXiv:2609.14026v2 Theorem 1.1 为纸面
   整数 tile iff CM，无经核 Lean 可消费。本文件不复制
   任何外部源码、不假设全文 Prop。

Terra 消费：无新增（未消费 Terra 内核包模块）。
未公开；未改既有定义/命题；未加实质假设（§4/§5 的
基数整除由真伙伴 + 已证小包导出，非外加假设）。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch54C

open Finset
open PaqBRC.SquareMissing

/-! ## §1 过强证书供给 Prop 的形式化反例 -/

/-- `Red 2 3 5`（阶 `4·9·5 = 180`）中 7 个点：
第二坐标 `n ∈ {0,…,6}` 互不相同。 -/
def sevenOdd23 : Finset (Red 2 3 5) :=
  (Finset.range 7).image
    (fun n : ℕ => ((n : ZMod (2 ^ 2)), (n : ZMod (3 ^ 2)), (0 : ZMod 5)))

theorem card_sevenOdd23 : sevenOdd23.card = 7 := by
  have hinj : Set.InjOn
      (fun n : ℕ => ((n : ZMod (2 ^ 2)), (n : ZMod (3 ^ 2)),
        (0 : ZMod 5))) ↑(Finset.range 7) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have h2 : (a : ZMod (3 ^ 2)) = (b : ZMod (3 ^ 2)) :=
      congrArg (fun x : Red 2 3 5 => x.2.1) hab
    rw [show (3 : ℕ) ^ 2 = 9 from rfl, ZMod.natCast_eq_natCast_iff] at h2
    exact Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)
  rw [sevenOdd23, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- 7 点岸无打包证书：基数条件 `7·|C'| = 180` 不可能。 -/
theorem not_hasPackingCertificate_sevenOdd23 :
    ¬ SquareBatch53C.HasPackingCertificate53 sevenOdd23 := by
  rintro ⟨C', hcard, -⟩
  rw [card_sevenOdd23] at hcard
  have hG : Nat.card (Red 2 3 5) = 180 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  rw [hG] at hcard
  omega

/-- **`CertificateSupplyOdd23` 为假**（字面「所有非空 `S`」
过强）：`p = 5`、7 点岸即反例。不得再把它当最小剩余。 -/
theorem not_certificateSupplyOdd23 :
    ¬ SquareBatch53C.CertificateSupplyOdd23 := by
  intro h
  obtain ⟨h23, -⟩ := h (p := 5) (by norm_num) (by norm_num) (by norm_num)
  exact not_hasPackingCertificate_sevenOdd23
    (h23 sevenOdd23 (by
      rw [← Finset.card_pos, card_sevenOdd23]; norm_num))

/-- `Red 3 5 2`（阶 `9·25·2 = 450`）中 7 个点。 -/
def sevenBinary : Finset (Red 3 5 2) :=
  (Finset.range 7).image
    (fun n : ℕ => ((n : ZMod (3 ^ 2)), (n : ZMod (5 ^ 2)), (0 : ZMod 2)))

theorem card_sevenBinary : sevenBinary.card = 7 := by
  have hinj : Set.InjOn
      (fun n : ℕ => ((n : ZMod (3 ^ 2)), (n : ZMod (5 ^ 2)),
        (0 : ZMod 2))) ↑(Finset.range 7) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have h2 : (a : ZMod (5 ^ 2)) = (b : ZMod (5 ^ 2)) :=
      congrArg (fun x : Red 3 5 2 => x.2.1) hab
    rw [show (5 : ℕ) ^ 2 = 25 from rfl, ZMod.natCast_eq_natCast_iff] at h2
    exact Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)
  rw [sevenBinary, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- 7 点岸无打包证书：`7·|C'| = 450` 不可能。 -/
theorem not_hasPackingCertificate_sevenBinary :
    ¬ SquareBatch53C.HasPackingCertificate53 sevenBinary := by
  rintro ⟨C', hcard, -⟩
  rw [card_sevenBinary] at hcard
  have hG : Nat.card (Red 3 5 2) = 450 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  rw [hG] at hcard
  omega

/-- **`CertificateSupplyBinaryClose` 为假**：`(q,r) = (3,5)`
（`max = 5 ≤ 2·3`）、7 点岸即反例。 -/
theorem not_certificateSupplyBinaryClose :
    ¬ SquareBatch53C.CertificateSupplyBinaryClose := by
  intro h
  exact not_hasPackingCertificate_sevenBinary
    (h (q := 3) (r := 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) sevenBinary (by
        rw [← Finset.card_pos, card_sevenBinary]; norm_num))

/-! ## §2 Uyar `theoremB_common_complement` 的 Red 消费桥 -/

/-- `stdAddChar` 在阶数识别 `ringEquivCongr` 下不变
（`val` 保持、阶数相等）。 -/
theorem stdAddChar_ringEquivCongr {m n : ℕ} [NeZero m] [NeZero n]
    (h : m = n) (a : ZMod m) :
    ZMod.stdAddChar (ZMod.ringEquivCongr h a) = ZMod.stdAddChar a := by
  have hcast : ((a.val : ℤ) : ZMod n) = ZMod.ringEquivCongr h a := by
    apply ZMod.val_injective
    rw [ZMod.ringEquivCongr_val]
    simp only [Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (h ▸ ZMod.val_lt a)
  have hself : ((a.val : ℤ) : ZMod m) = a := by
    apply ZMod.val_injective
    simp only [Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (ZMod.val_lt a)
  have e1 := congrArg ZMod.stdAddChar hcast
  have e2 := congrArg ZMod.stdAddChar hself
  rw [ZMod.stdAddChar_coe] at e1 e2
  rw [← e1, ← e2]
  have hn : ((n : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast h.symm
  rw [hn]

/-- **theoremB 消费桥（原固定铺砌岸、同一补集、真实伙伴族）**：
`Red u v t` 中固定岸 `S` 非空、`|S| = ℓ^vv·s`，因子分解
`ℓ^n·s·w = u²v²t` 满足 Uyar B 的互素与
`2^padicValNat 2 w < ℓ` 条件时，存在只依赖 `S` 的同一补集
铺砌一切与 `S` 成真谱对的伙伴。点侧 `phiRed`、频率侧
`psiRed`（双对偶映射不同）；互换伙伴后消费
`theoremB_common_complement`，补集只依赖固定岸频率像。 -/
theorem exists_common_of_theoremB_red {u v t ℓ n s w vv : ℕ}
    [NeZero u] [NeZero v] [NeZero t]
    (hcop1 : (u ^ 2).Coprime (v ^ 2))
    (hcop2 : (u ^ 2 * v ^ 2).Coprime t)
    (hℓ : ℓ.Prime) (hm : ℓ.Coprime (s * w)) (hst : s.Coprime w)
    (hlt : 2 ^ padicValNat 2 w < ℓ)
    (hN : ℓ ^ n * s * w = u ^ 2 * v ^ 2 * t)
    {S : Finset (Red u v t)} (hS : S.Nonempty)
    (hcard : S.card = ℓ ^ vv * s) :
    ∃ C' : Set (Red u v t),
      ∀ Y : Finset (Red u v t), IsSpectralPair S Y → TilesWith Y C' := by
  classical
  haveI : NeZero (ℓ ^ n * s * w) := by
    rw [hN]
    exact ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (NeZero.ne u))
      (pow_ne_zero 2 (NeZero.ne v))) (NeZero.ne t)⟩
  -- 点侧 / 频率侧双对偶 CRT 映射（阶数先经 ringEquivCongr 识别）
  set phi' : ZMod (ℓ ^ n * s * w) ≃+ Red u v t :=
    (ZMod.ringEquivCongr hN).toAddEquiv.trans
      (SquareBatch13B.phiRed hcop1 hcop2) with hphi'
  set psi' : ZMod (ℓ ^ n * s * w) ≃+ Red u v t :=
    (ZMod.ringEquivCongr hN).toAddEquiv.trans
      (SquareBatch13B.psiRed hcop1 hcop2) with hpsi'
  have hchar : ∀ x y : ZMod (ℓ ^ n * s * w),
      productChar (phi' x) (psi' y) = ZMod.stdAddChar (x * y) := by
    intro x y
    have h1 := SquareBatch13B.productChar_phiRed_psiRed hcop1 hcop2
      (ZMod.ringEquivCongr hN x) (ZMod.ringEquivCongr hN y)
    rw [← map_mul] at h1
    rw [show phi' x = SquareBatch13B.phiRed hcop1 hcop2
          (ZMod.ringEquivCongr hN x) from rfl,
      show psi' y = SquareBatch13B.psiRed hcop1 hcop2
          (ZMod.ringEquivCongr hN y) from rfl, h1,
      stdAddChar_ringEquivCongr hN (x * y)]
  -- 补集只依赖固定岸的频率侧像 B
  refine ⟨↑((FugledeCyclic.commonComplementB ℓ n s w
    (S.image psi'.symm)).image phi'), fun Y hs => ?_⟩
  have hY : Y.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hS
  set A := Y.image phi'.symm with hA
  set B := S.image psi'.symm with hB
  have hpair : CRTBridge.IsCyclicSpectralPair A B := by
    have hiff := CRTBridge.isSpectralTable_image_equiv_iff
      phi'.toEquiv psi'.toEquiv hchar (X := A) (Y := B)
    exact hiff.mpr (by
      simpa [hA, hB, Finset.image_image] using hs.symm)
  have hk : A.card = ℓ ^ vv * s := by
    rw [hA, Finset.card_image_of_injective _ phi'.symm.injective,
      ← hs.card_eq, hcard]
  have hU := FugledeCyclic.theoremB_common_complement hℓ hm hst hlt hk
    (SquareBatch13B.uyarPair_of_cyclicPair (hY.image _) hpair)
  have htiles := SquareBatch13B.tilesWith_image_addEquiv_of_uyar phi' hU
  rwa [show A.image phi' = Y from by simp [hA, Finset.image_image]] at htiles

/-- 桥的 `s·w = M` 形：互素条件在 `M` 上核对一次，
各估值分支共用（Odd23 的 `M = 9p` / `4p`，BinaryClose 的
`M = 2q²` / `2r²`）。 -/
theorem exists_common_of_theoremB_red_mul {u v t ℓ n s w vv M : ℕ}
    [NeZero u] [NeZero v] [NeZero t]
    (hcop1 : (u ^ 2).Coprime (v ^ 2))
    (hcop2 : (u ^ 2 * v ^ 2).Coprime t)
    (hℓ : ℓ.Prime) (hmM : ℓ.Coprime M) (hsw : s * w = M)
    (hst : s.Coprime w)
    (hlt : 2 ^ padicValNat 2 w < ℓ)
    (hN : ℓ ^ n * M = u ^ 2 * v ^ 2 * t)
    {S : Finset (Red u v t)} (hS : S.Nonempty)
    (hcard : S.card = ℓ ^ vv * s) :
    ∃ C' : Set (Red u v t),
      ∀ Y : Finset (Red u v t), IsSpectralPair S Y → TilesWith Y C' :=
  exists_common_of_theoremB_red hcop1 hcop2 hℓ (hsw ▸ hmM) hst hlt
    (by calc ℓ ^ n * s * w = ℓ ^ n * (s * w) := by ring
      _ = ℓ ^ n * M := by rw [hsw]
      _ = u ^ 2 * v ^ 2 * t := hN) hS hcard

/-! ## §3 真伙伴 ⇒ 基数整除群阶；三素数因子枚举 -/

/-- 铺砌 ⇒ 基数整除群阶（唯一表示给双射 `S × T ≃ G`）。 -/
theorem card_dvd_natCard_of_tilesWith {G : Type*} [AddCommGroup G]
    [Finite G] {S : Finset G} {T : Set G} (h : TilesWith S T) :
    S.card ∣ Nat.card G := by
  have hbij : Function.Bijective
      (fun a : S × T => a.1.val + a.2.val) := by
    constructor
    · intro a b hab
      exact (h (a.1.val + a.2.val)).unique (y₁ := a) (y₂ := b) rfl hab.symm
    · intro z
      obtain ⟨a, ha, -⟩ := h z
      exact ⟨a, ha⟩
  have hcard := Nat.card_congr (Equiv.ofBijective _ hbij)
  rw [Nat.card_prod] at hcard
  have hS : Nat.card S = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hS] at hcard
  exact ⟨Nat.card T, hcard.symm⟩

theorem card_dvd_natCard_of_tilesG {G : Type*} [AddCommGroup G]
    [Finite G] {S : Finset G} (h : TilesG S) :
    S.card ∣ Nat.card G := by
  obtain ⟨T, hT⟩ := h
  exact card_dvd_natCard_of_tilesWith hT

/-- 三个不同素数的幂乘积的因子枚举：`c ∣ x^A·y^B·z^C`
⇒ `c = x^a·y^b·z^e`，指数逐项不超。 -/
theorem exists_pow_mul_pow_mul_pow_of_dvd {c x y z A B C : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc : c ≠ 0) (hdvd : c ∣ x ^ A * y ^ B * z ^ C) :
    ∃ a b e, a ≤ A ∧ b ≤ B ∧ e ≤ C ∧ c = x ^ a * y ^ b * z ^ e := by
  have hRHS : x ^ A * y ^ B * z ^ C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero A hx.ne_zero)
      (pow_ne_zero B hy.ne_zero)) (pow_ne_zero C hz.ne_zero)
  have hle : c.factorization ≤ (x ^ A * y ^ B * z ^ C).factorization :=
    (Nat.factorization_le_iff_dvd hc hRHS).mpr hdvd
  -- RHS 在 x/y/z 处的 factorization 值
  have hfact : ∀ q : ℕ, (x ^ A * y ^ B * z ^ C).factorization q =
      (if q = x then A else 0) + (if q = y then B else 0) +
        (if q = z then C else 0) := by
    intro q
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero A hx.ne_zero)
        (pow_ne_zero B hy.ne_zero)) (pow_ne_zero C hz.ne_zero),
      Nat.factorization_mul (pow_ne_zero A hx.ne_zero)
        (pow_ne_zero B hy.ne_zero),
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
      Nat.Prime.factorization hx, Nat.Prime.factorization hy,
      Nat.Prime.factorization hz]
    simp [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
      eq_comm]
  have hbound : ∀ q : ℕ, c.factorization q ≤
      (if q = x then A else 0) + (if q = y then B else 0) +
        (if q = z then C else 0) := by
    intro q
    rw [← hfact q]
    exact hle q
  have hsupp : c.factorization.support ⊆ {x, y, z} := by
    intro q hq
    rw [Finsupp.mem_support_iff] at hq
    by_contra hqxyz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqxyz
    have := hbound q
    simp [hqxyz.1, hqxyz.2.1, hqxyz.2.2] at this
    exact hq this
  refine ⟨c.factorization x, c.factorization y, c.factorization z,
    ?_, ?_, ?_, ?_⟩
  · have := hbound x
    simpa [hxy, hxz] using this
  · have := hbound y
    simpa [Ne.symm hxy, hyz] using this
  · have := hbound z
    simpa [Ne.symm hxz, Ne.symm hyz] using this
  · have hprod := Nat.prod_factorization_pow_eq_self hc
    rw [c.factorization.prod_of_support_subset hsupp (fun q e => q ^ e)
      (fun q _ => pow_zero q)] at hprod
    calc c = ∏ q ∈ {x, y, z}, q ^ c.factorization q := hprod.symm
      _ = x ^ c.factorization x * y ^ c.factorization y *
            z ^ c.factorization z := by
          simp [Finset.prod_insert, Finset.prod_singleton, hxy, hxz, hyz,
            mul_assoc]

/-! ## §4 Odd23：残余基数 `3, 6, 3p, 6p` 之外全部核销 -/

theorem not_two_dvd_of_prime_ne_two {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : ¬ 2 ∣ p := by
  intro hd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm

theorem two_pow_padicValNat_lt_three_of_not_four_dvd {w : ℕ}
    (h : ¬ 4 ∣ w) : 2 ^ padicValNat 2 w < 3 := by
  by_contra hge
  push_neg at hge
  have h2 : 2 ≤ padicValNat 2 w := by
    by_contra hlt
    push_neg at hlt
    interval_cases h' : padicValNat 2 w <;> norm_num at hge
  exact h (dvd_trans (pow_dvd_pow 2 h2) pow_padicValNat_dvd)

theorem two_pow_padicValNat_eq_one_of_not_two_dvd {w : ℕ}
    (h : ¬ 2 ∣ w) : 2 ^ padicValNat 2 w = 1 := by
  rw [padicValNat.eq_zero_of_not_dvd h, pow_zero]

/-- **Odd23 非残余基数核销**（`Red 2 3 p`）：固定岸非空、
`|S| ∣ 36p`（真伙伴时由小包导出，见下条）、
`|S| ∉ {3, 6, 3p, 6p}` ⇒ 同一共用补集服务一切真伙伴。
分流：`ν₃ ∈ {0,2}` 变化素数 2；`ν₃ = 1, ν₂ = 2` 变化素数 3。 -/
theorem exists_common_odd23_of_card_not_residual {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (hdvd : S.card ∣ 36 * p)
    (hres : S.card ≠ 3 ∧ S.card ≠ 6 ∧ S.card ≠ 3 * p ∧
      S.card ≠ 6 * p) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y → TilesWith Y C' := by
  have h2p : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have h3p : Nat.Coprime 3 p :=
    (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp3)
  have hcop1 : (2 ^ 2).Coprime (3 ^ 2) := by decide
  have hcop2 : (2 ^ 2 * 3 ^ 2).Coprime p :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 h2p)
      (Nat.Coprime.pow_left 2 h3p)
  have hcardpos : 0 < S.card := Finset.card_pos.mpr hS
  obtain ⟨a, b, e, ha, hb, he, hc⟩ :=
    exists_pow_mul_pow_mul_pow_of_dvd Nat.prime_two (by norm_num) hp
      (by norm_num) (Ne.symm hp2) (Ne.symm hp3) hcardpos.ne'
      (by rwa [show (2 : ℕ) ^ 2 * 3 ^ 2 * p ^ 1 = 36 * p from by ring])
  interval_cases b <;> interval_cases e
  · -- b = 0, e = 0：变化素数 2，s = 1, w = 9p
    refine exists_common_of_theoremB_red_mul (ℓ := 2) (n := 2)
      (s := 1) (w := 9 * p) (vv := a) (M := 9 * p) hcop1 hcop2
      Nat.prime_two (Nat.Coprime.mul_right (by decide) h2p) (by ring)
      (Nat.coprime_one_left _) ?_ (by ring) hS ?_
    · rw [two_pow_padicValNat_eq_one_of_not_two_dvd]
      · norm_num
      · intro hd
        rcases (Nat.prime_two.dvd_mul.mp hd) with h | h
        · norm_num at h
        · exact not_two_dvd_of_prime_ne_two hp hp2 h
    · simpa using hc
  · -- b = 0, e = 1：变化素数 2，s = p, w = 9
    refine exists_common_of_theoremB_red_mul (ℓ := 2) (n := 2)
      (s := p) (w := 9) (vv := a) (M := 9 * p) hcop1 hcop2
      Nat.prime_two (Nat.Coprime.mul_right (by decide) h2p) (by ring)
      (Nat.Coprime.pow_right 2 h3p.symm) ?_ (by ring) hS ?_
    · rw [two_pow_padicValNat_eq_one_of_not_two_dvd (by decide)]
      norm_num
    · rw [hc]; ring
  · -- b = 1, e = 0：残余或变化素数 3
    interval_cases a
    · exact absurd (by simpa using hc) hres.1
    · exact absurd (by simpa using hc) hres.2.1
    · refine exists_common_of_theoremB_red_mul (ℓ := 3) (n := 2)
        (s := 4) (w := p) (vv := 1) (M := 4 * p) hcop1 hcop2
        (by norm_num) (Nat.Coprime.mul_right (by decide) h3p) (by ring)
        (Nat.Coprime.pow_left 2 h2p) ?_ (by ring) hS ?_
      · rw [two_pow_padicValNat_eq_one_of_not_two_dvd
          (not_two_dvd_of_prime_ne_two hp hp2)]
        norm_num
      · rw [hc]; norm_num
  · -- b = 1, e = 1：残余或变化素数 3
    interval_cases a
    · exact absurd (by simpa using hc) hres.2.2.1
    · exact absurd (by rw [hc]; ring) hres.2.2.2
    · refine exists_common_of_theoremB_red_mul (ℓ := 3) (n := 2)
        (s := 4 * p) (w := 1) (vv := 1) (M := 4 * p) hcop1 hcop2
        (by norm_num) (Nat.Coprime.mul_right (by decide) h3p) (by ring)
        (Nat.coprime_one_right _) ?_ (by ring) hS ?_
      · rw [two_pow_padicValNat_eq_one_of_not_two_dvd (by decide)]
        norm_num
      · rw [hc]; ring
  · -- b = 2, e = 0：变化素数 2，s = 9, w = p
    refine exists_common_of_theoremB_red_mul (ℓ := 2) (n := 2)
      (s := 9) (w := p) (vv := a) (M := 9 * p) hcop1 hcop2
      Nat.prime_two (Nat.Coprime.mul_right (by decide) h2p) (by ring)
      (Nat.Coprime.pow_left 2 h3p) ?_ (by ring) hS ?_
    · rw [two_pow_padicValNat_eq_one_of_not_two_dvd
        (not_two_dvd_of_prime_ne_two hp hp2)]
      norm_num
    · rw [hc]; ring
  · -- b = 2, e = 1：变化素数 2，s = 9p, w = 1
    refine exists_common_of_theoremB_red_mul (ℓ := 2) (n := 2)
      (s := 9 * p) (w := 1) (vv := a) (M := 9 * p) hcop1 hcop2
      Nat.prime_two (Nat.Coprime.mul_right (by decide) h2p) (by ring)
      (Nat.coprime_one_right _) ?_ (by ring) hS ?_
    · rw [two_pow_padicValNat_eq_one_of_not_two_dvd (by decide)]
      norm_num
    · rw [hc]; ring

/-- Odd23（`Red 2 3 p`）无整除假设版：无真伙伴时真空，
有真伙伴时小包 v2 普通端点给固定岸铺砌 ⇒ `|S| ∣ 36p`。
故残余恰基数 `3, 6, 3p, 6p` 的固定岸。 -/
theorem exists_common_odd23_of_card_not_residual' {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (hres : S.card ≠ 3 ∧ S.card ≠ 6 ∧ S.card ≠ 3 * p ∧
      S.card ≠ 6 * p) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y → TilesWith Y C' := by
  by_cases hex : ∃ Y : Finset (Red 2 3 p), IsSpectralPair S Y
  · obtain ⟨Y, hs⟩ := hex
    have htiles := (SquareBatch13A.smallPackV2Ordinary_proved
      Nat.prime_two (by norm_num) hp (by norm_num) hp2 hp3 S Y hS hs).1
    have hdvd : S.card ∣ 36 * p := by
      have h := card_dvd_natCard_of_tilesG htiles
      rwa [show Nat.card (Red 2 3 p) = 36 * p from by
        simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
        ring] at h
    exact exists_common_odd23_of_card_not_residual hp hp2 hp3 hS hdvd hres
  · exact ⟨∅, fun Y hs => absurd ⟨Y, hs⟩ hex⟩

/-- Odd23 另一轴序 `Red 3 2 p`：经前两轴交换搬运。 -/
theorem exists_common_odd32_of_card_not_residual' {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 3 2 p)} (hS : S.Nonempty)
    (hres : S.card ≠ 3 ∧ S.card ≠ 6 ∧ S.card ≠ 3 * p ∧
      S.card ≠ 6 * p) :
    ∃ C' : Set (Red 3 2 p),
      ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y → TilesWith Y C' := by
  apply SquareBatch13B.exists_common_complement_swap12
  have hcard : (S.image SquareBatch13B.swap12).card = S.card :=
    Finset.card_image_of_injective _ (fun x y h => by
      have := congrArg SquareBatch13B.swap12 h
      rwa [SquareBatch13B.swap12_swap12, SquareBatch13B.swap12_swap12]
        at this)
  exact exists_common_odd23_of_card_not_residual' hp hp2 hp3
    (hS.image _) (by rwa [hcard])

/-! ## §5 BinaryClose：残余基数 `qr, 2qr` 之外全部核销 -/

/-- used/unused 分拆的乘积：`(2^a·q^b)·(2^(1-a)·q^(2-b)) = 2q²`。 -/
theorem two_pow_mul_prime_pow_mul {a b q : ℕ} (ha : a ≤ 1)
    (hb : b ≤ 2) :
    (2 ^ a * q ^ b) * (2 ^ (1 - a) * q ^ (2 - b)) = 2 * q ^ 2 := by
  calc (2 ^ a * q ^ b) * (2 ^ (1 - a) * q ^ (2 - b))
      = (2 ^ a * 2 ^ (1 - a)) * (q ^ b * q ^ (2 - b)) := by ring
    _ = 2 * q ^ 2 := by
        rw [← pow_add, ← pow_add, Nat.add_sub_cancel' ha,
          Nat.add_sub_cancel' hb, pow_one]

/-- used/unused 互素：`b ∈ {0,2}` 时 `2^a·q^b` 与
`2^(1-a)·q^(2-b)` 互素（`q` 奇素数）。 -/
theorem coprime_two_pow_mul_prime_pow {a b q : ℕ} (ha : a ≤ 1)
    (hb : b = 0 ∨ b = 2) (hq : q.Prime) (hq2 : q ≠ 2) :
    Nat.Coprime (2 ^ a * q ^ b) (2 ^ (1 - a) * q ^ (2 - b)) := by
  have h2q : Nat.Coprime 2 q :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  interval_cases a <;> rcases hb with rfl | rfl <;>
    simp only [Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one] <;>
    first
      | exact Nat.coprime_one_left _
      | exact Nat.coprime_one_right _
      | exact Nat.Coprime.pow_left 2 h2q.symm
      | exact Nat.Coprime.pow_right 2 h2q

/-- unused 部分的 2-part `≤ 2`：`¬ 4 ∣ 2^(1-a)·q^(2-b)`。 -/
theorem not_four_dvd_two_pow_mul_prime_pow {a b q : ℕ} (ha : a ≤ 1)
    (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ 4 ∣ 2 ^ (1 - a) * q ^ (2 - b) := by
  have h2q : ¬ 2 ∣ q ^ (2 - b) := by
    intro hd
    by_cases hnb : 2 - b = 0
    · rw [hnb, pow_zero] at hd
      norm_num at hd
    · exact not_two_dvd_of_prime_ne_two hq hq2
        (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd)
  interval_cases a
  · -- w = 2 * q^(2-b)，¬2∣q^(2-b) ⇒ ¬4∣w
    simp only [Nat.reduceSub, pow_one]
    rintro ⟨k, hk⟩
    apply h2q
    exact ⟨k, by omega⟩
  · -- w = q^(2-b)，¬2∣w ⇒ ¬4∣w
    simp only [Nat.reduceSub, pow_zero, one_mul]
    intro hd
    exact h2q (dvd_trans (by norm_num) hd)

/-- **BinaryClose 非残余基数核销**（`Red q r 2`）：固定岸非空、
`|S| ∣ 2q²r²`、`|S| ∉ {qr, 2qr}` ⇒ 同一共用补集。
分流：一奇素数估值 `0/2` 时另一奇素数 varying、2 按
used/unused（2-part `≤ 2 <` 奇 varying 素数）。 -/
theorem exists_common_binaryClose_of_card_not_residual {q r : ℕ}
    [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {S : Finset (Red q r 2)} (hS : S.Nonempty)
    (hdvd : S.card ∣ 2 * q ^ 2 * r ^ 2)
    (hres : S.card ≠ q * r ∧ S.card ≠ 2 * q * r) :
    ∃ C' : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → TilesWith Y C' := by
  have h2q : Nat.Coprime 2 q :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have h2r : Nat.Coprime 2 r :=
    (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
  have hqrc : Nat.Coprime q r :=
    (Nat.coprime_primes hq hr).mpr hqr
  have hcop1 : (q ^ 2).Coprime (r ^ 2) :=
    Nat.Coprime.pow 2 2 hqrc
  have hcop2 : (q ^ 2 * r ^ 2).Coprime 2 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 h2q.symm)
      (Nat.Coprime.pow_left 2 h2r.symm)
  have hcardpos : 0 < S.card := Finset.card_pos.mpr hS
  obtain ⟨a, b, d, ha, hb, hd, hc⟩ :=
    exists_pow_mul_pow_mul_pow_of_dvd Nat.prime_two hq hr
      (Ne.symm hq2) (Ne.symm hr2) hqr hcardpos.ne'
      (by rwa [show (2 : ℕ) ^ 1 * q ^ 2 * r ^ 2 = 2 * q ^ 2 * r ^ 2 from by
        ring])
  -- 变化素数 r 支：ν_q ∈ {0,2}
  have branch_r : b = 0 ∨ b = 2 →
      ∃ C' : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          TilesWith Y C' := by
    intro hb02
    refine exists_common_of_theoremB_red_mul (ℓ := r) (n := 2)
      (s := 2 ^ a * q ^ b) (w := 2 ^ (1 - a) * q ^ (2 - b)) (vv := d)
      (M := 2 * q ^ 2) hcop1 hcop2 hr
      (Nat.Coprime.mul_right h2r.symm (Nat.Coprime.pow_right 2 hqrc.symm))
      (two_pow_mul_prime_pow_mul ha hb)
      (coprime_two_pow_mul_prime_pow ha hb02 hq hq2) ?_ (by ring) hS ?_
    · exact lt_of_lt_of_le
        (two_pow_padicValNat_lt_three_of_not_four_dvd
          (not_four_dvd_two_pow_mul_prime_pow ha hq hq2))
        (by have := hr.two_le; omega)
    · rw [hc]; ring
  -- 变化素数 q 支：ν_r ∈ {0,2}
  have branch_q : d = 0 ∨ d = 2 →
      ∃ C' : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          TilesWith Y C' := by
    intro hd02
    refine exists_common_of_theoremB_red_mul (ℓ := q) (n := 2)
      (s := 2 ^ a * r ^ d) (w := 2 ^ (1 - a) * r ^ (2 - d)) (vv := b)
      (M := 2 * r ^ 2) hcop1 hcop2 hq
      (Nat.Coprime.mul_right h2q.symm (Nat.Coprime.pow_right 2 hqrc))
      (two_pow_mul_prime_pow_mul ha hd)
      (coprime_two_pow_mul_prime_pow ha hd02 hr hr2) ?_ (by ring) hS ?_
    · exact lt_of_lt_of_le
        (two_pow_padicValNat_lt_three_of_not_four_dvd
          (not_four_dvd_two_pow_mul_prime_pow ha hr hr2))
        (by have := hq.two_le; omega)
    · rw [hc]; ring
  interval_cases b <;> interval_cases d
  · exact branch_r (Or.inl rfl)
  · exact branch_r (Or.inl rfl)
  · exact branch_r (Or.inl rfl)
  · exact branch_q (Or.inl rfl)
  · -- b = d = 1：残余基数 qr / 2qr，与 hres 矛盾
    interval_cases a
    · exact absurd (by rw [hc]; ring) hres.1
    · exact absurd (by rw [hc]; ring) hres.2
  · exact branch_q (Or.inr rfl)
  · exact branch_r (Or.inr rfl)
  · exact branch_r (Or.inr rfl)
  · exact branch_r (Or.inr rfl)

/-- BinaryClose 无整除假设版：无真伙伴真空；有真伙伴时
小包给 `|S| ∣ 2q²r²`。残余恰 `qr, 2qr`。注意本定理不需要
`max(q,r) ≤ 2·min(q,r)`——theoremB 分流对一切不同奇素数
`q r` 成立，close 条件只是原供给族的范围。 -/
theorem exists_common_binaryClose_of_card_not_residual' {q r : ℕ}
    [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {S : Finset (Red q r 2)} (hS : S.Nonempty)
    (hres : S.card ≠ q * r ∧ S.card ≠ 2 * q * r) :
    ∃ C' : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → TilesWith Y C' := by
  by_cases hex : ∃ Y : Finset (Red q r 2), IsSpectralPair S Y
  · obtain ⟨Y, hs⟩ := hex
    have htiles := (SquareBatch13A.smallPackV2Ordinary_proved
      hq hr Nat.prime_two hqr (Ne.symm hq2) (Ne.symm hr2) S Y hS hs).1
    have hdvd : S.card ∣ 2 * q ^ 2 * r ^ 2 := by
      have h := card_dvd_natCard_of_tilesG htiles
      rwa [show Nat.card (Red q r 2) = 2 * q ^ 2 * r ^ 2 from by
        simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
        ring] at h
    exact exists_common_binaryClose_of_card_not_residual hq hr hq2 hr2
      hqr hS hdvd hres
  · exact ⟨∅, fun Y hs => absurd ⟨Y, hs⟩ hex⟩

/-! ## §6 `p = 5` 重例真实局部接口（残余基数 `15 = 3p`） -/

/-- 重例的 `f = (0,1,2,2,2)`（按 `z ∈ {0,…,4}`）。 -/
def f54 : ℕ → ℕ := fun z => if z = 0 then 0 else if z = 1 then 1 else 2

/-- 重例的 `b(z,t) = 1 ↔ z ≥ 2 ∧ t = z - 2`。 -/
def b54 : ℕ → ℕ → ℕ :=
  fun z t => if 2 ≤ z ∧ t = z - 2 then 1 else 0

/-- 重例源点 `(b(z,t), f(z)+3t, z) ∈ C₄×C₉×C₅`。 -/
def pt54 (z t : ℕ) : Red 2 3 5 :=
  ((b54 z t : ZMod (2 ^ 2)), ((f54 z + 3 * t : ℕ) : ZMod (3 ^ 2)),
    (z : ZMod 5))

/-- 重例源 `S`（15 点，残余基数 `3p`，`p = 5`）。 -/
def source54 : Finset (Red 2 3 5) :=
  (Finset.range 5 ×ˢ Finset.range 3).image (fun p => pt54 p.1 p.2)

/-- 重例真 mate `{0}×{0,1,2}×C₅`。 -/
def mate54 : Finset (Red 2 3 5) :=
  {0} ×ˢ {0, 1, 2} ×ˢ Finset.univ

/-- 重例共享补集 `C₄×{0,3,6}×{0}`（12 点）。 -/
def comp54 : Finset (Red 2 3 5) :=
  Finset.univ ×ˢ {0, 3, 6} ×ˢ {0}

theorem f54_le (z : ℕ) : f54 z ≤ 2 := by
  unfold f54
  split_ifs <;> norm_num

theorem pt54_injOn :
    Set.InjOn (fun p : ℕ × ℕ => pt54 p.1 p.2)
      ↑(Finset.range 5 ×ˢ Finset.range 3) := by
  intro p hp q hq hpq
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod,
    Set.mem_Iio] at hp hq
  have hz : p.1 = q.1 := by
    have h3 : (p.1 : ZMod 5) = (q.1 : ZMod 5) :=
      congrArg (fun x : Red 2 3 5 => x.2.2) hpq
    rw [ZMod.natCast_eq_natCast_iff] at h3
    exact Nat.ModEq.eq_of_lt_of_lt h3 hp.1 hq.1
  have ht : p.2 = q.2 := by
    have h2 : ((f54 p.1 + 3 * p.2 : ℕ) : ZMod (3 ^ 2)) =
        ((f54 q.1 + 3 * q.2 : ℕ) : ZMod (3 ^ 2)) :=
      congrArg (fun x : Red 2 3 5 => x.2.1) hpq
    rw [show (3 : ℕ) ^ 2 = 9 from rfl, ZMod.natCast_eq_natCast_iff] at h2
    have hlt1 : f54 p.1 + 3 * p.2 < 9 := by
      have := f54_le p.1; omega
    have hlt2 : f54 q.1 + 3 * q.2 < 9 := by
      have := f54_le q.1; omega
    have heq := Nat.ModEq.eq_of_lt_of_lt h2 hlt1 hlt2
    rw [hz] at heq
    omega
  exact Prod.ext hz ht

theorem card_source54 : source54.card = 15 := by
  rw [source54, Finset.card_image_of_injOn pt54_injOn,
    Finset.card_product]
  simp

theorem card_mate54 : mate54.card = 15 := by
  simp only [mate54, Finset.card_product, Finset.card_singleton,
    Finset.card_univ, ZMod.card, one_mul]
  decide

theorem card_comp54 : comp54.card = 12 := by
  simp only [comp54, Finset.card_product, Finset.card_singleton,
    Finset.card_univ, ZMod.card, mul_one]
  decide

/-- 源上求和按 `(z,t)` 参数化展开。 -/
theorem sum_source54 (d : Red 2 3 5) :
    (∑ s ∈ source54, productChar s d) =
      ∑ z ∈ Finset.range 5, ∑ t ∈ Finset.range 3,
        productChar (pt54 z t) d := by
  rw [source54, Finset.sum_image pt54_injOn, Finset.sum_product]

theorem stdAddChar_nsmul {n : ℕ} [NeZero n] (k : ℕ) (x : ZMod n) :
    ZMod.stdAddChar (k • x) = (ZMod.stdAddChar x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, AddChar.map_add_eq_mul, ih, pow_succ]

/-- 几何和三项：`ω³ = 1, ω ≠ 1 ⇒ 1 + ω + ω² = 0`。 -/
theorem one_add_add_sq_eq_zero_of_cube_eq_one {ω : ℂ}
    (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) : 1 + ω + ω ^ 2 = 0 := by
  have h : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    have : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
    rw [this, h3, sub_self]
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd (sub_eq_zero.mp h') h1
  · exact h'

theorem mem_mate54 {y : Red 2 3 5} :
    y ∈ mate54 ↔ y.1 = 0 ∧ (y.2.1 = 0 ∨ y.2.1 = 1 ∨ y.2.1 = 2) := by
  simp only [mate54, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_univ, and_true]

theorem mem_comp54 {c : Red 2 3 5} :
    c ∈ comp54 ↔ (c.2.1 = 0 ∨ c.2.1 = 3 ∨ c.2.1 = 6) ∧ c.2.2 = 0 := by
  simp only [comp54, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_univ, true_and]

/-- **重例真谱对**：源与 mate `{0}×{0,1,2}×C₅` 成真谱对。
正交性按真实伙伴差 `d = (0, d₂, d₃)` 分：`ω = Ŝ` 的
`t`-方向因子 `stdAddChar (3d₂) ≠ 1` 时内层几何和为零；
`ω = 1` 时实际约束迫 `d₂ = 0`（`y₂,z₂ ∈ {0,1,2}`），
再由 `d₃ ≠ 0` 的五次几何和为零。不避开 unrealized zero。 -/
theorem isSpectralPair_source54_mate54 :
    IsSpectralPair source54 mate54 := by
  refine ⟨by rw [card_source54, card_mate54], ?_⟩
  intro y hy z hz hyz
  rw [SquareBatch13C.gram_eq_sum_char, sum_source54]
  obtain ⟨hy1, hy2⟩ := mem_mate54.mp hy
  obtain ⟨hz1, hz2⟩ := mem_mate54.mp hz
  set d2 : ZMod (3 ^ 2) := z.2.1 - y.2.1 with hd2
  set d3 : ZMod 5 := z.2.2 - y.2.2 with hd3
  have hd : z - y = (0, d2, d3) := by
    apply Prod.ext
    · simp [hy1, hz1]
    · rfl
  rw [hd]
  -- 每项化为 C(zz) * ω^t
  set ω : ℂ := ZMod.stdAddChar (3 * d2) with hω
  have hterm : ∀ zz t : ℕ,
      productChar (pt54 zz t) (0, d2, d3) =
        (ZMod.stdAddChar ((f54 zz : ZMod (3 ^ 2)) * d2) *
          ZMod.stdAddChar ((zz : ZMod 5) * d3)) * ω ^ t := by
    intro zz t
    have harg : ((f54 zz + 3 * t : ℕ) : ZMod (3 ^ 2)) * d2 =
        (f54 zz : ZMod (3 ^ 2)) * d2 + t • (3 * d2) := by
      push_cast
      rw [nsmul_eq_mul]
      ring
    show ZMod.stdAddChar ((b54 zz t : ZMod (2 ^ 2)) * 0) *
        ZMod.stdAddChar (((f54 zz + 3 * t : ℕ) : ZMod (3 ^ 2)) * d2) *
        ZMod.stdAddChar ((zz : ZMod 5) * d3) = _
    rw [mul_zero, AddChar.map_zero_eq_one, one_mul, harg,
      AddChar.map_add_eq_mul, stdAddChar_nsmul]
    ring
  have hsum0 : (∑ zz ∈ Finset.range 5, ∑ t ∈ Finset.range 3,
        productChar (pt54 zz t) (0, d2, d3)) =
      ∑ zz ∈ Finset.range 5, ∑ t ∈ Finset.range 3,
        (ZMod.stdAddChar ((f54 zz : ZMod (3 ^ 2)) * d2) *
          ZMod.stdAddChar ((zz : ZMod 5) * d3)) * ω ^ t :=
    Finset.sum_congr rfl (fun zz _ =>
      Finset.sum_congr rfl (fun t _ => hterm zz t))
  rw [hsum0]
  have hω3 : ω ^ 3 = 1 := by
    rw [hω, ← stdAddChar_nsmul]
    have : (3 : ℕ) • (3 * d2) = 0 := by
      rw [nsmul_eq_mul]
      have h9 : ((3 : ℕ) : ZMod (3 ^ 2)) * 3 = 0 := by decide
      calc ((3 : ℕ) : ZMod (3 ^ 2)) * (3 * d2)
          = (((3 : ℕ) : ZMod (3 ^ 2)) * 3) * d2 := by ring
        _ = 0 := by rw [h9, zero_mul]
    rw [this, AddChar.map_zero_eq_one]
  by_cases hω1 : ω = 1
  · -- ω = 1 ⇒ 3d₂ = 0 ⇒（实际约束）d₂ = 0, d₃ ≠ 0
    have h3d2 : 3 * d2 = 0 := by
      have hinj := ZMod.injective_stdAddChar (N := 3 ^ 2)
      apply hinj
      rw [← hω, hω1, AddChar.map_zero_eq_one]
    have hd2eq : d2 = 0 := by
      rcases hy2 with h | h | h <;> rcases hz2 with h' | h' | h' <;>
        rw [hd2, h, h'] at h3d2 ⊢ <;> revert h3d2 <;> decide
    have hd3ne : d3 ≠ 0 := by
      intro h0
      apply hyz
      have hzz : z.2.2 = y.2.2 := by
        have : z.2.2 - y.2.2 = 0 := h0
        exact sub_eq_zero.mp this
      have hy2z : y.2.1 = z.2.1 := by
        have : z.2.1 - y.2.1 = 0 := hd2eq
        exact (sub_eq_zero.mp this).symm
      exact Prod.ext (by rw [hy1, hz1])
        (Prod.ext hy2z hzz.symm)
    -- 内层和 = 3 * stdAddChar (zz * d3)，五次几何和为零
    have hinner : ∀ zz : ℕ,
        (∑ t ∈ Finset.range 3,
          (ZMod.stdAddChar ((f54 zz : ZMod (3 ^ 2)) * d2) *
            ZMod.stdAddChar ((zz : ZMod 5) * d3)) * ω ^ t) =
          3 * (ZMod.stdAddChar d3) ^ zz := by
      intro zz
      rw [hd2eq, mul_zero, AddChar.map_zero_eq_one, one_mul, hω1]
      have hzz : ZMod.stdAddChar ((zz : ZMod 5) * d3) =
          (ZMod.stdAddChar d3) ^ zz := by
        rw [show (zz : ZMod 5) * d3 = zz • d3 from by
          rw [nsmul_eq_mul], stdAddChar_nsmul]
      rw [hzz]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
        pow_one, mul_one, add_zero]
      ring
    rw [Finset.sum_congr rfl (fun zz _ => hinner zz), ← Finset.mul_sum]
    have hζ : (ZMod.stdAddChar d3) ^ 5 = 1 := by
      rw [← stdAddChar_nsmul]
      have : (5 : ℕ) • d3 = 0 := by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rw [this, AddChar.map_zero_eq_one]
    have hζ1 : ZMod.stdAddChar d3 ≠ 1 := by
      intro h
      apply hd3ne
      have hinj := ZMod.injective_stdAddChar (N := 5)
      apply hinj
      rw [h, AddChar.map_zero_eq_one]
    have hsum : (∑ zz ∈ Finset.range 5, (ZMod.stdAddChar d3) ^ zz) = 0 := by
      have hexpand : (∑ zz ∈ Finset.range 5,
            (ZMod.stdAddChar d3) ^ zz) =
          1 + ZMod.stdAddChar d3 + (ZMod.stdAddChar d3) ^ 2 +
            (ZMod.stdAddChar d3) ^ 3 + (ZMod.stdAddChar d3) ^ 4 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
          add_zero]
        ring
      have h : (ZMod.stdAddChar d3 - 1) *
          (∑ zz ∈ Finset.range 5, (ZMod.stdAddChar d3) ^ zz) = 0 := by
        rw [hexpand]
        linear_combination hζ
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd (sub_eq_zero.mp h') hζ1
      · exact h'
    rw [hsum, mul_zero]
  · -- ω ≠ 1：每条内层几何和为零
    apply Finset.sum_eq_zero
    intro zz _
    have hgeom : (1 : ℂ) + ω + ω ^ 2 = 0 :=
      one_add_add_sq_eq_zero_of_cube_eq_one hω3 hω1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
      pow_one, mul_one, add_zero]
    linear_combination
      (ZMod.stdAddChar ((f54 zz : ZMod (3 ^ 2)) * d2) *
        ZMod.stdAddChar ((zz : ZMod 5) * d3)) * hgeom

/-- **重例共享补集铺砌 mate**：`C₄×{0,3,6}×{0}` 铺砌
`{0}×{0,1,2}×C₅`（打包单射 + 基数 `15·12 = 180`）。 -/
theorem tilesWith_mate54_comp54 : TilesWith mate54 ↑comp54 := by
  apply SquareBatch13C.tilesWith_of_injective_card
  · intro a b hab
    obtain ⟨⟨y, hy⟩, ⟨c, hc⟩⟩ := a
    obtain ⟨⟨y', hy'⟩, ⟨c', hc'⟩⟩ := b
    rw [Finset.mem_coe] at hc hc'
    obtain ⟨hy1, hy2⟩ := mem_mate54.mp hy
    obtain ⟨hy1', hy2'⟩ := mem_mate54.mp hy'
    obtain ⟨hc2, hc3⟩ := mem_comp54.mp hc
    obtain ⟨hc2', hc3'⟩ := mem_comp54.mp hc'
    have h1 : c.1 = c'.1 := by
      have h := congrArg Prod.fst hab
      simp only [Prod.fst_add, hy1, hy1', zero_add] at h
      exact h
    have h3 : y.2.2 = y'.2.2 := by
      have h := congrArg (fun x : Red 2 3 5 => x.2.2) hab
      simp only [Prod.snd_add, hc3, hc3', add_zero] at h
      exact h
    have h2 : y.2.1 + c.2.1 = y'.2.1 + c'.2.1 := by
      have h := congrArg (fun x : Red 2 3 5 => x.2.1) hab
      simpa only [Prod.snd_add, Prod.fst_add] using h
    -- val 论证：y₂.val ≤ 2, c₂.val ∈ {0,3,6}，和 < 9 不进位
    have hy2v : y.2.1.val ≤ 2 := by
      rcases hy2 with h | h | h <;> rw [h] <;> decide
    have hy2v' : y'.2.1.val ≤ 2 := by
      rcases hy2' with h | h | h <;> rw [h] <;> decide
    have hc2v : c.2.1.val = 0 ∨ c.2.1.val = 3 ∨ c.2.1.val = 6 := by
      rcases hc2 with h | h | h <;> rw [h] <;> decide
    have hc2v' : c'.2.1.val = 0 ∨ c'.2.1.val = 3 ∨ c'.2.1.val = 6 := by
      rcases hc2' with h | h | h <;> rw [h] <;> decide
    have hval : y.2.1.val + c.2.1.val = y'.2.1.val + c'.2.1.val := by
      have e1 : (y.2.1 + c.2.1).val = y.2.1.val + c.2.1.val :=
        ZMod.val_add_of_lt (by rcases hc2v with h | h | h <;> omega)
      have e2 : (y'.2.1 + c'.2.1).val = y'.2.1.val + c'.2.1.val :=
        ZMod.val_add_of_lt (by rcases hc2v' with h | h | h <;> omega)
      rw [← e1, ← e2, h2]
    have hy2eq : y.2.1 = y'.2.1 := by
      apply ZMod.val_injective
      rcases hc2v with h | h | h <;> rcases hc2v' with h' | h' | h' <;>
        omega
    have hc2eq : c.2.1 = c'.2.1 := by
      apply ZMod.val_injective
      have : y.2.1.val = y'.2.1.val := by rw [hy2eq]
      omega
    apply Prod.ext <;> apply Subtype.ext
    · exact Prod.ext (by rw [hy1, hy1']) (Prod.ext hy2eq h3)
    · exact Prod.ext h1 (Prod.ext hc2eq (by rw [hc3, hc3']))
  · rw [card_mate54]
    have hC : Nat.card (↑comp54 : Set (Red 2 3 5)) = 12 := by
      simp [Nat.card_eq_fintype_card, card_comp54]
    rw [hC, show Nat.card (Red 2 3 5) = 180 from by
      norm_num [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]]

/-- **重例补集不是打包证书**：`Ŝ(2,3,0) = 0` 而
`(2,3,0) = (2,3,0) - (0,0,0)` 是补集两元之差。
证书充分非必要；该零点未被真实伙伴差实现
（mate 差的二元坐标恒为 0）。 -/
theorem not_packingCertificate_source54_comp54 :
    ¬ SquareBatch53C.PackingCertificate53 source54 comp54 := by
  intro hcert
  have hne := hcert.2 (2, 3, 0) (by simp [comp54]) (0, 0, 0)
    (by simp [comp54]) (by
      intro h
      have hfst := congrArg Prod.fst h
      exact absurd hfst (by decide))
  apply hne
  show SquareBatch53C.fourierSum53 source54 ((2, 3, 0) - (0, 0, 0)) = 0
  unfold SquareBatch53C.fourierSum53
  rw [sum_source54]
  set η : ℂ := ZMod.stdAddChar (3 : ZMod (3 ^ 2)) with hη
  have hη3 : η ^ 3 = 1 := by
    rw [hη, ← stdAddChar_nsmul]
    have : (3 : ℕ) • (3 : ZMod (3 ^ 2)) = 0 := by decide
    rw [this, AddChar.map_zero_eq_one]
  have hη1 : η ≠ 1 := by
    intro h
    have hinj := ZMod.injective_stdAddChar (N := 3 ^ 2)
    have h30 : (3 : ZMod (3 ^ 2)) = 0 := by
      apply hinj
      rw [← hη, h, AddChar.map_zero_eq_one]
    exact absurd h30 (by decide)
  have hηsum : (1 : ℂ) + η + η ^ 2 = 0 :=
    one_add_add_sq_eq_zero_of_cube_eq_one hη3 hη1
  have hstd9 : ∀ k : ℕ,
      ZMod.stdAddChar (((k : ℕ) : ZMod (3 ^ 2)) * 3) = η ^ k := by
    intro k
    rw [show ((k : ℕ) : ZMod (3 ^ 2)) * 3 = k • (3 : ZMod (3 ^ 2)) from by
      rw [nsmul_eq_mul], stdAddChar_nsmul]
  have hstd4 : ZMod.stdAddChar (2 : ZMod (2 ^ 2)) = -1 := by
    rw [show (2 : ZMod (2 ^ 2)) = ((2 : ℤ) : ZMod (2 ^ 2)) from by
      norm_num, ZMod.stdAddChar_coe]
    have : 2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / ((2 ^ 2 : ℕ) : ℂ) =
        Real.pi * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_pi_mul_I]
  have hterm : ∀ z t : ℕ,
      productChar (pt54 z t) ((2, 3, 0) - (0, 0, 0)) =
        (if b54 z t = 1 then (-1 : ℂ) else 1) * η ^ (f54 z) := by
    intro z t
    have hb01 : b54 z t = 0 ∨ b54 z t = 1 := by
      unfold b54
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hfirst : ZMod.stdAddChar ((b54 z t : ZMod (2 ^ 2)) * 2) =
        if b54 z t = 1 then (-1 : ℂ) else 1 := by
      rcases hb01 with hb | hb
      · rw [if_neg (by omega), hb]
        simp
      · rw [if_pos hb, hb]
        simpa using hstd4
    have hsecond : ZMod.stdAddChar
        (((f54 z + 3 * t : ℕ) : ZMod (3 ^ 2)) * 3) = η ^ (f54 z) := by
      rw [hstd9, pow_add, pow_mul, hη3, one_pow, mul_one]
    show ZMod.stdAddChar ((b54 z t : ZMod (2 ^ 2)) * (2 - 0)) *
        ZMod.stdAddChar (((f54 z + 3 * t : ℕ) : ZMod (3 ^ 2)) * (3 - 0)) *
        ZMod.stdAddChar ((z : ZMod 5) * (0 - 0)) = _
    rw [sub_zero, sub_zero, sub_zero, mul_zero, AddChar.map_zero_eq_one,
      mul_one, hfirst, hsecond]
  simp only [hterm]
  norm_num [Finset.sum_range_succ, f54, b54]
  try rw [← hη]
  linear_combination 3 * hηsum

/-- **重例局部接口汇总**（残余基数 `15 = 3·5` 的真实实例）：
真谱对 + 共享补集铺砌 mate + 该补集非打包证书。
不声称补集铺砌一切伙伴、不声称 `3p` 危险族已解决。 -/
theorem example54_p5_local :
    IsSpectralPair source54 mate54 ∧
    TilesWith mate54 ↑comp54 ∧
    ¬ SquareBatch53C.PackingCertificate53 source54 comp54 ∧
    source54.card = 3 * 5 :=
  ⟨isSpectralPair_source54_mate54, tilesWith_mate54_comp54,
    not_packingCertificate_source54_comp54, card_source54⟩

/-! ## §7 Reverse 隔离登记（不冒充、不假设全文） -/

/-- 反向条件接口的 `(2,3,5)` 实例（真调用 52C 适配器）：
`SquareCyclicT2Spec52 2 3 5` 本体未证，本定理条件于它，
不标无条件反向。53A 折叠 `(2,1,2)` 本体
（`switchPeriodSmall11_proved53A`）与此为不同命题，
不得互相冒充；外部 Prajapati formal 源码无许可、
Lean 4.23 vs 本工程 4.35、未重放（BATCH51 审计三阻碍），
Hu–Li et al. 2609.14026v2 Theorem 1.1 为纸面结果、
无经核 Lean 可消费。 -/
theorem squareReverseSupply235_of_spec52
    (hspec : SquareBatch52C.SquareCyclicT2Spec52 2 3 5) :
    SquareBatch2D.SquareReverseSupply 2 3 5 :=
  SquareBatch52C.squareReverseSupply_of_spec52 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hspec

/-! ## 验收登记

残余精确清单（本体均未证）：
* Odd23：基数 `3, 6, 3p, 6p` 的固定岸共用补集
  （`3` 点可直接源比较、6 点 Okezue Bell
  arXiv:2611.00307v1 Theorem 10.14/§10.4 原理、
  `3p/6p` 纸面真正残余；TOP period 残余按真期轨分解，
  本批未形式化）。纸稿：note-207 canonical 本体 /
  note-222 §0 残支。
* BinaryClose：基数 `qr, 2qr`。纸稿：note-216 §3。
* Reverse：`SquareCyclicT2Spec52` 本体（CM (T2) 必要性
  三平方特化）。纸稿：Coven–Meyerowitz (T2) 本体；
  Hu–Li et al. 2609.14026v2 Theorem 1.1（纸面）。
三平方顶层正向仍条件、反向仍条件，不标过 Lean。 -/

#check @not_certificateSupplyOdd23
#check @not_certificateSupplyBinaryClose
#check @exists_common_of_theoremB_red
#check @exists_common_odd23_of_card_not_residual'
#check @exists_common_odd32_of_card_not_residual'
#check @exists_common_binaryClose_of_card_not_residual'
#check @example54_p5_local
#check @squareReverseSupply235_of_spec52
#check @SquareBatch52C.SquareCyclicT2Spec52
#check @SquareBatch52B.Odd23ResidualSupply52
#check @SquareBatch52B.BinaryCloseResidualSupply52
#check @FugledeCyclic.theoremB_common_complement

#print axioms not_certificateSupplyOdd23
#print axioms not_certificateSupplyBinaryClose
#print axioms exists_common_of_theoremB_red
#print axioms exists_common_of_theoremB_red_mul
#print axioms exists_common_odd23_of_card_not_residual
#print axioms exists_common_odd23_of_card_not_residual'
#print axioms exists_common_odd32_of_card_not_residual'
#print axioms exists_common_binaryClose_of_card_not_residual
#print axioms exists_common_binaryClose_of_card_not_residual'
#print axioms isSpectralPair_source54_mate54
#print axioms tilesWith_mate54_comp54
#print axioms not_packingCertificate_source54_comp54
#print axioms example54_p5_local
#print axioms squareReverseSupply235_of_spec52

end PaqBRC.SquareBatch54C
