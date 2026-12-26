module

public import PaqBRC.SquareBatch52A
public import PaqBRC.SquareBatch52B
public import PaqBRC.SquareBatch52C

@[expose] public section

/-!
# 三平方 batch53 项 53M3：共用补集残余的打包证书子族与最小缺失桥

派单：batch53（对方 commit `3c6cf98`，基线 batch52 `cfa49c7`）53M3。
继续 52A/52B 真实剩余，优先共享的
`SquareBatch52B.Odd23ResidualSupply52` /
`SquareBatch52B.SingletonCommonComplement52`，另列 BinaryClose
（`SquareBatch52B.BinaryCloseResidualSupply52`）。只攻实际受限族：
(i) 周期轴奇、另两轴 `{2,3}`（`Red 2 3 p` / `Red 3 2 p`，`p` 异于
2,3 的素数）；(ii) 周期轴 `2` 且 `max(q,r) ≤ 2*min(q,r)`
（`Red q r 2`，`q r` 不同奇素数）。

## 结论先行（诚实登记）

**两族本体均未无条件闭合**，`Odd23ResidualSupply52` 与
`BinaryCloseResidualSupply52` 仍未证（52A 已证它们与受限 FKMS
Lemma 3.6 实例等价，本文件不把该名字当证明、不默认循环铺砌因子
是无进位整数区间因子、不借条件外的 Uyar 路由）。本文件真证的是
一条**严格超出 52A 已登记子情形（基数 1 / 满基数 / 子群陪集）**
的无条件子族机制，及与残余供给之间的精确桥：

1. **打包证书定理**（§1）：固定岸 `S` 若有有限候选补集 `C'` 使
   `|S|·|C'| = |G|` 且 Fourier 和
   `Ŝ(d) = ∑_{s∈S} χ(s,d)` 在一切非零差 `d = c - c'`
   （`c ≠ c' ∈ C'`）处非零，则**同一** `C'` 铺砌一切与 `S`
   成真谱对的伙伴 `Y`。机制：伙伴差 `z - y`（`z ≠ y ∈ Y`）由
   Gram 正交满足 `Ŝ(z-y) = 0`，故与 `C'` 的非零差不交，
   打包映射 `Y × C' → G` 单射，基数乘积满群 ⇒ 唯一铺砌。
   陪集情形是其特例（`C' = annFin H`，52A/13C 已证）；证书
   本身不要求 `S` 是陪集、不要求 `S` 铺砌、不吃小包/FKMS。
2. **子群版**（§1）：`C'` 可取子群 `K`，只需 `Ŝ` 在
   `K \ {0}` 上非零且 `|S|·|K| = |G|`。
3. **乘积证书与区间因子**（§2）：三轴乘积集的 Fourier 和因子化；
   一轴区间因子 `I_ℓ = {0, …, ℓ-1} ⊆ ZMod (ℓ^2)` 自带证书
   （`C = I_ℓ`，几何和论证：`Ŝ_I(d) = 0 ⇒ ℓ ∣ a - b ⇒ a = b`），
   单点因子 `{0}`（`C = univ`）与全群因子亦然。平移保持证书。
4. **两族内的无条件实例**（§3，严格非陪集）：
   * 族 (i)：`S = I_2 ×ˢ I_3 ×ˢ {0} ⊆ Red 2 3 p`（及轴序互换
     `I_3 ×ˢ I_2 ×ˢ {0} ⊆ Red 3 2 p`）及其一切平移，有共用
     补集 `I_2 ×ˢ I_3 ×ˢ univ`（相应轴序）。`|S| = 6`，
     `S - S ∋ (1,0,0)` 阶 4，故 `S` 不是任何子群陪集
     （陪集差集即子群，阶 4 元整除基数 6 不可能；形式化见
     `interval23_not_coset`，`p = 5` 数值版与一般版同证）。
   * 族 (ii)：`S = I_q ×ˢ I_r ×ˢ {0} ⊆ Red q r 2` 及其平移，
     共用补集 `I_q ×ˢ I_r ×ˢ univ`（`max ≤ 2min` 条件在此
     实例甚至不需要，照实登记；它不蕴含整族供给）。
5. **精确桥与最小缺失**（§4）：定义两族的「证书供给」
   `CertificateSupplyOdd23` / `CertificateSupplyBinaryClose`
   （每固定岸有打包证书），真证它们分别蕴含
   `Odd23ResidualSupply52` / `BinaryCloseResidualSupply52`。
   反向：共用补集 `C'` 成为证书**当且仅当**额外知道每个
   `Ŝ` 零点差都被某个真伙伴实现
   （`certificate_of_common_of_realization`）——伙伴差恒落在
   `Ŝ` 零点集内（正交），但零点未必被实现。故最小缺失桥
   精确地是二选一：(a) 对受限两族任意固定岸证打包证书存在
   （结构定理量级，纸稿 note-207 canonical / note-216 §3
   审计正是其来源，Lean 侧未证）；或 (b) 给出非证书形的
   共用补集构造。纸稿没有且非小问题，按派单交最小卡点，
   不硬上、不弱化命题、不加假设。

## 反向登记（与本批折叠区分）

`SquareBatch52C.SquareCyclicT2Spec52`（全三平方 `p²q²r²`、
层级 ≤ 2 的有界 (T2) 本体）仍**未证**，与本批 53M1 的折叠
指数 `(2,1,2)` 是不同命题；本文件只 `#check` 登记其签名，
不声称任何蕴含。三平方顶层正向仍吃供给、反向仍吃该签名，
不标顶层/双向过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch53C

open Finset
open PaqBRC.SquareMissing

variable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]

/-! ## 1. 打包证书：Fourier 非零差 ⇒ 同一补集铺砌一切伙伴 -/

/-- 固定岸 `S` 的 Fourier 和 `Ŝ(d) = ∑_{s∈S} χ(s,d)`。
真谱对 `IsSpectralPair S Y` 的 Gram 正交恰说：伙伴两异元之差
`d = z - y` 满足 `Ŝ(d) = 0`（13C `gram_eq_sum_char`）。 -/
noncomputable def fourierSum53 (S : Finset (ZMod m × ZMod n × ZMod k))
    (d : ZMod m × ZMod n × ZMod k) : ℂ :=
  ∑ s ∈ S, productChar s d

/-- **打包证书**：候选补集 `C'` 基数与 `S` 互补满群，且 `Ŝ`
在 `C'` 的一切非零差上非零。 -/
def PackingCertificate53 (S C' : Finset (ZMod m × ZMod n × ZMod k)) :
    Prop :=
  S.card * C'.card = Nat.card (ZMod m × ZMod n × ZMod k) ∧
    ∀ c ∈ C', ∀ c' ∈ C', c ≠ c' → fourierSum53 S (c - c') ≠ 0

/-- 固定岸 `S` 有打包证书（某个有限候选补集）。 -/
def HasPackingCertificate53 (S : Finset (ZMod m × ZMod n × ZMod k)) :
    Prop :=
  ∃ C' : Finset (ZMod m × ZMod n × ZMod k), PackingCertificate53 S C'

/-- **证书定理**：打包证书的 `C'` 铺砌每一个与 `S` 成真谱对的
伙伴——同一实际补集、非逐对铺砌。不需要 `S` 铺砌、不需要
小包、不需要 FKMS、不需要 `S` 非空以外的任何结构（事实上
连非空也不需要：伙伴存在时基数自动对齐）。 -/
theorem tilesWith_of_certificate
    {S C' : Finset (ZMod m × ZMod n × ZMod k)}
    (hcert : PackingCertificate53 S C')
    {Y : Finset (ZMod m × ZMod n × ZMod k)}
    (hs : IsSpectralPair S Y) :
    TilesWith Y ↑C' := by
  classical
  apply SquareBatch13C.tilesWith_of_injective_card
  · rintro ⟨⟨y, hy⟩, ⟨c, hc⟩⟩ ⟨⟨z, hz⟩, ⟨c', hc'⟩⟩ he
    have hyz : y = z := by
      by_contra hne
      have horth := hs.orthogonal y hy z hz hne
      rw [SquareBatch13C.gram_eq_sum_char] at horth
      have he' : y + c = z + c' := he
      have hdiff : z - y = c - c' := by
        rw [sub_eq_sub_iff_add_eq_add, ← he', add_comm]
      have hcc' : c ≠ c' := by
        intro hcc
        apply hne
        rw [hcc] at he'
        exact add_right_cancel he'
      exact hcert.2 c hc c' hc' hcc' (by
        rw [← hdiff]
        exact horth)
    subst hyz
    have hcc' : c = c' := add_left_cancel he
    subst hcc'
    rfl
  · have hC'card : Nat.card (↑C' : Set (ZMod m × ZMod n × ZMod k)) =
        C'.card := by
      simp [Nat.card_eq_fintype_card]
    rw [hC'card, ← hs.card_eq]
    exact hcert.1

/-- 证书 ⇒ 实际共用补集（全体伙伴版，`SingletonCommonComplement52`
的单岸形）。 -/
theorem exists_common_of_certificate
    {S : Finset (ZMod m × ZMod n × ZMod k)}
    (hcert : HasPackingCertificate53 S) :
    ∃ C' : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair S Y → TilesWith Y C' := by
  obtain ⟨C', hC'⟩ := hcert
  exact ⟨↑C', fun Y hs => tilesWith_of_certificate hC' hs⟩

/-- **子群版证书**：候选补集取子群 `K`，只需 `Ŝ` 在 `K` 的
非零元上非零且 `|S|·|K| = |G|`。陪集情形（13C）是
`K = annFin H` 的特例；一般 `S` 只要 Fourier 和在某个
互补基数子群上无零点即得共用补集。 -/
theorem exists_common_of_subgroup_certificate
    {S : Finset (ZMod m × ZMod n × ZMod k)}
    (K : AddSubgroup (ZMod m × ZMod n × ZMod k))
    (hcard : S.card * Nat.card K =
      Nat.card (ZMod m × ZMod n × ZMod k))
    (hnz : ∀ d ∈ K, d ≠ 0 → fourierSum53 S d ≠ 0) :
    ∃ C' : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair S Y → TilesWith Y C' := by
  classical
  refine ⟨↑K, fun Y hs => ?_⟩
  apply SquareBatch13C.tilesWith_of_injective_card
  · rintro ⟨⟨y, hy⟩, ⟨c, hc⟩⟩ ⟨⟨z, hz⟩, ⟨c', hc'⟩⟩ he
    have hyz : y = z := by
      by_contra hne
      have horth := hs.orthogonal y hy z hz hne
      rw [SquareBatch13C.gram_eq_sum_char] at horth
      have he' : y + c = z + c' := he
      have hdiff : z - y = c - c' := by
        rw [sub_eq_sub_iff_add_eq_add, ← he', add_comm]
      have hmem : c - c' ∈ K := K.sub_mem hc hc'
      have hne' : c - c' ≠ 0 := by
        intro h0
        apply hne
        have : z - y = 0 := by rw [hdiff, h0]
        exact (eq_of_sub_eq_zero this).symm
      exact hnz (c - c') hmem hne' (by rw [← hdiff]; exact horth)
    subst hyz
    have hcc' : c = c' := add_left_cancel he
    subst hcc'
    rfl
  · rw [← hs.card_eq]
    exact hcard

/-- 平移保持证书：`S` 的证书 `C'` 也是任一平移 `s₀ + S` 的
证书（`Ŝ_{s₀+S}(d) = χ(s₀,d)·Ŝ_S(d)`，相位非零）。 -/
theorem certificate_image_add
    {S C' : Finset (ZMod m × ZMod n × ZMod k)}
    (hcert : PackingCertificate53 S C')
    (s₀ : ZMod m × ZMod n × ZMod k) :
    PackingCertificate53 (S.image (s₀ + ·)) C' := by
  classical
  constructor
  · rw [Finset.card_image_of_injective _ (fun a b h => add_left_cancel h)]
    exact hcert.1
  · intro c hc c' hc' hcc'
    have hsum : fourierSum53 (S.image (s₀ + ·)) (c - c') =
        productChar s₀ (c - c') * fourierSum53 S (c - c') := by
      unfold fourierSum53
      rw [Finset.sum_image (fun x _ y _ h => add_left_cancel h),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [SquareBatch13C.productChar_add_left]
    rw [hsum]
    exact mul_ne_zero (SquareBatch13C.productChar_ne_zero s₀ (c - c'))
      (hcert.2 c hc c' hc' hcc')

/-! ## 2. 乘积证书与一轴因子（区间 / 单点 / 全群） -/

/-- 三轴乘积集的 Fourier 和因子化为一轴字符和之积。 -/
theorem fourierSum53_product
    (S₁ : Finset (ZMod m)) (S₂ : Finset (ZMod n)) (S₃ : Finset (ZMod k))
    (d : ZMod m × ZMod n × ZMod k) :
    fourierSum53 (S₁ ×ˢ S₂ ×ˢ S₃) d =
      (∑ s ∈ S₁, ZMod.stdAddChar (s * d.1)) *
        (∑ s ∈ S₂, ZMod.stdAddChar (s * d.2.1)) *
        (∑ s ∈ S₃, ZMod.stdAddChar (s * d.2.2)) := by
  classical
  unfold fourierSum53
  rw [Finset.sum_product]
  conv_rhs => rw [mul_assoc, Finset.sum_mul_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [productChar]
  ring

/-- **乘积证书**：每轴候选补集基数互补、且一轴字符和在该轴
候选差上处处非零（包括零差，此时和为 `|Sᵢ|`，非零即
`Sᵢ` 非空），则乘积候选是乘积固定岸的打包证书。 -/
theorem certificate_product
    {S₁ C₁ : Finset (ZMod m)} {S₂ C₂ : Finset (ZMod n)}
    {S₃ C₃ : Finset (ZMod k)}
    (hcard₁ : S₁.card * C₁.card = m)
    (hcard₂ : S₂.card * C₂.card = n)
    (hcard₃ : S₃.card * C₃.card = k)
    (hnz₁ : ∀ c ∈ C₁, ∀ c' ∈ C₁,
      (∑ s ∈ S₁, ZMod.stdAddChar (s * (c - c'))) ≠ 0)
    (hnz₂ : ∀ c ∈ C₂, ∀ c' ∈ C₂,
      (∑ s ∈ S₂, ZMod.stdAddChar (s * (c - c'))) ≠ 0)
    (hnz₃ : ∀ c ∈ C₃, ∀ c' ∈ C₃,
      (∑ s ∈ S₃, ZMod.stdAddChar (s * (c - c'))) ≠ 0) :
    PackingCertificate53 (S₁ ×ˢ S₂ ×ˢ S₃) (C₁ ×ˢ C₂ ×ˢ C₃) := by
  classical
  constructor
  · rw [Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_product]
    have hG : Nat.card (ZMod m × ZMod n × ZMod k) = m * n * k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
        ZMod.card, ZMod.card, ZMod.card, mul_assoc]
    rw [hG]
    have hfact : #S₁ * (#S₂ * #S₃) * (#C₁ * (#C₂ * #C₃)) =
        (#S₁ * #C₁) * ((#S₂ * #C₂) * (#S₃ * #C₃)) := by ring
    rw [hfact, hcard₁, hcard₂, hcard₃]
    ring
  · intro c hc c' hc' _
    rw [Finset.mem_product] at hc hc'
    obtain ⟨hc₁, hc₂₃⟩ := hc
    obtain ⟨hc₁', hc₂₃'⟩ := hc'
    rw [Finset.mem_product] at hc₂₃ hc₂₃'
    obtain ⟨hc₂, hc₃⟩ := hc₂₃
    obtain ⟨hc₂', hc₃'⟩ := hc₂₃'
    rw [fourierSum53_product]
    have e₁ : (c - c').1 = c.1 - c'.1 := rfl
    have e₂ : (c - c').2.1 = c.2.1 - c'.2.1 := rfl
    have e₃ : (c - c').2.2 = c.2.2 - c'.2.2 := rfl
    rw [e₁, e₂, e₃]
    exact mul_ne_zero (mul_ne_zero (hnz₁ c.1 hc₁ c'.1 hc₁')
      (hnz₂ c.2.1 hc₂ c'.2.1 hc₂')) (hnz₃ c.2.2 hc₃ c'.2.2 hc₃')

/-- 一轴区间因子 `I_ℓ = {0, 1, …, ℓ-1} ⊆ ZMod (ℓ^2)`。
注意：这是**固定岸因子本身**的显式集合，不是把循环铺砌因子
默认成无进位整数区间因子——证书对它逐字验证。 -/
def intervalFinset53 (ℓ : ℕ) : Finset (ZMod (ℓ ^ 2)) :=
  (Finset.range ℓ).image (fun j : ℕ => ((j : ZMod (ℓ ^ 2))))

theorem card_intervalFinset53 {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (intervalFinset53 ℓ).card = ℓ := by
  classical
  unfold intervalFinset53
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  have hle : ℓ ≤ ℓ ^ 2 := by
    calc ℓ = ℓ * 1 := (mul_one ℓ).symm
    _ ≤ ℓ * ℓ := Nat.mul_le_mul_left ℓ hℓ
    _ = ℓ ^ 2 := (pow_two ℓ).symm
  have hva : ((a : ZMod (ℓ ^ 2))).val = a :=
    ZMod.val_natCast_of_lt (lt_of_lt_of_le ha hle)
  have hvb : ((b : ZMod (ℓ ^ 2))).val = b :=
    ZMod.val_natCast_of_lt (lt_of_lt_of_le hb hle)
  have := congrArg ZMod.val hab
  rw [hva, hvb] at this
  exact this

/-- **区间因子自带一轴证书**：`I_ℓ` 的字符和在 `I_ℓ` 的一切
差上非零。几何和：`∑_{j<ℓ} w^j = 0`（`w = stdAddChar (a-b)`）
⇒ `w^ℓ = 1` ⇒ `ℓ·(a-b) = 0` 于 `ZMod (ℓ^2)` ⇒ `ℓ ∣ a - b`
⇒ `a = b`（`|a-b| < ℓ`），此时和为 `ℓ ≠ 0`，矛盾。 -/
theorem intervalFinset53_char_sum_ne_zero {ℓ : ℕ} [NeZero ℓ] (hℓ : 0 < ℓ)
    (c : ZMod (ℓ ^ 2)) (hc : c ∈ intervalFinset53 ℓ)
    (c' : ZMod (ℓ ^ 2)) (hc' : c' ∈ intervalFinset53 ℓ) :
    (∑ s ∈ intervalFinset53 ℓ, ZMod.stdAddChar (s * (c - c'))) ≠ 0 := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc'
  rw [Finset.mem_range] at ha hb
  intro hzero
  -- 化为几何和
  have hsum : (∑ s ∈ intervalFinset53 ℓ,
        ZMod.stdAddChar (s * ((a : ZMod (ℓ ^ 2)) - (b : ZMod (ℓ ^ 2))))) =
      ∑ j ∈ Finset.range ℓ,
        (ZMod.stdAddChar ((a : ZMod (ℓ ^ 2)) - (b : ZMod (ℓ ^ 2)))) ^ j := by
    unfold intervalFinset53
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j _
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_range] at hx hy
      have hle : ℓ ≤ ℓ ^ 2 := by
        calc ℓ = ℓ * 1 := (mul_one ℓ).symm
        _ ≤ ℓ * ℓ := Nat.mul_le_mul_left ℓ hℓ
        _ = ℓ ^ 2 := (pow_two ℓ).symm
      have hvx : ((x : ZMod (ℓ ^ 2))).val = x :=
        ZMod.val_natCast_of_lt (lt_of_lt_of_le hx hle)
      have hvy : ((y : ZMod (ℓ ^ 2))).val = y :=
        ZMod.val_natCast_of_lt (lt_of_lt_of_le hy hle)
      have := congrArg ZMod.val hxy
      rw [hvx, hvy] at this
      exact this
  rw [hsum] at hzero
  set w : ℂ := ZMod.stdAddChar ((a : ZMod (ℓ ^ 2)) - (b : ZMod (ℓ ^ 2))) with hw
  have hgeom := geom_sum_mul w ℓ
  rw [hzero, zero_mul] at hgeom
  -- w^ℓ = 1
  have hwℓ : w ^ ℓ = 1 := by
    have : w ^ ℓ - 1 = 0 := hgeom.symm
    exact sub_eq_zero.mp this
  -- ℓ·(a-b) = 0 于 ZMod (ℓ^2)
  have hℓab : (ℓ : ZMod (ℓ ^ 2)) * ((a : ZMod (ℓ ^ 2)) - (b : ZMod (ℓ ^ 2))) = 0 := by
    have h1 : ZMod.stdAddChar ((ℓ : ZMod (ℓ ^ 2)) *
        ((a : ZMod (ℓ ^ 2)) - (b : ZMod (ℓ ^ 2)))) = 1 := by
      rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
      exact hwℓ
    have h2 : ZMod.stdAddChar ((ℓ : ZMod (ℓ ^ 2)) *
        ((a : ZMod (ℓ ^ 2)) - (b : ZMod (ℓ ^ 2)))) =
        ZMod.stdAddChar (0 : ZMod (ℓ ^ 2)) := by
      rw [h1]
      simp
    exact ZMod.injective_stdAddChar h2
  -- 故 ℓ ∣ a - b（整数意义），结合 |a-b| < ℓ 得 a = b
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- b > a：ℓ·(b-a) ≡ 0
      have hpos : 0 < b - a := Nat.sub_pos_of_lt hlt
      have hlt' : b - a < ℓ := lt_of_le_of_lt (Nat.sub_le b a) hb
      have hcast : ((ℓ * (b - a) : ℕ) : ZMod (ℓ ^ 2)) = 0 := by
        have he : ((ℓ * (b - a) : ℕ) : ZMod (ℓ ^ 2)) =
            -((ℓ : ZMod (ℓ ^ 2)) * ((a : ZMod (ℓ ^ 2)) - (b : ZMod (ℓ ^ 2)))) := by
          rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hlt)]
          push_cast
          ring
        rw [he, hℓab, neg_zero]
      have hdvd : ℓ ^ 2 ∣ ℓ * (b - a) :=
        (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hdvd' : ℓ ∣ b - a := by
        have h := Nat.dvd_of_mul_dvd_mul_left hℓ
          (k := ℓ) (m := ℓ) (n := b - a) (by
            rwa [pow_two] at hdvd)
        exact h
      obtain ⟨t, ht⟩ := hdvd'
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · simp at ht
        omega
      · have : ℓ ≤ b - a := by
          rw [ht]
          exact Nat.le_mul_of_pos_right ℓ htpos
        omega
    · -- a > b：ℓ·(a-b) ≡ 0
      have hpos : 0 < a - b := Nat.sub_pos_of_lt hgt
      have hlt' : a - b < ℓ := lt_of_le_of_lt (Nat.sub_le a b) ha
      have hcast : ((ℓ * (a - b) : ℕ) : ZMod (ℓ ^ 2)) = 0 := by
        have he : ((ℓ * (a - b) : ℕ) : ZMod (ℓ ^ 2)) =
            (ℓ : ZMod (ℓ ^ 2)) * ((a : ZMod (ℓ ^ 2)) - (b : ZMod (ℓ ^ 2))) := by
          rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hgt)]
        rw [he, hℓab]
      have hdvd : ℓ ^ 2 ∣ ℓ * (a - b) :=
        (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hdvd' : ℓ ∣ a - b := by
        have h := Nat.dvd_of_mul_dvd_mul_left hℓ
          (k := ℓ) (m := ℓ) (n := a - b) (by
            rwa [pow_two] at hdvd)
        exact h
      obtain ⟨t, ht⟩ := hdvd'
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · simp at ht
        omega
      · have : ℓ ≤ a - b := by
          rw [ht]
          exact Nat.le_mul_of_pos_right ℓ htpos
        omega
  -- a = b 时和为 ℓ ≠ 0，与 hzero 矛盾
  subst hab
  have hw1 : w = 1 := by
    rw [hw]
    simp
  have hℓ0 : (ℓ : ℂ) = 0 := by
    simpa [hw1] using hzero
  exact (Nat.cast_ne_zero.mpr hℓ.ne') hℓ0

/-- 单点因子 `{0} ⊆ ZMod n` 的一轴证书（候选 `univ`）。 -/
theorem singleton_zero_char_sum_ne_zero {n : ℕ} [NeZero n]
    (c c' : ZMod n) :
    (∑ s ∈ ({0} : Finset (ZMod n)), ZMod.stdAddChar (s * (c - c'))) ≠ 0 := by
  simp

/-- 全群因子 `univ ⊆ ZMod n` 的一轴证书（候选 `{0}`）。 -/
theorem univ_char_sum_ne_zero {n : ℕ} [NeZero n] :
    (∑ s ∈ (Finset.univ : Finset (ZMod n)),
      ZMod.stdAddChar (s * ((0 : ZMod n) - 0))) ≠ 0 := by
  simp only [sub_self, mul_zero, AddChar.map_zero_eq_one, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  exact_mod_cast NeZero.ne n

/-! ## 3. 两族内的无条件实例（区间乘积岸及其平移，非陪集） -/

/-- 族 (i) 实例证书：`I_2 ×ˢ I_3 ×ˢ {0} ⊆ Red 2 3 p`，
共用补集候选 `I_2 ×ˢ I_3 ×ˢ univ`。对一切 `p`（含素数
`≠ 2,3` 的受限族）成立。 -/
theorem certificate_interval23 {p : ℕ} [NeZero p] :
    PackingCertificate53
      (intervalFinset53 2 ×ˢ intervalFinset53 3 ×ˢ {0} :
        Finset (Red 2 3 p))
      (intervalFinset53 2 ×ˢ intervalFinset53 3 ×ˢ Finset.univ) := by
  apply certificate_product
  · rw [card_intervalFinset53 (by norm_num)]; norm_num
  · rw [card_intervalFinset53 (by norm_num)]; norm_num
  · simp
  · exact fun c hc c' hc' =>
      intervalFinset53_char_sum_ne_zero (by norm_num) c hc c' hc'
  · exact fun c hc c' hc' =>
      intervalFinset53_char_sum_ne_zero (by norm_num) c hc c' hc'
  · intro c _ c' _
    exact singleton_zero_char_sum_ne_zero c c'

/-- 族 (i) 轴序互换实例证书：`I_3 ×ˢ I_2 ×ˢ {0} ⊆ Red 3 2 p`。 -/
theorem certificate_interval32 {p : ℕ} [NeZero p] :
    PackingCertificate53
      (intervalFinset53 3 ×ˢ intervalFinset53 2 ×ˢ {0} :
        Finset (Red 3 2 p))
      (intervalFinset53 3 ×ˢ intervalFinset53 2 ×ˢ Finset.univ) := by
  apply certificate_product
  · rw [card_intervalFinset53 (by norm_num)]; norm_num
  · rw [card_intervalFinset53 (by norm_num)]; norm_num
  · simp
  · exact fun c hc c' hc' =>
      intervalFinset53_char_sum_ne_zero (by norm_num) c hc c' hc'
  · exact fun c hc c' hc' =>
      intervalFinset53_char_sum_ne_zero (by norm_num) c hc c' hc'
  · intro c _ c' _
    exact singleton_zero_char_sum_ne_zero c c'

/-- 族 (ii) 实例证书：`I_q ×ˢ I_r ×ˢ {0} ⊆ Red q r 2`，
共用补集候选 `I_q ×ˢ I_r ×ˢ univ`。照实登记：此实例不需要
`max(q,r) ≤ 2*min(q,r)`，也不蕴含整族供给——它只是受限族
内的一个无条件子族（及其平移）。 -/
theorem certificate_interval_binary {q r : ℕ} [NeZero q] [NeZero r]
    (hq : 0 < q) (hr : 0 < r) :
    PackingCertificate53
      (intervalFinset53 q ×ˢ intervalFinset53 r ×ˢ {0} :
        Finset (Red q r 2))
      (intervalFinset53 q ×ˢ intervalFinset53 r ×ˢ Finset.univ) := by
  apply certificate_product
  · rw [card_intervalFinset53 hq, pow_two]
  · rw [card_intervalFinset53 hr, pow_two]
  · simp
  · exact fun c hc c' hc' =>
      intervalFinset53_char_sum_ne_zero hq c hc c' hc'
  · exact fun c hc c' hc' =>
      intervalFinset53_char_sum_ne_zero hr c hc c' hc'
  · intro c _ c' _
    exact singleton_zero_char_sum_ne_zero c c'

/-- 族 (i) 实例的共用补集（含一切平移）：同一补集铺砌一切
与平移区间岸成真谱对的伙伴。 -/
theorem exists_common_interval23_translate {p : ℕ} [NeZero p]
    (s₀ : Red 2 3 p) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p),
        IsSpectralPair
          ((intervalFinset53 2 ×ˢ intervalFinset53 3 ×ˢ {0} :
            Finset (Red 2 3 p)).image (s₀ + ·)) Y →
        TilesWith Y C' :=
  exists_common_of_certificate
    ⟨_, certificate_image_add certificate_interval23 s₀⟩

/-- 族 (ii) 实例的共用补集（含一切平移）。 -/
theorem exists_common_interval_binary_translate {q r : ℕ}
    [NeZero q] [NeZero r] (hq : 0 < q) (hr : 0 < r)
    (s₀ : Red q r 2) :
    ∃ C' : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2),
        IsSpectralPair
          ((intervalFinset53 q ×ˢ intervalFinset53 r ×ˢ {0} :
            Finset (Red q r 2)).image (s₀ + ·)) Y →
        TilesWith Y C' :=
  exists_common_of_certificate
    ⟨_, certificate_image_add (certificate_interval_binary hq hr) s₀⟩

/-- 区间岸 `I_2 ×ˢ I_3 ×ˢ {0}` **不是**子群陪集：差集含
`(1,0,0)`（阶 4），陪集差集即子群、基数 `= |S| = 6`，
`4 ∤ 6`。故 §3 实例严格超出 52A 的陪集/基数 1/满基数
子情形。 -/
theorem interval23_not_coset {p : ℕ} [NeZero p]
    {H : AddSubgroup (Red 2 3 p)} {s₀ : Red 2 3 p} :
    ¬ ∀ x, x ∈ (intervalFinset53 2 ×ˢ intervalFinset53 3 ×ˢ {0} :
        Finset (Red 2 3 p)) ↔ x - s₀ ∈ H := by
  classical
  intro hS
  set S : Finset (Red 2 3 p) :=
    intervalFinset53 2 ×ˢ intervalFinset53 3 ×ˢ {0} with hSdef
  have hcardS : S.card = 6 := by
    rw [hSdef, Finset.card_product, Finset.card_product,
      card_intervalFinset53 (by norm_num : (0:ℕ) < 2),
      card_intervalFinset53 (by norm_num : (0:ℕ) < 3)]
    simp
  have hcardH : Nat.card H = 6 := by
    rw [← SquareBatch13C.card_coset hS, hcardS]
  -- (1,0,0) 与 (0,0,0) 都在 S 中，差在 H 中
  have hmem : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ H := by
    intro x hx y hy
    have hx' : x - s₀ ∈ H := (hS x).mp hx
    have hy' : y - s₀ ∈ H := (hS y).mp hy
    have : x - y = (x - s₀) - (y - s₀) := by abel
    rw [this]
    exact H.sub_mem hx' hy'
  have h1mem : (1 : ZMod (2 ^ 2)) ∈ intervalFinset53 2 := by
    unfold intervalFinset53
    exact Finset.mem_image.mpr ⟨1, by norm_num, by norm_num⟩
  have h0mem2 : (0 : ZMod (2 ^ 2)) ∈ intervalFinset53 2 := by
    unfold intervalFinset53
    exact Finset.mem_image.mpr ⟨0, by norm_num, by norm_num⟩
  have h0mem3 : (0 : ZMod (3 ^ 2)) ∈ intervalFinset53 3 := by
    unfold intervalFinset53
    exact Finset.mem_image.mpr ⟨0, by norm_num, by norm_num⟩
  have hxS : ((1, 0, 0) : Red 2 3 p) ∈ S := by
    rw [hSdef, Finset.mem_product]
    exact ⟨h1mem, Finset.mem_product.mpr ⟨h0mem3, by simp⟩⟩
  have hyS : ((0, 0, 0) : Red 2 3 p) ∈ S := by
    rw [hSdef, Finset.mem_product]
    exact ⟨h0mem2, Finset.mem_product.mpr ⟨h0mem3, by simp⟩⟩
  have haH : ((1, 0, 0) : Red 2 3 p) ∈ H := by
    have h := hmem _ hxS _ hyS
    have hsub : ((1, 0, 0) : Red 2 3 p) - (0, 0, 0) = (1, 0, 0) := by
      ext <;> simp
    rw [hsub] at h
    exact h
  -- addOrderOf (1,0,0) = 4
  set a : Red 2 3 p := (1, 0, 0) with hadef
  have h4 : 4 • a = 0 := by
    rw [hadef]
    ext <;> simp <;> decide
  have h2 : 2 • a ≠ 0 := by
    intro h
    have hfst := congrArg Prod.fst h
    rw [hadef] at hfst
    exact absurd hfst (by
      show ¬ (2 • (1 : ZMod (2 ^ 2))) = 0
      decide)
  have h1 : 1 • a ≠ 0 := by
    intro h
    have hfst := congrArg Prod.fst h
    rw [hadef] at hfst
    exact absurd hfst (by
      show ¬ (1 • (1 : ZMod (2 ^ 2))) = 0
      decide)
  have hdvd4 : addOrderOf a ∣ 4 :=
    (addOrderOf_dvd_iff_nsmul_eq_zero).mpr h4
  have hle4 : addOrderOf a ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
  have hpos : 0 < addOrderOf a := addOrderOf_pos a
  have hord : addOrderOf a = 4 := by
    rcases (by omega : addOrderOf a = 1 ∨ addOrderOf a = 2 ∨
        addOrderOf a = 3 ∨ addOrderOf a = 4) with h | h | h | h
    · exfalso
      apply h1
      have hns := addOrderOf_nsmul_eq_zero a
      rw [h] at hns
      exact hns
    · exfalso
      apply h2
      have hns := addOrderOf_nsmul_eq_zero a
      rw [h] at hns
      exact hns
    · rw [h] at hdvd4
      norm_num at hdvd4
    · exact h
  -- 4 = |zmultiples a| ∣ |H| = 6，矛盾
  have hle : AddSubgroup.zmultiples a ≤ H :=
    AddSubgroup.zmultiples_le.mpr haH
  have hdvd : Nat.card (AddSubgroup.zmultiples a) ∣ Nat.card H :=
    AddSubgroup.card_dvd_of_le hle
  rw [Nat.card_zmultiples, hord, hcardH] at hdvd
  norm_num at hdvd

/-! ## 4. 精确桥：证书供给 ⇒ 残余供给；共用补集 ⇒ 证书需差实现 -/

/-- **族 (i) 证书供给（未证，登记为最小缺失桥的一侧）**：
`Red 2 3 p` 与 `Red 3 2 p`（`p` 异于 2,3 的素数）中每个
非空固定岸都有打包证书。 -/
def CertificateSupplyOdd23 : Prop :=
  ∀ {p : ℕ} [NeZero p], p.Prime → p ≠ 2 → p ≠ 3 →
    (∀ S : Finset (Red 2 3 p), S.Nonempty →
      HasPackingCertificate53 S) ∧
    (∀ S : Finset (Red 3 2 p), S.Nonempty →
      HasPackingCertificate53 S)

/-- **族 (ii) 证书供给（未证，另列）**：`Red q r 2`
（`q r` 不同奇素数、`max(q,r) ≤ 2*min(q,r)`）中每个非空
固定岸都有打包证书。 -/
def CertificateSupplyBinaryClose : Prop :=
  ∀ {q r : ℕ} [NeZero q] [NeZero r],
    q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    max q r ≤ 2 * min q r →
    ∀ S : Finset (Red q r 2), S.Nonempty →
      HasPackingCertificate53 S

/-- 证书供给 ⇒ §0/周期共享残支 `Odd23ResidualSupply52`。
即证书存在性一旦对受限族证出，一条引理同时核销 §0 残支与
周期出口（经 52B 既有消费接线）。 -/
theorem odd23Residual_of_certificateSupply
    (h : CertificateSupplyOdd23) :
    SquareBatch52B.Odd23ResidualSupply52 := by
  intro p _ hp hp2 hp3
  obtain ⟨h23, h32⟩ := h hp hp2 hp3
  constructor
  · intro S hS
    exact exists_common_of_certificate (h23 S hS)
  · intro S hS
    exact exists_common_of_certificate (h32 S hS)

/-- 证书供给 ⇒ BinaryClose 残支
`BinaryCloseResidualSupply52`（另列，与族 (i) 互不蕴含）。 -/
theorem binaryCloseResidual_of_certificateSupply
    (h : CertificateSupplyBinaryClose) :
    SquareBatch52B.BinaryCloseResidualSupply52 := by
  intro q r _ _ hq hr hq2 hr2 hqr hclose S hS
  exact exists_common_of_certificate
    (h hq hr hq2 hr2 hqr hclose S hS)

/-- **反向精确性**：共用补集 `C'` 成为打包证书，当且仅当
补上「每个 `Ŝ` 零点差都被真伙伴实现」这一额外信息。
本定理证该方向：若 `C'`（有限）铺砌一切伙伴、至少一个伙伴
存在（给基数），且每个满足 `Ŝ(d) = 0` 的非零差 `d` 都是
某伙伴两元之差，则 `C'` 是打包证书。无此实现信息时，
共用补集的差可以落在未被实现的 `Ŝ` 零点上，证书形构造
严格强于一般共用补集——这正是最小缺失桥的精确内容。 -/
theorem certificate_of_common_of_realization
    {S C' : Finset (ZMod m × ZMod n × ZMod k)}
    (hcommon : ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
      IsSpectralPair S Y → TilesWith Y ↑C')
    (hexists : ∃ Y : Finset (ZMod m × ZMod n × ZMod k),
      IsSpectralPair S Y)
    (hreal : ∀ d : ZMod m × ZMod n × ZMod k, d ≠ 0 →
      fourierSum53 S d = 0 →
      ∃ Y : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair S Y ∧ ∃ y ∈ Y, ∃ z ∈ Y, z - y = d) :
    PackingCertificate53 S C' := by
  classical
  obtain ⟨Y₀, hs₀⟩ := hexists
  constructor
  · -- 基数：C' 铺砌 Y₀ ⇒ |Y₀|·|C'| = |G|，|Y₀| = |S|
    have htiles := hcommon Y₀ hs₀
    have hbij : Function.Bijective
        (fun a : Y₀ × (↑C' : Set (ZMod m × ZMod n × ZMod k)) =>
          a.1.val + a.2.val) := by
      constructor
      · intro a b hab
        exact (htiles (a.1.val + a.2.val)).unique
          (y₁ := a) (y₂ := b) rfl hab.symm
      · intro z
        obtain ⟨a, ha, -⟩ := htiles z
        exact ⟨a, ha⟩
    have hcard := Nat.card_congr (Equiv.ofBijective _ hbij)
    rw [Nat.card_prod] at hcard
    have hY : Nat.card Y₀ = Y₀.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have hC : Nat.card (↑C' : Set (ZMod m × ZMod n × ZMod k)) =
        C'.card := by
      simp [Nat.card_eq_fintype_card]
    rw [hY, hC, ← hs₀.card_eq] at hcard
    exact hcard
  · intro c hc c' hc' hcc'
    intro hzero
    have hd : c - c' ≠ 0 := sub_ne_zero.mpr hcc'
    obtain ⟨Y, hsY, y, hy, z, hz, hzy⟩ := hreal (c - c') hd hzero
    have htiles := hcommon Y hsY
    -- z + c' = y + c 且 (z,c') ≠ (y,c)（c ≠ c'），与唯一表示矛盾
    have heq : z + c' = y + c := by
      have hthis : z - y = c - c' := hzy
      rw [sub_eq_sub_iff_add_eq_add] at hthis
      rw [hthis, add_comm]
    have huniq := (htiles (y + c)).unique
      (y₁ := (⟨y, hy⟩, ⟨c, hc⟩)) (y₂ := (⟨z, hz⟩, ⟨c', hc'⟩))
      rfl heq
    have : c = c' := congrArg (fun a => a.2.val) huniq
    exact hcc' this

/-! ## 5. 真含 2 正例与验收登记 -/

/-- 例一（族 i，`p = 5`）：区间岸 `I_2 ×ˢ I_3 ×ˢ {0} ⊆
Red 2 3 5` 有共用补集且非陪集，真调用 §3 两定理。 -/
theorem example53_odd23_interval_235 :
    (∃ C' : Set (Red 2 3 5),
      ∀ Y : Finset (Red 2 3 5),
        IsSpectralPair
          (intervalFinset53 2 ×ˢ intervalFinset53 3 ×ˢ {0} :
            Finset (Red 2 3 5)) Y →
        TilesWith Y C') ∧
    (∀ (H : AddSubgroup (Red 2 3 5)) (s₀ : Red 2 3 5),
      ¬ ∀ x, x ∈ (intervalFinset53 2 ×ˢ intervalFinset53 3 ×ˢ {0} :
          Finset (Red 2 3 5)) ↔ x - s₀ ∈ H) :=
  ⟨exists_common_of_certificate ⟨_, certificate_interval23⟩,
    fun H s₀ => interval23_not_coset⟩

/-- 例二（族 ii，`(q,r) = (3,5)`，`max = 5 ≤ 2*3`）：
区间岸 `I_3 ×ˢ I_5 ×ˢ {0} ⊆ Red 3 5 2` 有共用补集，
真调用族 (ii) 实例证书。 -/
theorem example53_binaryClose_interval_352 :
    ∃ C' : Set (Red 3 5 2),
      ∀ Y : Finset (Red 3 5 2),
        IsSpectralPair
          (intervalFinset53 3 ×ˢ intervalFinset53 5 ×ˢ {0} :
            Finset (Red 3 5 2)) Y →
        TilesWith Y C' :=
  exists_common_of_certificate
    ⟨_, certificate_interval_binary (by norm_num) (by norm_num)⟩

#check @fourierSum53
#check @PackingCertificate53
#check @HasPackingCertificate53
#check @tilesWith_of_certificate
#check @exists_common_of_certificate
#check @exists_common_of_subgroup_certificate
#check @certificate_image_add
#check @fourierSum53_product
#check @certificate_product
#check @intervalFinset53
#check @card_intervalFinset53
#check @intervalFinset53_char_sum_ne_zero
#check @certificate_interval23
#check @certificate_interval32
#check @certificate_interval_binary
#check @exists_common_interval23_translate
#check @exists_common_interval_binary_translate
#check @interval23_not_coset
#check @CertificateSupplyOdd23
#check @CertificateSupplyBinaryClose
#check @odd23Residual_of_certificateSupply
#check @binaryCloseResidual_of_certificateSupply
#check @certificate_of_common_of_realization
#check @example53_odd23_interval_235
#check @example53_binaryClose_interval_352
-- 反向登记：全三平方本体签名（未证，与折叠 (2,1,2) 区分）
#check @SquareBatch52C.SquareCyclicT2Spec52
#check @SquareBatch52B.Odd23ResidualSupply52
#check @SquareBatch52B.BinaryCloseResidualSupply52

#print axioms tilesWith_of_certificate
#print axioms exists_common_of_certificate
#print axioms exists_common_of_subgroup_certificate
#print axioms certificate_image_add
#print axioms fourierSum53_product
#print axioms certificate_product
#print axioms card_intervalFinset53
#print axioms intervalFinset53_char_sum_ne_zero
#print axioms certificate_interval23
#print axioms certificate_interval32
#print axioms certificate_interval_binary
#print axioms exists_common_interval23_translate
#print axioms exists_common_interval_binary_translate
#print axioms interval23_not_coset
#print axioms odd23Residual_of_certificateSupply
#print axioms binaryCloseResidual_of_certificateSupply
#print axioms certificate_of_common_of_realization
#print axioms example53_odd23_interval_235
#print axioms example53_binaryClose_interval_352

end PaqBRC.SquareBatch53C
