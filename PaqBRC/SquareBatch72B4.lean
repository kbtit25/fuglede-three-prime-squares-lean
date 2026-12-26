module

public import PaqBRC.SquareBatch72A1
public import PaqBRC.SquareBatch71A2
public import PaqBRC.SquareBatch72B3

@[expose] public section

/-!
# 三平方 batch72 项 B4：h45 直接证明 §4 同 profile + receiver 组装核

纸面：`weighted-common-family-qr-direct.md`（root + Max2，
2026-12-25）§4/§5。square scope：`H = ZMod (q^2) ×
ZMod (r^2)`，`q r` 不同素数（含 2），member 基数 `q*r`。
并行 B2 证 §1（支持 shell ⇒ 纯 mark）、B3 证 §2/§3
（每 member 恰一 `f,g` 纯 mark + 混合零）；本文件不重复，
其结论以显式假设参数进入（集成点明示，非新 Prop 打包）。

## 本文件真证

* §1 **CM 组装核**：`|A| = q*r`、`sel65 (A.image
  embedH70) 0 = {f}`、`sel65 .. 1 = {g}`（`f g ∈ {1,2}`）、
  一切阶 `(q^f, r^g)` 频率 `fourierH70 A ξ = 0`
  ⇒ `CM65 (A.image embedH70)`。路线 `FiniteT1`
  （`q^1 * r^1 * 2^0`；第三轴 dummy 素数 2、指数 0，
  `sel65_third_empty70`，与 `q/r` 重合无碍）+ `FiniteT2'`
  （`α ∈ {0,f}`、`β ∈ {0,g}`、`γ = 0` 分案：纯案走
  ReverseT2 `fourier_eq_zero_of_pureZero_fst/snd`，混合案
  走 `fourier`/`fourierH70` embed 桥）。
* §2 **depth/order 桥 + CM tag pair**：`Depth71 s 2 d x`
  （`d ∈ {1,2}`）⇔ `addOrderOf x = s^(3-d)`；CM member
  （sel 单点 `{f},{g}`）有只变 q tag 的 pair（q-depth 恰
  `f`、r-depth `≠ g`）与只变 r tag 的 pair（对称），经
  65A1 `selTuple65_bijective` + `self_cover65` +
  `digitAt65_ne_of_order`。
* §3 **§4 同 profile 核**：抽象 `μ`（`μ 0 0 = 1`、total
  `q*r`、非负、支持含于两 profile 的 selected 并集交、
  两 member 的 tag-pair `F` 方程）⇒ 两 profile 相等。
  纸面两案 square 具体化：一 profile 同另一异用 r（resp.
  q）marginal `W`（`W g = W g' = -1` 而 q-tag 方程迫
  `W 3 = q - 1`，与 total 矛盾）；两皆异用交叉 shell
  `(f,g'),(f',g)` 与 tag 方程迫质量 `q-1`/`r-1` 矛盾。
  随后实例化 `μ i j = mu71 (radial71 m) i j`、
  `F = F71 m`（71A2，轴名 `p:=q, q:=r, a=c=2`），
  支持假设即 B2 §1 结论的显式形式，tag 方程由 §2 +
  `F71_eq_zero_of_diff` 真供给。
* §4 **receiver 组装核**：同 `(f,g)` + 每 member CM
  （sel 单点同）+ 非空 ⇒ 共同 `εq εr` 使每 member
  `OR68 Z (compD68 εq εr) ∧ TilesWith Z ↑(compD68 εq εr)
  ∧ CM65 (Z.image embedH70) ∧ sel 单点同`。路线：共同
  reflected digitbox `B0 = axisBox65 q 2 {f} ×ˢ
  axisBox65 r 2 {g}` 是每 member 的谱 mate
  （`lambda65` 只依赖 sel、`isSpectralPair_lambda65`），
  `mate_reflected_cm_square71` 给 `B0` 自身 CM 与基数
  `q*r`，再以 `B0` 为源 `exists_common_compD71`
  （member 不是彼此的谱 mate，故源取共同谱 `B0`）。

batch73 续接（§5）：import B3，`member_profile73`
喂 `h45_assembly72` 得 actual h45 unconditional
（`h45_common73/h45_original73`）+ full-fibre 与
note222 h45-free consumer。定义对照：
`embedH70/fourierH70/WeightedFamily45` 沿 70B1；
`CM65/sel65/lambda65/axisBox65` 沿 65A1；`OR68/compD68`
沿 68；`mu71/radial71/F71/kernel71/Depth71` 沿 71A2；
`exists_common_compD71/mate_reflected_cm_square71` 沿
71A1。本文件无新定义（`B0` 为定理内 `let`/显式项）、
无新公理、无 sorry。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch72B4

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.ReverseT2
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1
open PaqBRC.SquareBatch70B1
open PaqBRC.SquareBatch71A1
open PaqBRC.SquareBatch71A2

variable {q r : ℕ} [NeZero q] [NeZero r]

/-! ## §1 CM 组装核 -/

/-- `fourier`（三轴 embed 形）= `fourierH70`（两轴形）：
第三坐标恒 0。 -/
theorem fourier_embedH70 (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
    (y : CRTBox.Crt q r 2 2 2 0) :
    ReverseDirection.fourier (A.image embedH70) y
      = fourierH70 A (y.1, y.2.1) := by
  classical
  unfold ReverseDirection.fourier fourierH70
  rw [Finset.sum_image (fun a _ b _ h => embedH70_injective h)]
  apply Finset.sum_congr rfl
  intro a _
  simp [embedH70, productChar, CRTBridge.productChar₂]

/-- **CM 组装核**（B3 §2/§3 输出 ⇒ CM）：基数 `q*r`、
sel 恰 `{f},{g}`（`f g ∈ {1,2}`）、一切阶 `(q^f,r^g)`
混合频率消失 ⇒ `CM65 (A.image embedH70)`。 -/
theorem cm65_of_profile72 (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {f g : ℕ}
    (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    (hcard : A.card = q * r)
    (hsel0 : sel65 (A.image embedH70) 0 = {f})
    (hsel1 : sel65 (A.image embedH70) 1 = {g})
    (hmixed : ∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
      addOrderOf ξ.1 = q ^ f → addOrderOf ξ.2 = r ^ g →
      fourierH70 A ξ = 0) :
    CM65 (A.image embedH70) := by
  classical
  have hsel2 : sel65 (A.image embedH70) 2 = ∅ :=
    sel65_third_empty70 A
  constructor
  · -- FiniteT1：|image| = q*r = q^1 * r^1 * 2^0
    unfold FiniteT1
    rw [Finset.card_image_of_injective _ embedH70_injective,
      hcard, Fin.prod_univ_three]
    show q * r = q ^ (sel65 (A.image embedH70) 0).card
      * r ^ (sel65 (A.image embedH70) 1).card
      * 2 ^ (sel65 (A.image embedH70) 2).card
    rw [hsel0, hsel1, hsel2]
    simp
  · -- FiniteT2'：α ∈ {0,f}, β ∈ {0,g}, γ = 0
    intro α β γ hαle hβle hγle hαpure hβpure hγpure hpos y
      hy1 hy2 hy3
    have hγ : γ = 0 := Nat.eq_zero_of_le_zero hγle
    subst hγ
    have hα : α = 0 ∨ α = f := by
      rcases hαpure with rfl | hpure
      · exact Or.inl rfl
      · by_cases hα0 : α = 0
        · exact Or.inl hα0
        · have hmem : α ∈ sel65 (A.image embedH70) 0 :=
            mem_sel65.mpr ⟨by omega, by simpa [CRTBox.axes] using hαle,
              hpure⟩
          rw [hsel0] at hmem
          exact Or.inr (Finset.mem_singleton.mp hmem)
    have hβ : β = 0 ∨ β = g := by
      rcases hβpure with rfl | hpure
      · exact Or.inl rfl
      · by_cases hβ0 : β = 0
        · exact Or.inl hβ0
        · have hmem : β ∈ sel65 (A.image embedH70) 1 :=
            mem_sel65.mpr ⟨by omega, by simpa [CRTBox.axes] using hβle,
              hpure⟩
          rw [hsel1] at hmem
          exact Or.inr (Finset.mem_singleton.mp hmem)
    have hy30 : y.2.2 = 0 := by
      have hval : y.2.2.val = 0 := by
        haveI : NeZero (2 ^ 0) := ⟨by norm_num⟩
        have h : y.2.2.val < 1 := by simpa using ZMod.val_lt y.2.2
        omega
      calc y.2.2 = ((y.2.2.val : ℕ) : ZMod (2 ^ 0)) :=
            (ZMod.natCast_zmod_val y.2.2).symm
        _ = 0 := by rw [hval]; simp
    rcases hα with hα0 | hαeq <;> rcases hβ with hβ0 | hβeq
    · omega
    · -- α = 0, β = g：纯 r 案
      have hg1 : 1 ≤ g := by rcases hg with rfl | rfl <;> omega
      have hpure : CRTBox.PureZero (A.image embedH70) 1 g := by
        have hmem : g ∈ sel65 (A.image embedH70) 1 := by
          rw [hsel1]; exact Finset.mem_singleton_self g
        exact (mem_sel65.mp hmem).2.2
      have hy10 : y.1 = 0 := by
        have h1 : addOrderOf y.1 = 1 := by
          rw [hα0] at hy1; simpa using hy1
        exact AddMonoid.addOrderOf_eq_one_iff.mp h1
      rw [hβeq] at hy2
      exact fourier_eq_zero_of_pureZero_snd hg1 hpure hy10 hy2 hy30
    · -- α = f, β = 0：纯 q 案
      have hf1 : 1 ≤ f := by rcases hf with rfl | rfl <;> omega
      have hpure : CRTBox.PureZero (A.image embedH70) 0 f := by
        have hmem : f ∈ sel65 (A.image embedH70) 0 := by
          rw [hsel0]; exact Finset.mem_singleton_self f
        exact (mem_sel65.mp hmem).2.2
      have hy20 : y.2.1 = 0 := by
        have h1 : addOrderOf y.2.1 = 1 := by
          rw [hβ0] at hy2; simpa using hy2
        exact AddMonoid.addOrderOf_eq_one_iff.mp h1
      rw [hαeq] at hy1
      exact fourier_eq_zero_of_pureZero_fst hf1 hpure hy1 hy20 hy30
    · -- α = f, β = g：混合案，embed 桥
      rw [hαeq] at hy1
      rw [hβeq] at hy2
      rw [fourier_embedH70]
      exact hmixed (y.1, y.2.1) hy1 hy2

/-! ## §2 depth/order 桥 -/

/-- `k • x = 0 ↔ s^2 ∣ k * x.val`（`x : ZMod (s^2)`）。 -/
theorem nsmul_eq_zero_iff72 {s : ℕ} [NeZero (s ^ 2)]
    (x : ZMod (s ^ 2)) (k : ℕ) :
    k • x = 0 ↔ s ^ 2 ∣ k * x.val := by
  have h1 : k • x = ((k * x.val : ℕ) : ZMod (s ^ 2)) := by
    rw [nsmul_eq_mul]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h1, ZMod.natCast_eq_zero_iff]

/-- depth `d ∈ {1,2}` ⇒ 阶恰 `s^(3-d)`。 -/
theorem addOrderOf_eq_of_depth72 {s d : ℕ} (hs : s.Prime)
    (hd : d = 1 ∨ d = 2) {x : ZMod (s ^ 2)}
    (hdepth : Depth71 s 2 d x) :
    addOrderOf x = s ^ (3 - d) := by
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  obtain ⟨-, -, hdvd, hndvd⟩ := hdepth
  have hndvd' : ¬ s ^ d ∣ x.val := by
    rcases hndvd with h | h
    · omega
    · exact h
  apply Nat.dvd_antisymm
  · -- order ∣ s^(3-d)：s^(3-d) • x = 0
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_zero_iff72]
    obtain ⟨t, ht⟩ := hdvd
    use t
    rw [ht]
    have : s ^ (3 - d) * (s ^ (d - 1) * t)
        = s ^ 2 * t := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      rcases hd with rfl | rfl <;> norm_num
    rw [this]
  · -- s^(3-d) ∣ order：否则 order ∣ s^(2-d) 迫 s^d ∣ val
    obtain ⟨i, hi2, hiord⟩ := exists_addOrderOf_eq_pow71 hs x
    rw [hiord]
    by_contra hnot
    have hi : i ≤ 2 - d := by
      by_contra hge
      apply hnot
      apply pow_dvd_pow
      omega
    have hzero : s ^ (2 - d) • x = 0 := by
      have hdvd2 : addOrderOf x ∣ s ^ (2 - d) := by
        rw [hiord]; exact pow_dvd_pow s hi
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd2
    rw [nsmul_eq_zero_iff72] at hzero
    apply hndvd'
    obtain ⟨t, ht⟩ := hzero
    use t
    have heq : s ^ 2 * t = s ^ (2 - d) * (s ^ d * t) := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      rcases hd with rfl | rfl <;> norm_num
    rw [heq] at ht
    exact Nat.mul_left_cancel (pow_pos hs.pos (2 - d)) ht

/-- 阶恰 `s^(3-d)`（`d ∈ {1,2}`）⇒ depth `d`。 -/
theorem depth_of_addOrderOf72 {s d : ℕ} (hs : s.Prime)
    (hd : d = 1 ∨ d = 2) {x : ZMod (s ^ 2)}
    (hord : addOrderOf x = s ^ (3 - d)) :
    Depth71 s 2 d x := by
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  refine ⟨by rcases hd with rfl | rfl <;> omega,
    by rcases hd with rfl | rfl <;> omega, ?_, Or.inr ?_⟩
  · -- s^(d-1) ∣ val：s^(3-d) • x = 0
    have hzero : s ^ (3 - d) • x = 0 := by
      rw [← hord]; exact addOrderOf_nsmul_eq_zero x
    rw [nsmul_eq_zero_iff72] at hzero
    obtain ⟨t, ht⟩ := hzero
    use t
    have heq : s ^ 2 * t = s ^ (3 - d) * (s ^ (d - 1) * t) := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      rcases hd with rfl | rfl <;> norm_num
    rw [heq] at ht
    exact Nat.mul_left_cancel (pow_pos hs.pos (3 - d)) ht
  · -- ¬ s^d ∣ val：否则 s^(2-d) • x = 0，阶整除更小幂
    intro hdvd
    have hzero : s ^ (2 - d) • x = 0 := by
      rw [nsmul_eq_zero_iff72]
      obtain ⟨t, ht⟩ := hdvd
      use t
      rw [ht, ← mul_assoc, ← pow_add]
      congr 2
      rcases hd with rfl | rfl <;> norm_num
    have hdvd2 : addOrderOf x ∣ s ^ (2 - d) :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero
    rw [hord] at hdvd2
    have hle := (Nat.pow_dvd_pow_iff_le_right hs.one_lt).mp hdvd2
    rcases hd with rfl | rfl <;> omega

/-- **只变 q tag 的 pair**：CM member（sel 单点 `{f},{g}`）
有两点 q-depth 恰 `f`、r-depth `≠ g`（r selected digit
相同）。`selTuple65_bijective` 取 tag 元组 `(0,0),(1,0)`
的原像，`self_cover65` 迫 q 轴首差。 -/
theorem exists_tag_pair_q72 (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {f g : ℕ}
    (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    (hCM : CM65 (A.image embedH70))
    (hsel0 : sel65 (A.image embedH70) 0 = {f})
    (hsel1 : sel65 (A.image embedH70) 1 = {g}) :
    ∃ y ∈ A, ∃ y' ∈ A, y ≠ y' ∧ Depth71 q 2 f (y - y').1 ∧
      ∃ dq, 1 ≤ dq ∧ dq ≤ 3 ∧ dq ≠ g ∧ Depth71 r 2 dq (y - y').2 := by
  classical
  set X := A.image embedH70 with hX
  have hbij := selTuple65_bijective hq hr (by norm_num) hCM
  obtain ⟨x, hx⟩ := hbij.surjective
    ((fun _ => (0 : Fin q)), (fun _ => (0 : Fin r)),
      (fun _ => (0 : Fin 2)))
  obtain ⟨x', hx'⟩ := hbij.surjective
    ((fun _ => (⟨1, hq.one_lt⟩ : Fin q)), (fun _ => (0 : Fin r)),
      (fun _ => (0 : Fin 2)))
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp x.property
  obtain ⟨y', hy', hyx'⟩ := Finset.mem_image.mp x'.property
  dsimp only at hx hx'
  rw [← hyx] at hx
  rw [← hyx'] at hx'
  have hfmem : f ∈ sel65 X 0 := by
    rw [hsel0]; exact Finset.mem_singleton_self f
  have hgmem : g ∈ sel65 X 1 := by
    rw [hsel1]; exact Finset.mem_singleton_self g
  have hdig_y : digitAt65 f y.1 = 0 := by
    have h := congrFun (congrArg Prod.fst hx) ⟨f, hfmem⟩
    have h2 := congrArg Fin.val h
    simpa [selTuple65, embedH70] using h2
  have hdig_y' : digitAt65 f y'.1 = 1 := by
    have h := congrFun (congrArg Prod.fst hx') ⟨f, hfmem⟩
    have h2 := congrArg Fin.val h
    simpa [selTuple65, embedH70] using h2
  have hdig_g : digitAt65 g y.2 = digitAt65 g y'.2 := by
    have h := congrFun (congrArg (fun t => t.2.1) hx) ⟨g, hgmem⟩
    have h' := congrFun (congrArg (fun t => t.2.1) hx') ⟨g, hgmem⟩
    have h2 := congrArg Fin.val h
    have h2' := congrArg Fin.val h'
    simp only [selTuple65, embedH70] at h2 h2'
    rw [h2, h2']
  have hyne : y ≠ y' := by
    intro h
    rw [h, hdig_y'] at hdig_y
    omega
  refine ⟨y, hy, y', hy', hyne, ?_, ?_⟩
  · -- q-depth 恰 f：cover 三案排除 r/第三轴
    rcases self_cover65 hq hr (by norm_num) hCM
        (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
        (Finset.mem_image.mpr ⟨y', hy', rfl⟩)
        (fun h => hyne (embedH70_injective h)) with
      ⟨α, hα, hord⟩ | ⟨β, hβ, hord⟩ | ⟨γ, hγ, -⟩
    · rw [hsel0] at hα
      have hαf : α = f := Finset.mem_singleton.mp hα
      rw [hαf] at hord
      apply depth_of_addOrderOf72 hq hf
      have hord' : addOrderOf (y'.1 - y.1) = q ^ (3 - f) := by
        have h := hord
        simp only [embedH70] at h
        rwa [show 2 + 1 - f = 3 - f by omega] at h
      have hneg : (y - y').1 = -(y'.1 - y.1) := by
        simp [sub_eq_add_neg, add_comm]
      rw [hneg, addOrderOf_neg]
      exact hord'
    · rw [hsel1] at hβ
      have hβg : β = g := Finset.mem_singleton.mp hβ
      rw [hβg] at hord
      exfalso
      have hord' : addOrderOf (y'.2 - y.2) = r ^ (2 + 1 - g) := by
        simpa [embedH70] using hord
      have hne := digitAt65_ne_of_order hr
        (by rcases hg with rfl | rfl <;> omega) hord'
      exact hne hdig_g
    · rw [sel65_third_empty70] at hγ
      exact absurd hγ (Finset.notMem_empty γ)
  · obtain ⟨dq, hdq⟩ := depth71_exists hr (y - y').2
    refine ⟨dq, hdq.1, hdq.2.1, ?_, hdq⟩
    intro hdqg
    have hdq' : Depth71 r 2 g (y - y').2 := hdqg ▸ hdq
    have hord : addOrderOf (y.2 - y'.2) = r ^ (2 + 1 - g) := by
      have h := addOrderOf_eq_of_depth72 hr hg hdq'
      rwa [show 3 - g = 2 + 1 - g by omega] at h
    have hne := digitAt65_ne_of_order hr
      (by rcases hg with rfl | rfl <;> omega) hord
    exact hne hdig_g.symm

/-- **只变 r tag 的 pair**（对称）：r-depth 恰 `g`、
q-depth `≠ f`。 -/
theorem exists_tag_pair_r72 (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {f g : ℕ}
    (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    (hCM : CM65 (A.image embedH70))
    (hsel0 : sel65 (A.image embedH70) 0 = {f})
    (hsel1 : sel65 (A.image embedH70) 1 = {g}) :
    ∃ y ∈ A, ∃ y' ∈ A, y ≠ y' ∧ Depth71 r 2 g (y - y').2 ∧
      ∃ dp, 1 ≤ dp ∧ dp ≤ 3 ∧ dp ≠ f ∧ Depth71 q 2 dp (y - y').1 := by
  classical
  set X := A.image embedH70 with hX
  have hbij := selTuple65_bijective hq hr (by norm_num) hCM
  obtain ⟨x, hx⟩ := hbij.surjective
    ((fun _ => (0 : Fin q)), (fun _ => (0 : Fin r)),
      (fun _ => (0 : Fin 2)))
  obtain ⟨x', hx'⟩ := hbij.surjective
    ((fun _ => (0 : Fin q)), (fun _ => (⟨1, hr.one_lt⟩ : Fin r)),
      (fun _ => (0 : Fin 2)))
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp x.property
  obtain ⟨y', hy', hyx'⟩ := Finset.mem_image.mp x'.property
  dsimp only at hx hx'
  rw [← hyx] at hx
  rw [← hyx'] at hx'
  have hfmem : f ∈ sel65 X 0 := by
    rw [hsel0]; exact Finset.mem_singleton_self f
  have hgmem : g ∈ sel65 X 1 := by
    rw [hsel1]; exact Finset.mem_singleton_self g
  have hdig_y : digitAt65 g y.2 = 0 := by
    have h := congrFun (congrArg (fun t => t.2.1) hx) ⟨g, hgmem⟩
    have h2 := congrArg Fin.val h
    simpa [selTuple65, embedH70] using h2
  have hdig_y' : digitAt65 g y'.2 = 1 := by
    have h := congrFun (congrArg (fun t => t.2.1) hx') ⟨g, hgmem⟩
    have h2 := congrArg Fin.val h
    simpa [selTuple65, embedH70] using h2
  have hdig_f : digitAt65 f y.1 = digitAt65 f y'.1 := by
    have h := congrFun (congrArg Prod.fst hx) ⟨f, hfmem⟩
    have h' := congrFun (congrArg Prod.fst hx') ⟨f, hfmem⟩
    have h2 := congrArg Fin.val h
    have h2' := congrArg Fin.val h'
    simp only [selTuple65, embedH70] at h2 h2'
    rw [h2, h2']
  have hyne : y ≠ y' := by
    intro h
    rw [h, hdig_y'] at hdig_y
    omega
  refine ⟨y, hy, y', hy', hyne, ?_, ?_⟩
  · rcases self_cover65 hq hr (by norm_num) hCM
        (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
        (Finset.mem_image.mpr ⟨y', hy', rfl⟩)
        (fun h => hyne (embedH70_injective h)) with
      ⟨α, hα, hord⟩ | ⟨β, hβ, hord⟩ | ⟨γ, hγ, -⟩
    · rw [hsel0] at hα
      have hαf : α = f := Finset.mem_singleton.mp hα
      rw [hαf] at hord
      exfalso
      have hord' : addOrderOf (y'.1 - y.1) = q ^ (2 + 1 - f) := by
        simpa [embedH70] using hord
      have hne := digitAt65_ne_of_order hq
        (by rcases hf with rfl | rfl <;> omega) hord'
      exact hne hdig_f
    · rw [hsel1] at hβ
      have hβg : β = g := Finset.mem_singleton.mp hβ
      rw [hβg] at hord
      apply depth_of_addOrderOf72 hr hg
      have hord' : addOrderOf (y'.2 - y.2) = r ^ (3 - g) := by
        have h := hord
        simp only [embedH70] at h
        rwa [show 2 + 1 - g = 3 - g by omega] at h
      have hneg : (y - y').2 = -(y'.2 - y.2) := by
        simp [sub_eq_add_neg, add_comm]
      rw [hneg, addOrderOf_neg]
      exact hord'
    · rw [sel65_third_empty70] at hγ
      exact absurd hγ (Finset.notMem_empty γ)
  · obtain ⟨dp, hdp⟩ := depth71_exists hq (y - y').1
    refine ⟨dp, hdp.1, hdp.2.1, ?_, hdp⟩
    intro hdpf
    have hdp' : Depth71 q 2 f (y - y').1 := hdpf ▸ hdp
    have hord : addOrderOf (y.1 - y'.1) = q ^ (2 + 1 - f) := by
      have h := addOrderOf_eq_of_depth72 hq hf hdp'
      rwa [show 3 - f = 2 + 1 - f by omega] at h
    have hne := digitAt65_ne_of_order hq
      (by rcases hf with rfl | rfl <;> omega) hord
    exact hne hdig_f.symm


/-! ## §3 §4 同 profile 核（抽象 μ 形） -/

/-- kernel 对角值。 -/
theorem kernel71_self72 (s d : ℕ) :
    kernel71 s d d = -1 / (s - 1) := by
  unfold kernel71
  rw [if_neg (lt_irrefl d), if_pos rfl]

/-- kernel 上三角值。 -/
theorem kernel71_of_lt72 {s i d : ℕ} (h : i < d) :
    kernel71 s i d = 1 := by
  unfold kernel71
  rw [if_pos h]

/-- kernel 下三角值。 -/
theorem kernel71_of_gt72 {s i d : ℕ} (h : d < i) :
    kernel71 s i d = 0 := by
  unfold kernel71
  rw [if_neg (by omega), if_neg (by omega)]

/-- 9 项展开（range 3 双重和）。 -/
theorem sum_range_three72 (μ : ℕ → ℕ → ℚ) (s t dp dq : ℕ) :
    (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      μ i j * kernel71 s i dp * kernel71 t j dq)
    = μ 0 0 * kernel71 s 0 dp * kernel71 t 0 dq
      + μ 0 1 * kernel71 s 0 dp * kernel71 t 1 dq
      + μ 0 2 * kernel71 s 0 dp * kernel71 t 2 dq
      + μ 1 0 * kernel71 s 1 dp * kernel71 t 0 dq
      + μ 1 1 * kernel71 s 1 dp * kernel71 t 1 dq
      + μ 1 2 * kernel71 s 1 dp * kernel71 t 2 dq
      + μ 2 0 * kernel71 s 2 dp * kernel71 t 0 dq
      + μ 2 1 * kernel71 s 2 dp * kernel71 t 1 dq
      + μ 2 2 * kernel71 s 2 dp * kernel71 t 2 dq := by
  norm_num [Finset.sum_range_succ]
  ring

/-- **一 profile 同、另一异（列形）**：支持只在列 `i = f`
（+原点）、`μ 0 0 = 1`、total `s*t`，两 member 的
r-tag 方程（depth `g`、`g'`，q-depth `≠ f`）与一个
q-tag 方程（q-depth `f`、r-depth `≠ g`）⇒ 矛盾。
纸面 §4 marginal `W` 论证的 square 形。 -/
theorem one_agree_col72 {s t : ℕ} (hs : s.Prime) (ht : t.Prime)
    {μ : ℕ → ℕ → ℚ} {f g g' : ℕ}
    (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    (hg' : g' = 1 ∨ g' = 2) (hgg : g ≠ g')
    (hμ00 : μ 0 0 = 1)
    (htotal : (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      μ i j) = s * t)
    (hsupp : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → (i, j) ≠ (0, 0) →
      μ i j = 0 ∨ i = f)
    (hFq : ∃ dq, 1 ≤ dq ∧ dq ≤ 3 ∧ dq ≠ g ∧
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j * kernel71 s i f * kernel71 t j dq) = 0)
    (hFr : ∃ dp, 1 ≤ dp ∧ dp ≤ 3 ∧ dp ≠ f ∧
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j * kernel71 s i dp * kernel71 t j g) = 0)
    (hFr' : ∃ dp, 1 ≤ dp ∧ dp ≤ 3 ∧ dp ≠ f ∧
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j * kernel71 s i dp * kernel71 t j g') = 0) :
    False := by
  classical
  -- 列外消失
  have hzero : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → i ≠ f →
      (i, j) ≠ (0, 0) → μ i j = 0 := by
    intro i j hi hj hif hne
    rcases hsupp i j hi hj hne with h | h
    · exact h
    · exact absurd h hif
  -- marginal W
  set W : ℕ → ℚ := fun dq =>
    μ f 0 * kernel71 t 0 dq + μ f 1 * kernel71 t 1 dq
      + μ f 2 * kernel71 t 2 dq with hW
  have hfactor : ∀ dp dq : ℕ, 1 ≤ dp → 1 ≤ dq →
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j * kernel71 s i dp * kernel71 t j dq)
      = 1 + kernel71 s f dp * W dq := by
    intro dp dq hdp hdq
    rw [sum_range_three72]
    have hk0 : kernel71 s 0 dp = 1 := kernel71_of_lt72 hdp
    have hk0' : kernel71 t 0 dq = 1 := kernel71_of_lt72 hdq
    rcases hf with rfl | rfl
    · have h01 : μ 0 1 = 0 :=
        hzero 0 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h02 : μ 0 2 = 0 :=
        hzero 0 2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h20 : μ 2 0 = 0 :=
        hzero 2 0 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h21 : μ 2 1 = 0 :=
        hzero 2 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h22 : μ 2 2 = 0 :=
        hzero 2 2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      rw [hμ00, hk0, hk0', h01, h02, h20, h21, h22]
      simp only [hW, hk0']
      ring
    · have h01 : μ 0 1 = 0 :=
        hzero 0 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h02 : μ 0 2 = 0 :=
        hzero 0 2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h10 : μ 1 0 = 0 :=
        hzero 1 0 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h11 : μ 1 1 = 0 :=
        hzero 1 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h12 : μ 1 2 = 0 :=
        hzero 1 2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      rw [hμ00, hk0, hk0', h01, h02, h10, h11, h12]
      simp only [hW, hk0']
      ring
  -- r-tag 方程 ⇒ W g = -1（kernel 或 1 或方程为 1 = 0）
  have hW_of_r : ∀ gg : ℕ, gg = 1 ∨ gg = 2 →
      (∃ dp, 1 ≤ dp ∧ dp ≤ 3 ∧ dp ≠ f ∧
        (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
          μ i j * kernel71 s i dp * kernel71 t j gg) = 0) →
      W gg = -1 := by
    intro gg hgg' ⟨dp, hdp1, hdp3, hdpf, hF⟩
    rw [hfactor dp gg hdp1 (by rcases hgg' with rfl | rfl <;> omega)]
      at hF
    by_cases hlt : f < dp
    · rw [kernel71_of_lt72 hlt] at hF
      linarith
    · have hgt : dp < f := by omega
      rw [kernel71_of_gt72 hgt] at hF
      linarith
  have hWg : W g = -1 := hW_of_r g hg hFr
  have hWg' : W g' = -1 := hW_of_r g' hg' hFr'
  -- q-tag 方程 ⇒ W dq = s - 1
  obtain ⟨dq, hdq1, hdq3, hdqg, hF⟩ := hFq
  rw [hfactor f dq (by rcases hf with rfl | rfl <;> omega) hdq1,
    kernel71_self72] at hF
  have hs2 : (2 : ℚ) ≤ s := by exact_mod_cast hs.two_le
  have ht2 : (2 : ℚ) ≤ t := by exact_mod_cast ht.two_le
  have hWdq : W dq = s - 1 := by
    have hs1 : ((s : ℚ) - 1) ≠ 0 := by linarith
    field_simp at hF
    linarith
  -- dq ≠ g 且 W dq = s-1 ≥ 1 > -1 = W g' ⇒ dq = 3
  have hdq3' : dq = 3 := by
    interval_cases dq
    · rcases hg with rfl | rfl
      · exact absurd rfl hdqg
      · -- dq = 1 = g' 或 g = 2：W 1 = s - 1 与 W g' = -1
        rcases hg' with rfl | rfl
        · rw [hWg'] at hWdq; linarith
        · exact absurd rfl hgg
    · rcases hg with rfl | rfl
      · rcases hg' with rfl | rfl
        · exact absurd rfl hgg
        · rw [hWg'] at hWdq; linarith
      · exact absurd rfl hdqg
    · rfl
  subst hdq3'
  -- total = 1 + W 3
  have htotalW : (s : ℚ) * t = 1 + W 3 := by
    have hexp : (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j)
        = μ 0 0 + μ 0 1 + μ 0 2 + μ 1 0 + μ 1 1 + μ 1 2
          + μ 2 0 + μ 2 1 + μ 2 2 := by
      norm_num [Finset.sum_range_succ]
      ring
    rw [hexp] at htotal
    have hk : ∀ j : ℕ, j ≤ 2 → kernel71 t j 3 = 1 :=
      fun j hj => kernel71_of_lt72 (by omega)
    rcases hf with rfl | rfl
    · have h01 : μ 0 1 = 0 :=
        hzero 0 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h02 : μ 0 2 = 0 :=
        hzero 0 2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h20 : μ 2 0 = 0 :=
        hzero 2 0 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h21 : μ 2 1 = 0 :=
        hzero 2 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h22 : μ 2 2 = 0 :=
        hzero 2 2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      rw [hμ00, h01, h02, h20, h21, h22] at htotal
      have hW3 : W 3 = μ 1 0 + μ 1 1 + μ 1 2 := by
        simp only [hW, hk 0 (by norm_num), hk 1 (by norm_num),
          hk 2 (by norm_num)]
        ring
      rw [hW3]
      linarith
    · have h01 : μ 0 1 = 0 :=
        hzero 0 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h02 : μ 0 2 = 0 :=
        hzero 0 2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h10 : μ 1 0 = 0 :=
        hzero 1 0 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h11 : μ 1 1 = 0 :=
        hzero 1 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      have h12 : μ 1 2 = 0 :=
        hzero 1 2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      rw [hμ00, h01, h02, h10, h11, h12] at htotal
      have hW3 : W 3 = μ 2 0 + μ 2 1 + μ 2 2 := by
        simp only [hW, hk 0 (by norm_num), hk 1 (by norm_num),
          hk 2 (by norm_num)]
        ring
      rw [hW3]
      linarith
  rw [hWdq] at htotalW
  have hst : (s : ℚ) * t ≥ s * 2 :=
    mul_le_mul_of_nonneg_left ht2 (by linarith)
  linarith


/-- **两 profile 皆异（有序形 `f = 1, f' = 2`）**：支持只在
交叉 shell `(1,g'),(2,g)`，A q-tag 方程迫 `μ 1 g' = q-1`，
再由一侧 r-tag 方程与 total/素数不同矛盾。纸面 §4
both-differ 案。 -/
theorem both_differ_aux72 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) {μ : ℕ → ℕ → ℚ} {g g' : ℕ}
    (hg : g = 1 ∨ g = 2) (hg' : g' = 1 ∨ g' = 2)
    (hgg : g ≠ g') (hμ00 : μ 0 0 = 1)
    (hμnn : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → 0 ≤ μ i j)
    (htotal : (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      μ i j) = q * r)
    (hsupp : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → (i, j) ≠ (0, 0) →
      μ i j = 0 ∨ (i = 1 ∧ j = g') ∨ (i = 2 ∧ j = g))
    (hFqA : ∃ dq, 1 ≤ dq ∧ dq ≤ 3 ∧ dq ≠ g ∧
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j * kernel71 q i 1 * kernel71 r j dq) = 0)
    (hFrA : ∃ dp, 1 ≤ dp ∧ dp ≤ 3 ∧ dp ≠ 1 ∧
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j * kernel71 q i dp * kernel71 r j g) = 0)
    (hFrB : ∃ dp, 1 ≤ dp ∧ dp ≤ 3 ∧ dp ≠ 2 ∧
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j * kernel71 q i dp * kernel71 r j g') = 0) :
    False := by
  classical
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
  have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hr.two_le
  set a : ℚ := μ 1 g' with ha
  set b : ℚ := μ 2 g with hb
  have ha_nn : 0 ≤ a :=
    hμnn 1 g' (by norm_num) (by rcases hg' with rfl | rfl <;> omega)
  have hb_nn : 0 ≤ b :=
    hμnn 2 g (by norm_num) (by rcases hg with rfl | rfl <;> omega)
  -- 交叉 shell 外消失 + F 因子形 + total
  have hfactor : ∀ dp dq : ℕ, 1 ≤ dp → 1 ≤ dq →
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j * kernel71 q i dp * kernel71 r j dq)
      = 1 + a * kernel71 q 1 dp * kernel71 r g' dq
        + b * kernel71 q 2 dp * kernel71 r g dq := by
    intro dp dq hdp hdq
    rw [sum_range_three72]
    have hk0 : kernel71 q 0 dp = 1 := kernel71_of_lt72 hdp
    have hk0' : kernel71 r 0 dq = 1 := kernel71_of_lt72 hdq
    have hzero : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → (i, j) ≠ (0, 0) →
        ¬ (i = 1 ∧ j = g') → ¬ (i = 2 ∧ j = g) → μ i j = 0 := by
      intro i j hi hj hne h1 h2
      rcases hsupp i j hi hj hne with h | h | h
      · exact h
      · exact absurd h h1
      · exact absurd h h2
    rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl
    · exact absurd rfl hgg
    · -- g = 1, g' = 2：a = μ 1 2, b = μ 2 1
      have h01 := hzero 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h02 := hzero 0 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h10 := hzero 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h11 := hzero 1 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h20 := hzero 2 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h22 := hzero 2 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      rw [hμ00, hk0, hk0', h01, h02, h10, h11, h20, h22]
      ring
    · -- g = 2, g' = 1：a = μ 1 1, b = μ 2 2
      have h01 := hzero 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h02 := hzero 0 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h10 := hzero 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h12 := hzero 1 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h20 := hzero 2 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h21 := hzero 2 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      rw [hμ00, hk0, hk0', h01, h02, h10, h12, h20, h21]
      ring
    · exact absurd rfl hgg
  have htotal_ab : (q : ℚ) * r = 1 + a + b := by
    have hexp : (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j)
        = μ 0 0 + μ 0 1 + μ 0 2 + μ 1 0 + μ 1 1 + μ 1 2
          + μ 2 0 + μ 2 1 + μ 2 2 := by
      norm_num [Finset.sum_range_succ]
      ring
    rw [hexp] at htotal
    have hzero : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → (i, j) ≠ (0, 0) →
        ¬ (i = 1 ∧ j = g') → ¬ (i = 2 ∧ j = g) → μ i j = 0 := by
      intro i j hi hj hne h1 h2
      rcases hsupp i j hi hj hne with h | h | h
      · exact h
      · exact absurd h h1
      · exact absurd h h2
    rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl
    · exact absurd rfl hgg
    · have h01 := hzero 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h02 := hzero 0 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h10 := hzero 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h11 := hzero 1 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h20 := hzero 2 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h22 := hzero 2 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      rw [hμ00, h01, h02, h10, h11, h20, h22] at htotal
      linarith
    · have h01 := hzero 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h02 := hzero 0 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h10 := hzero 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h12 := hzero 1 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h20 := hzero 2 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h21 := hzero 2 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      rw [hμ00, h01, h02, h10, h12, h20, h21] at htotal
      linarith
    · exact absurd rfl hgg
  -- A q-tag 方程 ⇒ a = q - 1
  obtain ⟨dq, hdq1, hdq3, hdqg, hF⟩ := hFqA
  rw [hfactor 1 dq (by norm_num) hdq1, kernel71_self72,
    kernel71_of_gt72 (show 1 < 2 by norm_num)] at hF
  have ha_eq : a = q - 1 := by
    have hq1 : ((q : ℚ) - 1) ≠ 0 := by linarith
    have hprod : a * kernel71 r g' dq = q - 1 := by
      field_simp at hF
      linarith
    rcases lt_trichotomy dq g' with h | h | h
    · rw [kernel71_of_gt72 h] at hprod
      simp at hprod
      linarith
    · subst h
      rw [kernel71_self72] at hprod
      have hr1 : ((r : ℚ) - 1) ≠ 0 := by linarith
      field_simp at hprod
      nlinarith [ha_nn, hq2, hr2]
    · rw [kernel71_of_lt72 h] at hprod
      linarith
  -- 分 g < g' / g > g'
  rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl
  · exact absurd rfl hgg
  · -- g = 1, g' = 2：A r-tag 方程（dq = g = 1）
    obtain ⟨dp, hdp1, hdp3, hdpf, hF⟩ := hFrA
    rw [hfactor dp 1 hdp1 (by norm_num)] at hF
    interval_cases dp
    · exact absurd rfl hdpf
    · norm_num [kernel71] at hF
      have hq1 : ((q : ℚ) - 1) ≠ 0 := by linarith
      have hr1 : ((r : ℚ) - 1) ≠ 0 := by linarith
      field_simp at hF
      nlinarith [hb_nn, hq2, hr2]
    · norm_num [kernel71] at hF
      have hr1 : ((r : ℚ) - 1) ≠ 0 := by linarith
      field_simp at hF
      have hb_eq : b = r - 1 := by linarith
      have h1 : (1 : ℚ) ≤ (q - 1) * (r - 1) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      nlinarith [htotal_ab, ha_eq, hb_eq, h1]
  · -- g = 2, g' = 1：B r-tag 方程（dq = g' = 1）
    obtain ⟨dp, hdp1, hdp3, hdpf, hF⟩ := hFrB
    rw [hfactor dp 1 hdp1 (by norm_num)] at hF
    interval_cases dp
    · norm_num [kernel71] at hF
      have hq1 : ((q : ℚ) - 1) ≠ 0 := by linarith
      have hr1 : ((r : ℚ) - 1) ≠ 0 := by linarith
      field_simp at hF
      nlinarith [ha_eq, ha_nn, hq2, hr2]
    · exact absurd rfl hdpf
    · norm_num [kernel71] at hF
      have hr1 : ((r : ℚ) - 1) ≠ 0 := by linarith
      field_simp at hF
      have hqr' : (q : ℚ) = r := by linarith
      exact hqr (by exact_mod_cast hqr')
  · exact absurd rfl hgg

/-- **§4 同 profile 核（抽象 μ 形）**：支持含于两 profile
selected 并集之交、tag-pair `F` 方程齐备 ⇒ 两 profile
相等。 -/
theorem same_profile72 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) {μ : ℕ → ℕ → ℚ} {f g f' g' : ℕ}
    (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    (hf' : f' = 1 ∨ f' = 2) (hg' : g' = 1 ∨ g' = 2)
    (hμ00 : μ 0 0 = 1)
    (hμnn : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → 0 ≤ μ i j)
    (htotal : (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      μ i j) = q * r)
    (hsupp : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → (i, j) ≠ (0, 0) →
      μ i j = 0 ∨ ((i = f ∨ j = g) ∧ (i = f' ∨ j = g')))
    (hFq : ∃ dq, 1 ≤ dq ∧ dq ≤ 3 ∧ dq ≠ g ∧
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j * kernel71 q i f * kernel71 r j dq) = 0)
    (hFr : ∃ dp, 1 ≤ dp ∧ dp ≤ 3 ∧ dp ≠ f ∧
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j * kernel71 q i dp * kernel71 r j g) = 0)
    (hFq' : ∃ dq, 1 ≤ dq ∧ dq ≤ 3 ∧ dq ≠ g' ∧
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j * kernel71 q i f' * kernel71 r j dq) = 0)
    (hFr' : ∃ dp, 1 ≤ dp ∧ dp ≤ 3 ∧ dp ≠ f' ∧
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        μ i j * kernel71 q i dp * kernel71 r j g') = 0) :
    f = f' ∧ g = g' := by
  classical
  by_cases hff : f = f'
  · by_cases hgg : g = g'
    · exact ⟨hff, hgg⟩
    · exfalso
      refine one_agree_col72 hq hr hf hg hg' hgg hμ00 htotal ?_
        hFq hFr ?_
      · intro i j hi hj hne
        rcases hsupp i j hi hj hne with h | ⟨h1, h2⟩
        · exact Or.inl h
        · by_cases hif : i = f
          · exact Or.inr hif
          · exfalso
            have hjg : j = g := by
              rcases h1 with h | h
              · exact absurd h hif
              · exact h
            have hjg' : j = g' := by
              rcases h2 with h | h
              · rw [← hff] at h
                exact absurd h hif
              · exact h
            exact hgg (hjg.symm.trans hjg')
      · -- hFr' 的 dp ≠ f' 化为 dp ≠ f
        obtain ⟨dp, h1, h2, h3, h4⟩ := hFr'
        exact ⟨dp, h1, h2, by rw [hff]; exact h3, h4⟩
  · by_cases hgg : g = g'
    · exfalso
      -- 转置 μ，列形（s := r, t := q，profile (g,f),(g,f')）
      have htranspose : ∀ dp dq : ℕ,
          (∑ j ∈ Finset.range 3, ∑ i ∈ Finset.range 3,
            μ i j * kernel71 r j dp * kernel71 q i dq)
          = ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
            μ i j * kernel71 q i dq * kernel71 r j dp := by
        intro dp dq
        norm_num [Finset.sum_range_succ]
        ring
      have htotalT : (∑ j ∈ Finset.range 3, ∑ i ∈ Finset.range 3,
          (fun j i => μ i j) j i) = r * q := by
        have hexp : ∀ (ν : ℕ → ℕ → ℚ),
            (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, ν i j)
            = ν 0 0 + ν 0 1 + ν 0 2 + ν 1 0 + ν 1 1 + ν 1 2
              + ν 2 0 + ν 2 1 + ν 2 2 := by
          intro ν
          norm_num [Finset.sum_range_succ]
          ring
        rw [hexp]
        rw [hexp μ] at htotal
        have hcomm : (q : ℚ) * r = r * q := by ring
        linarith
      apply one_agree_col72 (μ := fun j i => μ i j) hr hq hg hf hf'
        hff hμ00 htotalT _ _ _ _
      · -- support 列形：j = g
        intro j i hj hi hne
        have hne' : (i, j) ≠ (0, 0) := by
          intro h
          apply hne
          simp [Prod.ext_iff] at h ⊢
          exact ⟨h.2, h.1⟩
        rcases hsupp i j hi hj hne' with h | ⟨h1, h2⟩
        · exact Or.inl h
        · by_cases hjg : j = g
          · exact Or.inr hjg
          · exfalso
            have hif : i = f := by
              rcases h1 with h | h
              · exact h
              · exact absurd h hjg
            have hif' : i = f' := by
              rcases h2 with h | h
              · exact h
              · rw [← hgg] at h
                exact absurd h hjg
            exact hff (hif.symm.trans hif')
      · -- q-tag（转置）：∃ dq ≠ f, Fᵀ g dq = 0，即 A r-tag
        obtain ⟨dp, h1, h2, h3, h4⟩ := hFr
        exact ⟨dp, h1, h2, h3, by rw [htranspose]; exact h4⟩
      · -- r-tag（转置）：∃ dp ≠ g, Fᵀ dp f = 0，即 A q-tag
        obtain ⟨dq, h1, h2, h3, h4⟩ := hFq
        exact ⟨dq, h1, h2, h3, by rw [htranspose]; exact h4⟩
      · obtain ⟨dq, h1, h2, h3, h4⟩ := hFq'
        refine ⟨dq, h1, h2, ?_, by rw [htranspose]; exact h4⟩
        rw [hgg]
        exact h3
    · exfalso
      rcases hf with rfl | rfl <;> rcases hf' with rfl | rfl
      · exact hff rfl
      · -- f = 1, f' = 2
        apply both_differ_aux72 hq hr hqr hg hg' hgg hμ00 hμnn
          htotal _ hFq hFr hFr'
        intro i j hi hj hne
        rcases hsupp i j hi hj hne with h | ⟨h1, h2⟩
        · exact Or.inl h
        · interval_cases i
          · rcases h1 with h | h
            · omega
            · rcases h2 with h' | h'
              · omega
              · exact absurd (h.symm.trans h') hgg
          · rcases h2 with h | h
            · omega
            · exact Or.inr (Or.inl ⟨rfl, h⟩)
          · rcases h1 with h | h
            · omega
            · exact Or.inr (Or.inr ⟨rfl, h⟩)
      · -- f = 2, f' = 1：A/B 互换
        apply both_differ_aux72 hq hr hqr hg' hg (Ne.symm hgg) hμ00
          hμnn htotal _ hFq' hFr' hFr
        intro i j hi hj hne
        rcases hsupp i j hi hj hne with h | ⟨h1, h2⟩
        · exact Or.inl h
        · interval_cases i
          · rcases h1 with h | h
            · omega
            · rcases h2 with h' | h'
              · omega
              · exact absurd (h.symm.trans h') hgg
          · rcases h1 with h | h
            · omega
            · exact Or.inr (Or.inl ⟨rfl, h⟩)
          · rcases h2 with h | h
            · omega
            · exact Or.inr (Or.inr ⟨rfl, h⟩)
      · exact hff rfl

/-- **§4 同 profile（family 实例化）**：`WeightedFamily45`
两 member 皆 CM、sel 单点 `(f,g)`、`(f',g')`，且支持
shell 含于两 profile selected 并集之交（B2 §1 结论的
显式形式，集成点）⇒ profile 相等。tag 方程由 §2 tag
pair + `F71_eq_zero_of_diff` 真供给，`μ/F` 沿 71A2
（`mu71 (radial71 m)`、`F71 m`）。 -/
theorem same_profile_of_family72 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (hFam : WeightedFamily45 m (q * r) Fam)
    {A B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hA : A ∈ Fam) (hB : B ∈ Fam) {f g f' g' : ℕ}
    (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    (hf' : f' = 1 ∨ f' = 2) (hg' : g' = 1 ∨ g' = 2)
    (hCMa : CM65 (A.image embedH70))
    (hsel0a : sel65 (A.image embedH70) 0 = {f})
    (hsel1a : sel65 (A.image embedH70) 1 = {g})
    (hCMb : CM65 (B.image embedH70))
    (hsel0b : sel65 (B.image embedH70) 0 = {f'})
    (hsel1b : sel65 (B.image embedH70) 1 = {g'})
    (hsupp : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → (i, j) ≠ (0, 0) →
      mu71 (p := q) (q := r) (a := 2) (c := 2) (radial71 m) i j = 0
        ∨ ((i = f ∨ j = g) ∧ (i = f' ∨ j = g'))) :
    f = f' ∧ g = g' := by
  classical
  have hFam71 : WeightedFamily71 (p := q) (q := r) (a := 2) (c := 2)
      m (q * r) Fam :=
    weightedFamily45_iff71.mpr hFam
  have hcop : Nat.Coprime (q ^ 2) (r ^ 2) :=
    ((Nat.coprime_primes hq hr).mpr hqr).pow 2 2
  -- μ 基本数据
  have hμ00 : mu71 (p := q) (q := r) (a := 2) (c := 2)
      (radial71 m) 0 0 = 1 := by
    rw [mu71_zero_zero, radial71_zero hFam.2.1]
  have hμnn : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 →
      0 ≤ mu71 (p := q) (q := r) (a := 2) (c := 2)
        (radial71 m) i j := by
    intro i j _ _
    unfold mu71
    apply Finset.sum_nonneg
    intro ξ _
    exact radial71_nonneg hFam.1 ξ
  have htotal : (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      mu71 (p := q) (q := r) (a := 2) (c := 2) (radial71 m) i j)
      = q * r := by
    have h := mu71_total (p := q) (q := r) (a := 2) (c := 2)
      hq hr (radial71_total hFam.2.2.1)
    norm_num at h ⊢
    exact h
  -- tag 方程供给
  have htag_q : ∀ (Y : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
      (ff gg : ℕ), Y ∈ Fam → ff = 1 ∨ ff = 2 → gg = 1 ∨ gg = 2 →
      CM65 (Y.image embedH70) →
      sel65 (Y.image embedH70) 0 = {ff} →
      sel65 (Y.image embedH70) 1 = {gg} →
      ∃ dq, 1 ≤ dq ∧ dq ≤ 3 ∧ dq ≠ gg ∧
        (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
          mu71 (p := q) (q := r) (a := 2) (c := 2) (radial71 m) i j
            * kernel71 q i ff * kernel71 r j dq) = 0 := by
    intro Y ff gg hY hff hgg hCM hsel0 hsel1
    obtain ⟨y, hy, y', hy', hyne, hdepth, dq, hdq1, hdq3, hdqg,
      hdepth'⟩ :=
      exists_tag_pair_q72 hq hr hff hgg hCM hsel0 hsel1
    refine ⟨dq, hdq1, hdq3, hdqg, ?_⟩
    have hF := F71_eq_zero_of_diff (p := q) (q := r) (a := 2) (c := 2)
      hq hr hcop hFam71 hY hy hy' hyne hdepth hdepth'
    unfold F71 at hF
    norm_num at hF ⊢
    exact hF
  have htag_r : ∀ (Y : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
      (ff gg : ℕ), Y ∈ Fam → ff = 1 ∨ ff = 2 → gg = 1 ∨ gg = 2 →
      CM65 (Y.image embedH70) →
      sel65 (Y.image embedH70) 0 = {ff} →
      sel65 (Y.image embedH70) 1 = {gg} →
      ∃ dp, 1 ≤ dp ∧ dp ≤ 3 ∧ dp ≠ ff ∧
        (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
          mu71 (p := q) (q := r) (a := 2) (c := 2) (radial71 m) i j
            * kernel71 q i dp * kernel71 r j gg) = 0 := by
    intro Y ff gg hY hff hgg hCM hsel0 hsel1
    obtain ⟨y, hy, y', hy', hyne, hdepth, dp, hdp1, hdp3, hdpf,
      hdepth'⟩ :=
      exists_tag_pair_r72 hq hr hff hgg hCM hsel0 hsel1
    refine ⟨dp, hdp1, hdp3, hdpf, ?_⟩
    have hF := F71_eq_zero_of_diff (p := q) (q := r) (a := 2) (c := 2)
      hq hr hcop hFam71 hY hy hy' hyne hdepth' hdepth
    unfold F71 at hF
    norm_num at hF ⊢
    exact hF
  exact same_profile72 hq hr hqr hf hg hf' hg' hμ00 hμnn htotal
    hsupp (htag_q A f g hA hf hg hCMa hsel0a hsel1a)
    (htag_r A f g hA hf hg hCMa hsel0a hsel1a)
    (htag_q B f' g' hB hf' hg' hCMb hsel0b hsel1b)
    (htag_r B f' g' hB hf' hg' hCMb hsel0b hsel1b)


/-! ## §4 receiver 组装核 -/

/-- `ZMod (2^0)` 只有 0。 -/
theorem zmod_two_pow_zero_eq_zero72 (z : ZMod (2 ^ 0)) : z = 0 := by
  haveI : NeZero (2 ^ 0) := ⟨by norm_num⟩
  have hval : z.val = 0 := by
    have h : z.val < 1 := by simpa using ZMod.val_lt z
    omega
  calc z = ((z.val : ℕ) : ZMod (2 ^ 0)) :=
        (ZMod.natCast_zmod_val z).symm
    _ = 0 := by rw [hval]; simp

/-- 第三轴 digitbox 退化为 `{0}`。 -/
theorem axisBox65_two_zero_empty72 :
    axisBox65 2 0 (∅ : Finset ℕ) = {0} := by
  ext z
  constructor
  · intro _
    rw [Finset.mem_singleton]
    exact zmod_two_pow_zero_eq_zero72 z
  · intro hz
    rw [Finset.mem_singleton] at hz
    subst hz
    apply mem_axisBox65.mpr
    refine ⟨fun e => absurd e.2 (Finset.notMem_empty e.1), ?_⟩
    exact zmod_two_pow_zero_eq_zero72 _

/-- **receiver 组装核**：非空 family、每 member CM 且 sel
单点同为 `{f},{g}`、基数 `q*r` ⇒ 共同 `εq εr` 使每
member `OR68 ∧ TilesWith` 于同一 `compD68 εq εr`，且
CM/sel 单点同。共同谱源取 reflected digitbox
`B0 = axisBox65 q 2 {f} ×ˢ axisBox65 r 2 {g}`
（`lambda65` 只依赖 sel；member 彼此不是谱 mate）。 -/
theorem receiver72 (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (hne : Fam.Nonempty) {f g : ℕ}
    (hmem : ∀ Z ∈ Fam, CM65 (Z.image embedH70) ∧ Z.card = q * r
      ∧ sel65 (Z.image embedH70) 0 = {f}
      ∧ sel65 (Z.image embedH70) 1 = {g}) :
    ∃ εq εr : Bool, ∀ Z ∈ Fam,
      OR68 Z (compD68 (q := q) (r := r) εq εr)
        ∧ TilesWith Z ↑(compD68 (q := q) (r := r) εq εr)
        ∧ CM65 (Z.image embedH70)
        ∧ sel65 (Z.image embedH70) 0 = {f}
        ∧ sel65 (Z.image embedH70) 1 = {g} := by
  classical
  obtain ⟨A0, hA0⟩ := hne
  set B0 : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)) :=
    axisBox65 q 2 {f} ×ˢ axisBox65 r 2 {g} with hB0
  -- lambda65 只依赖 sel：每 member 的 lambda = B0 的 embed
  have hlambda : ∀ Z ∈ Fam,
      lambda65 (Z.image embedH70) = B0.image embedH70 := by
    intro Z hZ
    obtain ⟨-, -, hsel0, hsel1⟩ := hmem Z hZ
    ext w
    constructor
    · intro hw
      rw [lambda65, hsel0, hsel1, sel65_third_empty70,
        axisBox65_two_zero_empty72] at hw
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hw
      obtain ⟨h2', h3⟩ := Finset.mem_product.mp h2
      rw [Finset.mem_singleton] at h3
      apply Finset.mem_image.mpr
      refine ⟨(w.1, w.2.1), ?_, ?_⟩
      · rw [hB0]
        exact Finset.mem_product.mpr ⟨h1, h2'⟩
      · exact Prod.ext rfl (Prod.ext rfl h3.symm)
    · intro hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      rw [hB0] at hz
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz
      rw [lambda65, hsel0, hsel1, sel65_third_empty70,
        axisBox65_two_zero_empty72]
      exact Finset.mem_product.mpr
        ⟨h1, Finset.mem_product.mpr
          ⟨h2, Finset.mem_singleton.mpr rfl⟩⟩
  -- 每 member 与 B0 谱对
  have hspec : ∀ Z ∈ Fam,
      SquareBatch4D.IsSpectralPair₂₂ Z B0 := by
    intro Z hZ
    apply spectralPair_embed70.mp
    rw [← hlambda Z hZ]
    exact isSpectralPair_lambda65 hq hr (by norm_num) (hmem Z hZ).1
  -- B0 自身 CM、基数 q*r（mate_reflected）
  obtain ⟨hCMa0, hcarda0, -, -⟩ := hmem A0 hA0
  obtain ⟨-, hCMB0, -, -, hcardB0⟩ :=
    mate_reflected_cm_square71 hq hr hqr hCMa0 hcarda0
      (hspec A0 hA0)
  obtain ⟨εq, εr, hε⟩ :=
    exists_common_compD71 hq hr hqr hCMB0 hcardB0
  refine ⟨εq, εr, fun Z hZ => ?_⟩
  obtain ⟨hCM, -, hsel0, hsel1⟩ := hmem Z hZ
  obtain ⟨hOR, hTiles⟩ :=
    hε Z (SquareBatch4D.spectralPair₂₂_symm (hspec Z hZ))
  exact ⟨hOR, hTiles, hCM, hsel0, hsel1⟩

/-- **h45 组装（B4 版）**：`WeightedFamily45 m (q*r) Fam`
非空，每 member 有 profile `(f,g)`（sel 单点、基数
`q*r`、混合零、支持 shell 含于 selected 并集——后者即
B2 §1 结论的显式形式，集成点）⇒ 存在共同 `(f,g)` 与
共同 `εq εr`，每 member `OR68 ∧ TilesWith` 于同一
`compD68`、CM、sel 单点同。§1 组装 CM、§3 同 profile、
§4 receiver 串联；B3 §2/§3 的每 member profile/混合零
以 `hmem` 显式假设进入。 -/
theorem h45_assembly72 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (hFam : WeightedFamily45 m (q * r) Fam) (hne : Fam.Nonempty)
    (hmem : ∀ Z ∈ Fam, ∃ f g : ℕ,
      (f = 1 ∨ f = 2) ∧ (g = 1 ∨ g = 2) ∧ Z.card = q * r
        ∧ sel65 (Z.image embedH70) 0 = {f}
        ∧ sel65 (Z.image embedH70) 1 = {g}
        ∧ (∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
            addOrderOf ξ.1 = q ^ f → addOrderOf ξ.2 = r ^ g →
            fourierH70 Z ξ = 0)
        ∧ (∀ i j : ℕ, i ≤ 2 → j ≤ 2 → (i, j) ≠ (0, 0) →
            mu71 (p := q) (q := r) (a := 2) (c := 2)
                (radial71 m) i j = 0 ∨ i = f ∨ j = g)) :
    ∃ εq εr : Bool, ∃ f g : ℕ, ∀ Z ∈ Fam,
      OR68 Z (compD68 (q := q) (r := r) εq εr)
        ∧ TilesWith Z ↑(compD68 (q := q) (r := r) εq εr)
        ∧ CM65 (Z.image embedH70)
        ∧ sel65 (Z.image embedH70) 0 = {f}
        ∧ sel65 (Z.image embedH70) 1 = {g} := by
  classical
  have hne' := hne
  obtain ⟨A0, hA0⟩ := hne
  obtain ⟨f0, g0, hf0, hg0, hcard0, hsel00, hsel10, hmixed0,
    hsupp0⟩ := hmem A0 hA0
  have hCM0 : CM65 (A0.image embedH70) :=
    cm65_of_profile72 hq hr hf0 hg0 hcard0 hsel00 hsel10 hmixed0
  -- 每 member 与 A0 同 profile
  have hmem' : ∀ Z ∈ Fam, CM65 (Z.image embedH70)
      ∧ Z.card = q * r ∧ sel65 (Z.image embedH70) 0 = {f0}
      ∧ sel65 (Z.image embedH70) 1 = {g0} := by
    intro Z hZ
    obtain ⟨f, g, hf, hg, hcard, hsel0, hsel1, hmixed, hsupp⟩ :=
      hmem Z hZ
    have hCM : CM65 (Z.image embedH70) :=
      cm65_of_profile72 hq hr hf hg hcard hsel0 hsel1 hmixed
    obtain ⟨hff, hgg⟩ := same_profile_of_family72 hq hr hqr hFam
      hA0 hZ hf0 hg0 hf hg hCM0 hsel00 hsel10 hCM hsel0 hsel1
      (fun i j hi hj hne => by
        rcases hsupp0 i j hi hj hne with h | h | h
        · exact Or.inl h
        · rcases hsupp i j hi hj hne with h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨Or.inl h, Or.inl h'⟩
          · exact Or.inr ⟨Or.inl h, Or.inr h'⟩
        · rcases hsupp i j hi hj hne with h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨Or.inr h, Or.inl h'⟩
          · exact Or.inr ⟨Or.inr h, Or.inr h'⟩)
    exact ⟨hCM, hcard, by rw [hsel0, ← hff], by rw [hsel1, ← hgg]⟩
  obtain ⟨εq, εr, hε⟩ := receiver72 hq hr hqr hne' hmem'
  exact ⟨εq, εr, f0, g0, hε⟩

/-- 回归例（真调用）：单 member profile + 混合零经 §1
组装 CM、§4 receiver 得共同 complement 结论。 -/
theorem example72_b4 (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {f g : ℕ}
    (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    (hcard : A.card = q * r)
    (hsel0 : sel65 (A.image embedH70) 0 = {f})
    (hsel1 : sel65 (A.image embedH70) 1 = {g})
    (hmixed : ∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
      addOrderOf ξ.1 = q ^ f → addOrderOf ξ.2 = r ^ g →
      fourierH70 A ξ = 0) :
    ∃ εq εr : Bool,
      OR68 A (compD68 (q := q) (r := r) εq εr)
        ∧ TilesWith A ↑(compD68 (q := q) (r := r) εq εr)
        ∧ CM65 (A.image embedH70) := by
  have hCM : CM65 (A.image embedH70) :=
    cm65_of_profile72 hq hr hf hg hcard hsel0 hsel1 hmixed
  obtain ⟨εq, εr, hε⟩ := receiver72 hq hr hqr
    (Fam := {A}) ⟨A, rfl⟩
    (fun Z hZ => by
      rw [Set.mem_singleton_iff] at hZ
      subst hZ
      exact ⟨hCM, hcard, hsel0, hsel1⟩)
  obtain ⟨hOR, hTiles, hCM', -, -⟩ := hε A rfl
  exact ⟨εq, εr, hOR, hTiles, hCM'⟩

#check @cm65_of_profile72
#check @exists_tag_pair_q72
#check @exists_tag_pair_r72
#check @one_agree_col72
#check @both_differ_aux72
#check @same_profile72
#check @same_profile_of_family72
#check @receiver72
#check @h45_assembly72
#check @example72_b4

#print axioms cm65_of_profile72
#print axioms exists_tag_pair_q72
#print axioms exists_tag_pair_r72
#print axioms one_agree_col72
#print axioms both_differ_aux72
#print axioms same_profile72
#print axioms same_profile_of_family72
#print axioms receiver72
#print axioms h45_assembly72
#print axioms example72_b4



/-! ## §5 batch73 B 线续接：actual h45 unconditional + consumer

B3 `member_profile73`（T1/T2 + §1 orientation）喂
`h45_assembly72` 的 `hmem`，得共同 `(f,g)`、共同
`εq εr`、每 member `OR68 ∧ TilesWith ∧ CM65 ∧ sel 单点同`；
空 family 平凡。由此 discharge note222 的 `h45` 槽位
（原签名逐字）、full-fibre 子类、以及
`note222_forward72` 的 h45-free 版（残余原五接口
`h23/h32/hquota/horEven/horOdd`，不降前提）。 -/

open PaqBRC.SquareBatch72B3
open PaqBRC.SquareBatch69A1
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch72A1

/-- **actual h45（common profile 形，unconditional）**：
`WeightedFamily45 m (q*r) Fam`（任意不同素数 `q r` 含 2、
任意 family 含空）⇒ 共同 `εq εr f g` 使每 member
`OR68 ∧ TilesWith` 于同一 `compD68 εq εr`、`CM65`、
sel 单点同 `{f},{g}`。 -/
theorem h45_common73 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (hFam : WeightedFamily45 m (q * r) Fam) :
    ∃ εq εr : Bool, ∃ f g : ℕ, ∀ Z ∈ Fam,
      OR68 Z (compD68 (q := q) (r := r) εq εr)
        ∧ TilesWith Z ↑(compD68 (q := q) (r := r) εq εr)
        ∧ CM65 (Z.image embedH70)
        ∧ sel65 (Z.image embedH70) 0 = {f}
        ∧ sel65 (Z.image embedH70) 1 = {g} := by
  by_cases hne : Fam.Nonempty
  · exact h45_assembly72 hq hr hqr hFam hne
      (fun Z hZ => member_profile73 hq hr hqr hFam hZ)
  · refine ⟨false, false, 1, 1, fun Z hZ => ?_⟩
    exact absurd ⟨Z, hZ⟩ hne

/-- **actual h45（note222 原签名，unconditional）**：
`∀ m Fam, WeightedFamily45 m (q*r) Fam → ∃ εq εr,
∀ Z ∈ Fam, OR68 Z (compD68 εq εr)`。 -/
theorem h45_original73 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) :
    ∀ (m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ)
      (Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))),
      WeightedFamily45 m (q * r) Fam →
      ∃ εq εr : Bool, ∀ Z ∈ Fam,
        OR68 Z (compD68 (q := q) (r := r) εq εr) := by
  intro m Fam hFam
  obtain ⟨εq, εr, f, g, h⟩ := h45_common73 hq hr hqr hFam
  exact ⟨εq, εr, fun Z hZ => (h Z hZ).1⟩

/-- **full-fibre consumer（h45 已 discharge）**：
`hquota` 原签名保留 ⇒ 有 full binary fibre 的 even
source 满足 `horEven` 形（`horEven_fullFibre70` 真消费，
h45 槽位由 `h45_original73` 供给）。 -/
theorem horEven_fullFibre73 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r) :
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      (∃ h₀ : ZMod (q ^ 2) × ZMod (r ^ 2),
        (h₀.1, h₀.2, (0 : ZMod 2)) ∈ S ∧
        (h₀.1, h₀.2, (1 : ZMod 2)) ∈ S) →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr) :=
  horEven_fullFibre70 (h45_original73 hq hr hqr) hquota

/-- 回归例（真调用）：单 member family 经
`h45_common73` 得共同 complement OR/TilesWith/CM。 -/
theorem example73_b4 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hFam : WeightedFamily45 m (q * r) {A}) :
    ∃ εq εr : Bool,
      OR68 A (compD68 (q := q) (r := r) εq εr)
        ∧ TilesWith A ↑(compD68 (q := q) (r := r) εq εr)
        ∧ CM65 (A.image embedH70) := by
  obtain ⟨εq, εr, f, g, h⟩ := h45_common73 hq hr hqr hFam
  obtain ⟨hOR, hTiles, hCM, -, -⟩ := h A rfl
  exact ⟨εq, εr, hOR, hTiles, hCM⟩


/-- **note222 正向（h45-free 版，batch73）**：
`note222_forward72` 的结论逐字，`h45` 槽位由
`h45_original73` discharge；残余原五接口
`h23/h32/hquota/horEven/horOdd` 本体未闭合，
不标双向全过。 -/
theorem note222_forward73 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (h23 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 →
      p ≠ 3 → ∀ S : Finset (Red 2 3 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀
              (sliceH Y j))
    (h32 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 →
      p ≠ 3 → ∀ S : Finset (Red 3 2 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)),
          ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀
              (sliceH Y j))
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r)
    (horEven : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr))
    (horOdd : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y →
        OR68 (projH Y)
          (compD68 (q := q) (r := r) εq εr)) :
    ((SquareBatch52A.FKMSOdd23 ∧
    (∀ S : Finset (Red q r 2), S.Nonempty →
        ∃ C : Set (Red q r 2),
          ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
            TilesWith Y C) ∧
    (∀ (X B : Finset (CRTBox.Crt q r 2 2 2 1)),
        SquareBatch65A1.CM65 X → IsSpectralPair X B →
        SquareBatch65A1.MateCover65 X B →
        TilesWith B ↑(SquareBatch65A1.dBox65 X)) ∧
    ∀ (εq εr : Bool)
        {X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))},
        X.card = q * r →
        OR68 X (compD68 (q := q) (r := r) εq εr) →
        TilesWith X ↑(compD68 (q := q) (r := r) εq εr)) ∧
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      (∃ h₀ : ZMod (q ^ 2) × ZMod (r ^ 2),
        (h₀.1, h₀.2, (0 : ZMod 2)) ∈ S ∧
        (h₀.1, h₀.2, (1 : ZMod 2)) ∈ S) →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr)) ∧
    (∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red 2 3 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        (∃ Y : Finset (Red 2 3 p), IsSpectralPair S Y) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∃ D : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
            (A₀.card = 3 ∨ A₀.card = 6) ∧
              CM65 (A₀.image embedH70) ∧
              ∀ Y : Finset (Red 2 3 p),
                IsSpectralPair S Y → ∀ j : ZMod p,
                OR68 (sliceH Y j) D ∧
                  TilesWith (sliceH Y j) ↑D) ∧
    (∀ S : Finset (Red q r 2),
      (∃ A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        CM65 (A.image embedH70) ∧ A.card = q * r ∧
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2,
          SquareBatch4D.IsSpectralPair₂₂ A (sliceH Y j)) →
      ∃ εq εr : Bool,
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr)) :=
  note222_forward72 hq hr hq2 hr2 hqr h23 h32 hquota
    horEven horOdd (h45_original73 hq hr hqr)

#check @h45_common73
#check @h45_original73
#check @horEven_fullFibre73
#check @note222_forward73
#check @example73_b4

#print axioms h45_common73
#print axioms h45_original73
#print axioms horEven_fullFibre73
#print axioms note222_forward73
#print axioms example73_b4

end PaqBRC.SquareBatch72B4
