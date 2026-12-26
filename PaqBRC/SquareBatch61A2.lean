module

public import PaqBRC.SquareBatch60A2
public import PaqBRC.SquareBatch60A1

@[expose] public section

/-!
# 三平方 batch61 项 61A2：Bell 10.13/10.14、Odd23 与 BinaryClose 剩余供给

派单：batch61（对方 commit `04c66c8`，基线 batch60 `b9e3e17`）61A2，
A2a / A2b / A2c。消费 60A2 `digitB_certificate_iff60`、
`digitB_tiles_of_marking60`、`partner_proj_injective60`、
`exists_common_odd23_of_marking_inputs60`、
`exists_common_binaryClose_of_inputs60` 与 60A1
`bell_10_11_reduced23`。

## 核心审计结论（hmark 过强，精确反例）

60A2 组装的基数 6 输入 `hmark`（标记范围 `Ŝ` 处处非零）
对任意六点岸**不成立**，即使岸有真实谱伙伴：子群岸
`H = {0,2} ×ˢ {0,3,6} ×ˢ {0} ⊆ Red 2 3 p` 基数 6、
有真实伙伴 `{0,1} ×ˢ {0,1,2} ×ˢ {0}`，但
`Ŝ(1,0,0) = 0` 而 `(1,0,0)` 在 Mark2 标记范围内
（§1 真证）。故 Bell 10.13 的一致标记不能无条件喂给
`digitB` 证书；原共同补集结论须先分流：

* **空伙伴支**：无真实伙伴时任一 `C` 空真服务全族（§1）；
* **周期支**：`S` 有二阶周期 `(2,0,0)` 或三阶周期
  `(0,3,0)`（`Red 2 3 p` 中二/三阶元的全部可能，
  59A2 分类）时，商岸基数 3 / 2，商岸共补集（55A 三点 /
  本文件 §2 二点）经切片回提给原岸同一共补集（§3/§4）。
  反例岸 `H` 两周期皆有，落此支，且另有显式打包证书
  `{0,2} ×ˢ {0,3,6} ×ˢ univ`（§1）；
* **非周期 + 有伙伴支**：剩余恰为 Bell 10.13/10.14 本体
  ——非周期六点岸有真实伙伴 ⇒ 标记范围非零。本文件以
  精确显式输入登记此支并完成组装（§5），不冒充已证、
  不新造 Prop。

## A2b / A2c 落点

* `6p` 全纤维支的商岸六点证书输入弱化：商岸
  `embedShore S₀` 周期（二/三阶）时共补集由 §3/§4 直接
  给出，不再需要打包证书假设（§6）；`3p` 全纤维支已由
  59A2 核销，非全纤维 primitive aperiodic `3p/6p` 本体
  仍残余。
* 60A1 `bell_10_11_reduced23` 在 `n = 36` 的周期元分类
  消费：reduced 六点对的周期元必为 `18` 或 `12/24`
  （§6），与商岸周期支的 `(2,0,0)/(0,3,0)` 形对应登记；
  CRT 搬运本身未做，不冒充。
* BinaryClose `qr` 支同理审计：`Red 3 5 2` 子群岸
  `{0,3,6} ×ˢ {0,5,10,15,20} ×ˢ {0}` 基数 `15 = qr`、
  有真实伙伴、数字标记形 Fourier 非零不成立，但有显式
  打包证书给全族共补集（§7）；`2qr` 的 `(0,0,1)` 周期支
  等价于全纤维形，商岸 `qr` 共补集输入精确登记（§7）。
  非周期 `qr/2qr` 本体仍残余。

顶层双向仍条件，不标过 Lean；不恢复已证假
`CertificateSupplyOdd23/BinaryClose`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch61A2

open Finset
open PaqBRC.SquareMissing

/-! ## §0 一轴字符和助手 -/

/-- `∑ a ∈ {0,2} ⊆ ZMod 4, χ(a·d) = 1 + χ(2d)`。 -/
theorem sum_pair_char61 (d : ZMod (2 ^ 2)) :
    (∑ a ∈ ({0, 2} : Finset (ZMod (2 ^ 2))),
      ZMod.stdAddChar (a * d)) = 1 + ZMod.stdAddChar (2 * d) := by
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  simp

/-- `d ∈ {1,3}`（奇）⇒ `{0,2}` 字符和为零。 -/
theorem sum_pair_char_eq_zero61 {d : ZMod (2 ^ 2)}
    (hd : d ∈ ({1, 3} : Finset (ZMod (2 ^ 2)))) :
    (∑ a ∈ ({0, 2} : Finset (ZMod (2 ^ 2))),
      ZMod.stdAddChar (a * d)) = 0 := by
  rw [sum_pair_char61]
  have h2d : 2 * d = 2 := by
    have hcases : ∀ a : ZMod (2 ^ 2),
        a ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) → 2 * a = 2 := by
      decide
    exact hcases d hd
  rw [h2d, SquareBatch60A1.stdAddChar_eq_neg_one (by decide)
    (by decide)]
  norm_num

/-- `d ∈ {0,2}`（偶）⇒ `{0,2}` 字符和为 `2`。 -/
theorem sum_pair_char_eq_two61 {d : ZMod (2 ^ 2)}
    (hd : d ∈ ({0, 2} : Finset (ZMod (2 ^ 2)))) :
    (∑ a ∈ ({0, 2} : Finset (ZMod (2 ^ 2))),
      ZMod.stdAddChar (a * d)) = 2 := by
  rw [sum_pair_char61]
  have h2d : 2 * d = 0 := by
    have hcases : ∀ a : ZMod (2 ^ 2),
        a ∈ ({0, 2} : Finset (ZMod (2 ^ 2))) → 2 * a = 0 := by
      decide
    exact hcases d hd
  rw [h2d]
  simp
  norm_num

/-- `∑ b ∈ {0,3,6} ⊆ ZMod 9, χ(b·d) = 1 + ζ + ζ²`，
`ζ = χ(3d)`。 -/
theorem sum_triple_char61 (d : ZMod (3 ^ 2)) :
    (∑ b ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))),
      ZMod.stdAddChar (b * d)) =
      1 + ZMod.stdAddChar (3 * d) + (ZMod.stdAddChar (3 * d)) ^ 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have h6 : ZMod.stdAddChar (6 * d) =
      (ZMod.stdAddChar (3 * d)) ^ 2 := by
    have he : (6 : ZMod (3 ^ 2)) * d = 3 * d + 3 * d := by ring
    rw [he, AddChar.map_add_eq_mul]
    exact (pow_two _).symm
  rw [h6]
  simp
  ring

/-- `d ∉ {0,3,6}` ⇒ `{0,3,6}` 字符和为零
（`ζ = χ(3d)` 是非平凡三阶单位根）。 -/
theorem sum_triple_char_eq_zero61 {d : ZMod (3 ^ 2)}
    (hd : d ∉ ({0, 3, 6} : Finset (ZMod (3 ^ 2)))) :
    (∑ b ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))),
      ZMod.stdAddChar (b * d)) = 0 := by
  rw [sum_triple_char61]
  set ζ : ℂ := ZMod.stdAddChar (3 * d) with hζ
  have h3d : 3 * d ≠ 0 := by
    have hcases : ∀ a : ZMod (3 ^ 2), 3 * a = 0 →
        a ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by decide
    exact fun h => hd (hcases d h)
  have hζ1 : ζ ≠ 1 := by
    intro e
    apply h3d
    apply ZMod.injective_stdAddChar
    rw [← hζ, e]
    simp
  have hζ3 : ζ ^ 3 = 1 := by
    rw [hζ, ← AddChar.map_nsmul_eq_pow]
    have he : (3 : ℕ) • (3 * d) = 0 := by
      rw [nsmul_eq_mul]
      have h9 : ((9 : ℕ) : ZMod (3 ^ 2)) = 0 := by decide
      calc ((3 : ℕ) : ZMod (3 ^ 2)) * (3 * d)
          = ((9 : ℕ) : ZMod (3 ^ 2)) * d := by push_cast; ring
      _ = 0 := by rw [h9, zero_mul]
    rw [he]
    simp
  have hfact : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by
    have he : (ζ - 1) * (1 + ζ + ζ ^ 2) = ζ ^ 3 - 1 := by ring
    rw [he, hζ3, sub_self]
  rcases mul_eq_zero.mp hfact with h | h
  · exact absurd (sub_eq_zero.mp h) hζ1
  · exact h

/-- `d ∈ {0,3,6}` ⇒ `{0,3,6}` 字符和为 `3`。 -/
theorem sum_triple_char_eq_three61 {d : ZMod (3 ^ 2)}
    (hd : d ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2)))) :
    (∑ b ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))),
      ZMod.stdAddChar (b * d)) = 3 := by
  rw [sum_triple_char61]
  have h3d : 3 * d = 0 := by
    have hcases : ∀ a : ZMod (3 ^ 2),
        a ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) → 3 * a = 0 := by
      decide
    exact hcases d hd
  rw [h3d]
  simp
  norm_num

/-! ## §1 A2a：空伙伴支 + `hmark` 过强反例岸 -/

/-- **空伙伴支**：固定岸无真实谱伙伴时，任一补集
（取 `∅`）空真服务全族。原共同补集结论的空伴支，
不依赖标记。 -/
theorem exists_common_of_no_partner61 {m n k : ℕ} [NeZero m]
    [NeZero n] [NeZero k] {S : Finset (ZMod m × ZMod n × ZMod k)}
    (hno : ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
      ¬ IsSpectralPair S Y) :
    ∃ C : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair S Y → TilesWith Y C :=
  ⟨∅, fun Y hs => absurd hs (hno Y)⟩

/-- 子群反例岸 `H = {0,2} ×ˢ {0,3,6} ×ˢ {0} ⊆ Red 2 3 p`：
二/三阶周期皆有，标记范围 Fourier 非零不成立。 -/
def shoreH61 (p : ℕ) : Finset (Red 2 3 p) :=
  ({0, 2} : Finset (ZMod (2 ^ 2))) ×ˢ
    ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ {0}

/-- 反例岸的真实伙伴 `{0,1} ×ˢ {0,1,2} ×ˢ {0}`。 -/
def partnerH61 (p : ℕ) : Finset (Red 2 3 p) :=
  ({0, 1} : Finset (ZMod (2 ^ 2))) ×ˢ
    ({0, 1, 2} : Finset (ZMod (3 ^ 2))) ×ˢ {0}

theorem card_shoreH61 (p : ℕ) : (shoreH61 p).card = 6 := by
  unfold shoreH61
  rw [Finset.card_product, Finset.card_product,
    show ({0, 2} : Finset (ZMod (2 ^ 2))).card = 2 from by decide,
    show ({0, 3, 6} : Finset (ZMod (3 ^ 2))).card = 3 from by decide,
    Finset.card_singleton]

theorem card_partnerH61 (p : ℕ) : (partnerH61 p).card = 6 := by
  unfold partnerH61
  rw [Finset.card_product, Finset.card_product,
    show ({0, 1} : Finset (ZMod (2 ^ 2))).card = 2 from by decide,
    show ({0, 1, 2} : Finset (ZMod (3 ^ 2))).card = 3 from by decide,
    Finset.card_singleton]

/-- **标记范围非零不成立**：`Ŝ_H(1,0,0) = 0`，而
`(1,0,0)` 的第一坐标 `1 ∈ {1,3}`、第二坐标
`0 ∈ {0,1,2,7,8}`，正在 60A2 `hmark` 的 Mark2 范围内。 -/
theorem fourier_shoreH61_at_100 {p : ℕ} [NeZero p] :
    SquareBatch53C.fourierSum53 (shoreH61 p) (1, 0, 0) = 0 := by
  unfold shoreH61
  rw [SquareBatch53C.fourierSum53_product,
    sum_pair_char_eq_zero61 (by exact (by decide :
      (1 : ZMod (2 ^ 2)) ∈ ({1, 3} : Finset (ZMod (2 ^ 2)))))]
  simp

/-- **反例岸有真实伙伴**：`(H, {0,1}×ˢ{0,1,2}×ˢ{0})`
是真谱对。故 `hmark` 过强不是空伙伴现象：
有伙伴也不能推出标记范围非零，周期支必须先分流。 -/
theorem spectral_shoreH61 {p : ℕ} [NeZero p] :
    IsSpectralPair (shoreH61 p) (partnerH61 p) := by
  refine ⟨by rw [card_shoreH61, card_partnerH61], ?_⟩
  intro y hy z hz hyz
  rw [SquareBatch13C.gram_eq_sum_char]
  have hy1 : y.1 ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) := by
    have h := hy
    unfold partnerH61 at h
    rw [Finset.mem_product] at h
    exact h.1
  have hz1 : z.1 ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) := by
    have h := hz
    unfold partnerH61 at h
    rw [Finset.mem_product] at h
    exact h.1
  have hy2 : y.2.1 ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) := by
    have h := hy
    unfold partnerH61 at h
    rw [Finset.mem_product, Finset.mem_product] at h
    exact h.2.1
  have hz2 : z.2.1 ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) := by
    have h := hz
    unfold partnerH61 at h
    rw [Finset.mem_product, Finset.mem_product] at h
    exact h.2.1
  have hy3 : y.2.2 = 0 := by
    have h := hy
    unfold partnerH61 at h
    rw [Finset.mem_product, Finset.mem_product] at h
    exact Finset.mem_singleton.mp h.2.2
  have hz3 : z.2.2 = 0 := by
    have h := hz
    unfold partnerH61 at h
    rw [Finset.mem_product, Finset.mem_product] at h
    exact Finset.mem_singleton.mp h.2.2
  have hfourier : (∑ s ∈ shoreH61 p, productChar s (z - y)) =
      SquareBatch53C.fourierSum53 (shoreH61 p) (z - y) := rfl
  rw [hfourier]
  unfold shoreH61
  rw [SquareBatch53C.fourierSum53_product]
  by_cases hd2 : (z - y).2.1 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2)))
  · -- 第二坐标差只能为 0，于是第一坐标差奇
    have hz2y2 : z.2.1 = y.2.1 := by
      have hdec : ∀ a b : ZMod (3 ^ 2),
          a ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
          b ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
          b - a ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) → b = a := by
        decide
      exact hdec y.2.1 z.2.1 hy2 hz2 hd2
    have hz1y1 : z.1 ≠ y.1 := by
      intro h1
      apply hyz
      exact Prod.ext h1.symm (Prod.ext hz2y2.symm (by rw [hy3, hz3]))
    have hd1 : (z - y).1 ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) := by
      have hdec : ∀ a b : ZMod (2 ^ 2),
          a ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) →
          b ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) →
          b ≠ a → b - a ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) := by
        decide
      exact hdec y.1 z.1 hy1 hz1 hz1y1
    rw [sum_pair_char_eq_zero61 hd1]
    simp
  · rw [sum_triple_char_eq_zero61 hd2]
    simp

/-- 反例岸的显式打包证书候选
`{0,2} ×ˢ {0,3,6} ×ˢ univ`（第三轴 range 像形）。 -/
def certH61 (p : ℕ) : Finset (Red 2 3 p) :=
  ({0, 2} : Finset (ZMod (2 ^ 2))) ×ˢ
    ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ
    (Finset.range p).image (fun i : ℕ => (i : ZMod p))

/-- **反例岸有打包证书**：同一补集 `certH61 p` 铺砌
一切真实伙伴。周期/子群支的共同补集不经 `digitB`，
标记失败不等于共同补集失败。 -/
theorem certificate_shoreH61 {p : ℕ} [NeZero p] :
    SquareBatch53C.PackingCertificate53 (shoreH61 p) (certH61 p) := by
  constructor
  · have hinj : Set.InjOn (fun i : ℕ => (i : ZMod p))
        ↑(Finset.range p) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      have hva : ((a : ZMod p)).val = a := ZMod.val_natCast_of_lt ha
      have hvb : ((b : ZMod p)).val = b := ZMod.val_natCast_of_lt hb
      have hv := congrArg ZMod.val hab
      rw [hva, hvb] at hv
      exact hv
    have hcardC : (certH61 p).card = 6 * p := by
      unfold certH61
      rw [Finset.card_product, Finset.card_product,
        Finset.card_image_of_injOn hinj, Finset.card_range,
        show ({0, 2} : Finset (ZMod (2 ^ 2))).card = 2 from by decide,
        show ({0, 3, 6} : Finset (ZMod (3 ^ 2))).card = 3 from
          by decide]
      ring
    have hG : Nat.card (Red 2 3 p) = 36 * p := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
      ring
    rw [card_shoreH61, hcardC, hG]
    ring
  · intro c hc c' hc' _
    have hc1 : c.1 ∈ ({0, 2} : Finset (ZMod (2 ^ 2))) := by
      have h := hc
      unfold certH61 at h
      rw [Finset.mem_product] at h
      exact h.1
    have hc1' : c'.1 ∈ ({0, 2} : Finset (ZMod (2 ^ 2))) := by
      have h := hc'
      unfold certH61 at h
      rw [Finset.mem_product] at h
      exact h.1
    have hc2 : c.2.1 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by
      have h := hc
      unfold certH61 at h
      rw [Finset.mem_product, Finset.mem_product] at h
      exact h.2.1
    have hc2' : c'.2.1 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by
      have h := hc'
      unfold certH61 at h
      rw [Finset.mem_product, Finset.mem_product] at h
      exact h.2.1
    have hd1 : (c - c').1 ∈ ({0, 2} : Finset (ZMod (2 ^ 2))) := by
      have hdec : ∀ a b : ZMod (2 ^ 2),
          a ∈ ({0, 2} : Finset (ZMod (2 ^ 2))) →
          b ∈ ({0, 2} : Finset (ZMod (2 ^ 2))) →
          a - b ∈ ({0, 2} : Finset (ZMod (2 ^ 2))) := by decide
      exact hdec c.1 c'.1 hc1 hc1'
    have hd2 : (c - c').2.1 ∈
        ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by
      have hdec : ∀ a b : ZMod (3 ^ 2),
          a ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) →
          b ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) →
          a - b ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by decide
      exact hdec c.2.1 c'.2.1 hc2 hc2'
    unfold shoreH61
    rw [SquareBatch53C.fourierSum53_product,
      sum_pair_char_eq_two61 hd1, sum_triple_char_eq_three61 hd2]
    simp

/-- 反例岸全族共补集（证书形，真消费）。 -/
theorem exists_common_shoreH61 {p : ℕ} [NeZero p] :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p),
        IsSpectralPair (shoreH61 p) Y → TilesWith Y C :=
  SquareBatch53C.exists_common_of_certificate
    ⟨certH61 p, certificate_shoreH61⟩

/-! ## §2 二点固定岸共补集（55A 三点形的二点版） -/

/-- **二点固定岸共补集（完全无条件）**：`|S| = 2` ⇒
存在只依赖 `S` 的同一补集铺砌一切真实伙伴。
`C = {c | χ(c) = r(χ(c)²)}`，`χ` 由 `S` 两点之差定义，
`r` 固定平方根选择（与伙伴无关）。三阶周期六点岸的
商岸（基数 2）回提输入。 -/
theorem exists_common_complement_card_two61 {m n k : ℕ}
    [NeZero m] [NeZero n] [NeZero k]
    {S : Finset (ZMod m × ZMod n × ZMod k)} (hS : S.card = 2) :
    ∃ C : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair S Y → TilesWith Y C := by
  classical
  obtain ⟨a, b, hab, hSeq⟩ := Finset.card_eq_two.mp hS
  have ha : a ∈ S := by rw [hSeq]; simp
  have hb : b ∈ S := by rw [hSeq]; simp [hab]
  set χ : ZMod m × ZMod n × ZMod k → ℂ :=
    SquareBatch55A.shoreChar a b with hχdef
  have hχne : ∀ y, χ y ≠ 0 :=
    fun y => SquareBatch55A.shoreChar_ne_zero a b y
  have hchoice : ∀ v : ℂ, ∃ z : ℂ,
      (∃ t : ZMod m × ZMod n × ZMod k, χ t ^ 2 = v) →
        z ∈ Set.range χ ∧ z ^ 2 = v := by
    intro v
    by_cases hv : ∃ t : ZMod m × ZMod n × ZMod k, χ t ^ 2 = v
    · obtain ⟨t, ht⟩ := hv
      exact ⟨χ t, fun _ => ⟨⟨t, rfl⟩, ht⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose r hr using hchoice
  refine ⟨{c | χ c = r (χ c ^ 2)}, fun Y hs => ?_⟩
  have hYcard : Y.card = 2 := by rw [← hs.card_eq, hS]
  obtain ⟨y0, y1, hy01, hYeq⟩ := Finset.card_eq_two.mp hYcard
  have horth := hs.symm.orthogonal a ha b hb hab
  have hsum : (∑ y ∈ Y, χ y) = 0 := by
    have h2 : Selector.gram productChar Y a b = ∑ y ∈ Y, χ y := by
      unfold Selector.gram
      exact Finset.sum_congr rfl
        (fun y _ => SquareBatch55A.star_mul_productChar55 y a b)
    rw [h2] at horth
    exact horth
  have hχy1 : χ y1 = -χ y0 := by
    rw [hYeq, Finset.sum_insert (by simp [hy01]),
      Finset.sum_singleton] at hsum
    linear_combination hsum
  have hχinj : Set.InjOn χ ↑Y := by
    intro y hy y' hy' hχ
    rw [hYeq] at hy hy'
    simp only [Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hy hy'
    rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
    · rfl
    · exfalso
      rw [hχy1] at hχ
      exact hχne _ (by linear_combination hχ / 2)
    · exfalso
      rw [hχy1] at hχ
      exact hχne _ (by linear_combination -hχ / 2)
    · rfl
  intro x
  set θ : ℂ := χ x ^ 2 / χ y0 ^ 2 with hθdef
  have hθrange : ∃ t : ZMod m × ZMod n × ZMod k, χ t ^ 2 = θ := by
    refine ⟨x - y0, ?_⟩
    rw [hχdef]
    rw [SquareBatch55A.shoreChar_sub, div_pow, hθdef]
  obtain ⟨⟨_t, _ht⟩, hr2⟩ := hr θ hθrange
  have hr0 : r θ ≠ 0 := by
    intro e
    rw [e] at hr2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hr2
    rw [hθdef] at hr2
    exact div_ne_zero (pow_ne_zero 2 (hχne x))
      (pow_ne_zero 2 (hχne y0)) hr2.symm
  set s : ℂ := χ x / r θ with hsdef
  have hs2 : s ^ 2 = χ y0 ^ 2 := by
    rw [hsdef, div_pow, hr2, hθdef]
    field_simp [pow_ne_zero 2 (hχne x), pow_ne_zero 2 (hχne y0)]
    exact mul_div_cancel_left₀ _ (hχne x)
  obtain ⟨yi, hyi, hχyi⟩ : ∃ yi ∈ Y, χ yi = s := by
    have hfact : (s - χ y0) * (s + χ y0) = 0 := by
      have he : (s - χ y0) * (s + χ y0) = s ^ 2 - χ y0 ^ 2 := by
        ring
      rw [he, hs2, sub_self]
    rcases mul_eq_zero.mp hfact with h | h
    · exact ⟨y0, by rw [hYeq]; simp,
        by rw [← sub_eq_zero.mp h]⟩
    · refine ⟨y1, by rw [hYeq]; simp [hy01], ?_⟩
      rw [hχy1]
      have : s = -χ y0 := by linear_combination h
      rw [this]
  have hc_mem : x - yi ∈ {c | χ c = r (χ c ^ 2)} := by
    show χ (x - yi) = r (χ (x - yi) ^ 2)
    have hχsub : ∀ u v, χ (u - v) = χ u / χ v := by
      intro u v
      rw [hχdef]
      exact SquareBatch55A.shoreChar_sub a b u v
    have hχc : χ (x - yi) = r θ := by
      rw [hχsub, hχyi, hsdef]
      field_simp [hr0, hχne x]
    have hθc : χ (x - yi) ^ 2 = θ := by
      rw [hχsub, div_pow, hθdef]
      congr 1
      rw [hχyi]
      rcases (by
        have hfact : (s - χ y0) * (s + χ y0) = 0 := by
          have he : (s - χ y0) * (s + χ y0) =
              s ^ 2 - χ y0 ^ 2 := by ring
          rw [he, hs2, sub_self]
        exact mul_eq_zero.mp hfact) with h | h
      · rw [sub_eq_zero.mp h]
      · have : s = -χ y0 := by linear_combination h
        rw [this]
        ring
    rw [hθc, hχc]
  refine ⟨(⟨yi, hyi⟩, ⟨x - yi, hc_mem⟩), add_sub_cancel yi x, ?_⟩
  rintro ⟨⟨y, hy⟩, ⟨c, hc⟩⟩ hsum_yx
  have hcy : c = x - y := by
    have h2 : y + c = x := hsum_yx
    rw [← h2]
    exact (add_sub_cancel_left y c).symm
  have hχsub : ∀ u v, χ (u - v) = χ u / χ v := by
    intro u v
    rw [hχdef]
    exact SquareBatch55A.shoreChar_sub a b u v
  have hχy2 : χ y ^ 2 = χ y0 ^ 2 := by
    rw [hYeq] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rfl
    · rw [hχy1]
      ring
  have hχc : χ c = r θ := by
    have hc2 : χ c = r (χ c ^ 2) := hc
    have hθc : χ c ^ 2 = θ := by
      rw [hcy, hχsub, div_pow, hχy2, hθdef]
    rw [hc2, hθc]
  have hχy : χ y = s := by
    have h2 : χ (x - y) = r θ := by rw [← hcy]; exact hχc
    rw [hχsub] at h2
    rw [hsdef, eq_div_iff hr0, ← h2]
    field_simp [hχne y]
  have hy_eq : y = yi := hχinj hy hyi (by rw [hχy, hχyi])
  refine Prod.ext (Subtype.ext hy_eq) (Subtype.ext ?_)
  show c = x - yi
  rw [hcy, hy_eq]

/-! ## §3 周期支切片回提（抽象形 + 二阶周期） -/

/-- **切片回提（共同补集形）**：固定岸 `S` 的伙伴按
`key` 切片、经 `reset` 重置后与商岸 `D` 成真谱对
（正交性 `horth` + 总计数强迫每片基数 `= |D|`），
`D` 的全族共补集 `C₀` 回提为 `S` 的同一共补集
`{c | reset c ∈ C₀ ∧ good c}`。`good` 是周期子群的
对偶条件（补集元须落在周期方向的零片），
`hreset_add/hkey_good/hgood_sub` 是其字面坐标事实，
在二/三阶周期实例中逐项 `decide` 真证。 -/
theorem exists_common_of_slice_pullback61 {p : ℕ} [NeZero p]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S D : Finset (Red 2 3 p)}
    {reset : Red 2 3 p → Red 2 3 p} {key : Red 2 3 p → ι}
    {good : Red 2 3 p → Prop}
    (hScard : S.card = Fintype.card ι * D.card)
    (hDne : D.Nonempty)
    (horth : ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
      ∀ y ∈ Y, ∀ z ∈ Y, key y = key z → y ≠ z →
        Selector.gram productChar D (reset y) (reset z) = 0)
    (hinj : ∀ y z : Red 2 3 p, key y = key z →
      reset y = reset z → y = z)
    (hkey_good : ∀ y c : Red 2 3 p, good c → key (y + c) = key y)
    (hreset_add : ∀ y c : Red 2 3 p, good c →
      reset (y + c) = reset y + reset c)
    (hgood_sub : ∀ x y : Red 2 3 p, key y = key x → good (x - y))
    (hcommonD : ∃ C₀ : Set (Red 2 3 p),
      ∀ Z : Finset (Red 2 3 p), IsSpectralPair D Z →
        TilesWith Z C₀) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  classical
  obtain ⟨C₀, hC₀⟩ := hcommonD
  refine ⟨{c | reset c ∈ C₀ ∧ good c}, fun Y hs => ?_⟩
  -- 切片定义与基数
  set slice : ι → Finset (Red 2 3 p) := fun i =>
    (Y.filter (fun y => key y = i)).image reset with hslice
  have hcard_slice : ∀ i, (slice i).card =
      (Y.filter (fun y => key y = i)).card := by
    intro i
    rw [hslice]
    simp only []
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_coe,
      Set.mem_setOf_eq] at ha hb
    exact hinj a b (by rw [ha.2, hb.2]) hab
  have horth_slice : ∀ i, ∀ z ∈ slice i, ∀ z' ∈ slice i,
      z ≠ z' → Selector.gram productChar D z z' = 0 := by
    intro i z hz z' hz' hne
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hz'
    simp only [Finset.mem_filter] at hy hy'
    exact horth Y hs y hy.1 y' hy'.1 (by rw [hy.2, hy'.2])
      (fun e => hne (by rw [e]))
  have hle_slice : ∀ i, (slice i).card ≤ D.card := by
    intro i
    have hle := SquareBatch45B.card_le_of_orthogonal45
      (fun (a : slice i) (j : D) => productChar j.1 a.1)
      (by
        intro a a' haa'
        have hne : a.1 ≠ a'.1 := fun e => haa' (Subtype.ext e)
        have hg := horth_slice i a.1 a.2 a'.1 a'.2 hne
        unfold Selector.gram at hg
        rw [← hg]
        exact Finset.sum_coe_sort D
          (fun x => star (productChar x a.1) * productChar x a'.1))
      (by
        intro a
        have hsum : (∑ j : D,
              star (productChar j.1 a.1) * productChar j.1 a.1) =
            (D.card : ℂ) := by
          rw [Finset.sum_coe_sort D
              (fun x => star (productChar x a.1) *
                productChar x a.1),
            Finset.sum_congr rfl (fun j _ =>
              star_mul_self_of_norm_one (productChar_norm j a.1)),
            Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum]
        exact_mod_cast (Finset.card_pos.mpr hDne).ne')
    rwa [Fintype.card_coe, Fintype.card_coe] at hle
  have hsum_slice : (∑ i : ι, (slice i).card) =
      Fintype.card ι * D.card := by
    have h1 : (∑ i : ι, (slice i).card) = Y.card := by
      rw [Finset.sum_congr rfl (fun i _ => hcard_slice i)]
      exact (Finset.card_eq_sum_card_fiberwise
        (s := Y) (t := Finset.univ) (f := key)
        (fun y _ => Finset.mem_univ _)).symm
    rw [h1, ← hs.card_eq, hScard]
  have hcard_slice_eq : ∀ i, (slice i).card = D.card := by
    intro i
    by_contra hne
    have hlt : (slice i).card < D.card :=
      lt_of_le_of_ne (hle_slice i) hne
    have hsum_lt : (∑ i' : ι, (slice i').card) <
        ∑ _i' : ι, D.card :=
      Finset.sum_lt_sum (fun i' _ => hle_slice i')
        ⟨i, Finset.mem_univ i, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      hsum_slice] at hsum_lt
    exact lt_irrefl _ hsum_lt
  have hspectral_slice : ∀ i, IsSpectralPair D (slice i) :=
    fun i => ⟨(hcard_slice_eq i).symm,
      fun z hz z' hz' hne => horth_slice i z hz z' hz' hne⟩
  intro x
  obtain ⟨⟨⟨z, hz⟩, ⟨c₀, hc₀⟩⟩, hsum, huniq⟩ :=
    hC₀ (slice (key x)) (hspectral_slice (key x)) (reset x)
  obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hz
  simp only [Finset.mem_filter] at hy
  -- z = reset y，hsum : z + c₀ = reset x
  have hsum' : reset y + c₀ = reset x := by rw [hyz]; exact hsum
  have hgood : good (x - y) := hgood_sub x y hy.2
  have hreset_c : reset (x - y) = c₀ := by
    have h1 : reset x = reset y + reset (x - y) := by
      have he : x = y + (x - y) := (add_sub_cancel y x).symm
      conv_lhs => rw [he]
      exact hreset_add y (x - y) hgood
    rw [← hsum'] at h1
    exact (add_left_cancel h1).symm
  refine ⟨(⟨y, hy.1⟩, ⟨x - y, ⟨by rw [hreset_c]; exact hc₀,
    hgood⟩⟩), add_sub_cancel y x, ?_⟩
  rintro ⟨⟨y₂, hy₂⟩, ⟨c, hc⟩⟩ hsum₂
  obtain ⟨hcC₀, hcgood⟩ := hc
  have hkey_y₂ : key y₂ = key x := by
    have h1 : key (y₂ + c) = key x := by rw [hsum₂]
    rw [hkey_good y₂ c hcgood] at h1
    exact h1
  have hy₂slice : reset y₂ ∈ slice (key x) :=
    Finset.mem_image.mpr ⟨y₂,
      Finset.mem_filter.mpr ⟨hy₂, hkey_y₂⟩, rfl⟩
  have hsum₂' : reset y₂ + reset c = reset x := by
    rw [← hreset_add y₂ c hcgood, hsum₂]
  have huniq' := huniq
    (⟨reset y₂, hy₂slice⟩, ⟨reset c, hcC₀⟩) hsum₂'
  have hreset_y₂ : reset y₂ = z :=
    congrArg (fun a => a.1.val) huniq'
  have hy₂eq : y₂ = y :=
    hinj y₂ y (by rw [hkey_y₂, hy.2]) (by rw [hreset_y₂, ← hyz])
  refine Prod.ext (Subtype.ext hy₂eq) (Subtype.ext ?_)
  show c = x - y
  have h2 : y₂ + c = x := hsum₂
  rw [hy₂eq] at h2
  rw [← h2]
  exact (add_sub_cancel_left y c).symm

/-- 二阶周期重置：第一坐标 `a ↦ 2·(a.val/2) ∈ {0,2}`，
其余坐标不动。商岸 `D`（第一坐标 `{0,1}` 横截）的
对偶坐标。 -/
def reset2_61 {p : ℕ} (x : Red 2 3 p) : Red 2 3 p :=
  (((2 * (x.1.val / 2) : ℕ) : ZMod (2 ^ 2)), x.2.1, x.2.2)

/-- 二阶周期切片键：第一坐标奇偶。 -/
def key2_61 {p : ℕ} (x : Red 2 3 p) : ZMod 2 :=
  ((x.1.val % 2 : ℕ) : ZMod 2)

/-- **二阶周期六点岸共补集**：`S ⊆ Red 2 3 p` 基数 6、
在 `(2,0,0)` 下不变 ⇒ 同一共补集铺砌一切真实伙伴
（商岸基数 3，55A 三点共补集切片回提）。 -/
theorem exists_common_period200_six61 {p : ℕ} [NeZero p]
    {S : Finset (Red 2 3 p)} (hS : S.card = 6)
    (hper : ∀ x, x ∈ S ↔ x + (2, 0, 0) ∈ S) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  classical
  set t : Red 2 3 p := (2, 0, 0) with htdef
  set D : Finset (Red 2 3 p) :=
    S.filter (fun x => x.1 ∈ ({0, 1} : Finset (ZMod (2 ^ 2))))
    with hDdef
  have hsub : ∀ x ∈ S, x - t ∈ S := by
    intro x hx
    have hmem : x - t + t ∈ S := by rwa [sub_add_cancel]
    exact (hper (x - t)).mpr hmem
  have hSeq : S = D ∪ D.image (· + t) := by
    ext x
    simp only [hDdef, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · intro hx
      have hcases : ∀ a : ZMod (2 ^ 2),
          a ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) ∨
            a ∈ ({2, 3} : Finset (ZMod (2 ^ 2))) := by decide
      rcases hcases x.1 with h1 | h1
      · exact Or.inl ⟨hx, h1⟩
      · refine Or.inr ⟨x - t, ⟨hsub x hx, ?_⟩, sub_add_cancel x t⟩
        have hdec : ∀ a : ZMod (2 ^ 2),
            a ∈ ({2, 3} : Finset (ZMod (2 ^ 2))) →
            a - 2 ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) := by decide
        have := hdec x.1 h1
        convert this using 2
    · rintro (⟨hx, -⟩ | ⟨y, ⟨hy, -⟩, rfl⟩)
      · exact hx
      · exact (hper y).mp hy
  have hdisj : Disjoint D (D.image (· + t)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨-, hx1⟩ := Finset.mem_filter.mp hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    obtain ⟨-, hy1⟩ := Finset.mem_filter.mp hy
    have hdec : ∀ a b : ZMod (2 ^ 2),
        a ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) →
        b ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) → a ≠ b + 2 := by
      decide
    apply hdec x.1 y.1 hx1 hy1
    have h1 : x.1 = (y + t : Red 2 3 p).1 := by rw [← hyx]
    convert h1 using 2
  have hDcard : D.card = 3 := by
    have hcard : S.card = 2 * D.card := by
      rw [hSeq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _
          (fun a b hab => add_right_cancel hab)]
      omega
    omega
  apply exists_common_of_slice_pullback61
    (D := D) (reset := reset2_61) (key := key2_61)
    (good := fun c => c.1 ∈ ({0, 2} : Finset (ZMod (2 ^ 2))))
  · rw [hS, hDcard]
    simp [ZMod.card]
  · rw [← Finset.card_pos, hDcard]
    norm_num
  · -- 正交性：gram_S = 2 · gram_D(reset·, reset·)
    intro Y hs y hy z hz hkey hyz
    have hkey' : y.1.val % 2 = z.1.val % 2 := by
      have h := congrArg ZMod.val hkey
      unfold key2_61 at h
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num)),
        ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num))] at h
      exact h
    have hgramS : Selector.gram productChar S y z = 0 :=
      hs.orthogonal y hy z hz hyz
    have hfactor : Selector.gram productChar S y z =
        2 * Selector.gram productChar D (reset2_61 y)
          (reset2_61 z) := by
      have htermD : ∀ d : Red 2 3 p,
          star (productChar d y) * productChar d z =
            star (productChar d (reset2_61 y)) *
              productChar d (reset2_61 z) := by
        intro d
        rw [SquareBatch55A.star_mul_productChar55 d y z,
          SquareBatch55A.star_mul_productChar55 d
            (reset2_61 y) (reset2_61 z)]
        unfold productChar reset2_61
        have hdiff : z.1 - y.1 =
            ((2 * (z.1.val / 2) : ℕ) : ZMod (2 ^ 2)) -
              ((2 * (y.1.val / 2) : ℕ) : ZMod (2 ^ 2)) := by
          have hdec : ∀ a b : ZMod (2 ^ 2), a.val % 2 = b.val % 2 →
              b - a = ((2 * (b.val / 2) : ℕ) : ZMod (2 ^ 2)) -
                ((2 * (a.val / 2) : ℕ) : ZMod (2 ^ 2)) := by decide
          exact hdec y.1 z.1 hkey'
        simp only [Prod.fst_sub, Prod.snd_sub]
        rw [hdiff]
      have htermT : ∀ d : Red 2 3 p,
          star (productChar (d + t) y) * productChar (d + t) z =
            star (productChar d y) * productChar d z := by
        intro d
        rw [SquareBatch55A.star_mul_productChar55 (d + t) y z,
          SquareBatch55A.star_mul_productChar55 d y z,
          SquareBatch55A.productChar_add_left55 d t (z - y)]
        have ht1 : productChar t (z - y) = 1 := by
          unfold productChar
          have h2 : (2 : ZMod (2 ^ 2)) * (z.1 - y.1) = 0 := by
            have hdec : ∀ a b : ZMod (2 ^ 2),
                a.val % 2 = b.val % 2 → 2 * (b - a) = 0 := by decide
            exact hdec y.1 z.1 hkey'
          simp [htdef, h2, Prod.fst_sub, Prod.snd_sub]
        rw [ht1, mul_one]
      unfold Selector.gram
      rw [hSeq, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ hab => add_right_cancel hab),
        Finset.sum_congr rfl (fun d _ => htermT d),
        Finset.sum_congr rfl (fun d _ => htermD d)]
      ring
    rw [hfactor] at hgramS
    rcases mul_eq_zero.mp hgramS with h | h
    · norm_num at h
    · exact h
  · intro y z hkey hreset
    have hkey' : y.1.val % 2 = z.1.val % 2 := by
      have h := congrArg ZMod.val hkey
      unfold key2_61 at h
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num)),
        ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num))] at h
      exact h
    have h1 : y.1 = z.1 := by
      have hr1 : ((2 * (y.1.val / 2) : ℕ) : ZMod (2 ^ 2)) =
          ((2 * (z.1.val / 2) : ℕ) : ZMod (2 ^ 2)) :=
        congrArg Prod.fst hreset
      have hdec : ∀ a b : ZMod (2 ^ 2), a.val % 2 = b.val % 2 →
          ((2 * (a.val / 2) : ℕ) : ZMod (2 ^ 2)) =
            ((2 * (b.val / 2) : ℕ) : ZMod (2 ^ 2)) → a = b := by
        decide
      exact hdec y.1 z.1 hkey' hr1
    have h2 : y.2.1 = z.2.1 := by
      have h := congrArg (fun x : Red 2 3 p => x.2.1) hreset
      exact h
    have h3 : y.2.2 = z.2.2 := by
      have h := congrArg (fun x : Red 2 3 p => x.2.2) hreset
      exact h
    exact Prod.ext h1 (Prod.ext h2 h3)
  · intro y c hc
    unfold key2_61
    have hdec : ∀ a b : ZMod (2 ^ 2),
        b ∈ ({0, 2} : Finset (ZMod (2 ^ 2))) →
        (a + b).val % 2 = a.val % 2 := by decide
    congr 1
    exact hdec y.1 c.1 hc
  · intro y c hc
    unfold reset2_61
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    have hdec : ∀ a b : ZMod (2 ^ 2),
        b ∈ ({0, 2} : Finset (ZMod (2 ^ 2))) →
        ((2 * ((a + b).val / 2) : ℕ) : ZMod (2 ^ 2)) =
          ((2 * (a.val / 2) : ℕ) : ZMod (2 ^ 2)) +
            ((2 * (b.val / 2) : ℕ) : ZMod (2 ^ 2)) := by decide
    exact hdec y.1 c.1 hc
  · intro x y hkey
    have hkey' : y.1.val % 2 = x.1.val % 2 := by
      have h := congrArg ZMod.val hkey
      unfold key2_61 at h
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num)),
        ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num))] at h
      exact h
    have hdec : ∀ a b : ZMod (2 ^ 2), b.val % 2 = a.val % 2 →
        a - b ∈ ({0, 2} : Finset (ZMod (2 ^ 2))) := by decide
    exact hdec x.1 y.1 hkey'
  · exact SquareBatch55A.exists_common_complement_card_three hDcard

/-- 三阶周期重置：第二坐标 `b ↦ 3·(b.val/3) ∈ {0,3,6}`，
其余坐标不动。 -/
def reset3_61 {p : ℕ} (x : Red 2 3 p) : Red 2 3 p :=
  (x.1, ((3 * (x.2.1.val / 3) : ℕ) : ZMod (3 ^ 2)), x.2.2)

/-- 三阶周期切片键：第二坐标模 3。 -/
def key3_61 {p : ℕ} (x : Red 2 3 p) : ZMod 3 :=
  ((x.2.1.val % 3 : ℕ) : ZMod 3)

/-- **三阶周期六点岸共补集**：`S ⊆ Red 2 3 p` 基数 6、
在 `(0,3,0)` 下不变 ⇒ 同一共补集铺砌一切真实伙伴
（商岸基数 2，§2 二点共补集切片回提）。 -/
theorem exists_common_period030_six61 {p : ℕ} [NeZero p]
    {S : Finset (Red 2 3 p)} (hS : S.card = 6)
    (hper : ∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  classical
  set t : Red 2 3 p := (0, 3, 0) with htdef
  set D : Finset (Red 2 3 p) :=
    S.filter (fun x => x.2.1 ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))))
    with hDdef
  have hsub : ∀ x ∈ S, x - t ∈ S := by
    intro x hx
    have hmem : x - t + t ∈ S := by rwa [sub_add_cancel]
    exact (hper (x - t)).mpr hmem
  have hSeq : S = D ∪ D.image (· + t) ∪ D.image (· + (t + t)) := by
    ext x
    simp only [hDdef, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · intro hx
      have hcases : ∀ a : ZMod (3 ^ 2),
          a ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) ∨
            a ∈ ({3, 4, 5} : Finset (ZMod (3 ^ 2))) ∨
            a ∈ ({6, 7, 8} : Finset (ZMod (3 ^ 2))) := by decide
      rcases hcases x.2.1 with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
      · refine Or.inl (Or.inr ⟨x - t, ⟨hsub x hx, ?_⟩,
          sub_add_cancel x t⟩)
        have hdec : ∀ a : ZMod (3 ^ 2),
            a ∈ ({3, 4, 5} : Finset (ZMod (3 ^ 2))) →
            a - 3 ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) := by decide
        have := hdec x.2.1 h1
        convert this using 2
      · have hsub2 : x - (t + t) ∈ S := by
          have h1' : x - t ∈ S := hsub x hx
          have h2' : x - t - t ∈ S := hsub (x - t) h1'
          have heq : x - t - t = x - (t + t) := by rw [sub_sub]
          rwa [heq] at h2'
        refine Or.inr ⟨x - (t + t), ⟨hsub2, ?_⟩,
          sub_add_cancel x (t + t)⟩
        have hdec : ∀ a : ZMod (3 ^ 2),
            a ∈ ({6, 7, 8} : Finset (ZMod (3 ^ 2))) →
            a - 6 ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) := by decide
        have := hdec x.2.1 h1
        convert this using 2
        rfl
    · rintro ((⟨hx, -⟩ | ⟨y, ⟨hy, -⟩, rfl⟩) | ⟨y, ⟨hy, -⟩, rfl⟩)
      · exact hx
      · exact (hper y).mp hy
      · have h1' : y + t ∈ S := (hper y).mp hy
        have h2' : y + t + t ∈ S := (hper (y + t)).mp h1'
        have heq : y + (t + t) = y + t + t := by rw [add_assoc]
        rwa [heq]
  have hcoord : ∀ x ∈ D, x.2.1 ∈
      ({0, 1, 2} : Finset (ZMod (3 ^ 2))) :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hdisj1 : Disjoint D (D.image (· + t)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    have hdec : ∀ a b : ZMod (3 ^ 2),
        a ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
        b ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) → a ≠ b + 3 := by
      decide
    apply hdec x.2.1 y.2.1 (hcoord x hx) (hcoord y hy)
    have h1 : x.2.1 = (y + t : Red 2 3 p).2.1 := by rw [← hyx]
    convert h1 using 2
  have hdisj2 : Disjoint (D ∪ D.image (· + t))
      (D.image (· + (t + t))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    have hx2 : x.2.1 ∈ ({6, 7, 8} : Finset (ZMod (3 ^ 2))) := by
      have hdec : ∀ b : ZMod (3 ^ 2),
          b ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
          b + 6 ∈ ({6, 7, 8} : Finset (ZMod (3 ^ 2))) := by decide
      have h := hdec y.2.1 (hcoord y hy)
      have heq : x.2.1 = y.2.1 + 6 := by
        have h1 : x.2.1 = (y + (t + t) : Red 2 3 p).2.1 := by
          rw [← hyx]
        convert h1 using 2
        rfl
      rwa [heq]
    rcases Finset.mem_union.mp hx with hxD | hxI
    · have hdec : ∀ a : ZMod (3 ^ 2),
          a ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
          a ∉ ({6, 7, 8} : Finset (ZMod (3 ^ 2))) := by decide
      exact hdec x.2.1 (hcoord x hxD) hx2
    · obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hxI
      have hx2' : x.2.1 ∈ ({3, 4, 5} : Finset (ZMod (3 ^ 2))) := by
        have hdec : ∀ b : ZMod (3 ^ 2),
            b ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
            b + 3 ∈ ({3, 4, 5} : Finset (ZMod (3 ^ 2))) := by decide
        have h := hdec z.2.1 (hcoord z hz)
        have heq : x.2.1 = z.2.1 + 3 := by
          have h1 : x.2.1 = (z + t : Red 2 3 p).2.1 := by
            rw [← hzx]
          convert h1 using 2
        rwa [heq]
      have hdec : ∀ a : ZMod (3 ^ 2),
          a ∈ ({3, 4, 5} : Finset (ZMod (3 ^ 2))) →
          a ∉ ({6, 7, 8} : Finset (ZMod (3 ^ 2))) := by decide
      exact hdec x.2.1 hx2' hx2
  have hDcard : D.card = 2 := by
    have hcard : S.card = 3 * D.card := by
      rw [hSeq, Finset.card_union_of_disjoint hdisj2,
        Finset.card_union_of_disjoint hdisj1,
        Finset.card_image_of_injective _
          (fun a b hab => add_right_cancel hab),
        Finset.card_image_of_injective _
          (fun a b hab => add_right_cancel hab)]
      omega
    omega
  apply exists_common_of_slice_pullback61
    (D := D) (reset := reset3_61) (key := key3_61)
    (good := fun c => c.2.1 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))))
  · rw [hS, hDcard]
    simp [ZMod.card]
  · rw [← Finset.card_pos, hDcard]
    norm_num
  · intro Y hs y hy z hz hkey hyz
    have hkey' : y.2.1.val % 3 = z.2.1.val % 3 := by
      have h := congrArg ZMod.val hkey
      unfold key3_61 at h
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num)),
        ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num))] at h
      exact h
    have hgramS : Selector.gram productChar S y z = 0 :=
      hs.orthogonal y hy z hz hyz
    have hfactor : Selector.gram productChar S y z =
        3 * Selector.gram productChar D (reset3_61 y)
          (reset3_61 z) := by
      have htermD : ∀ d : Red 2 3 p,
          star (productChar d y) * productChar d z =
            star (productChar d (reset3_61 y)) *
              productChar d (reset3_61 z) := by
        intro d
        rw [SquareBatch55A.star_mul_productChar55 d y z,
          SquareBatch55A.star_mul_productChar55 d
            (reset3_61 y) (reset3_61 z)]
        unfold productChar reset3_61
        have hdiff : z.2.1 - y.2.1 =
            ((3 * (z.2.1.val / 3) : ℕ) : ZMod (3 ^ 2)) -
              ((3 * (y.2.1.val / 3) : ℕ) : ZMod (3 ^ 2)) := by
          have hdec : ∀ a b : ZMod (3 ^ 2), a.val % 3 = b.val % 3 →
              b - a = ((3 * (b.val / 3) : ℕ) : ZMod (3 ^ 2)) -
                ((3 * (a.val / 3) : ℕ) : ZMod (3 ^ 2)) := by decide
          exact hdec y.2.1 z.2.1 hkey'
        simp only [Prod.fst_sub, Prod.snd_sub]
        rw [hdiff]
      have htermT : ∀ (u : Red 2 3 p) (d : Red 2 3 p),
          productChar u (z - y) = 1 →
          star (productChar (d + u) y) * productChar (d + u) z =
            star (productChar d y) * productChar d z := by
        intro u d hu
        rw [SquareBatch55A.star_mul_productChar55 (d + u) y z,
          SquareBatch55A.star_mul_productChar55 d y z,
          SquareBatch55A.productChar_add_left55 d u (z - y), hu,
          mul_one]
      have ht1 : productChar t (z - y) = 1 := by
        unfold productChar
        have h3 : (3 : ZMod (3 ^ 2)) * (z.2.1 - y.2.1) = 0 := by
          have hdec : ∀ a b : ZMod (3 ^ 2),
              a.val % 3 = b.val % 3 → 3 * (b - a) = 0 := by decide
          exact hdec y.2.1 z.2.1 hkey'
        simp [htdef, h3, Prod.fst_sub, Prod.snd_sub]
      have htt1 : productChar (t + t) (z - y) = 1 := by
        rw [SquareBatch55A.productChar_add_left55 t t (z - y), ht1]
        norm_num
      unfold Selector.gram
      rw [hSeq, Finset.sum_union hdisj2,
        Finset.sum_union hdisj1,
        Finset.sum_image (fun a _ b _ hab => add_right_cancel hab),
        Finset.sum_image (fun a _ b _ hab => add_right_cancel hab),
        Finset.sum_congr rfl (fun d _ => htermT t d ht1),
        Finset.sum_congr rfl (fun d _ => htermT (t + t) d htt1),
        Finset.sum_congr rfl (fun d _ => htermD d)]
      ring
    rw [hfactor] at hgramS
    rcases mul_eq_zero.mp hgramS with h | h
    · norm_num at h
    · exact h
  · intro y z hkey hreset
    have hkey' : y.2.1.val % 3 = z.2.1.val % 3 := by
      have h := congrArg ZMod.val hkey
      unfold key3_61 at h
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num)),
        ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num))] at h
      exact h
    have h2 : y.2.1 = z.2.1 := by
      have hr2 : ((3 * (y.2.1.val / 3) : ℕ) : ZMod (3 ^ 2)) =
          ((3 * (z.2.1.val / 3) : ℕ) : ZMod (3 ^ 2)) := by
        have h := congrArg (fun x : Red 2 3 p => x.2.1) hreset
        exact h
      have hdec : ∀ a b : ZMod (3 ^ 2), a.val % 3 = b.val % 3 →
          ((3 * (a.val / 3) : ℕ) : ZMod (3 ^ 2)) =
            ((3 * (b.val / 3) : ℕ) : ZMod (3 ^ 2)) → a = b := by
        decide
      exact hdec y.2.1 z.2.1 hkey' hr2
    have h1 : y.1 = z.1 := by
      have h := congrArg Prod.fst hreset
      exact h
    have h3 : y.2.2 = z.2.2 := by
      have h := congrArg (fun x : Red 2 3 p => x.2.2) hreset
      exact h
    exact Prod.ext h1 (Prod.ext h2 h3)
  · intro y c hc
    unfold key3_61
    have hdec : ∀ a b : ZMod (3 ^ 2),
        b ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) →
        (a + b).val % 3 = a.val % 3 := by decide
    congr 1
    exact hdec y.2.1 c.2.1 hc
  · intro y c hc
    unfold reset3_61
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    have hdec : ∀ a b : ZMod (3 ^ 2),
        b ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) →
        ((3 * ((a + b).val / 3) : ℕ) : ZMod (3 ^ 2)) =
          ((3 * (a.val / 3) : ℕ) : ZMod (3 ^ 2)) +
            ((3 * (b.val / 3) : ℕ) : ZMod (3 ^ 2)) := by decide
    exact hdec y.2.1 c.2.1 hc
  · intro x y hkey
    have hkey' : y.2.1.val % 3 = x.2.1.val % 3 := by
      have h := congrArg ZMod.val hkey
      unfold key3_61 at h
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num)),
        ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num))] at h
      exact h
    have hdec : ∀ a b : ZMod (3 ^ 2), b.val % 3 = a.val % 3 →
        a - b ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by decide
    exact hdec x.2.1 y.2.1 hkey'
  · exact exists_common_complement_card_two61 hDcard

/-- 反例岸二阶周期（真例输入）。 -/
theorem period200_shoreH61 (p : ℕ) :
    ∀ x, x ∈ shoreH61 p ↔ x + (2, 0, 0) ∈ shoreH61 p := by
  intro x
  unfold shoreH61
  simp only [Finset.mem_product, Finset.mem_singleton]
  have hdec : ∀ a : ZMod (2 ^ 2),
      a ∈ ({0, 2} : Finset (ZMod (2 ^ 2))) ↔
        a + 2 ∈ ({0, 2} : Finset (ZMod (2 ^ 2))) := by decide
  constructor
  · intro h
    exact ⟨by simpa using (hdec x.1).mp h.1, by simpa using h.2⟩
  · intro h
    exact ⟨(hdec x.1).mpr (by simpa using h.1), by simpa using h.2⟩

/-! ## §5 A2a 组装：六点岸分流（剩余恰非周期有伙伴标记） -/

/-- **六点岸共补集组装（61A2 弱化输入形）**：周期支
（§3/§4）与空伙伴支（§1）无条件核销；剩余输入恰为
Bell 10.13/10.14 本体——非周期六点岸有真实伙伴 ⇒
标记范围非零（60A2 `digitB_certificate_iff60` 右端）。
不假设任意六点标记成立（§1 反例），不新造 Prop。 -/
theorem exists_common_odd23_card_six61 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.card = 6)
    (haper : (¬ ∀ x, x ∈ S ↔ x + (2, 0, 0) ∈ S) →
      (¬ ∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S) →
      (∃ Y : Finset (Red 2 3 p), IsSpectralPair S Y) →
      (∀ d : Red 2 3 p,
        d.1 ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) →
        d.2.1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
        SquareBatch53C.fourierSum53 S d ≠ 0) ∧
      (∀ d : Red 2 3 p, d.1 = 0 →
        d.2.1 ∈ ({1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
        SquareBatch53C.fourierSum53 S d ≠ 0)) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  classical
  by_cases hper2 : ∀ x, x ∈ S ↔ x + (2, 0, 0) ∈ S
  · exact exists_common_period200_six61 hS hper2
  by_cases hper3 : ∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S
  · exact exists_common_period030_six61 hS hper3
  by_cases hpartner : ∃ Y : Finset (Red 2 3 p),
      IsSpectralPair S Y
  · obtain ⟨hm2, hm3⟩ := haper hper2 hper3 hpartner
    exact SquareBatch53C.exists_common_of_certificate
      (SquareBatch60A2.digitB_tiles_of_marking60 hp hp2 hp3 hS
        hm2 hm3).1
  · push_neg at hpartner
    exact exists_common_of_no_partner61 hpartner

/-- **Odd23 组装（61A2 弱化输入形）**：相对 60A2
`exists_common_odd23_of_marking_inputs60`，基数 6 输入
弱化为非周期有伙伴标记（§5 分流），`6p` 商岸证书输入
弱化为商岸非周期时才需要（周期商岸 §3/§4 核销，见
§6）。`3p/6p` 非全纤维输入不变（primitive aperiodic
本体残余）。 -/
theorem exists_common_odd23_of_aperiodic_inputs61 {p : ℕ}
    [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (haper : S.card = 6 →
      (¬ ∀ x, x ∈ S ↔ x + (2, 0, 0) ∈ S) →
      (¬ ∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S) →
      (∃ Y : Finset (Red 2 3 p), IsSpectralPair S Y) →
      (∀ d : Red 2 3 p,
        d.1 ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) →
        d.2.1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
        SquareBatch53C.fourierSum53 S d ≠ 0) ∧
      (∀ d : Red 2 3 p, d.1 = 0 →
        d.2.1 ∈ ({1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
        SquareBatch53C.fourierSum53 S d ≠ 0))
    (h3p : S.card = 3 * p →
      (∀ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S ≠ SquareBatch59A2.fibreShore S₀) →
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          TilesWith Y C)
    (h6p : S.card = 6 * p →
      (∀ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S ≠ SquareBatch59A2.fibreShore S₀) →
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          TilesWith Y C)
    (h6p_quot : ∀ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      S = SquareBatch59A2.fibreShore S₀ →
      (¬ ∀ x, x ∈ SquareBatch59A2.embedShore S₀ ↔
        x + (2, 0, 0) ∈ SquareBatch59A2.embedShore S₀) →
      (¬ ∀ x, x ∈ SquareBatch59A2.embedShore S₀ ↔
        x + (0, 3, 0) ∈ SquareBatch59A2.embedShore S₀) →
      SquareBatch53C.HasPackingCertificate53
        (SquareBatch59A2.embedShore S₀)) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  classical
  by_cases hcard6 : S.card = 6
  · exact exists_common_odd23_card_six61 hp hp2 hp3 hcard6
      (haper hcard6)
  by_cases hcard3p : S.card = 3 * p
  · by_cases hfibre : ∃ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S = SquareBatch59A2.fibreShore S₀
    · obtain ⟨S₀, rfl⟩ := hfibre
      have hS₀ : S₀.card = 3 := by
        have h := hcard3p
        rw [SquareBatch59A2.card_fibreShore] at h
        have h' : p * S₀.card = p * 3 := by linear_combination h
        exact Nat.mul_left_cancel hp.pos h'
      exact (SquareBatch59A2.exists_common_odd23_periodic_3p59
        hS₀).2
    · push_neg at hfibre
      exact h3p hcard3p hfibre
  by_cases hcard6p : S.card = 6 * p
  · by_cases hfibre : ∃ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S = SquareBatch59A2.fibreShore S₀
    · obtain ⟨S₀, hSeq⟩ := hfibre
      have hS₀ : S₀.card = 6 := by
        have h := hcard6p
        rw [hSeq, SquareBatch59A2.card_fibreShore] at h
        have h' : p * S₀.card = p * 6 := by linear_combination h
        exact Nat.mul_left_cancel hp.pos h'
      have hS₀ne : S₀.Nonempty := by
        rw [← Finset.card_pos, hS₀]
        norm_num
      have hembedcard :
          (SquareBatch59A2.embedShore S₀).card = 6 := by
        rw [SquareBatch59A2.card_embedShore, hS₀]
      rw [hSeq]
      by_cases hper2 : ∀ x, x ∈ SquareBatch59A2.embedShore S₀ ↔
          x + (2, 0, 0) ∈ SquareBatch59A2.embedShore S₀
      · exact SquareBatch59A2.exists_common_fibreShore59 hS₀ne
          (exists_common_period200_six61 hembedcard hper2)
      by_cases hper3 : ∀ x, x ∈ SquareBatch59A2.embedShore S₀ ↔
          x + (0, 3, 0) ∈ SquareBatch59A2.embedShore S₀
      · exact SquareBatch59A2.exists_common_fibreShore59 hS₀ne
          (exists_common_period030_six61 hembedcard hper3)
      · exact (SquareBatch59A2.exists_common_odd23_periodic_6p59
          hS₀ (h6p_quot S₀ hSeq hper2 hper3)).2
    · push_neg at hfibre
      exact h6p hcard6p hfibre
  · exact SquareBatch55A.exists_common_odd23_of_card_not_residual55
      hp hp2 hp3 hS ⟨hcard6, hcard3p, hcard6p⟩

/-! ## §6 A2b：`6p` 商岸周期核销 + reduced23 周期元分类 -/

/-- **`6p` 全纤维支商岸周期核销**：商岸 `embedShore S₀`
（基数 6）有二阶或三阶周期时，全纤维岸共补集无条件
（§3/§4 + 59A2 回提），不再需要商岸打包证书假设。
商岸非周期六点本体与非全纤维 `6p` 仍残余。 -/
theorem exists_common_odd23_6p_fibre_periodic61 {p : ℕ} [NeZero p]
    {S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))}
    (hS₀ : S₀.card = 6)
    (hper : (∀ x, x ∈ SquareBatch59A2.embedShore S₀ ↔
        x + (2, 0, 0) ∈ SquareBatch59A2.embedShore S₀) ∨
      (∀ x, x ∈ SquareBatch59A2.embedShore S₀ ↔
        x + (0, 3, 0) ∈ SquareBatch59A2.embedShore S₀)) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p),
        IsSpectralPair (SquareBatch59A2.fibreShore S₀) Y →
          TilesWith Y C := by
  have hS₀ne : S₀.Nonempty := by
    rw [← Finset.card_pos, hS₀]
    norm_num
  have hembedcard : (SquareBatch59A2.embedShore S₀).card = 6 := by
    rw [SquareBatch59A2.card_embedShore, hS₀]
  apply SquareBatch59A2.exists_common_fibreShore59 hS₀ne
  rcases hper with h | h
  · exact exists_common_period200_six61 hembedcard h
  · exact exists_common_period030_six61 hembedcard h

/-- **60A1 reduced23 在 `n = 36` 的周期元分类消费**：
reduced 六点对 `(D, S)`（`ZMod (2^2·3^2)`，primitive、
真谱对）的周期元必为 `18`（二阶）或 `12/24`（三阶）。
与商岸周期支 `(2,0,0)/(0,3,0)` 形对应；CRT 搬运到
`Red 2 3 1` 本身未做，不冒充商岸证书已由此闭合。 -/
theorem bell_period36_classify61
    {D S : Finset (ZMod (2 ^ 2 * 3 ^ 2))}
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    (∀ x, x ∈ D ↔ x + 18 ∈ D) ∨
      (∀ x, x ∈ D ↔ x + 12 ∈ D) ∨
      (∀ x, x ∈ D ↔ x + 24 ∈ D) := by
  rcases SquareBatch60A1.bell_10_11_reduced23 hD hS h0D h0S
      hDprim hSprim hspec with ⟨t, ht2, ht0, hper⟩ |
    ⟨t, ht3, ht0, hper⟩
  · left
    have ht : t = 18 := by
      have hdec : ∀ a : ZMod (2 ^ 2 * 3 ^ 2),
          a + a = 0 → a ≠ 0 → a = 18 := by decide
      exact hdec t ht2 ht0
    rw [ht] at hper
    exact hper
  · have ht : t = 12 ∨ t = 24 := by
      have hdec : ∀ a : ZMod (2 ^ 2 * 3 ^ 2),
          a + a + a = 0 → a ≠ 0 → a = 12 ∨ a = 24 := by decide
      exact hdec t ht3 ht0
    rcases ht with rfl | rfl
    · exact Or.inr (Or.inl hper)
    · exact Or.inr (Or.inr hper)

/-! ## §7 A2c：BinaryClose `qr` 反例岸 + `2qr` 周期支 -/

/-- `∑ b ∈ {0,5,10,15,20} ⊆ ZMod 25, χ(b·d)
= 1 + ζ + ζ² + ζ³ + ζ⁴`，`ζ = χ(5d)`。 -/
theorem sum_five_char61 (d : ZMod (5 ^ 2)) :
    (∑ b ∈ ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))),
      ZMod.stdAddChar (b * d)) =
      1 + ZMod.stdAddChar (5 * d) + (ZMod.stdAddChar (5 * d)) ^ 2 +
        (ZMod.stdAddChar (5 * d)) ^ 3 +
        (ZMod.stdAddChar (5 * d)) ^ 4 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have h10 : ZMod.stdAddChar (10 * d) =
      (ZMod.stdAddChar (5 * d)) ^ 2 := by
    have he : (10 : ZMod (5 ^ 2)) * d = 5 * d + 5 * d := by ring
    rw [he, AddChar.map_add_eq_mul]
    exact (pow_two _).symm
  have h15 : ZMod.stdAddChar (15 * d) =
      (ZMod.stdAddChar (5 * d)) ^ 3 := by
    have he : (15 : ZMod (5 ^ 2)) * d = 5 * d + 5 * d + 5 * d := by
      ring
    rw [he, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  have h20 : ZMod.stdAddChar (20 * d) =
      (ZMod.stdAddChar (5 * d)) ^ 4 := by
    have he : (20 : ZMod (5 ^ 2)) * d =
        5 * d + 5 * d + 5 * d + 5 * d := by ring
    rw [he, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul]
    ring
  rw [h10, h15, h20]
  simp
  ring

/-- `d ∉ {0,5,10,15,20}` ⇒ 五点字符和为零。 -/
theorem sum_five_char_eq_zero61 {d : ZMod (5 ^ 2)}
    (hd : d ∉ ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2)))) :
    (∑ b ∈ ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))),
      ZMod.stdAddChar (b * d)) = 0 := by
  rw [sum_five_char61]
  set ζ : ℂ := ZMod.stdAddChar (5 * d) with hζ
  have h5d : 5 * d ≠ 0 := by
    have hcases : ∀ a : ZMod (5 ^ 2), 5 * a = 0 →
        a ∈ ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))) := by
      decide
    exact fun h => hd (hcases d h)
  have hζ1 : ζ ≠ 1 := by
    intro e
    apply h5d
    apply ZMod.injective_stdAddChar
    rw [← hζ, e]
    simp
  have hζ5 : ζ ^ 5 = 1 := by
    rw [hζ, ← AddChar.map_nsmul_eq_pow]
    have he : (5 : ℕ) • (5 * d) = 0 := by
      rw [nsmul_eq_mul]
      have h25 : ((25 : ℕ) : ZMod (5 ^ 2)) = 0 := by decide
      calc ((5 : ℕ) : ZMod (5 ^ 2)) * (5 * d)
          = ((25 : ℕ) : ZMod (5 ^ 2)) * d := by push_cast; ring
      _ = 0 := by rw [h25, zero_mul]
    rw [he]
    simp
  have hfact : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by
    have he : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) =
        ζ ^ 5 - 1 := by ring
    rw [he, hζ5, sub_self]
  rcases mul_eq_zero.mp hfact with h | h
  · exact absurd (sub_eq_zero.mp h) hζ1
  · exact h

/-- `d ∈ {0,5,10,15,20}` ⇒ 五点字符和为 `5`。 -/
theorem sum_five_char_eq_five61 {d : ZMod (5 ^ 2)}
    (hd : d ∈ ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2)))) :
    (∑ b ∈ ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))),
      ZMod.stdAddChar (b * d)) = 5 := by
  rw [sum_five_char61]
  have h5d : 5 * d = 0 := by
    have hcases : ∀ a : ZMod (5 ^ 2),
        a ∈ ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))) →
        5 * a = 0 := by decide
    exact hcases d hd
  rw [h5d]
  simp
  norm_num

/-- BinaryClose 子群反例岸
`{0,3,6} ×ˢ {0,5,10,15,20} ×ˢ {0} ⊆ Red 3 5 2`，
基数 `15 = qr`。 -/
def shoreB61 : Finset (Red 3 5 2) :=
  ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ
    ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))) ×ˢ {0}

/-- 反例岸真实伙伴 `{0,1,2} ×ˢ {0,1,2,3,4} ×ˢ {0}`。 -/
def partnerB61 : Finset (Red 3 5 2) :=
  ({0, 1, 2} : Finset (ZMod (3 ^ 2))) ×ˢ
    ({0, 1, 2, 3, 4} : Finset (ZMod (5 ^ 2))) ×ˢ {0}

theorem card_shoreB61 : shoreB61.card = 15 := by
  unfold shoreB61
  rw [Finset.card_product, Finset.card_product,
    show ({0, 3, 6} : Finset (ZMod (3 ^ 2))).card = 3 from by decide,
    show ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))).card = 5 from
      by decide, Finset.card_singleton]

theorem card_partnerB61 : partnerB61.card = 15 := by
  unfold partnerB61
  rw [Finset.card_product, Finset.card_product,
    show ({0, 1, 2} : Finset (ZMod (3 ^ 2))).card = 3 from by decide,
    show ({0, 1, 2, 3, 4} : Finset (ZMod (5 ^ 2))).card = 5 from
      by decide, Finset.card_singleton]

/-- **BinaryClose 数字标记形非零不成立**：
`Ŝ(1,0,0) = 0`。`qr` 本体不能无条件经数字证书，
周期/子群支须先分流（同 A2a）。 -/
theorem fourier_shoreB61_at_100 :
    SquareBatch53C.fourierSum53 shoreB61 (1, 0, 0) = 0 := by
  unfold shoreB61
  rw [SquareBatch53C.fourierSum53_product,
    sum_triple_char_eq_zero61 (by exact (by decide :
      (1 : ZMod (3 ^ 2)) ∉ ({0, 3, 6} : Finset (ZMod (3 ^ 2)))))]
  simp

/-- **反例岸有真实伙伴**（`qr` 基数、伙伴投影单射
60A2 `partner_proj_injective_binary60` 的非空真例）。 -/
theorem spectral_shoreB61 : IsSpectralPair shoreB61 partnerB61 := by
  refine ⟨by rw [card_shoreB61, card_partnerB61], ?_⟩
  intro y hy z hz hyz
  rw [SquareBatch13C.gram_eq_sum_char]
  have hy1 : y.1 ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) := by
    have h := hy
    unfold partnerB61 at h
    rw [Finset.mem_product] at h
    exact h.1
  have hz1 : z.1 ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) := by
    have h := hz
    unfold partnerB61 at h
    rw [Finset.mem_product] at h
    exact h.1
  have hy2 : y.2.1 ∈ ({0, 1, 2, 3, 4} : Finset (ZMod (5 ^ 2))) := by
    have h := hy
    unfold partnerB61 at h
    rw [Finset.mem_product, Finset.mem_product] at h
    exact h.2.1
  have hz2 : z.2.1 ∈ ({0, 1, 2, 3, 4} : Finset (ZMod (5 ^ 2))) := by
    have h := hz
    unfold partnerB61 at h
    rw [Finset.mem_product, Finset.mem_product] at h
    exact h.2.1
  have hy3 : y.2.2 = 0 := by
    have h := hy
    unfold partnerB61 at h
    rw [Finset.mem_product, Finset.mem_product] at h
    exact Finset.mem_singleton.mp h.2.2
  have hz3 : z.2.2 = 0 := by
    have h := hz
    unfold partnerB61 at h
    rw [Finset.mem_product, Finset.mem_product] at h
    exact Finset.mem_singleton.mp h.2.2
  have hfourier : (∑ s ∈ shoreB61, productChar s (z - y)) =
      SquareBatch53C.fourierSum53 shoreB61 (z - y) := rfl
  rw [hfourier]
  unfold shoreB61
  rw [SquareBatch53C.fourierSum53_product]
  by_cases hd1 : (z - y).1 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2)))
  · have hz1y1 : z.1 = y.1 := by
      have hdec : ∀ a b : ZMod (3 ^ 2),
          a ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
          b ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
          b - a ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) → b = a := by
        decide
      exact hdec y.1 z.1 hy1 hz1 hd1
    by_cases hd2 : (z - y).2.1 ∈
        ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2)))
    · exfalso
      apply hyz
      have hz2y2 : z.2.1 = y.2.1 := by
        have hdec : ∀ a b : ZMod (5 ^ 2),
            a ∈ ({0, 1, 2, 3, 4} : Finset (ZMod (5 ^ 2))) →
            b ∈ ({0, 1, 2, 3, 4} : Finset (ZMod (5 ^ 2))) →
            b - a ∈ ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))) →
            b = a := by decide
        exact hdec y.2.1 z.2.1 hy2 hz2 hd2
      exact Prod.ext hz1y1.symm (Prod.ext hz2y2.symm (by rw [hy3, hz3]))
    · rw [sum_five_char_eq_zero61 hd2]
      simp
  · rw [sum_triple_char_eq_zero61 hd1]
    simp

/-- 反例岸显式打包证书候选
`{0,3,6} ×ˢ {0,5,10,15,20} ×ˢ {0,1}`。 -/
def certB61 : Finset (Red 3 5 2) :=
  ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ
    ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))) ×ˢ {0, 1}

/-- **反例岸有打包证书**：同一补集铺砌一切真实伙伴。 -/
theorem certificate_shoreB61 :
    SquareBatch53C.PackingCertificate53 shoreB61 certB61 := by
  constructor
  · have hcardC : certB61.card = 30 := by
      unfold certB61
      rw [Finset.card_product, Finset.card_product,
        show ({0, 3, 6} : Finset (ZMod (3 ^ 2))).card = 3 from
          by decide,
        show ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))).card = 5
          from by decide,
        show ({0, 1} : Finset (ZMod 2)).card = 2 from by decide]
    have hG : Nat.card (Red 3 5 2) = 450 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
      norm_num
    rw [card_shoreB61, hcardC, hG]
  · intro c hc c' hc' _
    have hc1 : c.1 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by
      have h := hc
      unfold certB61 at h
      rw [Finset.mem_product] at h
      exact h.1
    have hc1' : c'.1 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by
      have h := hc'
      unfold certB61 at h
      rw [Finset.mem_product] at h
      exact h.1
    have hc2 : c.2.1 ∈
        ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))) := by
      have h := hc
      unfold certB61 at h
      rw [Finset.mem_product, Finset.mem_product] at h
      exact h.2.1
    have hc2' : c'.2.1 ∈
        ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))) := by
      have h := hc'
      unfold certB61 at h
      rw [Finset.mem_product, Finset.mem_product] at h
      exact h.2.1
    have hd1 : (c - c').1 ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by
      have hdec : ∀ a b : ZMod (3 ^ 2),
          a ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) →
          b ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) →
          a - b ∈ ({0, 3, 6} : Finset (ZMod (3 ^ 2))) := by decide
      exact hdec c.1 c'.1 hc1 hc1'
    have hd2 : (c - c').2.1 ∈
        ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))) := by
      have hdec : ∀ a b : ZMod (5 ^ 2),
          a ∈ ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))) →
          b ∈ ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))) →
          a - b ∈ ({0, 5, 10, 15, 20} : Finset (ZMod (5 ^ 2))) := by
        decide
      exact hdec c.2.1 c'.2.1 hc2 hc2'
    unfold shoreB61
    rw [SquareBatch53C.fourierSum53_product,
      sum_triple_char_eq_three61 hd1, sum_five_char_eq_five61 hd2]
    simp

/-- **`2qr` 的 `(0,0,1)` 周期支 = 全纤维形**：周期岸
字面等于 `fibreShore S₀`（`S₀` 为第三坐标 0 片投影），
商岸共补集输入经 59A2 回提给原岸同一共补集。
商岸 `qr` 本体仍是输入，不冒充。 -/
theorem exists_common_binaryClose_period00161 {q r : ℕ}
    [NeZero q] [NeZero r] {S : Finset (Red q r 2)}
    (hSne : S.Nonempty)
    (hper : ∀ x, x ∈ S ↔ x + (0, 0, 1) ∈ S)
    (hquot : ∃ C₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2) × ZMod 1),
      ∀ Z : Finset (ZMod (q ^ 2) × ZMod (r ^ 2) × ZMod 1),
        IsSpectralPair
          (SquareBatch59A2.embedShore
            ((S.filter (fun x => x.2.2 = 0)).image
              (fun x => (x.1, x.2.1)))) Z →
          TilesWith Z C₀) :
    ∃ C : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith Y C := by
  classical
  set S₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)) :=
    (S.filter (fun x => x.2.2 = 0)).image (fun x => (x.1, x.2.1))
    with hS₀def
  have hsub : ∀ x ∈ S, x - (0, 0, 1) ∈ S := by
    intro x hx
    have hmem : x - (0, 0, 1) + (0, 0, 1) ∈ S := by
      rwa [sub_add_cancel]
    exact (hper (x - (0, 0, 1))).mpr hmem
  have hS₀ne : S₀.Nonempty := by
    obtain ⟨s, hs⟩ := hSne
    by_cases hs3 : s.2.2 = 0
    · exact ⟨(s.1, s.2.1), Finset.mem_image.mpr
        ⟨s, Finset.mem_filter.mpr ⟨hs, hs3⟩, rfl⟩⟩
    · have hs3' : s.2.2 = 1 := by
        have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases hcases s.2.2 with h | h
        · exact absurd h hs3
        · exact h
      refine ⟨(s.1, s.2.1), Finset.mem_image.mpr
        ⟨s - (0, 0, 1), Finset.mem_filter.mpr ⟨hsub s hs, ?_⟩, ?_⟩⟩
      · show (s - (0, 0, 1) : Red q r 2).2.2 = 0
        have h : s.2.2 - 1 = 0 := by rw [hs3']; decide
        convert h using 2
      · apply Prod.ext <;> simp
  have hSeq : S = SquareBatch59A2.fibreShore S₀ := by
    ext x
    simp only [SquareBatch59A2.fibreShore, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hx
      by_cases hx3 : x.2.2 = 0
      · exact Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨hx, hx3⟩, rfl⟩
      · have hx3' : x.2.2 = 1 := by
          have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases hcases x.2.2 with h | h
          · exact absurd h hx3
          · exact h
        refine Finset.mem_image.mpr
          ⟨x - (0, 0, 1), Finset.mem_filter.mpr ⟨hsub x hx, ?_⟩, ?_⟩
        · show (x - (0, 0, 1) : Red q r 2).2.2 = 0
          have h : x.2.2 - 1 = 0 := by rw [hx3']; decide
          convert h using 2
        · apply Prod.ext <;> simp
    · intro hx
      obtain ⟨s, hs, hsx⟩ := Finset.mem_image.mp hx
      obtain ⟨hsS, hs3⟩ := Finset.mem_filter.mp hs
      have h1 : s.1 = x.1 := by
        have h := congrArg Prod.fst hsx
        exact h
      have h2 : s.2.1 = x.2.1 := by
        have h := congrArg Prod.snd hsx
        exact h
      have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hcases x.2.2 with hx3 | hx3
      · have hxs : x = s :=
          Prod.ext h1.symm (Prod.ext h2.symm (by rw [hx3, hs3]))
        rw [hxs]
        exact hsS
      · have hxs : x = s + (0, 0, 1) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · show x.1 = s.1 + 0
            rw [add_zero, h1]
          · show x.2.1 = s.2.1 + 0
            rw [add_zero, h2]
          · show x.2.2 = s.2.2 + 1
            rw [hx3, hs3]
            decide
        rw [hxs]
        exact (hper s).mp hsS
  rw [hSeq]
  exact SquareBatch59A2.exists_common_fibreShore59 hS₀ne hquot

/-! ## §8 真例（真调用，非空真） -/

/-- 例一：反例岸证书补集铺砌真实伙伴（`p = 5`）。 -/
theorem example61_H_tiles_partner :
    TilesWith (partnerH61 5) ↑(certH61 5) :=
  SquareBatch53C.tilesWith_of_certificate certificate_shoreH61
    spectral_shoreH61

/-- 例二：反例岸经二阶周期支得全族共补集并铺砌伙伴。 -/
theorem example61_H_periodic_common :
    ∃ C : Set (Red 2 3 5),
      TilesWith (partnerH61 5) C := by
  obtain ⟨C, hC⟩ := exists_common_period200_six61
    (card_shoreH61 5) (period200_shoreH61 5)
  exact ⟨C, hC _ spectral_shoreH61⟩

/-- 例三：六点组装真调用反例岸（非周期输入空真，
周期支实际承担）。 -/
theorem example61_assembly_H :
    ∃ C : Set (Red 2 3 5),
      ∀ Y : Finset (Red 2 3 5),
        IsSpectralPair (shoreH61 5) Y → TilesWith Y C := by
  apply exists_common_odd23_card_six61 (by norm_num) (by norm_num)
    (by norm_num) (card_shoreH61 5)
  intro hnot _ _
  exact absurd (period200_shoreH61 5) hnot

/-- 例四：二点共补集真调用。`S = {0, (1,0,0)}`、
伙伴 `Y = {0, (2,0,0)} ⊆ Red 2 3 5` 真谱对，
同一补集铺砌之。 -/
theorem example61_card_two :
    ∃ C : Set (Red 2 3 5),
      TilesWith ({0, (2, 0, 0)} : Finset (Red 2 3 5)) C := by
  obtain ⟨C, hC⟩ := exists_common_complement_card_two61
    (S := ({0, (1, 0, 0)} : Finset (Red 2 3 5))) (by decide)
  refine ⟨C, hC _ ⟨by decide, ?_⟩⟩
  intro y hy z hz hyz
  rw [SquareBatch13C.gram_eq_sum_char]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
  have hsum : ∀ d : Red 2 3 5, d = (2, 0, 0) →
      (∑ s ∈ ({0, (1, 0, 0)} : Finset (Red 2 3 5)),
        productChar s d) = 0 := by
    intro d rfl
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : productChar (0 : Red 2 3 5) (2, 0, 0) = 1 := by
      simp [productChar]
    have h2 : productChar (1, 0, 0) ((2, 0, 0) : Red 2 3 5) = -1 := by
      unfold productChar
      simp only [Prod.fst_mul, Prod.snd_mul]
      have hchar : ZMod.stdAddChar (2 : ZMod (2 ^ 2)) = -1 :=
        SquareBatch60A1.stdAddChar_eq_neg_one (by decide) (by decide)
      simp [hchar]
    rw [h1, h2]
    norm_num
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact absurd rfl hyz
  · exact hsum _ (by decide)
  · exact hsum _ (by decide)
  · exact absurd rfl hyz

/-- 例五：BinaryClose 反例岸证书补集铺砌真实伙伴。 -/
theorem example61_B_tiles_partner :
    TilesWith partnerB61 ↑certB61 :=
  SquareBatch53C.tilesWith_of_certificate certificate_shoreB61
    spectral_shoreB61

/-! ## 验收登记

* 已真证：空伙伴支；`hmark` 过强反例（六点子群岸有
  真实伙伴但标记范围 Fourier 为零）及其显式证书；
  二点固定岸共补集；二/三阶周期六点岸共补集
  （商岸 3/2 点切片回提）；六点与 Odd23 组装输入
  弱化（剩余恰非周期有伙伴标记、`3p/6p` 非全纤维、
  `6p` 商岸非周期证书）；`6p` 商岸周期核销；
  60A1 reduced23 在 `n=36` 周期元分类；
  BinaryClose `qr` 反例岸（有伙伴、标记形非零失败、
  显式证书）；`2qr` 周期支 = 全纤维形回提；五真例。
* 未证（残余，精确）：Bell 10.13/10.14 本体
  （非周期六点有伙伴 ⇒ 标记非零）；primitive aperiodic
  `3p/6p` 非全纤维本体；BinaryClose 非周期 `qr/2qr`
  本体；CRT 搬运 reduced36 周期到商岸。顶层双向仍
  条件，不标过 Lean。
-/

#check @exists_common_of_no_partner61
#check @fourier_shoreH61_at_100
#check @spectral_shoreH61
#check @certificate_shoreH61
#check @exists_common_complement_card_two61
#check @exists_common_of_slice_pullback61
#check @exists_common_period200_six61
#check @exists_common_period030_six61
#check @exists_common_odd23_card_six61
#check @exists_common_odd23_of_aperiodic_inputs61
#check @exists_common_odd23_6p_fibre_periodic61
#check @bell_period36_classify61
#check @fourier_shoreB61_at_100
#check @spectral_shoreB61
#check @certificate_shoreB61
#check @exists_common_binaryClose_period00161
#check @example61_H_tiles_partner
#check @example61_H_periodic_common
#check @example61_assembly_H
#check @example61_card_two
#check @example61_B_tiles_partner
#print axioms exists_common_of_no_partner61
#print axioms fourier_shoreH61_at_100
#print axioms spectral_shoreH61
#print axioms certificate_shoreH61
#print axioms exists_common_complement_card_two61
#print axioms exists_common_of_slice_pullback61
#print axioms exists_common_period200_six61
#print axioms exists_common_period030_six61
#print axioms exists_common_odd23_card_six61
#print axioms exists_common_odd23_of_aperiodic_inputs61
#print axioms exists_common_odd23_6p_fibre_periodic61
#print axioms bell_period36_classify61
#print axioms spectral_shoreB61
#print axioms certificate_shoreB61
#print axioms exists_common_binaryClose_period00161
#print axioms example61_H_tiles_partner
#print axioms example61_card_two
#print axioms example61_B_tiles_partner

end PaqBRC.SquareBatch61A2
