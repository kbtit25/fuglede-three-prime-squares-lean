module

public import PaqBRC.SquareBatch4D

@[expose] public section

/-!
# 三平方 batch63 项 63A1：六点 `Red 2 3 p` 共补集捷径

派单：batch63（`ea923d6`）A1，基线 batch62 `7dfb84d`。

真 6 点固定岸 `S ⊂ Red 2 3 p = C₄ × C₉ × C_p`（`p` 素、
`p ≠ 2, 3`，故 `p ∤ 6`）。已有 4D odd absent deletion
（`SquareBatch4D.spectator_pair`）消去 `p` 轴：投影
`projRed : Red 2 3 p → C₄ × C₉` 在固定岸与一切 mate 上单射，
且投影是 `C₄ × C₉` 中真同谱对（两投影皆 6 点）。于是
`C₄ × C₉` 投影的一个共同补集 `C₀` 经满 `C_p` 因子原像
`projRed ⁻¹' C₀` 提升为原环境中服务一切 mate 的共同补集，
绕开 Bell shape / `hmark6` / 非 primitive 与 `p = 5` 变体。

## 残余（显式登记，不宣称无条件）

两素数共补集供给本体未证。本文件隔离两层精确接口：

* `SixPointC4C9Supply63`：本捷径实际消费的最小形——
  `C₄ × C₉` 中每个 6 点固定岸有服务一切两轴谱对 mate 的
  共同补集（B1 若先闭合 `C₄ × C₉` scoped 供给即可喂入）；
* `SharedTwoPrimeSupply63 := SquareBatch4D.TwoPrimeCanonicalSupply22 2 3`：
  与 B1 相同的共享依赖原名原形，推出上一层。

六点结论只在上述供给下成立，**不宣称六点无条件**，
不造 FKMS 前提，不改任何原签名、不降前提。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch63A1

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch4D

variable {p : ℕ} [NeZero p]

/-! ## §1 共享依赖与 scoped 供给接口 -/

/-- **与 B1 相同的共享依赖（未证，显式登记）**：两素数
canonical 共用补集在 `(2,3)` 的实例，原名原形
`SquareBatch4D.TwoPrimeCanonicalSupply22 2 3`，不改签名。 -/
def SharedTwoPrimeSupply63 : Prop :=
  TwoPrimeCanonicalSupply22 2 3

/-- **本捷径实际消费的 scoped 供给（未证，显式登记）**：
`C₄ × C₉` 中每个 6 点固定岸 `X₀` 有只依赖 `X₀` 的补集
`C₀`，铺砌一切与 `X₀` 成两轴谱对的 mate `Y₀`。
这是 `TwoPrimeCanonicalSupply22 2 3` 限制到 6 点固定岸的形；
B1 的 `C₄ × C₉` 六形树若闭合，喂入的正是这一层。 -/
def SixPointC4C9Supply63 : Prop :=
  ∀ X₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)), X₀.card = 6 →
    ∃ C₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      ∀ Y₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        IsSpectralPair₂₂ X₀ Y₀ → TilesWith Y₀ C₀

/-- 共享依赖 ⇒ scoped 供给（6 点固定岸非空，直接特化）。 -/
theorem sixPointSupply63_of_shared
    (hsup : SharedTwoPrimeSupply63) : SixPointC4C9Supply63 := by
  intro X₀ hcard
  exact hsup (by norm_num) (by norm_num) (by norm_num) X₀
    (Finset.card_pos.mp (by rw [hcard]; norm_num))

/-! ## §2 消 `p` 轴：投影真同谱对 + 两岸单射 -/

/-- `p` 素、`p ≠ 2, 3` ⇒ `p ∤ 6`（odd absent deletion 的
点数条件在 6 点自动满足，含 `p = 5`）。 -/
theorem not_dvd_six63 (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ p ∣ 6 := by
  intro hdvd
  have h6 : (6 : ℕ) = 2 * 3 := by norm_num
  rw [h6] at hdvd
  rcases (hp.dvd_mul.mp hdvd) with h | h
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp
      (by norm_num)).mp h)
  · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp
      (by norm_num)).mp h)

/-- **投影包（无条件）**：6 点固定岸 `S ⊂ Red 2 3 p` 与任一
mate `Y`（`IsSpectralPair S Y`）投影到 `C₄ × C₉` 后仍是真
两轴同谱对，投影在 `S` 与 `Y` 上皆单射，两投影皆恰 6 点。
真消费 4D `spectator_pair`（odd absent deletion）。 -/
theorem projection63 (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S Y : Finset (Red 2 3 p)} (hS : S.card = 6)
    (hs : IsSpectralPair S Y) :
    IsSpectralPair₂₂ (S.image (projRed (q := 2) (r := 3) (t := p)))
        (Y.image (projRed (q := 2) (r := 3) (t := p))) ∧
      Set.InjOn (projRed (q := 2) (r := 3) (t := p))
        (↑S : Set (Red 2 3 p)) ∧
      Set.InjOn (projRed (q := 2) (r := 3) (t := p))
        (↑Y : Set (Red 2 3 p)) ∧
      (S.image (projRed (q := 2) (r := 3) (t := p))).card = 6 ∧
      (Y.image (projRed (q := 2) (r := 3) (t := p))).card = 6 := by
  have hN : ¬ p ∣ S.card := by
    rw [hS]; exact not_dvd_six63 hp hp2 hp3
  obtain ⟨hs2, hinjS, hinjY⟩ :=
    spectator_pair (q := 2) (r := 3) (t := p)
      (by norm_num) (by norm_num) hp hp2 hp2 hp3 hs hN
  refine ⟨hs2, hinjS, hinjY, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinjS, hS]
  · rw [Finset.card_image_of_injOn hinjY, ← hs.card_eq, hS]

/-! ## §3 满 `C_p` 因子提升 -/

/-- 原像补集是满 `C_p` 因子：第三坐标任意换不改变成员资格。 -/
theorem mem_preimage_projRed63
    {C₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2))}
    (z : Red 2 3 p) (w : ZMod p) :
    z ∈ (projRed (q := 2) (r := 3) (t := p)) ⁻¹' C₀ ↔
      (z.1, z.2.1, w) ∈
        (projRed (q := 2) (r := 3) (t := p)) ⁻¹' C₀ :=
  Iff.rfl

/-- **满因子提升（无条件）**：若 `C₀ ⊂ C₄ × C₉` 铺砌一切
mate 的投影，则原像 `projRed ⁻¹' C₀`（满 `C_p` 因子）
铺砌一切原 mate。真消费投影单射与
`SquareMissing.tilesWith_preimage`。 -/
theorem lift_common63 (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.card = 6)
    {C₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2))}
    (hC₀ : ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
      TilesWith (Y.image (projRed (q := 2) (r := 3) (t := p))) C₀) :
    ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
      TilesWith Y ((projRed (q := 2) (r := 3) (t := p)) ⁻¹' C₀) := by
  intro Y hs
  obtain ⟨-, -, hinjY, -, -⟩ := projection63 hp hp2 hp3 hS hs
  exact tilesWith_preimage _ (fun a b => rfl) (fun a b => rfl)
    hinjY (hC₀ Y hs)

/-! ## §4 六点共补集（供给条件下） -/

/-- **63A1 主定理（scoped 供给条件下）**：6 点固定岸
`S ⊂ Red 2 3 p`（`p` 素、`p ≠ 2, 3`）有共同补集
`C' = projRed ⁻¹' C₀`；有 mate 时 `C₀` 是 `S` 的实际投影
在 `C₄ × C₉` 中的共同补集（结论第二合取项），无 mate 时
结论空真；`C'` 铺砌一切与 `S` 成谱对的
原 mate，且是满 `C_p` 因子（第三坐标任意换不变）。
供给 `SixPointC4C9Supply63` 未证时不宣称无条件。 -/
theorem six_point_common_complement63_of_scoped
    (hsup : SixPointC4C9Supply63)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.card = 6) :
    ∃ C₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      ∃ C' : Set (Red 2 3 p),
        C' = (projRed (q := 2) (r := 3) (t := p)) ⁻¹' C₀ ∧
        (∀ z : Red 2 3 p, ∀ w : ZMod p,
          z ∈ C' ↔ (z.1, z.2.1, w) ∈ C') ∧
        ((∃ Y, IsSpectralPair S Y) →
          ∀ Y₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
            IsSpectralPair₂₂
              (S.image (projRed (q := 2) (r := 3) (t := p))) Y₀ →
              TilesWith Y₀ C₀) ∧
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          TilesWith Y C' := by
  classical
  -- 固定岸投影恰 6 点：任取 mate 时由 projection63 给；
  -- 无 mate 时投影单射性仍需点数——改用供给前先证投影基数。
  -- 投影基数：若无 mate 结论空真，但 C₀ 仍须给出，故先分情形。
  by_cases hmate : ∃ Y, IsSpectralPair S Y
  · obtain ⟨Y₀, hs₀⟩ := hmate
    obtain ⟨-, -, -, hcardS, -⟩ :=
      projection63 hp hp2 hp3 hS hs₀
    obtain ⟨C₀, hC₀⟩ := hsup _ hcardS
    refine ⟨C₀, _, rfl, fun z w => mem_preimage_projRed63 z w,
      fun _ => hC₀, fun Y hs => ?_⟩
    obtain ⟨hs2, -, hinjY, -, -⟩ :=
      projection63 hp hp2 hp3 hS hs
    exact tilesWith_preimage _ (fun a b => rfl) (fun a b => rfl)
      hinjY (hC₀ _ hs2)
  · refine ⟨∅, _, rfl, fun z w => mem_preimage_projRed63 z w,
      fun h => absurd h hmate,
      fun Y hs => absurd ⟨Y, hs⟩ hmate⟩

/-- **63A1 主定理（与 B1 相同共享依赖条件下）**：供给取
原名原形 `TwoPrimeCanonicalSupply22 2 3`
（`SharedTwoPrimeSupply63`）。结论同上：共同补集是实际投影
共同补集的满 `C_p` 因子原像，服务一切原 mate。 -/
theorem six_point_common_complement63
    (hsup : SharedTwoPrimeSupply63)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.card = 6) :
    ∃ C₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      ∃ C' : Set (Red 2 3 p),
        C' = (projRed (q := 2) (r := 3) (t := p)) ⁻¹' C₀ ∧
        (∀ z : Red 2 3 p, ∀ w : ZMod p,
          z ∈ C' ↔ (z.1, z.2.1, w) ∈ C') ∧
        ((∃ Y, IsSpectralPair S Y) →
          ∀ Y₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
            IsSpectralPair₂₂
              (S.image (projRed (q := 2) (r := 3) (t := p))) Y₀ →
              TilesWith Y₀ C₀) ∧
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          TilesWith Y C' :=
  six_point_common_complement63_of_scoped
    (sixPointSupply63_of_shared hsup) hp hp2 hp3 hS

/-- **双岸铺砌（共享供给条件下）**：6 点谱对两岸皆
`TilesG`。固定岸轮换 + 谱对对称性真消费主定理。 -/
theorem six_point_tiles_both63
    (hsup : SharedTwoPrimeSupply63)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S Y : Finset (Red 2 3 p)} (hS : S.card = 6)
    (hs : IsSpectralPair S Y) :
    TilesG S ∧ TilesG Y := by
  obtain ⟨-, C', -, -, -, hC'⟩ :=
    six_point_common_complement63 hsup hp hp2 hp3 hS
  have hY : Y.card = 6 := by rw [← hs.card_eq, hS]
  obtain ⟨-, D', -, -, -, hD'⟩ :=
    six_point_common_complement63 hsup hp hp2 hp3 hY
  exact ⟨⟨D', hD' S hs.symm⟩, ⟨C', hC' Y hs⟩⟩

/-! ## §5 真调用例（`p = 5`） -/

/-- 例：`p = 5`、显式 6 点固定岸真调用主定理（供给为
显式假设，不冒充无条件）；同时无条件核 `5 ∤ 6` 与
满因子成员等价。 -/
theorem example63 (hsup : SharedTwoPrimeSupply63) :
    (¬ (5 : ℕ) ∣ 6) ∧
    ∃ C₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      ∃ C' : Set (Red 2 3 5),
        C' = (projRed (q := 2) (r := 3) (t := 5)) ⁻¹' C₀ ∧
        ∀ Y : Finset (Red 2 3 5),
          IsSpectralPair
            ({(0, 0, 0), (2, 0, 0), (0, 3, 0), (2, 3, 0),
              (0, 6, 0), (2, 6, 0)} : Finset (Red 2 3 5)) Y →
            TilesWith Y C' := by
  refine ⟨not_dvd_six63 (by norm_num) (by norm_num) (by norm_num),
    ?_⟩
  obtain ⟨C₀, C', hC', -, -, hC'Y⟩ :=
    six_point_common_complement63 (p := 5) hsup
      (by norm_num) (by norm_num) (by norm_num)
      (S := {(0, 0, 0), (2, 0, 0), (0, 3, 0), (2, 3, 0),
        (0, 6, 0), (2, 6, 0)}) (by decide)
  exact ⟨C₀, C', hC', hC'Y⟩

#check @SharedTwoPrimeSupply63
#check @SixPointC4C9Supply63
#check @sixPointSupply63_of_shared
#check @not_dvd_six63
#check @projection63
#check @mem_preimage_projRed63
#check @lift_common63
#check @six_point_common_complement63_of_scoped
#check @six_point_common_complement63
#check @six_point_tiles_both63
#check @example63

#print axioms sixPointSupply63_of_shared
#print axioms not_dvd_six63
#print axioms projection63
#print axioms mem_preimage_projRed63
#print axioms lift_common63
#print axioms six_point_common_complement63_of_scoped
#print axioms six_point_common_complement63
#print axioms six_point_tiles_both63
#print axioms example63

end PaqBRC.SquareBatch63A1
