module

public import PaqBRC.SquareBatch74A2

@[expose] public section

/-!
# 三平方 batch75 项 A1：h23 transport（q/r 交换）

派单 batch75 A.1：把已证 `SquareBatch74A2.h32_original74`
（原 `h32` 签名无条件）经真 product coordinate `AddEquiv`
交换前两轴，得到原 `h23` 签名（与
`SquareBatch72B4.note222_forward73` 的 `h23` 假设逐字一致），
不重证长证明、无新 supply Prop、无假设打包。

路线：`swapRed : Red a b t ≃+ Red b a t`
（`(x₁,x₂,x₃) ↦ (x₂,x₁,x₃)`）与水平面
`swapH : ZMod (a²) × ZMod (b²) ≃+ ZMod (b²) × ZMod (a²)`
（`Prod.swap`）保：character pairing（`productChar`
前两因子交换，乘法交换）/ Fourier 正交
（`IsSpectralTable.image`）、`TilesG`（复用 batch13A
`tilesG_image_addEquiv` 的 `AddEquiv` transport）、
`sliceH` 像（切片与交换可交换）、`IsSpectralPair`、
`IsSpectralPair₂₂`（复用 batch10B
`spectralPair₂₂_swap`）。消费 `h32_original74` 后换回。

边写边编：骨架先上 Modal 迭代（骨架仅
`DecidableEq` 实例一错，其余签名/名字通过）。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75A1

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1

variable {a b t : ℕ} [NeZero a] [NeZero b] [NeZero t]

/-! ## §1 坐标交换 `AddEquiv` -/

/-- 前两轴交换：`Red a b t ≃+ Red b a t`，
`(x₁, x₂, x₃) ↦ (x₂, x₁, x₃)`，第三轴不动。 -/
def swapRed : Red a b t ≃+ Red b a t where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl

@[simp]
theorem swapRed_apply (x : Red a b t) :
    swapRed x = (x.2.1, x.1, x.2.2) := rfl

/-- `swapRed` 对合（像集换回用）。 -/
theorem swapRed_swapRed (x : Red a b t) :
    swapRed (swapRed x) = x := rfl

/-- 水平面交换：
`ZMod (a²) × ZMod (b²) ≃+ ZMod (b²) × ZMod (a²)`。 -/
def swapH :
    (ZMod (a ^ 2) × ZMod (b ^ 2)) ≃+
      (ZMod (b ^ 2) × ZMod (a ^ 2)) where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl

@[simp]
theorem swapH_apply (x : ZMod (a ^ 2) × ZMod (b ^ 2)) :
    swapH x = Prod.swap x := rfl

/-! ## §2 transport 保持性 -/

/-- `TilesG` 沿前两轴交换 transport
（batch13A `tilesG_image_addEquiv` 特化）。 -/
theorem tilesG_image_swapRed {S : Finset (Red a b t)}
    (hS : TilesG S) :
    TilesG (S.image swapRed) :=
  (SquareBatch13A.tilesG_image_addEquiv swapRed).mpr hS

/-- character pairing 在前两轴交换下不变：
`productChar` 前两因子交换、第三因子不动。 -/
theorem productChar_swapRed (x y : Red a b t) :
    productChar (swapRed x) (swapRed y) =
      productChar x y := by
  simp only [swapRed_apply, productChar]
  ring

/-- `IsSpectralPair`（Fourier 正交）沿前两轴交换
transport：核逐项不变（`productChar_swapRed`）。 -/
theorem isSpectralPair_image_swapRed
    {S Y : Finset (Red a b t)}
    (h : IsSpectralPair S Y) :
    IsSpectralPair (S.image swapRed)
      (Y.image swapRed) :=
  h.image swapRed swapRed
    swapRed.injective.injOn swapRed.injective.injOn
    (fun x _ y _ => productChar_swapRed x y)

/-- `sliceH` 像与交换可交换：
交换后的 `j` 切片 = 原 `j` 切片的水平交换像
（第三坐标不动，切片指标 `j` 不变）。 -/
theorem sliceH_image_swapRed (Y : Finset (Red a b t))
    (j : ZMod t) :
    sliceH (Y.image swapRed) j =
      (sliceH Y j).image Prod.swap := by
  ext w
  constructor
  · intro hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hyY, hyj⟩ := Finset.mem_filter.mp hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hyY
    refine Finset.mem_image.mpr
      ⟨(u.1, u.2.1), ?_, rfl⟩
    exact Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨hu, hyj⟩, rfl⟩
  · intro hw
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨huY, huj⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_image.mpr
      ⟨swapRed u, ?_, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨u, huY, rfl⟩, huj⟩

/-- 水平交换两次回到原集。 -/
theorem image_swap_swap
    (X : Finset (ZMod (a ^ 2) × ZMod (b ^ 2))) :
    (X.image Prod.swap).image Prod.swap = X := by
  rw [Finset.image_image]
  simp [Function.comp_def]

/-- 交换像基数不变（`h32` 点数假设 transport）。 -/
theorem card_image_swapRed (S : Finset (Red a b t)) :
    (S.image swapRed).card = S.card :=
  Finset.card_image_of_injective S swapRed.injective

/-! ## §3 h23 原签名 -/

/-- **`h23` 原签名**（batch72B4 `note222_forward73`
的 `h23` 假设逐字）：由已证 `h32_original74`
经 q/r 交换 transport。`S ⊆ Red 2 3 p` 交换为
`S.image swapRed ⊆ Red 3 2 p` 喂 `h32`，得共同岸
`B₀ ⊆ ZMod (3²) × ZMod (2²)`，换回
`A₀ = B₀.image Prod.swap`；mate `Y` 交换后切片
`= (sliceH Y j).image Prod.swap`，两轴谱对经
batch10B `spectralPair₂₂_swap` 换回。 -/
theorem h23_original75 :
    ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 →
      p ≠ 3 → ∀ S : Finset (Red 2 3 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀
              (sliceH Y j) := by
  intro p _ hp hp2 hp3 S hStiles hcardS
  obtain ⟨B₀, hB₀⟩ :=
    SquareBatch74A2.h32_original74 p hp hp2 hp3
      (S.image swapRed)
      (tilesG_image_swapRed hStiles)
      (by rw [card_image_swapRed]; exact hcardS)
  refine ⟨B₀.image Prod.swap, ?_⟩
  intro Y hspec j
  have h := hB₀ (Y.image swapRed)
    (isSpectralPair_image_swapRed hspec) j
  rw [sliceH_image_swapRed] at h
  have h' := SquareBatch10B.spectralPair₂₂_swap h
  rwa [image_swap_swap] at h'

/-! ## §4 回归例（真调用） -/

/-- 回归例 1：`p = 5` 真调用 `h23_original75`。 -/
example (S : Finset (Red 2 3 5)) (hStiles : TilesG S)
    (hcardS : S.card = 3 * 5 ∨ S.card = 6 * 5) :
    ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      ∀ Y : Finset (Red 2 3 5), IsSpectralPair S Y →
      ∀ j : ZMod 5,
        SquareBatch4D.IsSpectralPair₂₂ A₀
          (sliceH Y j) :=
  h23_original75 5 (by norm_num) (by norm_num)
    (by norm_num) S hStiles hcardS

/-- 回归例 2：签名与 `note222_forward73` 的 `h23`
假设槽逐字对齐（类型 ascription 真调用）。 -/
example :
    ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 →
      p ≠ 3 → ∀ S : Finset (Red 2 3 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀
              (sliceH Y j) :=
  h23_original75

/-- 回归例 3：transport 工具真调用（交换两次、
切片交换、谱对交换在 `(2,3,5)` 上）。 -/
example (Y : Finset (Red 2 3 5)) (j : ZMod 5)
    {S : Finset (Red 2 3 5)}
    (hspec : IsSpectralPair S Y) :
    sliceH (Y.image swapRed) j =
        (sliceH Y j).image Prod.swap ∧
      IsSpectralPair (S.image swapRed)
        (Y.image swapRed) :=
  ⟨sliceH_image_swapRed Y j,
    isSpectralPair_image_swapRed hspec⟩

#check @swapRed
#check @swapH
#check @tilesG_image_swapRed
#check @productChar_swapRed
#check @isSpectralPair_image_swapRed
#check @sliceH_image_swapRed
#check @h23_original75

#print axioms tilesG_image_swapRed
#print axioms isSpectralPair_image_swapRed
#print axioms sliceH_image_swapRed
#print axioms h23_original75

/-!
## 残余登记

无残余：`h23` 原签名无条件闭合（消费已证
`h32_original74`，transport 全部真证/复用已证工具，
无新 supply Prop、无假设打包、无 `sorry`）。
`note222_forward73` 的其余接口
（`hquota/horEven/horOdd`）不在本线范围。
-/

end PaqBRC.SquareBatch75A1
