module

public import PaqBRC.DeleteSupply
public import PaqBRC.SquareBatch64B1

@[expose] public section

/-!
# 三平方 batch79 项 A2：一般奇 spectator 全轴删除 + H lift

纸稿 `coordination/papers/batch79-root-hpq-final-packing.md` §2
（及 §3 末 `L=1,E` 路由）：`E F D` 两两不同素数，`D` 奇
（spectator，第三轴），`E F` 任意水平素数含 `2`、任意顺序。
原谱对 `(X,Y)` 在 `C_{E²}×C_{F²}×C_{D²}`，`D ∤ |X|`、`X` 非空
⇒ 双岸皆铺砌。无未证一般两素数定理、无新 supply Prop。

路线（actual 签名，grep 核实）：
* `DeleteSupply.delete_spectral_pair_of_not_dvd`
  （`p:=D, m:=E², k:=F²`，`hcop : Coprime D (E²*F²)` 由不同
  素数导出）两次：`B=1,d=0`（`X` 删低位、`Y` 删反射位 `B-d=1`），
  再 `B=0,d=0` 删余位 ⇒ 谱对落在
  `C_{E²}×C_{F²}×C₁`，复合恰为横向投影 `projH79`（第三坐标平凡），
  两岸投影单射、基数不变。
* 平凡坐标对字面嵌入 `Red E F D = C_{E²}×C_{F²}×C_D` 第三坐标
  `0`，谱保持（`IsSpectralTable.image`，核第三因子两侧皆 `1`），
  消费 smallpack v2 `SquareBatch64B1.tilesG_of_mate`
  （74A2/75A2 同款用法）⇒ 嵌入双岸铺砌。
* 补集限制纤维 `0` 恢复横向 `H` 铺砌；原图以
  `projH79 ⁻¹' C_H`（即 `C_H ×` 全 spectator 轴）graph lift
  （`SquareMissing.tilesWith_preimage` + 投影单射）⇒ 原双岸铺砌。

接口供 C2：`odd_spectator_package79`（双岸 `TilesG` + 两岸
`projH79` 单射 + 投影像基数）与简形
`odd_spectator_tilesG79`。nonfull 支（A1 产出 Even 后得
`D ∤ N`）与 full `L=1,E` 支（B1 把 `F` 旋到第三轴后
`F ∤ N`）皆以参数 `(E,F,D)` 直接消费；旋转本身不在本文件。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch79A2

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1

/-- 三平方 ambient，spectator 轴第三。 -/
abbrev Amb79 (E F D : ℕ) :=
  ZMod (E ^ 2) × ZMod (F ^ 2) × ZMod (D ^ 2)

/-- 横向投影 `H = C_{E²}×C_{F²}`（删全 spectator 轴）。 -/
def projH79 {E F D : ℕ} (x : Amb79 E F D) :
    ZMod (E ^ 2) × ZMod (F ^ 2) :=
  (x.1, x.2.1)

/-- 横向点字面嵌入 `Red E F D`，第三坐标 `0`。 -/
def embedRed79 {E F D : ℕ}
    (h : ZMod (E ^ 2) × ZMod (F ^ 2)) : Red E F D :=
  (h.1, h.2, 0)

/-- 平凡第三坐标点字面嵌入 `Red E F D`，第三坐标 `0`
（第三模 `n` 任意，删除后为 `D^0`）。 -/
def embedTriv79 {E F D n : ℕ}
    (x : ZMod (E ^ 2) × ZMod (F ^ 2) × ZMod n) : Red E F D :=
  (x.1, x.2.1, 0)

/-! ## §1 纤维 0 恢复与 graph lift -/

/-- **补集限制纤维 0**：`H×{0}` 以 `C` 铺砌 `Red E F D`
⇒ `H` 以 `{h | (h,0) ∈ C}` 铺砌横向群。目标第三坐标 `0`
迫使补集元第三坐标 `0`。 -/
theorem tilesWith_H_of_tilesWith_embedRed79 {E F D : ℕ}
    {S : Finset (ZMod (E ^ 2) × ZMod (F ^ 2))}
    {C : Set (Red E F D)}
    (hC : TilesWith (S.image embedRed79) C) :
    TilesWith S {h | embedRed79 h ∈ C} := by
  intro z
  obtain ⟨⟨⟨s, hs⟩, ⟨c, hc⟩⟩, hsum, huniq⟩ :=
    hC (embedRed79 z)
  change s + c = embedRed79 z at hsum
  obtain ⟨h, hh, hheq⟩ := mem_image.mp hs
  have hs_eq : s = embedRed79 h := hheq.symm
  have hc3 : c.2.2 = 0 := by
    have h3 := congrArg (fun w : Red E F D => w.2.2) hsum
    rw [hs_eq] at h3
    simpa [embedRed79] using h3
  have hc_eq : c = embedRed79 (c.1, c.2.1) :=
    Prod.ext_iff.mpr ⟨rfl, Prod.ext_iff.mpr ⟨rfl, hc3⟩⟩
  have hsum' : embedRed79 (D := D) h
        + embedRed79 (D := D) (c.1, c.2.1)
      = embedRed79 (D := D) z := by
    rw [← hs_eq, ← hc_eq]; exact hsum
  have hsumH : h + (c.1, c.2.1) = z := by
    apply Prod.ext
    · simpa [embedRed79] using
        congrArg (fun w : Red E F D => w.1) hsum'
    · simpa [embedRed79] using
        congrArg (fun w : Red E F D => w.2.1) hsum'
  refine ⟨(⟨h, hh⟩, ⟨(c.1, c.2.1), ?_⟩), hsumH, ?_⟩
  · show embedRed79 (c.1, c.2.1) ∈ C
    rw [← hc_eq]; exact hc
  · intro a ha_eq
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := a
    have ha_eq' : u + v = z := ha_eq
    have hv' : embedRed79 v ∈ C := hv
    have hred := huniq
      (⟨embedRed79 u, mem_image_of_mem embedRed79 hu⟩,
        ⟨embedRed79 v, hv'⟩) (by
        show embedRed79 (D := D) u + embedRed79 (D := D) v
          = embedRed79 (D := D) z
        have he : embedRed79 (D := D) u + embedRed79 (D := D) v
            = embedRed79 (D := D) (u + v) :=
          Prod.ext_iff.mpr
            ⟨rfl, Prod.ext_iff.mpr ⟨rfl, add_zero 0⟩⟩
        rw [he, ha_eq'])
    have hu_eq : u = h := by
      have h1 := congrArg (fun a => a.1.val) hred
      change embedRed79 (D := D) u = s at h1
      rw [hs_eq] at h1
      simp only [embedRed79, Prod.mk.injEq] at h1
      exact Prod.ext h1.1 h1.2.1
    have hv_eq : v = (c.1, c.2.1) := by
      have h2 := congrArg (fun a => a.2.val) hred
      change embedRed79 (D := D) v = c at h2
      rw [hc_eq] at h2
      simp only [embedRed79, Prod.mk.injEq] at h2
      exact Prod.ext h2.1 h2.2.1
    exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext hv_eq)

/-- **graph lift**：投影单射 + 投影像以 `C_H` 铺砌横向群
⇒ 原岸以 `projH79 ⁻¹' C_H`（`C_H ×` 全 spectator 轴）铺砌。 -/
theorem tilesWith_of_projH79 {E F D : ℕ}
    {X : Finset (Amb79 E F D)}
    (hinj : Set.InjOn projH79 (↑X : Set (Amb79 E F D)))
    {C : Set (ZMod (E ^ 2) × ZMod (F ^ 2))}
    (hC : TilesWith (X.image projH79) C) :
    TilesWith X (projH79 ⁻¹' C) :=
  tilesWith_preimage projH79 (fun a b => rfl) (fun a b => rfl)
    hinj hC

/-! ## §2 平凡坐标嵌入谱保持 -/

/-- **嵌入谱保持**：`C_{E²}×C_{F²}×C₁` 谱对字面嵌入
`Red E F D` 第三坐标 `0` 仍谱对。 -/
theorem isSpectralPair_embedTriv79 {E F D n : ℕ}
    [NeZero E] [NeZero F] [NeZero D] [NeZero n]
    (hsub : ∀ u v : ZMod n, u = v)
    {S T : Finset (ZMod (E ^ 2) × ZMod (F ^ 2) × ZMod n)}
    (hs : IsSpectralPair S T) :
    IsSpectralPair (S.image (embedTriv79 (D := D)))
      (T.image (embedTriv79 (D := D))) := by
  have hinj : ∀ U : Finset (ZMod (E ^ 2) × ZMod (F ^ 2) × ZMod n),
      Set.InjOn (embedTriv79 (E := E) (F := F) (D := D) (n := n)) (↑U : Set _) := by
    intro U a _ b _ hab
    simp only [embedTriv79, Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (Prod.ext hab.2.1 (hsub _ _))
  refine hs.image (embedTriv79 (D := D)) (embedTriv79 (D := D)) (hinj S) (hinj T) ?_
  intro x _ y _
  have hx3 : x.2.2 = 0 := hsub _ _
  simp [productChar, embedTriv79, hx3]


/-! ## §3 主定理：奇 spectator 全轴删除 + H lift -/

/-- **batch79 A2 主包**（纸稿 §2/§3 末）：`E F D` 两两不同
素数、`D` 奇、`E F` 任意含 `2` 任意顺序，`(X,Y)` 原谱对、
`X` 非空、`D ∤ |X|` ⇒ 双岸铺砌、两岸横向投影单射、投影像
基数不变。删除两次 `B=1,d=0` → `B=0,d=0`，嵌入
`Red E F D` 字面 `0` 消费 smallpack v2，纤维 `0` 恢复，
全 spectator 轴 graph lift。 -/
theorem odd_spectator_package79 {E F D : ℕ}
    [NeZero E] [NeZero F] [NeZero D]
    (hE : E.Prime) (hF : F.Prime) (hD : D.Prime) (hD2 : D ≠ 2)
    (hEF : E ≠ F) (hDE : D ≠ E) (hDF : D ≠ F)
    {X Y : Finset (Amb79 E F D)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y) (hN : ¬ D ∣ X.card) :
    TilesG X ∧ TilesG Y
      ∧ Set.InjOn projH79 (↑X : Set (Amb79 E F D))
      ∧ Set.InjOn projH79 (↑Y : Set (Amb79 E F D))
      ∧ (X.image projH79).card = X.card
      ∧ (Y.image projH79).card = Y.card := by
  have hcop : Nat.Coprime D (E ^ 2 * F ^ 2) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.pow_right 2
        ((Nat.coprime_primes hD hE).mpr hDE))
      (Nat.Coprime.pow_right 2
        ((Nat.coprime_primes hD hF).mpr hDF))
  -- 第一次删除 B=1, d=0：X 删低位，Y 删反射位 1
  obtain ⟨hs1, hcardX1, _hcardY1, hinjX1, hinjY1⟩ :=
    DeleteSupply.delete_spectral_pair_of_not_dvd
      (p := D) (m := E ^ 2) (k := F ^ 2) (B := 1) (d := 0)
      hD hD2 hcop (by norm_num) hs hN
  -- 第二次删除 B=0, d=0：删余位，落平凡第三坐标
  obtain ⟨hs2, _hcardX2, _hcardY2, hinjX2, hinjY2⟩ :=
    DeleteSupply.delete_spectral_pair_of_not_dvd
      (p := D) (m := E ^ 2) (k := F ^ 2) (B := 0) (d := 0)
      hD hD2 hcop (by norm_num) hs1 (by rw [hcardX1]; exact hN)
  -- 复合删除单射
  have hinjXcomp : Set.InjOn
      (ReflectDigit.deleteAxis (p := D) (m := E ^ 2)
          (k := F ^ 2) (B := 0) 0
        ∘ ReflectDigit.deleteAxis (p := D) (m := E ^ 2)
          (k := F ^ 2) (B := 1) 0)
      (↑X : Set (Amb79 E F D)) :=
    Set.InjOn.comp hinjX2 hinjX1
      (fun x hx => Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _
          (Finset.mem_coe.mp hx)))
  have hinjYcomp : Set.InjOn
      (ReflectDigit.deleteAxis (p := D) (m := E ^ 2)
          (k := F ^ 2) (B := 0) 0
        ∘ ReflectDigit.deleteAxis (p := D) (m := E ^ 2)
          (k := F ^ 2) (B := 1) 1)
      (↑Y : Set (Amb79 E F D)) :=
    Set.InjOn.comp hinjY2 hinjY1
      (fun x hx => Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _
          (Finset.mem_coe.mp hx)))
  -- 横向投影单射（复合第三坐标平凡）
  have hinjHX : Set.InjOn projH79
      (↑X : Set (Amb79 E F D)) := by
    intro a ha b hb hab
    have hab1 : a.1 = b.1 :=
      congrArg (fun w : ZMod (E ^ 2) × ZMod (F ^ 2) => w.1) hab
    have hab2 : a.2.1 = b.2.1 :=
      congrArg (fun w : ZMod (E ^ 2) × ZMod (F ^ 2) => w.2) hab
    apply hinjXcomp ha hb
    exact Prod.ext_iff.mpr
      ⟨hab1, Prod.ext_iff.mpr
        ⟨hab2, Subsingleton.elim (α := ZMod 1) _ _⟩⟩
  have hinjHY : Set.InjOn projH79
      (↑Y : Set (Amb79 E F D)) := by
    intro a ha b hb hab
    have hab1 : a.1 = b.1 :=
      congrArg (fun w : ZMod (E ^ 2) × ZMod (F ^ 2) => w.1) hab
    have hab2 : a.2.1 = b.2.1 :=
      congrArg (fun w : ZMod (E ^ 2) × ZMod (F ^ 2) => w.2) hab
    apply hinjYcomp ha hb
    exact Prod.ext_iff.mpr
      ⟨hab1, Prod.ext_iff.mpr
        ⟨hab2, Subsingleton.elim (α := ZMod 1) _ _⟩⟩
  -- 嵌入像 = 横向投影像再嵌入（两岸）
  have hembX :
      (((X.image (ReflectDigit.deleteAxis (p := D) (m := E ^ 2)
            (k := F ^ 2) (B := 1) 0)).image
          (ReflectDigit.deleteAxis (p := D) (m := E ^ 2)
            (k := F ^ 2) (B := 0) 0)).image
        (embedTriv79 (D := D)))
      = (X.image projH79).image (embedRed79 (D := D)) := by
    rw [Finset.image_image, Finset.image_image,
      Finset.image_image]
    congr 1
  have hembY :
      (((Y.image (ReflectDigit.deleteAxis (p := D) (m := E ^ 2)
            (k := F ^ 2) (B := 1) (1 - 0))).image
          (ReflectDigit.deleteAxis (p := D) (m := E ^ 2)
            (k := F ^ 2) (B := 0) (0 - 0))).image
        (embedTriv79 (D := D)))
      = (Y.image projH79).image (embedRed79 (D := D)) := by
    rw [Finset.image_image, Finset.image_image,
      Finset.image_image]
    congr 1
  -- smallpack v2：嵌入双岸铺砌
  have hsEmb := isSpectralPair_embedTriv79 (D := D) (n := D ^ 0) (fun u v =>
    Subsingleton.elim (α := ZMod 1) u v) hs2
  have hSne :
      (((X.image (ReflectDigit.deleteAxis (p := D) (m := E ^ 2)
            (k := F ^ 2) (B := 1) 0)).image
          (ReflectDigit.deleteAxis (p := D) (m := E ^ 2)
            (k := F ^ 2) (B := 0) 0)).image
        (embedTriv79 (D := D))).Nonempty :=
    ((hX.image _).image _).image _
  obtain ⟨hTilesXred, hTilesYred⟩ :=
    tilesG_of_mate hE hF hD hEF hDE hDF hSne hsEmb
  rw [hembX] at hTilesXred
  rw [hembY] at hTilesYred
  obtain ⟨CX, hCX⟩ := hTilesXred
  obtain ⟨CY, hCY⟩ := hTilesYred
  refine ⟨⟨projH79 ⁻¹' {h | embedRed79 h ∈ CX},
      tilesWith_of_projH79 hinjHX
        (tilesWith_H_of_tilesWith_embedRed79 hCX)⟩,
    ⟨projH79 ⁻¹' {h | embedRed79 h ∈ CY},
      tilesWith_of_projH79 hinjHY
        (tilesWith_H_of_tilesWith_embedRed79 hCY)⟩,
    hinjHX, hinjHY,
    Finset.card_image_of_injOn hinjHX,
    Finset.card_image_of_injOn hinjHY⟩

/-- **简形接口**（供 C2 直接消费）：同假设 ⇒ 双岸 `TilesG`。
nonfull 支 `D ∤ N`、full `L=1,E` 支旋转后 `F ∤ N` 皆以
参数 `(E,F,D)` 代入。 -/
theorem odd_spectator_tilesG79 {E F D : ℕ}
    [NeZero E] [NeZero F] [NeZero D]
    (hE : E.Prime) (hF : F.Prime) (hD : D.Prime) (hD2 : D ≠ 2)
    (hEF : E ≠ F) (hDE : D ≠ E) (hDF : D ≠ F)
    {X Y : Finset (Amb79 E F D)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y) (hN : ¬ D ∣ X.card) :
    TilesG X ∧ TilesG Y :=
  let h := odd_spectator_package79 hE hF hD hD2 hEF hDE hDF
    hX hs hN
  ⟨h.1, h.2.1⟩

/-! ## §4 回归例（真调用，两方向水平含 2） -/

/-- 单点谱对（正交空真）。 -/
theorem isSpectralPair_singleton79 {E F D : ℕ}
    [NeZero E] [NeZero F] [NeZero D] :
    IsSpectralPair ({0} : Finset (Amb79 E F D))
      ({0} : Finset (Amb79 E F D)) :=
  ⟨rfl, fun y hy z hz hne => by
    rw [mem_singleton] at hy hz
    exact absurd (hy.trans hz.symm) hne⟩

/-- 回归：`E=2,F=3,D=5`（水平含 2），主包真调用。 -/
theorem regression_package79 :
    TilesG ({0} : Finset (Amb79 2 3 5))
      ∧ TilesG ({0} : Finset (Amb79 2 3 5))
      ∧ Set.InjOn projH79
          (↑({0} : Finset (Amb79 2 3 5))
            : Set (Amb79 2 3 5)) :=
  let h := odd_spectator_package79 (E := 2) (F := 3) (D := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨0, by simp⟩ isSpectralPair_singleton79
    (by simp)
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- 回归：镜像方向 `E=3,F=2,D=5`，简形真调用。 -/
theorem regression_tilesG79_mirror :
    TilesG ({0} : Finset (Amb79 3 2 5))
      ∧ TilesG ({0} : Finset (Amb79 3 2 5)) :=
  odd_spectator_tilesG79 (E := 3) (F := 2) (D := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨0, by simp⟩ isSpectralPair_singleton79
    (by simp)

#check @tilesWith_H_of_tilesWith_embedRed79
#check @tilesWith_of_projH79
#check @isSpectralPair_embedTriv79
#print axioms tilesWith_H_of_tilesWith_embedRed79
#print axioms tilesWith_of_projH79
#print axioms isSpectralPair_embedTriv79
#check @odd_spectator_package79
#check @odd_spectator_tilesG79
#check @regression_package79
#check @regression_tilesG79_mirror
#print axioms odd_spectator_package79
#print axioms odd_spectator_tilesG79
#print axioms isSpectralPair_singleton79
#print axioms regression_package79
#print axioms regression_tilesG79_mirror

end PaqBRC.SquareBatch79A2
