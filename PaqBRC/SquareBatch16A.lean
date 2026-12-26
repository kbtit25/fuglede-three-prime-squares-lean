module

public import PaqBRC.SquareBatch15B

@[expose] public section

/-!
# 三平方 batch16：二元 / 单低标签 missing 消去 `LiT2Input`

消费交接 commit `d10a425`（15:00 节）。batch15 已证
`tiles_variant_of_missing`、`tiles_data_of_missing` 均无
`LiT2Input`，只有 `tiles_both_of_missing_li` 仍吃该输入。
本文件按 15:00 节的直接陪集回提关闭二元情形，并给出
一般 `t` 的单低标签复用接口：

* `tiles_both_of_one_low_label`：原 `Amb q r t`、两两不同
  素数、非空、真实 `IsSpectralPair X Y`、原 missing 条件，
  再加「所有 `y ∈ Y` 共用同一低标签 `ℓ < t`」，则
  `TilesG X ∧ TilesG Y`，不加任何供给 Prop。
* `tiles_both_of_missing_two`：`t = 2` 时 missing 条件本身
  迫使单一低标签，故只保留原条件即得双岸普通铺砌，
  无 `LiT2Input`。

路径：消费 batch15 `tiles_variant_of_missing` 的 `σ ≡ 0`，
得较小群 `Red q r t` 中 `Y.image (sourceMap 0)` 的真实铺砌
补集 `C'`。源 `Y` 全落在固定低标签 `ℓ` 的陪集
`y = (0,0,ℓ) + embedT (sourceMap 0 y)`，其中
`embedT (a,b,u) = (a,b,t·u)` 把小群等同到原群的 `t` 倍数
子群；补集经 `embedT` 嵌入再加低位代表
`{(0,0,w) : w < t}` 回提：目标的低位先决定唯一代表
（`castHom` 到 `ZMod t` 读出），消去代表后用原子群唯一
分解——低位加 `ℓ` 的 carry 由平移吸收，不需要共同补集
对所有 shift 成立。数据岸 `X` 复用
`tiles_data_of_missing` 与 `tilesWith_data_preimage`。
不绕逐桶 `RowZeroFamily`、FKMS 或外部公理；现有条件定理
`tiles_both_of_missing_li` 不动。

边界：奇素数旧源有两个以上低标签时此直接陪集方法不覆盖，
`LiT2Input` 的精确边界保留；不把整个 missing 或三平方
标为无条件全过，顶层未闭合不标过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch16A

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch15A
open PaqBRC.SquareBatch15B

variable {q r t : ℕ} [NeZero q] [NeZero r] [NeZero t]

/-! ## 1. 一般 `t` 的子群嵌入与陪集代表回提 -/

/-- 子群嵌入 `Red q r t → Amb q r t`：第三坐标 `u ↦ t·u`
（`u` 以 `0 ≤ u.val < t` 的代表读出），前两轴恒等。
像即原群的 `t` 倍数子群（第三坐标低位恒 `0`）。
`SquareMissing.subgroupEmbed` 的一般 `t` 版。 -/
def embedT (c : Red q r t) : Amb q r t :=
  (c.1, c.2.1, ((t * c.2.2.val : ℕ) : ZMod (t ^ 2)))

theorem embedT_injective : Function.Injective (embedT (q := q) (r := r) (t := t)) := by
  intro a b h
  have h1 : a.1 = b.1 := congrArg (fun x : Amb q r t => x.1) h
  have h2 : a.2.1 = b.2.1 := congrArg (fun x : Amb q r t => x.2.1) h
  have h3 : ((t * a.2.2.val : ℕ) : ZMod (t ^ 2)) =
      ((t * b.2.2.val : ℕ) : ZMod (t ^ 2)) :=
    congrArg (fun x : Amb q r t => x.2.2) h
  have ha2 : a.2.2.val < t := ZMod.val_lt _
  have hb2 : b.2.2.val < t := ZMod.val_lt _
  have hval : a.2.2.val = b.2.2.val := by
    have h4 := congrArg ZMod.val h3
    rw [ZMod.val_natCast_of_lt (by
          have h := Nat.mul_le_mul_left t (Nat.succ_le_of_lt ha2)
          nlinarith [NeZero.pos t]),
      ZMod.val_natCast_of_lt (by
          have h := Nat.mul_le_mul_left t (Nat.succ_le_of_lt hb2)
          nlinarith [NeZero.pos t])] at h4
    exact Nat.mul_left_cancel (NeZero.pos t) h4
  exact Prod.ext h1 (Prod.ext h2 (ZMod.val_injective _ hval))

theorem embedT_add (a b : Red q r t) :
    embedT (a + b) = embedT a + embedT b := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show ((t * (a.2.2 + b.2.2).val : ℕ) : ZMod (t ^ 2)) =
    ((t * a.2.2.val : ℕ) : ZMod (t ^ 2)) +
      ((t * b.2.2.val : ℕ) : ZMod (t ^ 2))
  have hmod : (a.2.2 + b.2.2).val ≡ a.2.2.val + b.2.2.val [MOD t] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  have hcast : ((t * (a.2.2 + b.2.2).val : ℕ) : ZMod (t ^ 2)) =
      ((t * (a.2.2.val + b.2.2.val) : ℕ) : ZMod (t ^ 2)) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    have h := hmod.mul_left' t
    rwa [pow_two] 
  rw [hcast]
  push_cast
  ring

/-- 低位代表集 `{(0,0,w) : w < t}`，子群 `embedT` 的陪集代表。 -/
def repsT : Set (Amb q r t) :=
  {z | ∃ w < t, z = (0, 0, ((w : ℕ) : ZMod (t ^ 2)))}

/-- 较小群补集的回提：经 `embedT` 嵌入再加低位代表。 -/
def insertSetT (C' : Set (Red q r t)) : Set (Amb q r t) :=
  {z | ∃ c ∈ C', ∃ ρ ∈ repsT, embedT c + ρ = z}

/-- **陪集回提（一般 `t`）**：若 `C'` 在小群 `Red q r t`
铺砌 `Y'`，则 `insertSetT C'` 在原群铺砌 `embedT Y'`。
目标低位由 `castHom` 读出并唯一决定低位代表，消去代表后
用原子群唯一分解。 -/
theorem tilesWith_embedT_insert {Y' : Finset (Red q r t)}
    {C' : Set (Red q r t)} (hC : TilesWith Y' C') :
    TilesWith (Y'.image embedT) (insertSetT C') := by
  classical
  intro z
  set r₀ : Amb q r t := (0, 0, ((low z : ℕ) : ZMod (t ^ 2))) with hr₀_def
  have hr₀ : r₀ ∈ repsT := ⟨low z, low_lt z, rfl⟩
  set g : Red q r t := (z.1, z.2.1, high z) with hg_def
  have hgz : embedT g + r₀ = z := by
    refine Prod.ext (by simp [embedT, hr₀_def, hg_def])
      (Prod.ext (by simp [embedT, hr₀_def, hg_def]) ?_)
    show ((t * (high z).val : ℕ) : ZMod (t ^ 2)) +
        ((low z : ℕ) : ZMod (t ^ 2)) = z.2.2
    rw [high_val]
    conv_rhs => rw [third_split z]
    push_cast
    ring
  obtain ⟨⟨⟨y', hy'⟩, ⟨c', hc'⟩⟩, ha, hua⟩ := hC g
  have ha' : y' + c' = g := ha
  refine ⟨(⟨embedT y', Finset.mem_image_of_mem _ hy'⟩,
    ⟨embedT c' + r₀, ⟨c', hc', r₀, hr₀, rfl⟩⟩), ?_, ?_⟩
  · show embedT y' + (embedT c' + r₀) = z
    rw [← add_assoc, ← embedT_add, ha']
    exact hgz
  · intro a ha_eq
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := a
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨c, hc, ρ, hρ, rfl⟩ := hv
    obtain ⟨w, hw, rfl⟩ := hρ
    have ha_eq' : embedT y₁ + (embedT c + (0, 0, ((w : ℕ) : ZMod (t ^ 2))))
        = z := ha_eq
    -- 低位代表由目标低位唯一决定（castHom 到 ZMod t 读出）
    have hw_eq : w = low z := by
      have hcast := congrArg
        (fun u : Amb q r t =>
          ZMod.castHom (dvd_pow_self t (two_ne_zero)) (ZMod t) u.2.2)
        ha_eq'
      have hzero : ∀ d : Red q r t,
          ZMod.castHom (dvd_pow_self t (two_ne_zero)) (ZMod t)
            (embedT d).2.2 = 0 := by
        intro d
        show ZMod.castHom _ _ ((t * d.2.2.val : ℕ) : ZMod (t ^ 2)) = 0
        rw [castHom_eq_low_cast,
          ZMod.val_natCast_of_lt (by
            have h := Nat.mul_le_mul_left t
              (Nat.succ_le_of_lt (ZMod.val_lt d.2.2))
            nlinarith [NeZero.pos t])]
        simp
      have hρcast :
          ZMod.castHom (dvd_pow_self t (two_ne_zero)) (ZMod t)
              (((w : ℕ) : ZMod (t ^ 2))) = ((w : ℕ) : ZMod t) := by
        rw [castHom_eq_low_cast,
          ZMod.val_natCast_of_lt (lt_of_lt_of_le hw
            (Nat.le_self_pow two_ne_zero t)),
          Nat.mod_eq_of_lt hw]
      have hzcast :
          ZMod.castHom (dvd_pow_self t (two_ne_zero)) (ZMod t) z.2.2
            = ((low z : ℕ) : ZMod t) := by
        rw [castHom_eq_low_cast]
        rfl
      rw [hzcast] at hcast
      have hsum : ZMod.castHom (dvd_pow_self t (two_ne_zero)) (ZMod t)
            (embedT y₁ + (embedT c +
              (0, 0, ((w : ℕ) : ZMod (t ^ 2))))).2.2
          = ((w : ℕ) : ZMod t) := by
        show ZMod.castHom _ _
            ((embedT y₁).2.2 + ((embedT c).2.2 +
              ((w : ℕ) : ZMod (t ^ 2)))) = _
        rw [map_add, map_add, hzero, hzero, hρcast]
        simp
      rw [hsum] at hcast
      have hmod : w ≡ low z [MOD t] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      exact hmod.eq_of_lt_of_lt hw (low_lt z)
    -- 消去代表后得到原子群分解
    have hred : y₁ + c = g := by
      apply embedT_injective
      have hsum : embedT y₁ + embedT c = embedT g := by
        have h := ha_eq'
        have hrep : (0, 0, ((w : ℕ) : ZMod (t ^ 2))) = r₀ := by
          rw [hw_eq, hr₀_def]
        rw [hrep, ← hgz] at h
        have h' : (embedT y₁ + embedT c) + r₀ = embedT g + r₀ := by
          rw [add_assoc]
          exact h
        exact add_right_cancel h'
      rw [embedT_add]
      exact hsum
    have huniq := hua (⟨y₁, hy₁⟩, ⟨c, hc⟩) hred
    have hy_eq : y₁ = y' := congrArg (fun a => a.1.val) huniq
    have hc_eq : c = c' := congrArg (fun a => a.2.val) huniq
    refine Prod.ext (Subtype.ext (by
      show embedT y₁ = embedT y'
      rw [hy_eq])) (Subtype.ext ?_)
    show embedT c + (0, 0, ((w : ℕ) : ZMod (t ^ 2))) = embedT c' + r₀
    rw [hc_eq, hw_eq]

theorem embedT_sourceMap_zero_of_low_eq {y : Amb q r t} {a : ℕ}
    (hy : low y = a) :
    embedT (sourceMap (fun _ => 0) y) =
      y - (0, 0, ((a : ℕ) : ZMod (t ^ 2))) := by
  refine Prod.ext (by simp [embedT, sourceMap])
    (Prod.ext (by simp [embedT, sourceMap]) ?_)
  show ((t * (sourceMap (fun _ => 0) y).2.2.val : ℕ) : ZMod (t ^ 2)) =
    y.2.2 - ((a : ℕ) : ZMod (t ^ 2))
  have hval : (sourceMap (fun _ => 0) y).2.2.val = y.2.2.val / t := by
    show (high y + 0).val = _
    rw [add_zero, high_val]
  rw [hval]
  conv_rhs => rw [third_split y, hy]
  push_cast
  ring

/-- **单低标签源岸回提**：`Y` 全落在低标签 `ℓ` 的陪集时，
较小群补集（铺砌未平移约化源岸 `Y.image (sourceMap 0)`）
经平移 + 陪集回提给出原源岸补集。低位加 `ℓ` 的 carry
由整体平移吸收。 -/
theorem tiles_source_of_one_low_label {Y : Finset (Amb q r t)}
    (hone : ∃ ℓ < t, ∀ y ∈ Y, low y = ℓ)
    {C' : Set (Red q r t)}
    (hC : TilesWith (Y.image (sourceMap (fun _ => 0))) C') :
    TilesG Y := by
  classical
  obtain ⟨ℓ, -, hlow⟩ := hone
  set d : Amb q r t := -(0, 0, ((ℓ : ℕ) : ZMod (t ^ 2))) with hd_def
  have himage : Y.image (· + d) =
      (Y.image (sourceMap (fun _ => 0))).image embedT := by
    ext u
    constructor
    · intro hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_image.mpr
        ⟨sourceMap (fun _ => 0) y, Finset.mem_image_of_mem _ hy, ?_⟩
      rw [embedT_sourceMap_zero_of_low_eq (hlow y hy), hd_def,
        sub_eq_add_neg]
    · intro hu
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
      rw [embedT_sourceMap_zero_of_low_eq (hlow y hy), hd_def,
        sub_eq_add_neg]
  refine ⟨insertSetT C', ?_⟩
  apply tilesWith_of_image_add d
  rw [himage]
  exact tilesWith_embedT_insert hC

/-! ## 2. 双岸普通铺砌：单低标签（一般 `t`）与二元 missing -/

/-- **单低标签双岸普通铺砌（无 `LiT2Input`）**：原
`Amb q r t`、两两不同素数、非空、真实谱对、原 missing
条件，且所有 `y ∈ Y` 共用同一低标签 `ℓ < t`，则双岸
普通铺砌。源岸消费 batch15 `tiles_variant_of_missing`
的 `σ ≡ 0` 真实较小群补集经陪集回提；数据岸复用
`tiles_data_of_missing` + `tilesWith_data_preimage`。
不加任何供给 Prop。 -/
theorem tiles_both_of_one_low_label (ht : t.Prime) (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, SquareMissing.low y ≠ b)
    (hone : ∃ ℓ < t, ∀ y ∈ Y, SquareMissing.low y = ℓ) :
    TilesG X ∧ TilesG Y := by
  classical
  have red := SquareMissing.square_missing_reduction ht hq hr htq htr
    hs miss
  -- 数据岸：约化铺砌沿 dataMap 全纤维原像回提
  obtain ⟨Cdata, hCdata⟩ :=
    tiles_data_of_missing ht hq hr hqr htq htr hX hs miss
  have hTilesX : TilesG X :=
    ⟨dataMap ⁻¹' Cdata, tilesWith_data_preimage red.data_inj hCdata⟩
  -- 源岸：σ ≡ 0 变体即未平移约化源岸（经第三轴 cast）
  have hvar := tiles_variant_of_missing ht hq hr hqr htq htr hX hs miss
    (fun _ _ => 0)
  rw [shiftedVariant_zero_eq] at hvar
  have hshift : shiftOfSigma (fun _ _ => (0 : ℕ)) =
      (fun _ => (0 : ZMod t)) := by
    funext b
    simp [shiftOfSigma]
  rw [hshift] at hvar
  have hTilesY' : TilesG (Y.image (sourceMap (fun _ => 0))) :=
    (SquareBatch13A.tilesG_image_addEquiv (redCast q r t)).mp hvar
  obtain ⟨C', hC'⟩ := hTilesY'
  exact ⟨hTilesX, tiles_source_of_one_low_label hone hC'⟩

/-- **二元 missing 双岸普通铺砌（无 `LiT2Input`）**：
`t = 2` 时原 missing 条件本身迫使 `Y` 单一低标签，
故保持两两不同素数、非空、真实谱对、原
`miss : ∃ b < 2, ∀ y ∈ Y, low y ≠ b` 即得
`TilesG X ∧ TilesG Y`，不加任何供给 Prop。
奇素数多低标签情形不在此覆盖内，`LiT2Input` 边界保留。 -/
theorem tiles_both_of_missing_two {q r : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    {X Y : Finset (Amb q r 2)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < 2, ∀ y ∈ Y, SquareMissing.low y ≠ b) :
    TilesG X ∧ TilesG Y := by
  obtain ⟨b, hb, hm⟩ := miss
  have miss' : ∃ b < 2, ∀ y ∈ Y, SquareMissing.low y ≠ b :=
    ⟨b, hb, hm⟩
  have hone : ∃ ℓ < 2, ∀ y ∈ Y, SquareMissing.low y = ℓ := by
    refine ⟨1 - b, by omega, fun y hy => ?_⟩
    have h1 : SquareMissing.low y < 2 := low_lt y
    have h2 := hm y hy
    omega
  exact tiles_both_of_one_low_label (t := 2) Nat.prime_two hq hr hqr
    (fun e => hq2 e.symm) (fun e => hr2 e.symm) hX hs miss' hone

/-! ## 3. 平移源岸保持谱对（`ℓ = 1` 验收例用） -/

/-- 源岸整体平移不改变 Gram：每坐标相位差中平移量消去。 -/
theorem gram_add_right {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    (X : Finset (ZMod m × ZMod n × ZMod k))
    (y z d : ZMod m × ZMod n × ZMod k) :
    Selector.gram productChar X (y + d) (z + d) =
      Selector.gram productChar X y z := by
  unfold Selector.gram
  apply Finset.sum_congr rfl
  intro x _
  have h1 : star (ZMod.stdAddChar (x.1 * (y + d).1)) *
        ZMod.stdAddChar (x.1 * (z + d).1) =
      star (ZMod.stdAddChar (x.1 * y.1)) *
        ZMod.stdAddChar (x.1 * z.1) := by
    rw [phase, phase]
    congr 1
    simp only [Prod.fst_add]
    ring
  have h2 : star (ZMod.stdAddChar (x.2.1 * (y + d).2.1)) *
        ZMod.stdAddChar (x.2.1 * (z + d).2.1) =
      star (ZMod.stdAddChar (x.2.1 * y.2.1)) *
        ZMod.stdAddChar (x.2.1 * z.2.1) := by
    rw [phase, phase]
    congr 1
    simp only [Prod.snd_add, Prod.fst_add]
    ring
  have h3 : star (ZMod.stdAddChar (x.2.2 * (y + d).2.2)) *
        ZMod.stdAddChar (x.2.2 * (z + d).2.2) =
      star (ZMod.stdAddChar (x.2.2 * y.2.2)) *
        ZMod.stdAddChar (x.2.2 * z.2.2) := by
    rw [phase, phase]
    congr 1
    simp only [Prod.snd_add]
    ring
  unfold productChar
  rw [show star (ZMod.stdAddChar (x.1 * (y + d).1) *
        ZMod.stdAddChar (x.2.1 * (y + d).2.1) *
        ZMod.stdAddChar (x.2.2 * (y + d).2.2)) *
      (ZMod.stdAddChar (x.1 * (z + d).1) *
        ZMod.stdAddChar (x.2.1 * (z + d).2.1) *
        ZMod.stdAddChar (x.2.2 * (z + d).2.2)) =
      (star (ZMod.stdAddChar (x.1 * (y + d).1)) *
        ZMod.stdAddChar (x.1 * (z + d).1)) *
      (star (ZMod.stdAddChar (x.2.1 * (y + d).2.1)) *
        ZMod.stdAddChar (x.2.1 * (z + d).2.1)) *
      (star (ZMod.stdAddChar (x.2.2 * (y + d).2.2)) *
        ZMod.stdAddChar (x.2.2 * (z + d).2.2)) by
    simp only [star_mul]
    ring]
  rw [h1, h2, h3]
  simp only [star_mul]
  ring

/-- 真实谱对的源岸可整体平移。 -/
theorem isSpectralPair_image_add_right {m n k : ℕ}
    [NeZero m] [NeZero n] [NeZero k]
    {X Y : Finset (ZMod m × ZMod n × ZMod k)}
    (hs : IsSpectralPair X Y) (d : ZMod m × ZMod n × ZMod k) :
    IsSpectralPair X (Y.image (· + d)) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _
      (fun a b h => add_right_cancel h)]
    exact hs.card_eq
  · intro y hy z hz hne
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
    have hne₀ : y₀ ≠ z₀ := fun e => hne (by rw [e])
    rw [gram_add_right]
    exact hs.orthogonal y₀ hy₀ z₀ hz₀ hne₀

/-! ## 4. 验收例 -/

/-- **验收例 1（batch15 非空 `t = 2` 例，无 Li）**：
由原 `example_spectral`、`example_miss` 直接经
`tiles_both_of_missing_two` 得双岸铺砌，不调用
`liT2Input_exampleSource`。 -/
theorem example_t2_both_no_li :
    (exampleData (q := 3) (r := 5) (t := 2)).Nonempty
      ∧ (∀ y ∈ exampleSource (q := 3) (r := 5) (t := 2),
          SquareMissing.low y ≠ 1)
      ∧ TilesG (exampleData (q := 3) (r := 5) (t := 2))
      ∧ TilesG (exampleSource (q := 3) (r := 5) (t := 2)) := by
  have hs := example_spectral (q := 3) (r := 5) (t := 2) Nat.prime_two
  have miss := example_miss (q := 3) (r := 5) (t := 2) Nat.prime_two
  have hX : (exampleData (q := 3) (r := 5) (t := 2)).Nonempty :=
    ⟨(0, 0, 0), by decide⟩
  have miss_one : ∀ y ∈ exampleSource (q := 3) (r := 5) (t := 2),
      SquareMissing.low y ≠ 1 := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    show SquareMissing.low (0, 0, ((2 * j.val : ℕ) : ZMod (2 ^ 2))) ≠ 1
    unfold SquareMissing.low
    have hj : 2 * j.val < 2 ^ 2 := by
      have := j.isLt
      nlinarith
    rw [ZMod.val_natCast_of_lt hj]
    simp
  have main := tiles_both_of_missing_two Nat.prime_three (by decide)
    (by decide) (by decide) (by decide) hX hs miss
  exact ⟨hX, miss_one, main.1, main.2⟩

/-- `ℓ = 1` 验收例源岸：batch15 源岸整体平移 `(0,0,1)`，
即 `{(0,0,1), (0,0,3)}`，唯一低标签为 `1`。 -/
def exampleSourceOne : Finset (Amb 3 5 2) :=
  (exampleSource (q := 3) (r := 5) (t := 2)).image (· + (0, 0, 1))

theorem exampleSourceOne_low_eq_one :
    ∀ y ∈ exampleSourceOne, SquareMissing.low y = 1 := by
  intro y hy
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy₀
  show SquareMissing.low
    ((0, 0, ((2 * j.val : ℕ) : ZMod (2 ^ 2))) + (0, 0, 1)) = 1
  have hj : j.val < 2 := j.isLt
  have hthird : ((2 * j.val : ℕ) : ZMod (2 ^ 2)) + 1 =
      ((2 * j.val + 1 : ℕ) : ZMod (2 ^ 2)) := by
    push_cast
    ring
  unfold SquareMissing.low
  show (((2 * j.val : ℕ) : ZMod (2 ^ 2)) + 1).val % 2 = 1
  rw [hthird, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- **验收例 2（唯一低标签 `ℓ = 1`，走 carry 分支）**：
源岸平移后低标签恒 `1`、缺标签 `0`，与原数据岸仍成
真实谱对（平移保持 Gram）；经
`tiles_both_of_one_low_label`（`ℓ = 1`）得双岸铺砌，
回提时低位加 `1` 的 carry 由陪集平移吸收。 -/
theorem example_one_low_label_one :
    exampleSourceOne.Nonempty
      ∧ (∀ y ∈ exampleSourceOne, SquareMissing.low y = 1)
      ∧ TilesG (exampleData (q := 3) (r := 5) (t := 2))
      ∧ TilesG exampleSourceOne := by
  have hs₀ := example_spectral (q := 3) (r := 5) (t := 2) Nat.prime_two
  have hs : IsSpectralPair (exampleData (q := 3) (r := 5) (t := 2))
      exampleSourceOne :=
    isSpectralPair_image_add_right hs₀ (0, 0, 1)
  have hX : (exampleData (q := 3) (r := 5) (t := 2)).Nonempty :=
    ⟨(0, 0, 0), by decide⟩
  have hYne : exampleSourceOne.Nonempty :=
    ⟨(0, 0, 1), by
      unfold exampleSourceOne
      exact Finset.mem_image.mpr ⟨(0, 0, 0), by decide, by decide⟩⟩
  have miss : ∃ b < 2, ∀ y ∈ exampleSourceOne,
      SquareMissing.low y ≠ b :=
    ⟨0, by norm_num, fun y hy => by
      rw [exampleSourceOne_low_eq_one y hy]; norm_num⟩
  have hone : ∃ ℓ < 2, ∀ y ∈ exampleSourceOne,
      SquareMissing.low y = ℓ :=
    ⟨1, by norm_num, exampleSourceOne_low_eq_one⟩
  have main := tiles_both_of_one_low_label (t := 2) Nat.prime_two
    Nat.prime_three (by decide) (by decide) (by decide) (by decide)
    hX hs miss hone
  exact ⟨hYne, exampleSourceOne_low_eq_one, main.1, main.2⟩

/-! ## 5. 签名与公理核查 -/

#check @embedT
#check @tilesWith_embedT_insert
#check @tiles_source_of_one_low_label
#check @tiles_both_of_one_low_label
#check @tiles_both_of_missing_two
#check @example_t2_both_no_li
#check @example_one_low_label_one

#print axioms tilesWith_embedT_insert
#print axioms tiles_source_of_one_low_label
#print axioms tiles_both_of_one_low_label
#print axioms tiles_both_of_missing_two
#print axioms example_t2_both_no_li
#print axioms example_one_low_label_one

end PaqBRC.SquareBatch16A
