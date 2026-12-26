module

public import PaqBRC.SquareBatch54C
public import PaqBRC.SquareBatch13C
public import PaqBRC.ReverseDirection

@[expose] public section

/-!
# 三平方 batch55 项 55C：六点共享补集（子群 pullback 闭合）+ 反向独立小闭包

派单：batch55（对方 commit `ed6069a`，基线 batch54 `15a0243`）55C。
与 55A/55B 并行、不重叠。

## 文献归属与诚实边界（先行登记）

* Alexander Okezue Bell, *Spectral unions of intervals with few
  rational relation tile the real line*, arXiv:2611.00307v1
  （2026-10-30，108 页）。摘要自述结论含「common tiling
  complements for all spectra of primitive sets of at most seven
  elements in finite cyclic groups」；派单指认其 §10.4
  Theorems 10.13–10.14 为固定 primitive 六点集共用补集的
  纸面出处。本批**没有**把 Theorem 10.14 写成 axiom / 未证
  Prop 供应，也**没有**完成 §10.4 技术本体的形式化：
  本机 browser 对 arXiv HTML 全文的抓取本轮失败（摘要页可达、
  HTML/PDF 链接索引错位），§10.4 的逐字技术陈述（10.13 的
  刚性输入如何喂给 10.14）未能在本轮核到原文，故不凭摘要
  复述其证明骨架冒充已核。**精确最小卡点**：primitive 六点
  本体——固定 `S`、`|S| = 6`、`⟨S - S⟩ = G`（`G` 有限循环或
  本工程 `Red` 形）时，存在只依赖 `S` 的 `C` 铺砌一切真谱
  伙伴 `Y`——仍未证；失败位置不在 pullback/平移/陪集/证书
  接口（本文件已闭合），而在 Bell §10.4 的六点刚性本体本身。
  下列已证的是该本体之外的全部约化与特殊闭包。
* 反向：`SquareBatch52C.SquareCyclicT2Spec52` 本体仍未证。
  Hu–Li et al. arXiv:2609.14026v2 Theorem 1.1 为纸面整数
  tile ⟺ CM 条件，无经核 Lean 可消费；Prajapati Lean 源
  `actual_cyclic_tiling_T2` 的 license（formal 源码无授权）/
  version（Lean 4.23 vs 本工程 4.35）/ replay（未重放）
  三点仍未核消（`coordination/BATCH51_REVERSE_AUDIT.md`，
  52C/54C 登记不变）。本文件不复制外部源码、不假设全文
  Prop、不用 53A 折叠 `(2,1,2)` 冒充三平方；只独立证一个
  精确必要性小闭包（§5）。
* 三平方双向顶层仍条件，不标过 Lean。

## 本批真证

1. **Generic subgroup pullback（§1，全闭合）**：抽象有限群对
   `(G, H)`、嵌入 `ι : H → G`、对偶 restriction
   `res : G → H`、字符相容 `χG (ι s) y = χH s (res y)` 与
   单位模时：每个真伙伴 `Y` 沿 `res` 注入（重复投影令
   Gram = `|S₀| ≠ 0`，与正交矛盾，即两 Fourier 行比例的
   字面形式），`(S₀, Y.image res)` 是 `H` 中真谱对；`H` 中
   固定共补集 `C'` 沿 `res` 取完整逆像 `res ⁻¹' C'` 即原群
   同一 `C`（消费 `SquareMissing.tilesWith_preimage`）。
   平移版：`S = s₀ + ι(S₀)` 同一 `C`（平移谱对等价真证）。
2. **Primitive 约化存在性（§2）**：任意非空 `S`、任取
   `s₀ ∈ S`，`H := ⟨S - S⟩`、`S₀ = {h : H | s₀ + h ∈ S}`，
   则 `S₀` 非空、等势、`S = s₀ + S₀` 且 `S₀` 在 `H` 中
   primitive（差集生成全 `H`，闭包归纳真证）。与 §1 复合
   即派单的「非 primitive 先平移到 `H`」约化；剩余输入
   精确地是 primitive 本体 + 该 `H` 的对偶 restriction 数据
   （抽象层以 `res`/相容为显式数据，不默认自对偶识别）。
3. **六点特殊闭包（§3）**：`|S| = 6 = |G|` 时共补集
   `{0}`；六点陪集岸共补集 `annFin H`（消费 13C
   `exists_common_complement_coset`）；六点打包证书岸共
   补集（消费 53C `exists_common_of_certificate`）。三者
   均不冒充 Bell primitive 本体。
4. **真含 2 格模型（§4）**：`G = C₂ × C₃ × C₅` 中六点
   非 primitive 岸 `S = C₂ × C₃ × {0}`（差集第三坐标恒 0，
   非 primitive 真证），`H = C₂ × C₃ × C₁` 中 `S₀ = univ`
   primitive 六点，经 §1 pullback 得同一共补集铺砌一切
   真伙伴；真伙伴 `Y = S` 本身谱对真证（全群字符和），
   故消费非空真。平移 `(0,0,1) + S` 同理。
5. **反向必要性小闭包（§5）**：有界三素数 mask (T2)
   `BoundedMaskT2Three52` 在「任两素数乘积都不整除
   `|A|`」时成立——两正层级同时出现会经
   `prime_dvd_card52` 迫使素数乘积整除基数，矛盾；至多
   一正层级时结论即假设本身。真例 `A = {0,2,4} ⊆ ZMod 6`
   （与 `{0,1}` 真铺砌对，40C）满足之。混合层级本体
   （`SquareCyclicT2Spec52`）不在此列，照实登记。

Terra 消费：无新增。未公开；未改既有定义/命题；未加实质
假设（§1 的 `res`/相容是 pullback 的显式结构数据，§4 在
具体模型中逐项真证）。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch55C

open Finset
open PaqBRC.SquareMissing

/-! ## §1 Generic subgroup pullback -/

/-- 差集生成的子群为全群：`S` primitive。 -/
def IsPrimitive55 {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  AddSubgroup.closure {d | ∃ x ∈ S, ∃ y ∈ S, x - y = d} = ⊤

section Pullback

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  [DecidableEq G] [DecidableEq H]
  {χG : G → G → ℂ} {χH : H → H → ℂ}
  {ι : H → G} {res : G → H} {S₀ : Finset H} {Y : Finset G}

/-- 重复投影不可能：`res y = res z`、`y ≠ z` 时 Gram
`= |S₀| ≠ 0`，与正交矛盾。故真伙伴沿对偶 restriction 注入。 -/
theorem res_injOn_of_spectral
    (hcompat : ∀ s y, χG (ι s) y = χH s (res y))
    (hunit : ∀ s t, star (χH s t) * χH s t = 1)
    (hι : Set.InjOn ι (↑S₀ : Set H)) (hS₀ : S₀.Nonempty)
    (hs : IsSpectralTable χG (S₀.image ι) Y) :
    Set.InjOn res (↑Y : Set G) := by
  intro y hy z hz hres
  by_contra hne
  have horth := hs.orthogonal y hy z hz hne
  unfold Selector.gram at horth
  rw [Finset.sum_image hι] at horth
  have hterm : ∀ s ∈ S₀,
      star (χG (ι s) y) * χG (ι s) z = 1 := by
    intro s _
    rw [hcompat s y, hcompat s z, hres]
    exact hunit s (res z)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    mul_one] at horth
  have hcard : (S₀.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hS₀).ne'
  exact hcard horth

/-- 限制谱对：`(S₀, Y.image res)` 是 `H` 中真谱对，
同一 primitive 源岸 `S₀`。 -/
theorem spectral_restrict
    (hcompat : ∀ s y, χG (ι s) y = χH s (res y))
    (hunit : ∀ s t, star (χH s t) * χH s t = 1)
    (hι : Set.InjOn ι (↑S₀ : Set H)) (hS₀ : S₀.Nonempty)
    (hs : IsSpectralTable χG (S₀.image ι) Y) :
    IsSpectralTable χH S₀ (Y.image res) := by
  have hinj := res_injOn_of_spectral hcompat hunit hι hS₀ hs
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, ← hs.card_eq,
      Finset.card_image_of_injOn hι]
  · intro a ha b hb hab
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
    have hyz : y ≠ z := fun e => hab (congrArg res e)
    have horth := hs.orthogonal y hy z hz hyz
    unfold Selector.gram at horth ⊢
    rw [Finset.sum_image hι] at horth
    rw [← horth]
    apply Finset.sum_congr rfl
    intro s _
    rw [hcompat s y, hcompat s z]

/-- **Generic subgroup pullback（共补集版）**：`H` 中固定
共补集 `C'` 沿 `res` 取完整逆像，即原群同一共补集，
服务一切真伙伴。 -/
theorem exists_common_pullback
    (hcompat : ∀ s y, χG (ι s) y = χH s (res y))
    (hunit : ∀ s t, star (χH s t) * χH s t = 1)
    (hι : Set.InjOn ι (↑S₀ : Set H)) (hS₀ : S₀.Nonempty)
    (hres_add : ∀ a b, res (a + b) = res a + res b)
    (hres_sub : ∀ a b, res (a - b) = res a - res b)
    (hcommon : ∃ C' : Set H,
      ∀ Y' : Finset H, IsSpectralTable χH S₀ Y' →
        TilesWith Y' C') :
    ∃ C : Set G,
      ∀ Y : Finset G, IsSpectralTable χG (S₀.image ι) Y →
        TilesWith Y C := by
  obtain ⟨C', hC'⟩ := hcommon
  refine ⟨res ⁻¹' C', fun Y hs => ?_⟩
  exact tilesWith_preimage res hres_add hres_sub
    (res_injOn_of_spectral hcompat hunit hι hS₀ hs)
    (hC' (Y.image res)
      (spectral_restrict hcompat hunit hι hS₀ hs))

/-- 平移谱对等价：`χ` 左加性、处处非零时，
`(s₀ + S, Y)` 谱对 ⟺ `(S, Y)` 谱对（Gram 差一个非零相位）。 -/
theorem spectral_image_add_iff {S : Finset G} {s₀ : G}
    (hadd : ∀ a b y, χG (a + b) y = χG a y * χG b y)
    (hne : ∀ a y, χG a y ≠ 0) :
    IsSpectralTable χG (S.image (s₀ + ·)) Y ↔
      IsSpectralTable χG S Y := by
  classical
  have hgram : ∀ y z, Selector.gram χG (S.image (s₀ + ·)) y z =
      (star (χG s₀ y) * χG s₀ z) * Selector.gram χG S y z := by
    intro y z
    unfold Selector.gram
    rw [Finset.sum_image (fun a _ b _ h => add_left_cancel h),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [hadd s₀ s y, hadd s₀ s z, star_mul]
    ring
  constructor
  · intro hs
    refine ⟨?_, fun y hy z hz hyz => ?_⟩
    · rw [← hs.card_eq,
        Finset.card_image_of_injective _
          (fun a b h => add_left_cancel h)]
    · have h0 := hs.orthogonal y hy z hz hyz
      rw [hgram y z] at h0
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (star_ne_zero.mpr (hne s₀ y)) (hne s₀ z))
  · intro hs
    refine ⟨?_, fun y hy z hz hyz => ?_⟩
    · rw [Finset.card_image_of_injective _
          (fun a b h => add_left_cancel h), hs.card_eq]
    · rw [hgram y z, hs.orthogonal y hy z hz hyz, mul_zero]

/-- **Pullback 平移版**：非 primitive 岸 `S = s₀ + ι(S₀)`，
`H` 中共补集逆像仍是原群同一共补集。 -/
theorem exists_common_pullback_translate {s₀ : G}
    (hcompat : ∀ s y, χG (ι s) y = χH s (res y))
    (hunit : ∀ s t, star (χH s t) * χH s t = 1)
    (hι : Set.InjOn ι (↑S₀ : Set H)) (hS₀ : S₀.Nonempty)
    (hres_add : ∀ a b, res (a + b) = res a + res b)
    (hres_sub : ∀ a b, res (a - b) = res a - res b)
    (hadd : ∀ a b y, χG (a + b) y = χG a y * χG b y)
    (hne : ∀ a y, χG a y ≠ 0)
    (hcommon : ∃ C' : Set H,
      ∀ Y' : Finset H, IsSpectralTable χH S₀ Y' →
        TilesWith Y' C') :
    ∃ C : Set G,
      ∀ Y : Finset G,
        IsSpectralTable χG ((S₀.image ι).image (s₀ + ·)) Y →
        TilesWith Y C := by
  obtain ⟨C, hC⟩ := exists_common_pullback hcompat hunit hι hS₀
    hres_add hres_sub hcommon
  exact ⟨C, fun Y hs =>
    hC Y ((spectral_image_add_iff hadd hne).mp hs)⟩

end Pullback

/-! ## §2 Primitive 约化存在性 -/

/-- **非 primitive 约化**：任意非空 `S` 平移到
`H = ⟨S - S⟩` 后是 `H` 中 primitive 集，等势、非空。 -/
theorem exists_primitive_reduction {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {S : Finset G} (hS : S.Nonempty) :
    ∃ s₀ ∈ S, ∃ H : AddSubgroup G, ∃ S₀ : Finset H,
      S₀.Nonempty ∧ S₀.card = S.card ∧ IsPrimitive55 S₀ ∧
        S = S₀.image (fun h => s₀ + h.val) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS
  set H : AddSubgroup G :=
    AddSubgroup.closure {d | ∃ x ∈ S, ∃ y ∈ S, x - y = d} with hH
  set S₀ : Finset H :=
    Finset.univ.filter (fun h => s₀ + h.val ∈ S) with hS₀def
  have hmemS₀ : ∀ h : H, h ∈ S₀ ↔ s₀ + h.val ∈ S := by
    intro h
    simp [hS₀def]
  have h0mem : (0 : H) ∈ S₀ := by
    rw [hmemS₀]
    simpa using hs₀
  have himage : S₀.image (fun h => s₀ + h.val) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
      exact (hmemS₀ h).mp hh
    · intro hx
      have hmem : x - s₀ ∈ H :=
        AddSubgroup.subset_closure ⟨x, hx, s₀, hs₀, rfl⟩
      refine Finset.mem_image.mpr
        ⟨⟨x - s₀, hmem⟩, ?_, by simp⟩
      rw [hmemS₀]
      simpa using hx
  have hinj : Set.InjOn (fun h : H => s₀ + h.val) (↑S₀ : Set H) := by
    intro a _ b _ hab
    exact Subtype.ext (add_left_cancel hab)
  refine ⟨s₀, hs₀, H, S₀, ⟨0, h0mem⟩, ?_, ?_, himage.symm⟩
  · rw [← himage, Finset.card_image_of_injOn hinj]
  · -- primitive：闭包归纳，每个 `h : H` 都是 `S₀` 差的组合
    rw [IsPrimitive55, AddSubgroup.eq_top_iff']
    intro h
    have key : ∀ g : G, g ∈ H →
        ∃ k ∈ AddSubgroup.closure
            {d | ∃ x ∈ S₀, ∃ y ∈ S₀, x - y = d}, k.val = g := by
      intro g hg
      induction hg using AddSubgroup.closure_induction with
      | mem d hd =>
        obtain ⟨x, hx, y, hy, rfl⟩ := hd
        have hxm : x - s₀ ∈ H :=
          AddSubgroup.subset_closure ⟨x, hx, s₀, hs₀, rfl⟩
        have hym : y - s₀ ∈ H :=
          AddSubgroup.subset_closure ⟨y, hy, s₀, hs₀, rfl⟩
        set a : H := ⟨x - s₀, hxm⟩ with ha
        set b : H := ⟨y - s₀, hym⟩ with hb
        have haS₀ : a ∈ S₀ := by
          rw [hmemS₀]; simpa [ha] using hx
        have hbS₀ : b ∈ S₀ := by
          rw [hmemS₀]; simpa [hb] using hy
        exact ⟨a - b,
          AddSubgroup.subset_closure ⟨a, haS₀, b, hbS₀, rfl⟩,
          by simp [ha, hb]⟩
      | zero => exact ⟨0, AddSubgroup.zero_mem _, rfl⟩
      | add g₁ g₂ _ _ ih₁ ih₂ =>
        obtain ⟨k₁, hk₁, rfl⟩ := ih₁
        obtain ⟨k₂, hk₂, rfl⟩ := ih₂
        exact ⟨k₁ + k₂, AddSubgroup.add_mem _ hk₁ hk₂, rfl⟩
      | neg g _ ih =>
        obtain ⟨k, hk, rfl⟩ := ih
        exact ⟨-k, AddSubgroup.neg_mem _ hk, rfl⟩
    obtain ⟨k, hk, hkv⟩ := key h.val h.property
    have : k = h := Subtype.ext hkv
    rwa [this] at hk

/-! ## §3 六点特殊闭包 -/

/-- 满基数岸：`S = univ`、伙伴亦 `univ`，共补集 `{0}`。 -/
theorem exists_common_of_card_eq_natCard {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {χ : G → G → ℂ} {S : Finset G}
    (hcard : S.card = Nat.card G) :
    ∃ C : Set G, ∀ Y : Finset G, IsSpectralTable χ S Y →
      TilesWith Y C := by
  classical
  refine ⟨{0}, fun Y hs => ?_⟩
  have hY : Y = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← hs.card_eq, hcard, Nat.card_eq_fintype_card]
  subst hY
  intro z
  refine ⟨(⟨z, Finset.mem_univ z⟩, ⟨0, rfl⟩), add_zero z, ?_⟩
  intro a0 hEq
  have hc0 : a0.2.val = 0 := a0.2.property
  have hyz : a0.1.val = z := by simpa [hc0] using hEq
  exact Prod.ext (Subtype.ext hyz) (Subtype.ext hc0)

/-- 六点满群闭包：`|S| = 6 = |G|`。 -/
theorem exists_common_six_full {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {χ : G → G → ℂ} {S : Finset G}
    (hS : S.card = 6) (hG : Nat.card G = 6) :
    ∃ C : Set G, ∀ Y : Finset G, IsSpectralTable χ S Y →
      TilesWith Y C :=
  exists_common_of_card_eq_natCard (by rw [hS, hG])

/-- 六点陪集岸闭包（消费 13C；不冒充 primitive 本体）。 -/
theorem exists_common_six_coset {m n k : ℕ}
    [NeZero m] [NeZero n] [NeZero k]
    {H : AddSubgroup (ZMod m × ZMod n × ZMod k)}
    {s₀ : ZMod m × ZMod n × ZMod k}
    {S : Finset (ZMod m × ZMod n × ZMod k)}
    (_hS : S.card = 6)
    (hcoset : ∀ x, x ∈ S ↔ x - s₀ ∈ H) :
    ∃ C' : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y' : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair S Y' → TilesWith Y' C' :=
  SquareBatch13C.exists_common_complement_coset hcoset

/-- 六点打包证书岸闭包（消费 53C；证书存在性本身未证）。 -/
theorem exists_common_six_certificate {m n k : ℕ}
    [NeZero m] [NeZero n] [NeZero k]
    {S : Finset (ZMod m × ZMod n × ZMod k)}
    (_hS : S.card = 6)
    (hcert : SquareBatch53C.HasPackingCertificate53 S) :
    ∃ C' : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair S Y → TilesWith Y C' :=
  SquareBatch53C.exists_common_of_certificate hcert

/-! ## §4 真含 2 格模型：六点非 primitive 岸 pullback -/

/-- `H = C₂ × C₃ × C₁` 嵌入 `G = C₂ × C₃ × C₅`。 -/
def ι55 : (ZMod 2 × ZMod 3 × ZMod 1) →
    (ZMod 2 × ZMod 3 × ZMod 5) :=
  fun x => (x.1, x.2.1, 0)

/-- 对偶 restriction：投影前两坐标。 -/
def res55 : (ZMod 2 × ZMod 3 × ZMod 5) →
    (ZMod 2 × ZMod 3 × ZMod 1) :=
  fun y => (y.1, y.2.1, 0)

theorem res55_add (a b : ZMod 2 × ZMod 3 × ZMod 5) :
    res55 (a + b) = res55 a + res55 b :=
  Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))

theorem res55_sub (a b : ZMod 2 × ZMod 3 × ZMod 5) :
    res55 (a - b) = res55 a - res55 b :=
  Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))

/-- 六点岸 `S = C₂ × C₃ × {0} ⊆ C₂ × C₃ × C₅`。 -/
def S55 : Finset (ZMod 2 × ZMod 3 × ZMod 5) :=
  Finset.univ.image ι55

theorem ι55_injective : Function.Injective ι55 := by
  intro a b hab
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [ι55, Prod.mk.injEq] at hab
  exact Prod.ext hab.1 (Prod.ext hab.2.1 (Subsingleton.elim _ _))

theorem card_S55 : S55.card = 6 := by
  rw [S55, Finset.card_image_of_injective _ ι55_injective]
  decide

/-- `S55` 非 primitive：差集第三坐标恒 0，`(0,0,1)` 不在
差生成子群中。 -/
theorem not_primitive_S55 : ¬ IsPrimitive55 S55 := by
  intro hprim
  have hmem : ((0, 0, 1) : ZMod 2 × ZMod 3 × ZMod 5) ∈
      AddSubgroup.closure
        {d | ∃ x ∈ S55, ∃ y ∈ S55, x - y = d} := by
    rw [hprim]
    exact AddSubgroup.mem_top _
  have hthird : ∀ d ∈ AddSubgroup.closure
      {d | ∃ x ∈ S55, ∃ y ∈ S55, x - y = d}, d.2.2 = 0 := by
    intro d hd
    induction hd using AddSubgroup.closure_induction with
    | mem d hd =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hd
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
      simp [ι55]
    | zero => rfl
    | add d₁ d₂ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | neg d _ ih => simp [ih]
  have := hthird _ hmem
  exact absurd this (by decide)

/-- `H` 中 `univ` 六点 primitive：任一点是与 0 的差。 -/
theorem primitive_univ55 :
    IsPrimitive55 (Finset.univ :
      Finset (ZMod 2 × ZMod 3 × ZMod 1)) := by
  rw [IsPrimitive55, AddSubgroup.eq_top_iff']
  intro h
  have : h - 0 = h := sub_zero h
  rw [← this]
  exact AddSubgroup.subset_closure
    ⟨h, Finset.mem_univ h, 0, Finset.mem_univ 0, rfl⟩

/-- 字符相容与单位模（具体模型逐项真证）。 -/
theorem compat55 (s : ZMod 2 × ZMod 3 × ZMod 1)
    (y : ZMod 2 × ZMod 3 × ZMod 5) :
    productChar (ι55 s) y = productChar s (res55 y) := by
  simp [productChar, ι55, res55]

theorem unit55 (s t : ZMod 2 × ZMod 3 × ZMod 1) :
    star (productChar s t) * productChar s t = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, productChar_norm]
  norm_num

/-- `H` 中六点 `univ` 的共补集（满基数闭包）。 -/
theorem common_univ55 :
    ∃ C' : Set (ZMod 2 × ZMod 3 × ZMod 1),
      ∀ Y' : Finset (ZMod 2 × ZMod 3 × ZMod 1),
        IsSpectralPair Finset.univ Y' → TilesWith Y' C' :=
  exists_common_of_card_eq_natCard (by
    simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card])

/-- **Pullback 真消费**：六点非 primitive 岸 `S55` 有同一
共补集铺砌一切真伙伴。 -/
theorem exists_common_S55 :
    ∃ C : Set (ZMod 2 × ZMod 3 × ZMod 5),
      ∀ Y : Finset (ZMod 2 × ZMod 3 × ZMod 5),
        IsSpectralPair S55 Y → TilesWith Y C :=
  exists_common_pullback compat55 unit55
    (fun a _ b _ h => ι55_injective h)
    ⟨0, Finset.mem_univ 0⟩
    res55_add res55_sub common_univ55

/-- 全群谱对：`univ` 与 `univ`（全群字符和消失）。 -/
theorem spectral_univ55 :
    IsSpectralPair (Finset.univ :
      Finset (ZMod 2 × ZMod 3 × ZMod 1)) Finset.univ := by
  refine ⟨rfl, fun y _ z _ hyz => ?_⟩
  rw [ReverseDirection.gram_eq_fourier]
  unfold ReverseDirection.fourier
  exact ReverseDirection.sum_univ_productChar_eq_zero
    (sub_ne_zero.mpr (Ne.symm hyz))

/-- 真伙伴存在：`S55` 与自身成真谱对（消费非空真）。 -/
theorem spectral_S55_self : IsSpectralPair S55 S55 := by
  apply spectral_univ55.image ι55 ι55
  · intro a _ b _ h; exact ι55_injective h
  · intro a _ b _ h; exact ι55_injective h
  · intro s _ t _
    have h0 : s.2.2 * t.2.2 = 0 := Subsingleton.elim _ _
    simp [productChar, ι55, h0]

/-- 平移版真消费：`(0,0,1) + S55` 同一共补集 + 真伙伴。 -/
theorem exists_common_translate_S55 :
    ∃ C : Set (ZMod 2 × ZMod 3 × ZMod 5),
      (∀ Y : Finset (ZMod 2 × ZMod 3 × ZMod 5),
        IsSpectralPair (S55.image ((0, 0, 1) + ·)) Y →
        TilesWith Y C) ∧
      IsSpectralPair (S55.image ((0, 0, 1) + ·)) S55 := by
  have hadd : ∀ a b y : ZMod 2 × ZMod 3 × ZMod 5,
      productChar (a + b) y =
        productChar a y * productChar b y :=
    fun a b y => ReverseDirection.productChar_add_left a b y
  have hne : ∀ a y : ZMod 2 × ZMod 3 × ZMod 5,
      productChar a y ≠ 0 := by
    intro a y h0
    have := productChar_norm a y
    rw [h0] at this
    simp at this
  obtain ⟨C, hC⟩ := exists_common_pullback_translate
    (s₀ := ((0, 0, 1) : ZMod 2 × ZMod 3 × ZMod 5))
    compat55 unit55 (fun a _ b _ h => ι55_injective h)
    ⟨0, Finset.mem_univ 0⟩ res55_add res55_sub
    hadd hne common_univ55
  exact ⟨C, hC,
    (spectral_image_add_iff hadd hne).mpr spectral_S55_self⟩

/-- §4 汇总真例（含 2、六点、非 primitive、真伙伴铺砌）。 -/
theorem example55 :
    S55.card = 6 ∧ ¬ IsPrimitive55 S55 ∧
    IsSpectralPair S55 S55 ∧
    ∃ C : Set (ZMod 2 × ZMod 3 × ZMod 5),
      (∀ Y : Finset (ZMod 2 × ZMod 3 × ZMod 5),
        IsSpectralPair S55 Y → TilesWith Y C) ∧
      TilesWith S55 C := by
  obtain ⟨C, hC⟩ := exists_common_S55
  exact ⟨card_S55, not_primitive_S55, spectral_S55_self, C, hC,
    hC S55 spectral_S55_self⟩

/-! ## §5 反向独立小闭包：pair-not-dvd 时有界 (T2) -/

/-- **反向必要性小闭包**：任两素数乘积都不整除 `|A|` 时，
有界三素数 mask (T2) 成立。两正层级迫使对应素数乘积
整除基数（`prime_dvd_card52` + 互素），故至多一正层级，
结论即该层级假设。混合层级本体不在此列。 -/
theorem boundedMaskT2Three55_of_pair_not_dvd_card
    {p q r M : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A : Finset (ZMod M)}
    (hpq' : ¬ p * q ∣ A.card) (hpr' : ¬ p * r ∣ A.card)
    (hqr' : ¬ q * r ∣ A.card) :
    SquareBatch52C.BoundedMaskT2Three52 p q r A := by
  intro α β γ _ _ _ hα hβ hγ hpos
  have hdvd : ∀ {s t : ℕ}, s.Prime → t.Prime → s ≠ t →
      s ∣ A.card → t ∣ A.card → s * t ∣ A.card :=
    fun hs ht hst h1 h2 =>
      ((Nat.coprime_primes hs ht).mpr hst).mul_dvd_of_dvd_of_dvd h1 h2
  have hαβ : ¬ (0 < α ∧ 0 < β) := by
    rintro ⟨hα0, hβ0⟩
    exact hpq' (hdvd hp hq hpq
      (SquareBatch52C.prime_dvd_card52 hp hα0
        (hα.resolve_left (by omega)))
      (SquareBatch52C.prime_dvd_card52 hq hβ0
        (hβ.resolve_left (by omega))))
  have hαγ : ¬ (0 < α ∧ 0 < γ) := by
    rintro ⟨hα0, hγ0⟩
    exact hpr' (hdvd hp hr hpr
      (SquareBatch52C.prime_dvd_card52 hp hα0
        (hα.resolve_left (by omega)))
      (SquareBatch52C.prime_dvd_card52 hr hγ0
        (hγ.resolve_left (by omega))))
  have hβγ : ¬ (0 < β ∧ 0 < γ) := by
    rintro ⟨hβ0, hγ0⟩
    exact hqr' (hdvd hq hr hqr
      (SquareBatch52C.prime_dvd_card52 hq hβ0
        (hβ.resolve_left (by omega)))
      (SquareBatch52C.prime_dvd_card52 hr hγ0
        (hγ.resolve_left (by omega))))
  by_cases hα0 : α = 0
  · by_cases hβ0 : β = 0
    · have hγ0 : 0 < γ := by omega
      simpa [hα0, hβ0] using hγ.resolve_left (by omega)
    · have hγ0 : γ = 0 := by
        by_contra hne
        exact hβγ ⟨by omega, by omega⟩
      simpa [hα0, hγ0] using hβ.resolve_left hβ0
  · have hβ0 : β = 0 := by
      by_contra hne
      exact hαβ ⟨by omega, by omega⟩
    have hγ0 : γ = 0 := by
      by_contra hne
      exact hαγ ⟨by omega, by omega⟩
    simpa [hβ0, hγ0] using hα.resolve_left hα0

/-- 反向真例（含 2）：`A = {0,2,4} ⊆ ZMod 6` 与 `{0,1}`
真铺砌对，且满足有界 (T2) 小闭包条件。 -/
theorem example55_reverse :
    ReverseV7.TilesPair ({0, 2, 4} : Finset (ZMod 6))
        ({0, 1} : Finset (ZMod 6)) ∧
    SquareBatch52C.BoundedMaskT2Three52 2 3 5
      ({0, 2, 4} : Finset (ZMod 6)) := by
  refine ⟨SquareBatch40C.example_tilesPair, ?_⟩
  apply boundedMaskT2Three55_of_pair_not_dvd_card
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) <;> decide

/-! ## 验收登记

* Bell primitive 六点本体（§10.4 Thm 10.13–10.14）：未证，
  卡点如文件头；本文件只闭合 pullback/平移/primitive
  约化/满群/陪集/证书特殊闭包与具体模型。
* 反向 `SquareCyclicT2Spec52` 本体：未证；Hu–Li et al.
  arXiv:2609.14026v2 Thm 1.1 纸面、Prajapati license/
  version/replay 三点未核消；§5 只是 pair-not-dvd 小闭包。
* 顶层双向仍条件，不标过 Lean。
-/

#check @IsPrimitive55
#check @res_injOn_of_spectral
#check @spectral_restrict
#check @exists_common_pullback
#check @spectral_image_add_iff
#check @exists_common_pullback_translate
#check @exists_primitive_reduction
#check @exists_common_six_full
#check @exists_common_six_coset
#check @exists_common_six_certificate
#check @example55
#check @exists_common_translate_S55
#check @boundedMaskT2Three55_of_pair_not_dvd_card
#check @example55_reverse
#check @SquareBatch52C.SquareCyclicT2Spec52
#print axioms res_injOn_of_spectral
#print axioms spectral_restrict
#print axioms exists_common_pullback
#print axioms exists_common_pullback_translate
#print axioms exists_primitive_reduction
#print axioms exists_common_six_full
#print axioms example55
#print axioms exists_common_translate_S55
#print axioms boundedMaskT2Three55_of_pair_not_dvd_card
#print axioms example55_reverse

end PaqBRC.SquareBatch55C
