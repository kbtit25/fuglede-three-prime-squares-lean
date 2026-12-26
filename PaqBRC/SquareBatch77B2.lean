module

public import PaqBRC.SquareBatch76B1
public import PaqBRC.SquareBatch76B2
public import PaqBRC.SquareBatch2D

@[expose] public section

/-!
# 三平方 batch77 线 B2：note-221 §2 One 后半组装

目标原签名 `SquareBatch11C.OneType221Core11`（§2 一型，
结论 `TilesG X ∧ TilesG Y`）。77B1（mode-matrix/common
line 前半）由并行线负责、尚未落地；本文件不重证前半，
把后半按 B1 应输出的确切形状证完：剩余一律以**显式
定理参数（原类型）**标注，不造新 supply Prop 打包。

组装内容：
1. **selector 二分**（§1）：消费 B1 的 rank=trace 输出形
   `∀ lam, ((min (m lam) d : ℕ) : ℚ) = m lam * (E*a_E/N)`
   （76B1 `common_line_of_rank_trace76` 输入形）+ mask
   `N = E*a_E + F*a_F` + prime 线正交推论
   `2 ≤ d → ∀ lam, m lam = D`（B1 供给）⇒ 公共线长、
   迹方程、`0 < d < m`、二分 `(∀ lam, m lam = D) ∨ d = 1`，
   且 `d = 1` 支给出整数迹 `m*(E*a_E) = N` 与系数关系
   `(m-1)*N = m*(F*a_F)`（76B2 QMQ 源系数）。
2. **轴置换归约**（§2）：`OneType221Core11` 归约到 PQ
   位置单支（原类型参数 `hPQ`）：PR 支经 76B1 `swap23`、
   QR 支经 `rotate` 对齐（`peeled221Hyps_image_*`、
   `pairType01_image_*`、`planarPQ_image_*`），`TilesG`
   经 2D `tilesG_swap23_iff/rotate_iff` 拉回；三支对齐
   用 76B1 `oneType_hcase_hstruct_align76`。`hPQ` 只需
   `Peeled221Hyps + PairType01 + PQ 平面结构`（75B6
   `oneType_pq_geometry75` 同形输入，mask 方程由几何包
   内部导出，不重复要求）。
3. **nonfull 后半链**（§3）：raw QMQ 块 + `m ≥ E` 计数
   + `L` 四情形 + additive 表 + `L` 偶 + 删除坐标谱对
   ⇒ `E = 2 ∧ m ∈ {2,3} ∧ L = 2F ∧ ¬F ∣ a_F ∧` full
   `E` 线 `∧ ¬D ∣ 4mF ∧` 删除后谱对包（76B2
   `nonfull_deleted_package` 真接）。
4. **full 后半链**（§4）：`S` 图形（`L = F`）+ 乘积 lift
   + shear 图形 tile + shear 选择三分 + 素数根和非零 +
   `L ∈ {1,E}` 旁观者算术，一条组装定理消费 76B2 §2/§5。
5. **S 饱和 ⇒ 图形 tile**（§5）：H 基槽饱和计数
   （76B2 `slot_saturation`）+ `S` 第二投影单射 ⇒
   每槽恰 `L` 且 `S` 图形识别真 tile。

未闭合：`OneType221Core11` 本体。确切剩余见文末登记
（B1 mode-matrix 真源、PQ 支几何→tile 本体、坐标桥）。
无 sorry/admit/自定义公理/新 supply Prop；不改旧签名、
不改根。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch77B2

open Finset
open PaqBRC.SquareBranches

/-! ## §1 selector 二分（消费 B1 rank=trace 输出形） -/

/-- **selector 二分组装**（note-221 §2 前段→后半接口）：
B1 输出真 `D` 线长 `m lam`、源标签数 `d`、rank=trace
方程（`α = E*a_E/N` 形）与 prime 线正交推论
`2 ≤ d → ∀ lam, m lam = D`；mask `N = E*a_E + F*a_F`。
结论：迹方程 `m lam * α = d`、`0 < d < m lam`、所有线长
相等、二分 full/nonfull，且 nonfull（`d = 1`）支整数迹
与 QMQ 系数关系 `(m-1)*N = m*(F*a_F)`。 -/
theorem selector_dichotomy77 {ι : Type*} [Nonempty ι]
    {m : ι → ℕ} {d E F aE aF N D : ℕ}
    (hE : 0 < E) (hF : 0 < F) (haE : 0 < aE) (haF : 0 < aF)
    (hmask : N = E * aE + F * aF)
    (hmpos : ∀ lam, 0 < m lam)
    (hrank_trace : ∀ lam,
      ((min (m lam) d : ℕ) : ℚ) =
        (m lam : ℚ) * (((E * aE : ℕ) : ℚ) / N))
    (hfull : 2 ≤ d → ∀ lam, m lam = D) :
    (∀ lam, (m lam : ℚ) * (((E * aE : ℕ) : ℚ) / N) = d ∧
      d < m lam) ∧
    (∀ lam mu, m lam = m mu) ∧
    0 < d ∧
    ((∀ lam, m lam = D) ∨ d = 1) ∧
    (d = 1 → ∀ lam, m lam * (E * aE) = N ∧
      (m lam - 1) * N = m lam * (F * aF)) := by
  obtain ⟨hα0, hα1⟩ :=
    SquareBatch76B2.alpha_mem_Ioo hE hF haE haF hmask
  have htrace :=
    SquareBatch76B1.common_line_of_rank_trace76 hα0 hα1 hmpos
      hrank_trace
  have hcommon : ∀ lam mu, m lam = m mu := fun lam mu =>
    SquareBatch76B2.common_line_length_of_trace hα0
      (fun lam => (htrace lam).1) lam mu
  obtain ⟨lam₀⟩ := ‹Nonempty ι›
  have hdpos : 0 < d := by
    by_contra h
    push_neg at h
    interval_cases d
    have h1 := (htrace lam₀).1
    simp only [Nat.cast_zero] at h1
    have hmQ : (0 : ℚ) < m lam₀ := by exact_mod_cast hmpos lam₀
    have : (0 : ℚ) < (m lam₀ : ℚ) * (((E * aE : ℕ) : ℚ) / N) :=
      mul_pos hmQ hα0
    rw [h1] at this
    exact lt_irrefl 0 this
  have hdich : (∀ lam, m lam = D) ∨ d = 1 := by
    by_cases h2 : 2 ≤ d
    · exact Or.inl (hfull h2)
    · exact Or.inr (by omega)
  refine ⟨htrace, hcommon, hdpos, hdich, fun hd1 lam => ?_⟩
  -- d = 1：迹方程清分母得整数迹，再接系数关系
  have hNpos : 0 < N := by rw [hmask]; positivity
  have h1 := (htrace lam).1
  rw [hd1] at h1
  have hNne : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hint : m lam * (E * aE) = N := by
    have h2 : (m lam : ℚ) * ((E * aE : ℕ) : ℚ) = N := by
      field_simp at h1
      simpa using h1
    have h3 : ((m lam * (E * aE) : ℕ) : ℚ) = (N : ℚ) := by
      push_cast
      push_cast at h2
      linarith [h2]
    exact_mod_cast h3
  exact ⟨hint,
    SquareBatch76B2.coeff_relation (hmpos lam) hint hmask⟩

/-! ## §2 轴置换归约：One 核心 ⇐ PQ 单支（原类型参数） -/

/-- **One 核心归约到 PQ 支**（note-221 §2，实际轴置换）：
若 PQ 位置单支成立——任意三素数坐标下
`Peeled221Hyps + PairType01 + PQ 平面结构 ⇒ TilesG X ∧
TilesG Y`（显式参数 `hPQ`，原类型，不打包成新 Prop）——
则原 `SquareBatch11C.OneType221Core11` 成立。PR/QR 支
分别经 `swap23`/`rotate` 对齐到 PQ 位置消费 `hPQ`，
`TilesG` 沿置换拉回。剩余本体恰 `hPQ`（B1 前半 +
PQ 后半几何→tile，见 §3–§5 与文末登记）。 -/
theorem oneType221Core11_of_pq77
    (hPQ : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) :
    SquareBatch11C.OneType221Core11 := by
  intro p q r _ _ _ X Y hhyps _hnotriple hcase _hdata _hbound
    _hcenter hstruct _hdata9 _hextra
  rcases SquareBatch76B1.oneType_hcase_hstruct_align76
      hcase hstruct with
    ⟨hcase, hstruct⟩ | ⟨hcase, hstruct⟩ | ⟨hcase, hstruct⟩
  · -- PQ 支：直接消费 hPQ
    exact hPQ hhyps hcase.1 hstruct.2.2.2
  · -- PR 支：swap23 对齐到 (p,r,q) 的 PQ 位置
    obtain ⟨hX, hY⟩ := hPQ
      (SquareBatch76B1.peeled221Hyps_image_swap23 hhyps)
      (SquareBatch76B1.pairType01_image_swap23_of_pair02
        hcase.2.1)
      (SquareBatch76B1.planarPQ_image_swap23_of_planarPR
        hstruct.2.2.2)
    exact ⟨SquareBatch2D.tilesG_swap23_iff.mp hX,
      SquareBatch2D.tilesG_swap23_iff.mp hY⟩
  · -- QR 支：rotate 对齐到 (q,r,p) 的 PQ 位置
    obtain ⟨hX, hY⟩ := hPQ
      (SquareBatch76B1.peeled221Hyps_image_rotate hhyps)
      (SquareBatch76B1.pairType01_image_rotate_of_pair12
        hcase.2.2)
      (SquareBatch76B1.planarPQ_image_rotate_of_planarQR
        hstruct.2.2.2)
    exact ⟨SquareBatch2D.tilesG_rotate_iff.mp hX,
      SquareBatch2D.tilesG_rotate_iff.mp hY⟩

/-! ## §3 nonfull 后半链（QMQ + additive + 删除包组装） -/

/-- **nonfull 后半组装**（note-221 §2 nonfull 支，消费
B1/几何真源的原类型参数）：raw QMQ 块（`c = (m-1)/m`
形，§1 系数关系供给）、`m ≥ E` 行计数输入、`L` 四情形、
`F*a_F = 2(m-1)L`、additive `E/F` 顶表（`|A| = a_F`）、
`L` 偶（full `E` 线⇒pure `E` 顶⇒`L` 偶，几何供给）、
删除坐标谱对（`Sq → G` 桥供给）。结论：`E = 2`、
`m ∈ {2,3}`、`L = 2F`、`¬F ∣ a_F`、full `E` 线存在、
奇旁观者 `¬D ∣ 4mF`、删除后真谱对包。 -/
theorem nonfull_back77 {E F D m L aF mm k B dd : ℕ}
    [NeZero D] [NeZero mm] [NeZero k]
    (hE : E.Prime) (hF : F.Prime) (hD : D.Prime)
    (hF2 : F ≠ 2) (hD2 : D ≠ 2) (hDF : D ≠ F)
    (hm : 2 ≤ m) (hmD : m < D)
    {M : Fin E → Fin E → ℤ} {c' : ℚ}
    (hraw : ∀ i j : Fin E, ((m : ℚ) - 1) / m * (M i j : ℚ) -
        c' = -(1 / m) * ((if i = j then 1 else 0) - 1 / E))
    {count : Fin F → ℕ}
    (hused : ∃ j, 0 < count j)
    (hdvd : ∀ j, E ∣ count j)
    (hle : ∀ j, count j ≤ m)
    (hLcases : L = 1 ∨ L = 2 ∨ L = F ∨ L = 2 * F)
    (heq : F * aF = 2 * (m - 1) * L)
    (heven : Even L)
    {A : Finset (Fin E × Fin F)} {u : Fin E → ℚ}
    {v : Fin F → ℚ}
    (hadd : ∀ i j, (if (i, j) ∈ A then (1 : ℚ) else 0) =
      u i + v j)
    (hAne : A.Nonempty) (hAcard : A.card = aF)
    (hcop : Nat.Coprime D (mm * k)) (hd : dd ≤ B)
    {Xg Yg : Finset (PaqBRC.ZeroFamilySupply.G mm k D B)}
    (hs : IsSpectralPair Xg Yg)
    (hN : Xg.card = 4 * m * F) :
    E = 2 ∧ (m = 2 ∨ m = 3) ∧ L = 2 * F ∧ ¬ F ∣ aF ∧
    (∃ j, ∀ i, (i, j) ∈ A) ∧ ¬ D ∣ 4 * m * F ∧
    IsSpectralPair (Xg.image (PaqBRC.ReflectDigit.deleteAxis dd))
        (Yg.image (PaqBRC.ReflectDigit.deleteAxis (B - dd))) ∧
      (Xg.image (PaqBRC.ReflectDigit.deleteAxis dd)).card =
        Xg.card ∧
      (Yg.image (PaqBRC.ReflectDigit.deleteAxis (B - dd))).card =
        Yg.card ∧
      Set.InjOn (PaqBRC.ReflectDigit.deleteAxis dd)
        (↑Xg : Set (PaqBRC.ZeroFamilySupply.G mm k D B)) ∧
      Set.InjOn (PaqBRC.ReflectDigit.deleteAxis (B - dd))
        (↑Yg : Set (PaqBRC.ZeroFamilySupply.G mm k D B)) := by
  have hmE : E ≤ m :=
    SquareBatch76B2.m_ge_E_of_counts hused hdvd hle
  have hE2 : E = 2 := by
    by_contra hne
    have hE3 : 3 ≤ E := by
      have := hE.two_le
      omega
    exact SquareBatch76B2.nonfull_raw_E_ge_three_impossible
      hE3 (le_trans hE3 hmE) rfl hraw
  subst hE2
  have hm23 : m = 2 ∨ m = 3 :=
    SquareBatch76B2.nonfull_raw_E_eq_two hm rfl hraw
  obtain ⟨hL, hndvd, hdel⟩ :=
    SquareBatch76B2.nonfull_deleted_package hD hF hD2 hF2 hDF
      hm23 hmD hLcases heq heven hcop hd hs hN
  have hfullcol : ∃ j, ∀ i, (i, j) ∈ A :=
    SquareBatch76B2.exists_full_col_of_additive hadd hAne
      (by rw [hAcard]; exact hndvd)
  have hspec : ¬ D ∣ 4 * m * F :=
    (SquareBatch75B6.nonfull_spectator_input hD hF hD2 hDF
      hm23 hmD hL (N := 4 * m * F) (by rw [hL]; ring)).1
  exact ⟨rfl, hm23, hL, hndvd, hfullcol, hspec, hdel⟩

/-! ## §4 full 后半链（S 图形 + 乘积 lift + shear + 根和） -/

/-- **full 后半组装**（note-221 §2 full `m = D` 支部件
组装）：`L ∣ E*F`、`N = E*D*L` 给 `L` 四情形与
`L ∈ {1,E}` 奇旁观者 `¬F ∣ N`；`L = F` 图形输入
（`|S| = F`、第二投影单射）给图形识别 `u = e(f)`、
`S` 真 tile 及其 `× C_D` 乘积 lift（full 支支撑
`S × C_D` 本体）；shear 图形真 tile 与选择三分；
`E` 个 `D` 根和非零（`L = EF` Fourier 步）。真实
`Sq` 坐标识别与 Y 打包 Fourier 验算为剩余（文末）。 -/
theorem full_back77 {E F D L N : ℕ} [NeZero E] [NeZero F]
    [NeZero D]
    (hE : E.Prime) (hF : F.Prime) (hD : D.Prime)
    (hEF : E ≠ F) (hFE : F ≠ E) (hFD : F ≠ D)
    (hdvd : L ∣ E * F) (hN : N = E * D * L)
    {S : Finset (ZMod E × ZMod F)}
    (hScard : S.card = F)
    (hSinj : Set.InjOn Prod.snd (↑S : Set (ZMod E × ZMod F)))
    (φ : ZMod E → ZMod D → ZMod F)
    (e : ZMod F → ZMod E) (z : ZMod F → ZMod D → ZMod E)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ D)
    {s : Finset (Fin D)} (hscard : s.card = E)
    (hE1 : 1 ≤ E) (hED : E < D) :
    (L = 1 ∨ L = E ∨ L = F ∨ L = E * F) ∧
    ((L = 1 ∨ L = E) → ¬ F ∣ N) ∧
    (∃ e' : ZMod F → ZMod E,
      S = Finset.univ.image (fun f => (e' f, f))) ∧
    SquareMissing.TilesWith S (Set.univ ×ˢ {0}) ∧
    SquareMissing.TilesWith (S ×ˢ (Finset.univ : Finset (ZMod D)))
      ((Set.univ ×ˢ {0}) ×ˢ ({0} : Set (ZMod D))) ∧
    SquareMissing.TilesWith
      (Finset.univ.image
        (fun td : ZMod E × ZMod D => (td.1, φ td.1 td.2, td.2)))
      ({0} ×ˢ Set.univ ×ˢ {0}) ∧
    (((∃ f f', e f ≠ e f') ∨ (∀ f f', e f = e f')) ∧
      ((∃ d₀ f f', z f d₀ ≠ z f' d₀) ∨
        (∀ d₀ f f', z f d₀ = z f' d₀))) ∧
    ∑ j ∈ s, ζ ^ j.val ≠ 0 := by
  obtain ⟨hLcases, hspec⟩ :=
    SquareBatch75B6.full_L_cases hE hF hD hEF hFE hFD hdvd hN
  obtain ⟨hgraph, hStile⟩ :=
    SquareBatch76B2.s_graph_of_card_eq hScard hSinj
  exact ⟨hLcases, hspec, hgraph, hStile,
    SquareBatch76B2.tilesWith_prod_univ hStile,
    SquareBatch76B2.shear_graph_tilesWith_td φ,
    SquareBatch76B2.shear_choice_cases e z,
    SquareBatch76B2.prime_root_sum_ne_zero_of_card_lt hD hζ
      hscard hE1 hED⟩

/-! ## §5 S 饱和计数 ⇒ 图形 tile -/

/-- **H 基饱和 + S 图形组装**（note-221 §2 `S` 真 tile
步）：每 `τ` 槽源列计数 `≤ L`、总和恰 `d*L`（B1 供给
`a_E = L*d` 与每槽上界）⇒ 每槽恰 `L` 饱和；同时
`|S| = F`、第二投影单射 ⇒ `S` 图形识别与真 tile。 -/
theorem s_saturation_graph77 {ι : Type*} [Fintype ι]
    {count : ι → ℕ} {L E F : ℕ} [NeZero E] [NeZero F]
    (hle : ∀ i, count i ≤ L)
    (hsum : ∑ i, count i = Fintype.card ι * L)
    {S : Finset (ZMod E × ZMod F)}
    (hScard : S.card = F)
    (hSinj : Set.InjOn Prod.snd (↑S : Set (ZMod E × ZMod F))) :
    (∀ i, count i = L) ∧
    (∃ e : ZMod F → ZMod E,
      S = Finset.univ.image (fun f => (e f, f))) ∧
    SquareMissing.TilesWith S (Set.univ ×ˢ {0}) :=
  ⟨SquareBatch76B2.slot_saturation hle hsum,
    SquareBatch76B2.s_graph_of_card_eq hScard hSinj⟩

/-! ## 回归例（真调用） -/

/-- 回归例：selector 二分数值实例 `m=4,d=2,α=1/2,D=4`
真调用（full 支）。 -/
theorem example77b2_selector :
    (∀ lam : Fin 2, ((4 : ℕ) : ℚ) *
        (((3 * 2 : ℕ) : ℚ) / 12) = 2 ∧ 2 < 4) ∧
    (∀ lam mu : Fin 2, (4 : ℕ) = 4) ∧ 0 < 2 ∧
    ((∀ lam : Fin 2, (4 : ℕ) = 4) ∨ (2 : ℕ) = 1) ∧
    ((2 : ℕ) = 1 → ∀ lam : Fin 2, 4 * (3 * 2) = 12 ∧
      (4 - 1) * 12 = 4 * (3 * 2)) :=
  selector_dichotomy77 (m := fun _ => 4) (d := 2) (E := 3)
    (F := 3) (aE := 2) (aF := 2) (N := 12) (D := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ _ => rfl)

/-- 回归例：PQ 支参数真调用归约得原核心（`hPQ` 为
显式假设实例，不冒充已证）。 -/
theorem example77b2_core_of_pq
    (hPQ : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) :
    SquareBatch11C.OneType221Core11 :=
  oneType221Core11_of_pq77 hPQ

/-- 回归例：full 后半 `(E,F,D)=(2,3,5)` 真调用。 -/
theorem example77b2_full
    {S : Finset (ZMod 2 × ZMod 3)} (hScard : S.card = 3)
    (hSinj : Set.InjOn Prod.snd (↑S : Set (ZMod 2 × ZMod 3)))
    (φ : ZMod 2 → ZMod 5 → ZMod 3)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5)
    {s : Finset (Fin 5)} (hscard : s.card = 2) :
    ((3 : ℕ) = 1 ∨ (3 : ℕ) = 2 ∨ (3 : ℕ) = 3 ∨
      (3 : ℕ) = 2 * 3) ∧
    (((3 : ℕ) = 1 ∨ (3 : ℕ) = 2) → ¬ (3 : ℕ) ∣ 2 * 5 * 3) ∧
    (∃ e' : ZMod 3 → ZMod 2,
      S = Finset.univ.image (fun f => (e' f, f))) ∧
    SquareMissing.TilesWith S (Set.univ ×ˢ {0}) ∧
    SquareMissing.TilesWith
      (S ×ˢ (Finset.univ : Finset (ZMod 5)))
      ((Set.univ ×ˢ {0}) ×ˢ ({0} : Set (ZMod 5))) ∧
    SquareMissing.TilesWith
      (Finset.univ.image
        (fun td : ZMod 2 × ZMod 5 => (td.1, φ td.1 td.2, td.2)))
      ({0} ×ˢ Set.univ ×ˢ {0}) ∧
    (((∃ f f', (fun _ : ZMod 3 => (0 : ZMod 2)) f ≠
        (fun _ : ZMod 3 => (0 : ZMod 2)) f') ∨
      (∀ f f', (fun _ : ZMod 3 => (0 : ZMod 2)) f =
        (fun _ : ZMod 3 => (0 : ZMod 2)) f')) ∧
      ((∃ d₀ f f', (fun _ : ZMod 3 => fun _ : ZMod 5 =>
          (0 : ZMod 2)) f d₀ ≠
          (fun _ : ZMod 3 => fun _ : ZMod 5 => (0 : ZMod 2))
            f' d₀) ∨
        (∀ d₀ f f', (fun _ : ZMod 3 => fun _ : ZMod 5 =>
            (0 : ZMod 2)) f d₀ =
          (fun _ : ZMod 3 => fun _ : ZMod 5 => (0 : ZMod 2))
            f' d₀))) ∧
    ∑ j ∈ s, ζ ^ j.val ≠ 0 :=
  full_back77 (E := 2) (F := 3) (D := 5) (L := 3)
    (N := 2 * 5 * 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rfl hScard hSinj φ _ _ hζ hscard (by norm_num) (by norm_num)

/-- 回归例：S 饱和图形 `(E,F)=(2,3)`、两槽真调用。 -/
theorem example77b2_saturation
    {count : Fin 2 → ℕ}
    (hle : ∀ i, count i ≤ 3)
    (hsum : ∑ i, count i = Fintype.card (Fin 2) * 3)
    {S : Finset (ZMod 2 × ZMod 3)} (hScard : S.card = 3)
    (hSinj : Set.InjOn Prod.snd (↑S : Set (ZMod 2 × ZMod 3))) :
    (∀ i, count i = 3) ∧
    (∃ e : ZMod 3 → ZMod 2,
      S = Finset.univ.image (fun f => (e f, f))) ∧
    SquareMissing.TilesWith S (Set.univ ×ˢ {0}) :=
  s_saturation_graph77 hle hsum hScard hSinj

/-! ## 残余登记（精确，不冒充闭合）

`OneType221Core11` 本体**未闭合**。本文件已真证组装：
selector 二分（B1 rank=trace 形 ⇒ 公共 `m`/二分/系数
关系）、三支轴置换归约到 PQ 单支（原类型参数 `hPQ`）、
nonfull 后半全链（raw QMQ+计数+additive+删除包 ⇒
`E=2,m∈{2,3},L=2F`,full `E` 线,奇旁观者,删除谱对）、
full 后半部件组装（`L` 四情形/`S` 图形+乘积 lift/
shear tile/选择三分/根和非零）、H 基饱和+S 图形。

**确切剩余参数（原类型，集成/B1 接线）**：
1. `hPQ` 本体：`∀ {p q r} [NeZero p] [NeZero q]
   [NeZero r] {X Y : Finset (Sq p q r)},
   SquareBatch6C.Peeled221Hyps p q r X Y →
   SquareBatch4C.PairType01 X → (∀ a b c, PQ 平面结构)
   → SquareMissing.TilesG X ∧ SquareMissing.TilesG Y`
   （`oneType221Core11_of_pq77` 参数逐字）。其内部：
   75B6 `oneType_pq_geometry75` 给 `E = min p q` 几何
   二分；B1（77B1 mode-matrix/common line）须供给
   §1 的 `hrank_trace` 真源（mode 压缩=实际投影、
   offblock 消去、均匀 `a_E`/`d_s` 枚举、幂等⇒
   rank=trace）与 `hfull : 2 ≤ d → ∀ lam, m lam = D`。
2. nonfull 真源参数（`nonfull_back77` 逐字）：raw 块
   `hraw`（同 exact `D` 顶 `τ0`、`Q_E = J_m/m` on
   zero-sum、`Q_F` raw 形导出）、`m ≥ E` 计数
   `count/hused/hdvd/hle`、additive 表 `A/u/v/hadd/
   hAcard`、`heven : Even L`、删除坐标桥
   `Xg/Yg/hs/hN/hcop/hd` 及删除后 `TilesG` 回搬原
   `X/Y`（删除包只给谱对+基数+单射）。
3. full 真源参数（`full_back77` 逐字）：`S` 真识别
   （`|S| = F`、第二投影单射的几何来源）、`S × C_D`
   支撑与 `X` 补集的 `Sq` 坐标识别、`L = EF` 的 Y
   打包 Fourier 避零完整验算、`L = F` 的 `z(f,d)`
   识别与三情形 shear 谱避零（相对 Galois 分离与
   Lam–Leung 长度步）、`L ∈ {1,E}` 删除后 `TilesG`
   回搬。
4. `S` 饱和真源（`s_saturation_graph77`）：每槽计数
   上界/总和的几何导出（`a_E = L*d_s`）。
-/

#check @selector_dichotomy77
#check @oneType221Core11_of_pq77
#check @nonfull_back77
#check @full_back77
#check @s_saturation_graph77
#check @example77b2_selector
#check @example77b2_core_of_pq
#check @example77b2_full
#check @example77b2_saturation

#print axioms selector_dichotomy77
#print axioms oneType221Core11_of_pq77
#print axioms nonfull_back77
#print axioms full_back77
#print axioms s_saturation_graph77
#print axioms example77b2_selector
#print axioms example77b2_core_of_pq
#print axioms example77b2_full
#print axioms example77b2_saturation

end PaqBRC.SquareBatch77B2
