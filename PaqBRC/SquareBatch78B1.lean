module

public import PaqBRC.SquareBatch75B6
public import PaqBRC.SquareBatch76B3
public import PaqBRC.SquareBatch76B4

@[expose] public section

/-!
# 三平方 batch78 线 B1：note-221 局部源（喂 B2 hPQ / C1 hB3P）

root clarification B（`coordination/papers/
batch78-root-local-projection-residual.md` §B）三步本体：

1. **局部单点排除**：`SquareBatch75B5.noneType221Core11_75`
   的 `hle` 只用在选定立方内，refactor 为任意实际
   `x ∈ X`、其立方 `={x}` 即 `False`
   （`singleton_cube_false78`）；故每非空立方 `≥2` 点，
   与全局对型无关（`cube_card_ge_two78`）。
2. **局部满立方传播**（无邻立方满/全局平面假设）：匹配
   立方（活跃两轴顶单射、非活跃轴顶常数）三块常数行和
   分子 `N_E=(E-k)a_E+k z_E`、`N_F`、`N_D=k|absD|>0`，
   和为 `N`。抽象核：若 `N_E,N_F>0`，则沿单轴边用
   实际 `AbsBlocks.incoming_annihilation` 对本立方字面
   `x` 求和 + Hermitian 得三块 `Q_i 1_C` 立方外全零
   （`cubeVec_eq_zero_outside78`），幂等
   （76B3 `eq_zero_of_cubeVec_supported`）与
   `0<λ_E<1` 矛盾。故 `N_E=0∨N_F=0`，即满较小活跃
   素数且该轴中心质量零。PQ/PR/QR 三向实例
   `full_PQ_cube_local78 / full_PR_cube_local78 /
   full_QR_cube_local78`（行和走 62B4 `const_diag_*` /
   63B4 `cubeVec_abs{P,Q}_of_mem_cube`、64C2
   `cubeVec_absR_of_mem_cube_inj`、75B6 无 Uniform 的
   inactive 常数形；不造新几何假设/supply Prop）。
3. **公共 P 实际形状**（PQ+PR、无 QR）：同立方异点对
   顶差型经实际 mask（`SquareBatch2B.mask_sq`）+ 01 型
   mask 方程排除 triple、纯顶由 `Peeled221Hyps` 纯顶
   free 排除、QR 由假设排除 ⇒ 每对恰 PQ 或 PR 型，
   顶 P 单射、且整立方 R 常数/Q 单射或 Q 常数/R 单射
   （`commonP_cube_shape78`）。注：root 建议经
   `triple221Core11_75` 排 triple，但该核心需
   hdata/hcube/hinj 等额外核心数据，hB3P 输入
   （hyps+01+02+¬12）没有；mask 方程是同一实际源的
   直接排除，不加假设。组装 `commonP_cubes_full78`：
   存在吸收分拆使每非空立方恰一型、大小 = 较小活跃
   素数、较小轴中心质量零（C1 直接消费）；
   `oneTypePQ_cubes_full78` 为 B2 hPQ 输入形
   （hyps+01+PQ 平面结构 ⇒ 每非空立方满 min p q、
   较小轴中心零，同一吸收分拆）。

## 接口定理（B2/C1 消费形，签名以 #check 为准）

* `singleton_cube_false78 : Peeled221Hyps p q r X Y →
  x ∈ X → cube X (lowP x) (lowQ x) (lowR x) = {x} → False`
* `cube_card_ge_two78 : Peeled221Hyps p q r X Y →
  (cube X a b c).Nonempty → 2 ≤ (cube X a b c).card`
* `full_PQ_cube_local78 / full_PR_cube_local78 /
  full_QR_cube_local78`：见各定理（匹配立方 ⇒
  `(k=E∧z_E=0)∨(k=F∧z_F=0)` ∧ `k=min E F` ∧
  较小轴中心零）。
* `commonP_cubes_full78 : Peeled221Hyps → PairType01 →
  PairType02 → ¬PairType12 → ∃ cP cQ cR,
  CenterAbsorption Y cP cQ cR ∧ ∀ a b c,
  (cube X a b c).Nonempty → 2 ≤ card ∧
  (PQ 型∧满 min p q∧较小中心零 ∨ PR 型∧满 min p r∧…)`
* `oneTypePQ_cubes_full78 : Peeled221Hyps → PairType01 →
  (hPQ 平面结构) → ∃ cP cQ cR, CenterAbsorption ∧
  ∀ a b c, Nonempty → 2 ≤ card ∧ injP ∧ injQ ∧ constR ∧
  card = min p q ∧ 较小轴中心零`

无 sorry/自定义公理/新 supply Prop；不改旧签名。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch78B1

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch58B2 (entry)
open PaqBRC.SquareBatch62B4 (absP absQ absR CenterAbsorption
  AbsBlocks)
open PaqBRC.SquareBatch63B4 (cubeVec)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 局部单点排除（root B.1，75B5 refactor） -/

/-- **局部单点立方不可能**：`Peeled221Hyps` 下任意实际
`x ∈ X` 的立方不能是单点 `{x}`。75B5
`noneType221Core11_75` 的证明逐字 refactor：全局
`hle` 的每次使用都只在选定立方
`cube X (lowP x) (lowQ x) (lowR x)` 内，换成本地
`hsingle`；其余（吸收分拆、单点接收器轴置换版、
64C2 `singleton_outside_contradiction`）不变。
无任何其他立方的条件。 -/
theorem singleton_cube_false78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    {x : Sq p q r} (hx : x ∈ X)
    (hsingle : cube X (lowP x) (lowQ x) (lowR x) = {x}) :
    False := by
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    hline, -⟩ := hhyps
  obtain ⟨cP, cQ, cR, habs⟩ :=
    SquareBatch62B4.exists_centerAbsorption hp hq hr hpq hpr hqr
      hline
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  obtain ⟨hPpos, hQpos, hRpos⟩ :=
    SquareBatch75B5.abs_pos75 hp hq hr hY
  have hxC : x ∈ cube X (lowP x) (lowQ x) (lowR x) := by
    simp [cube, hx]
  have hcard1 : (cube X (lowP x) (lowQ x) (lowR x)).card ≤ 1 := by
    rw [hsingle]; simp
  have hfilterQ : X.filter (fun w => lowQ w = lowQ x ∧
      lowP w = lowP x ∧ lowR w = lowR x) = {x} := by
    ext w
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hwX, hQ, hP, hR⟩
      have hwC : w ∈ cube X (lowP x) (lowQ x) (lowR x) := by
        simp [cube, hwX, hP, hQ, hR]
      exact Finset.card_le_one.mp hcard1 w hwC x hxC
    · rintro rfl
      exact ⟨hx, rfl, rfl, rfl⟩
  have hfilterR : X.filter (fun w => lowR w = lowR x ∧
      lowP w = lowP x ∧ lowQ w = lowQ x) = {x} := by
    ext w
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hwX, hR, hP, hQ⟩
      have hwC : w ∈ cube X (lowP x) (lowQ x) (lowR x) := by
        simp [cube, hwX, hP, hQ, hR]
      exact Finset.card_le_one.mp hcard1 w hwC x hxC
    · rintro rfl
      exact ⟨hx, rfl, rfl, rfl⟩
  have hout : ∀ y ∈ X, y ≠ x →
      cubeVec X (absP Y cP) {x} y = 0 := by
    intro y hy hyx
    have hentry : entry X (absP Y cP) y x = 0 := by
      by_cases hP : lowP y = lowP x
      · by_cases hQ : lowQ y = lowQ x
        · by_cases hR : lowR y = lowR x
          · have hyC : y ∈ cube X (lowP x) (lowQ x) (lowR x) := by
              simp [cube, hy, hP, hQ, hR]
            exact absurd
              (Finset.card_le_one.mp hcard1 y hyC x hxC) hyx
          · have h := (hblocks.swapBC.swapAB).singleton_receiver
              hs hx hy (fun e => hR e.symm) hP.symm hQ.symm
              hfilterR hRpos
            have hstar := SquareBatch63B4.star_entry
              (A := absP Y cP) hx hy
            rw [h] at hstar
            simpa using hstar.symm
        · by_cases hR : lowR y = lowR x
          · have h := hblocks.swapAB.singleton_receiver
              hs hx hy (fun e => hQ e.symm) hP.symm hR.symm
              hfilterQ hQpos
            have hstar := SquareBatch63B4.star_entry
              (A := absP Y cP) hx hy
            rw [h] at hstar
            simpa using hstar.symm
          · have hsum := hblocks.entry_sum hs hy (z := x)
            have hQ0 : entry X (absQ Y cQ) y x = 0 :=
              hblocks.hoffB y hy x hx hQ
            have hR0 : entry X (absR Y cR) y x = 0 :=
              hblocks.hoffC y hy x hx hR
            rw [hQ0, hR0] at hsum
            simp [SquareBatch2B.ind, hyx] at hsum
            exact hsum
      · exact hblocks.hoffA y hy x hx hP
    unfold cubeVec
    rw [Finset.sum_singleton]
    exact hentry
  exact SquareBatch64C2.singleton_outside_contradiction
    hp hq hr hpq hpr hqr hs hY.1 habs hx hPpos hQpos hout

/-- **每非空立方至少两点**（与全局对型无关）：非空
立方取一点，其自身低位立方即该立方，单点排除给
`card ≥ 2`。 -/
theorem cube_card_ge_two78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    {a b c : ℕ} (hne : (cube X a b c).Nonempty) :
    2 ≤ (cube X a b c).card := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxX, hxP, hxQ, hxR⟩ :=
    SquareBatch62B4.lows_of_mem_cube hx
  have hcube : cube X (lowP x) (lowQ x) (lowR x) =
      cube X a b c := by rw [hxP, hxQ, hxR]
  by_contra hlt
  push_neg at hlt
  have hsingle : cube X (lowP x) (lowQ x) (lowR x) = {x} := by
    rw [hcube]
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hx, fun w hw => ?_⟩
    exact Finset.card_le_one.mp (by omega) w hw x hx
  exact singleton_cube_false78 hhyps hxX hsingle

/-! ## §2 局部满立方传播抽象核（root B.2）

`s` 是字面低位立方（`X.filter` 形），三块常数行和
`λ_A,λ_B,λ_C`。沿单轴边 incoming 湮灭对 `s` 内字面
`x` 求和：`λ_{边轴} · Σ_{w∈s} Q_{目标}(w,z) = 0`
（Hermitian 把行和换成共轭），故 `λ≠0` 时目标块
常数向量在边外点为零。≥2 轴差走 AbsBlocks offblock。
全程无邻立方形状/行和条件。 -/

/-- **单边 incoming 平均消失**：`s` 为 `(f,g,h)` 低位
立方，`B` 块在 `s` 内常数行和 `λB ≠ 0`，`z` 与 `s`
恰差 `f` 轴低位 ⇒ `Q_A 1_s (z) = 0`。对每个
`x ∈ s` 用 `AbsBlocks.incoming_annihilation` 后对
`x` 求和、交换求和、Hermitian 化行和。 -/
theorem cubeVec_eq_zero_of_edge78 {X Y A B C : Finset (Sq p q r)}
    {f g h : Sq p q r → ℕ}
    (hs : IsSpectralPair X Y)
    (habs : AbsBlocks X Y B A C f g h)
    {s : Finset (Sq p q r)} {fa fb fc : ℕ}
    (hseq : s = X.filter (fun w => f w = fa ∧ g w = fb ∧
      h w = fc))
    {lamB : ℂ} (hlamB : lamB ≠ 0)
    (hrowB : ∀ x ∈ s, cubeVec X B s x = lamB)
    {z : Sq p q r} (hz : z ∈ X)
    (hf : f z ≠ fa) (hg : g z = fb) (hh : h z = fc) :
    cubeVec X A s z = 0 := by
  classical
  have hsX : s ⊆ X := by
    rw [hseq]; exact Finset.filter_subset _ _
  have hlows : ∀ w ∈ s, f w = fa ∧ g w = fb ∧ h w = fc := by
    intro w hw
    rw [hseq] at hw
    exact (Finset.mem_filter.mp hw).2
  have hann : ∀ x ∈ s,
      ∑ w ∈ s, entry X B x w * entry X A w z = 0 := by
    intro x hx
    have hxX := hsX hx
    obtain ⟨hfx, hgx, hhx⟩ := hlows x hx
    have hannx := habs.incoming_annihilation hs hxX hz
      (fun e => hf (e.symm.trans hfx))
      (hgx.trans hg.symm) (hhx.trans hh.symm)
    have hfilter : X.filter (fun w => f w = f x ∧ g w = g x ∧
        h w = h x) = s := by
      rw [hseq]
      apply Finset.filter_congr
      intro w _
      rw [hfx, hgx, hhx]
    rwa [hfilter] at hannx
  have hsum0 : (∑ x ∈ s, ∑ w ∈ s,
      entry X B x w * entry X A w z) = 0 :=
    Finset.sum_eq_zero hann
  rw [Finset.sum_comm] at hsum0
  have hcol : ∀ w ∈ s, (∑ x ∈ s, entry X B x w) = star lamB := by
    intro w hw
    have hwX := hsX hw
    have h1 : (∑ x ∈ s, entry X B x w) =
        star (∑ x ∈ s, entry X B w x) := by
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro x hx
      exact (SquareBatch63B4.star_entry hwX (hsX hx)).symm
    rw [h1]
    have h2 := hrowB w hw
    unfold cubeVec at h2
    rw [h2]
  have hfact : star lamB * (∑ w ∈ s, entry X A w z) = 0 := by
    rw [Finset.mul_sum]
    rw [← hsum0]
    apply Finset.sum_congr rfl
    intro w hw
    rw [← Finset.sum_mul, hcol w hw]
  have hsumA : (∑ w ∈ s, entry X A w z) = 0 :=
    (mul_eq_zero.mp hfact).resolve_left
      (star_ne_zero.mpr hlamB)
  unfold cubeVec
  have hstar : star (∑ w ∈ s, entry X A z w) = 0 := by
    rw [star_sum, ← hsumA]
    apply Finset.sum_congr rfl
    intro w hw
    exact SquareBatch63B4.star_entry hz (hsX hw)
  exact star_eq_zero.mp hstar

/-- **目标块外消失**（`A` 为目标，`B/C` 行和非零）：
`z ∉ s` 按低位差分类——差 `f` 轴走本轴 offblock，
恰差 `g`/`h` 一轴走单边平均消失，双差走 ≥2 轴
offblock，三低位全同则 `z ∈ s` 矛盾。 -/
theorem cubeVec_target_eq_zero_outside78
    {X Y A B C : Finset (Sq p q r)}
    {f g h : Sq p q r → ℕ}
    (hs : IsSpectralPair X Y)
    (habs : AbsBlocks X Y A B C f g h)
    {s : Finset (Sq p q r)} {fa fb fc : ℕ}
    (hseq : s = X.filter (fun w => f w = fa ∧ g w = fb ∧
      h w = fc))
    {lamB lamC : ℂ} (hlamB : lamB ≠ 0) (hlamC : lamC ≠ 0)
    (hrowB : ∀ x ∈ s, cubeVec X B s x = lamB)
    (hrowC : ∀ x ∈ s, cubeVec X C s x = lamC)
    {z : Sq p q r} (hz : z ∈ X) (hzC : z ∉ s) :
    cubeVec X A s z = 0 := by
  classical
  have hsX : s ⊆ X := by
    rw [hseq]; exact Finset.filter_subset _ _
  have hlows : ∀ w ∈ s, f w = fa ∧ g w = fb ∧ h w = fc := by
    intro w hw
    rw [hseq] at hw
    exact (Finset.mem_filter.mp hw).2
  by_cases hf : f z = fa
  · by_cases hg : g z = fb
    · by_cases hh : h z = fc
      · exact absurd (by
          rw [hseq]
          exact Finset.mem_filter.mpr ⟨hz, hf, hg, hh⟩) hzC
      · -- 恰差 h 轴：边块 C、目标 A，块序 (C,A,B)/(h,f,g)
        apply cubeVec_eq_zero_of_edge78 hs
          habs.rotate.rotate (fa := fc) (fb := fa) (fc := fb)
          _ hlamC hrowC hz hh hf hg
        rw [hseq]
        ext w
        simp only [mem_filter]
        tauto
    · by_cases hh : h z = fc
      · -- 恰差 g 轴：边块 B、目标 A，块序 (B,A,C)/(g,f,h)
        apply cubeVec_eq_zero_of_edge78 hs
          habs.swapAB (fa := fb) (fb := fa) (fc := fc)
          _ hlamB hrowB hz hg hf hh
        rw [hseq]
        ext w
        simp only [mem_filter]
        tauto
      · -- g/h 双差：≥2 轴 offblock 逐入口
        unfold cubeVec
        apply Finset.sum_eq_zero
        intro w hw
        obtain ⟨-, hgw, hhw⟩ := hlows w hw
        exact SquareBatch63B4.entry_A_eq_zero_of_gh_ne hs habs
          hz (hsX hw) (fun e => hg (e.trans hgw))
          (fun e => hh (e.trans hhw))
  · unfold cubeVec
    apply Finset.sum_eq_zero
    intro w hw
    obtain ⟨hfw, -, -⟩ := hlows w hw
    exact habs.hoffA z hz w (hsX hw)
      (fun e => hf (e.trans hfw))

/-- **三块外消失**：三行和皆非零 ⇒ 三块常数向量在
立方外全零（目标块引理轴置换三次）。 -/
theorem cubeVec_eq_zero_outside78
    {X Y A B C : Finset (Sq p q r)}
    {f g h : Sq p q r → ℕ}
    (hs : IsSpectralPair X Y)
    (habs : AbsBlocks X Y A B C f g h)
    {s : Finset (Sq p q r)} {fa fb fc : ℕ}
    (hseq : s = X.filter (fun w => f w = fa ∧ g w = fb ∧
      h w = fc))
    {lamA lamB lamC : ℂ}
    (hlamA : lamA ≠ 0) (hlamB : lamB ≠ 0) (hlamC : lamC ≠ 0)
    (hrowA : ∀ x ∈ s, cubeVec X A s x = lamA)
    (hrowB : ∀ x ∈ s, cubeVec X B s x = lamB)
    (hrowC : ∀ x ∈ s, cubeVec X C s x = lamC)
    {z : Sq p q r} (hz : z ∈ X) (hzC : z ∉ s) :
    cubeVec X A s z = 0 ∧ cubeVec X B s z = 0 ∧
      cubeVec X C s z = 0 := by
  refine ⟨cubeVec_target_eq_zero_outside78 hs habs hseq
      hlamB hlamC hrowB hrowC hz hzC, ?_, ?_⟩
  · apply cubeVec_target_eq_zero_outside78 hs habs.swapAB
      (fa := fb) (fb := fa) (fc := fc) _ hlamA hlamC
      hrowA hrowC hz hzC
    rw [hseq]
    ext w
    simp only [mem_filter]
    tauto
  · apply cubeVec_target_eq_zero_outside78 hs
      habs.rotate.rotate (fa := fc) (fb := fa) (fc := fb)
      _ hlamA hlamB hrowA hrowB hz hzC
    rw [hseq]
    ext w
    simp only [mem_filter]
    tauto

/-- **λ 分子二分核**：常数行和分子 `NA,NB,NC`（自然数，
和为 `X.card`，`NC > 0`）⇒ `NA = 0 ∨ NB = 0`。
否则三 λ 皆在 `(0,1)` 内、外消失给 `Q_A 1_s` 为
特征值 `λ_A` 的特征向量，幂等迫 `λ_A ∈ {0,1}`，
矛盾。无邻立方条件。 -/
theorem lambda_num_zero_or78
    {X Y A B C : Finset (Sq p q r)}
    {f g h : Sq p q r → ℕ}
    (hs : IsSpectralPair X Y)
    (habs : AbsBlocks X Y A B C f g h)
    {s : Finset (Sq p q r)} {fa fb fc : ℕ}
    (hseq : s = X.filter (fun w => f w = fa ∧ g w = fb ∧
      h w = fc))
    (hsne : s.Nonempty)
    {NA NB NC : ℕ} (hNC : 0 < NC)
    (hsum : NA + NB + NC = X.card)
    (hrowA : ∀ x ∈ s, cubeVec X A s x = (NA : ℂ) / X.card)
    (hrowB : ∀ x ∈ s, cubeVec X B s x = (NB : ℂ) / X.card)
    (hrowC : ∀ x ∈ s, cubeVec X C s x = (NC : ℂ) / X.card) :
    NA = 0 ∨ NB = 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨hNA, hNB⟩ := hcon
  have hNApos : 0 < NA := Nat.pos_of_ne_zero hNA
  have hNBpos : 0 < NB := Nat.pos_of_ne_zero hNB
  have hNpos : 0 < X.card := by omega
  have hNc : (X.card : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hlamA : (NA : ℂ) / X.card ≠ 0 :=
    div_ne_zero (by exact_mod_cast hNA) hNc
  have hlamB : (NB : ℂ) / X.card ≠ 0 :=
    div_ne_zero (by exact_mod_cast hNB) hNc
  have hlamC : (NC : ℂ) / X.card ≠ 0 :=
    div_ne_zero (by exact_mod_cast hNC.ne') hNc
  have hsX : s ⊆ X := by
    rw [hseq]; exact Finset.filter_subset _ _
  have hγ0 : (0 : ℝ) ≤ NA / X.card := by positivity
  have hγ1 : (NA : ℝ) / X.card < 1 := by
    rw [div_lt_one (by exact_mod_cast hNpos)]
    exact_mod_cast (by omega : NA < X.card)
  have hinside : ∀ x ∈ s,
      cubeVec X A s x = ((NA / X.card : ℝ) : ℂ) := by
    intro x hx
    rw [hrowA x hx]
    push_cast
    ring
  have houtside : ∀ x ∈ X, x ∉ s → cubeVec X A s x = 0 :=
    fun x hx hxC =>
      (cubeVec_eq_zero_outside78 hs habs hseq hlamA hlamB
        hlamC hrowA hrowB hrowC hx hxC).1
  have hγ := SquareBatch76B3.eq_zero_of_cubeVec_supported
    hs habs.hA hsX hsne hγ0 hγ1 hinside houtside
  have hpos : (0 : ℝ) < NA / X.card :=
    div_pos (by exact_mod_cast hNApos) (by exact_mod_cast hNpos)
  linarith

/-! ## §3 PQ/PR/QR 局部满立方实例 -/

/-- 分子为零 ⇒ 满轴 + 中心零（`k>0, a>0, k≤E`）。 -/
theorem full_of_num_eq_zero78 {E k a z : ℕ}
    (hk : 0 < k) (ha : 0 < a) (hkE : k ≤ E)
    (h : (E - k) * a + k * z = 0) : k = E ∧ z = 0 := by
  obtain ⟨h1, h2⟩ := Nat.add_eq_zero.mp h
  constructor
  · rcases Nat.mul_eq_zero.mp h1 with h' | h'
    · omega
    · omega
  · rcases Nat.mul_eq_zero.mp h2 with h' | h'
    · omega
    · exact h'

/-- **PQ 匹配立方局部满**（root B.2，PQ 向）：顶 P/Q
单射、顶 R 常数的非空立方，行和分子
`NP=(p-k)a₀+k·cP.card`、`NQ=(q-k)a₁+k·cQ.card`、
`NR=k·|absR|>0`。结论 `(k=p∧cP=0)∨(k=q∧cQ=0)`，
且 `k=min p q`、较小活跃轴中心质量零。只用本立方
形状 + 两活跃轴 Uniform/臂计数（01 型 mask 供给），
inactive 轴不需 Uniform（75B6 常数形），无邻立方/
全局平面条件。 -/
theorem full_PQ_cube_local78 {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (habsR : 0 < (absR Y cR).card)
    {a b c : ℕ}
    (hinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v)
    (hne : (cube X a b c).Nonempty) :
    (((cube X a b c).card = p ∧ cP.card = 0) ∨
      ((cube X a b c).card = q ∧ cQ.card = 0)) ∧
    (cube X a b c).card = min p q ∧
    (p < q → cP.card = 0) ∧ (q < p → cQ.card = 0) := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨hz0X, -, -, -⟩ :=
    SquareBatch75B7.lows_eq_of_mem_cube hz0 hz0
  have hkpos : 0 < (cube X a b c).card :=
    Finset.card_pos.mpr ⟨z0, hz0⟩
  have hkp : (cube X a b c).card ≤ p :=
    SquareBatch63B4.card_cube_le_of_topP_inj hp hinjP
  have hkq : (cube X a b c).card ≤ q :=
    SquareBatch63B4.card_cube_le_of_topQ_inj hq hinjQ
  set NP := (p - (cube X a b c).card) *
    SquareStar.aCount (Y.image SquareStar.ePt) 0 +
    (cube X a b c).card * cP.card with hNP
  set NQ := (q - (cube X a b c).card) *
    SquareStar.aCount (Y.image SquareStar.ePt) 1 +
    (cube X a b c).card * cQ.card with hNQ
  set NR := (cube X a b c).card * (absR Y cR).card with hNR
  have hrowP : ∀ x ∈ cube X a b c,
      cubeVec X (absP Y cP) (cube X a b c) x =
        (NP : ℂ) / X.card := by
    intro x hx
    rw [SquareBatch63B4.cubeVec_absP_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubP huni0 harmP hx hinjP,
      SquareBatch63B4.lambdaP_num_eq_natCast hkp]
  have hrowQ : ∀ x ∈ cube X a b c,
      cubeVec X (absQ Y cQ) (cube X a b c) x =
        (NQ : ℂ) / X.card := by
    intro x hx
    rw [SquareBatch63B4.cubeVec_absQ_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubQ huni1 harmQ hx hinjQ,
      SquareBatch63B4.lambdaQ_num_eq_natCast hkq]
  have hrowR : ∀ x ∈ cube X a b c,
      cubeVec X (absR Y cR) (cube X a b c) x =
        (NR : ℂ) / X.card := by
    intro x hx
    rw [SquareBatch75B6.cubeVec_absR_of_mem_cube75 hp hq hr
      hpq hpr hqr hs hY habs.hsubR hx hconstR]
    push_cast [hNR]
    ring
  have hsum : NP + NQ + NR = X.card := by
    have htotal := SquareBatch63B4.cubeVec_add_add hs hblocks
      (C := cube X a b c) hz0X
    rw [if_pos hz0, hrowP z0 hz0, hrowQ z0 hz0,
      hrowR z0 hz0] at htotal
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨z0, hz0X⟩).ne'
    have hmul := congrArg (fun t : ℂ => t * X.card) htotal
    simp only [add_mul, div_mul_cancel₀ _ hN, one_mul] at hmul
    push_cast at hmul
    exact_mod_cast hmul
  have hNRpos : 0 < NR := Nat.mul_pos hkpos habsR
  have hseq : cube X a b c = X.filter (fun w => lowP w = a ∧
      lowQ w = b ∧ lowR w = c) := rfl
  rcases lambda_num_zero_or78 hs hblocks hseq ⟨z0, hz0⟩ hNRpos
      hsum hrowP hrowQ hrowR with h | h
  · have hfull := full_of_num_eq_zero78 hkpos ha0 hkp h
    refine ⟨Or.inl hfull, ?_, fun _ => hfull.2, fun hqp => ?_⟩
    · omega
    · omega
  · have hfull := full_of_num_eq_zero78 hkpos ha1 hkq h
    refine ⟨Or.inr hfull, ?_, fun hpq' => ?_, fun _ => hfull.2⟩
    · omega
    · omega


/-- inactive 常数块行和（入口常数形求和）。 -/
theorem cubeVec_const_of_entry78 {X A : Finset (Sq p q r)}
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ cube X a b c)
    (hentry : ∀ w ∈ cube X a b c,
      entry X A x w = (A.card : ℂ) / X.card) :
    cubeVec X A (cube X a b c) x =
      ((cube X a b c).card * A.card : ℕ) / X.card := by
  unfold cubeVec
  rw [Finset.sum_congr rfl hentry, Finset.sum_const,
    nsmul_eq_mul]
  push_cast
  ring

/-- **PR 匹配立方局部满**（PQ 镜像，块序 (P,R,Q)）：
顶 P/R 单射、顶 Q 常数 ⇒ `(k=p∧cP=0)∨(k=r∧cR=0)`，
`k=min p r`、较小活跃轴中心零。02 型 mask 供给
Uniform 0/2；inactive Q 不需 Uniform。 -/
theorem full_PR_cube_local78 {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (habsQ : 0 < (absQ Y cQ).card)
    {a b c : ℕ}
    (hinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hconstQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v)
    (hne : (cube X a b c).Nonempty) :
    (((cube X a b c).card = p ∧ cP.card = 0) ∨
      ((cube X a b c).card = r ∧ cR.card = 0)) ∧
    (cube X a b c).card = min p r ∧
    (p < r → cP.card = 0) ∧ (r < p → cR.card = 0) := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨hz0X, -, -, -⟩ :=
    SquareBatch75B7.lows_eq_of_mem_cube hz0 hz0
  have hkpos : 0 < (cube X a b c).card :=
    Finset.card_pos.mpr ⟨z0, hz0⟩
  have hkp : (cube X a b c).card ≤ p :=
    SquareBatch63B4.card_cube_le_of_topP_inj hp hinjP
  have hkr : (cube X a b c).card ≤ r :=
    SquareBatch64C2.card_cube_le_of_topR_inj hr hinjR
  set NP := (p - (cube X a b c).card) *
    SquareStar.aCount (Y.image SquareStar.ePt) 0 +
    (cube X a b c).card * cP.card with hNP
  set NR := (r - (cube X a b c).card) *
    SquareStar.aCount (Y.image SquareStar.ePt) 2 +
    (cube X a b c).card * cR.card with hNR
  set NQ := (cube X a b c).card * (absQ Y cQ).card with hNQ
  have hrowP : ∀ x ∈ cube X a b c,
      cubeVec X (absP Y cP) (cube X a b c) x =
        (NP : ℂ) / X.card := by
    intro x hx
    rw [SquareBatch63B4.cubeVec_absP_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubP huni0 harmP hx hinjP,
      SquareBatch63B4.lambdaP_num_eq_natCast hkp]
  have hrowR : ∀ x ∈ cube X a b c,
      cubeVec X (absR Y cR) (cube X a b c) x =
        (NR : ℂ) / X.card := by
    intro x hx
    rw [SquareBatch64C2.cubeVec_absR_of_mem_cube_inj hp hq hr
      hpq hpr hqr hs hY habs.hsubR huni2 harmR hx hinjR,
      SquareBatch64C2.lambdaR_num_eq_natCast hkr]
  have hrowQ : ∀ x ∈ cube X a b c,
      cubeVec X (absQ Y cQ) (cube X a b c) x =
        (NQ : ℂ) / X.card := by
    intro x hx
    rw [cubeVec_const_of_entry78 hx (fun w hw =>
      SquareBatch75B6.entry_absQ_cube_const75 hp hq hr hpq hpr
        hqr hs hY habs.hsubQ hx hw (hconstQ x hx w hw))]
  have hsum : NP + NR + NQ = X.card := by
    have htotal := SquareBatch63B4.cubeVec_add_add hs hblocks
      (C := cube X a b c) hz0X
    rw [if_pos hz0, hrowP z0 hz0, hrowQ z0 hz0,
      hrowR z0 hz0] at htotal
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨z0, hz0X⟩).ne'
    have hmul := congrArg (fun t : ℂ => t * X.card) htotal
    simp only [add_mul, div_mul_cancel₀ _ hN, one_mul] at hmul
    have hsum' : NP + NQ + NR = X.card := by
      push_cast at hmul
      exact_mod_cast hmul
    omega
  have hNQpos : 0 < NQ := Nat.mul_pos hkpos habsQ
  have hseq : cube X a b c = X.filter (fun w => lowP w = a ∧
      lowR w = c ∧ lowQ w = b) := by
    ext w
    simp only [cube, mem_filter]
    tauto
  rcases lambda_num_zero_or78 hs hblocks.swapBC hseq
      ⟨z0, hz0⟩ hNQpos hsum hrowP hrowR hrowQ with h | h
  · have hfull := full_of_num_eq_zero78 hkpos ha0 hkp h
    refine ⟨Or.inl hfull, ?_, fun _ => hfull.2, fun hrp => ?_⟩
    · omega
    · omega
  · have hfull := full_of_num_eq_zero78 hkpos ha2 hkr h
    refine ⟨Or.inr hfull, ?_, fun hpr' => ?_, fun _ => hfull.2⟩
    · omega
    · omega

/-- **QR 匹配立方局部满**（块序 (Q,R,P)）：顶 Q/R
单射、顶 P 常数 ⇒ `(k=q∧cQ=0)∨(k=r∧cR=0)`，
`k=min q r`、较小活跃轴中心零。12 型 mask 供给
Uniform 1/2；inactive P 不需 Uniform。 -/
theorem full_QR_cube_local78 {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (habsP : 0 < (absP Y cP).card)
    {a b c : ℕ}
    (hinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hconstP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v)
    (hne : (cube X a b c).Nonempty) :
    (((cube X a b c).card = q ∧ cQ.card = 0) ∨
      ((cube X a b c).card = r ∧ cR.card = 0)) ∧
    (cube X a b c).card = min q r ∧
    (q < r → cQ.card = 0) ∧ (r < q → cR.card = 0) := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨hz0X, -, -, -⟩ :=
    SquareBatch75B7.lows_eq_of_mem_cube hz0 hz0
  have hkpos : 0 < (cube X a b c).card :=
    Finset.card_pos.mpr ⟨z0, hz0⟩
  have hkq : (cube X a b c).card ≤ q :=
    SquareBatch63B4.card_cube_le_of_topQ_inj hq hinjQ
  have hkr : (cube X a b c).card ≤ r :=
    SquareBatch64C2.card_cube_le_of_topR_inj hr hinjR
  set NQ := (q - (cube X a b c).card) *
    SquareStar.aCount (Y.image SquareStar.ePt) 1 +
    (cube X a b c).card * cQ.card with hNQ
  set NR := (r - (cube X a b c).card) *
    SquareStar.aCount (Y.image SquareStar.ePt) 2 +
    (cube X a b c).card * cR.card with hNR
  set NP := (cube X a b c).card * (absP Y cP).card with hNP
  have hrowQ : ∀ x ∈ cube X a b c,
      cubeVec X (absQ Y cQ) (cube X a b c) x =
        (NQ : ℂ) / X.card := by
    intro x hx
    rw [SquareBatch63B4.cubeVec_absQ_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubQ huni1 harmQ hx hinjQ,
      SquareBatch63B4.lambdaQ_num_eq_natCast hkq]
  have hrowR : ∀ x ∈ cube X a b c,
      cubeVec X (absR Y cR) (cube X a b c) x =
        (NR : ℂ) / X.card := by
    intro x hx
    rw [SquareBatch64C2.cubeVec_absR_of_mem_cube_inj hp hq hr
      hpq hpr hqr hs hY habs.hsubR huni2 harmR hx hinjR,
      SquareBatch64C2.lambdaR_num_eq_natCast hkr]
  have hrowP : ∀ x ∈ cube X a b c,
      cubeVec X (absP Y cP) (cube X a b c) x =
        (NP : ℂ) / X.card := by
    intro x hx
    rw [cubeVec_const_of_entry78 hx (fun w hw =>
      SquareBatch75B6.entry_absP_cube_const75 hp hq hr hpq hpr
        hqr hs hY habs.hsubP hx hw (hconstP x hx w hw))]
  have hsum : NQ + NR + NP = X.card := by
    have htotal := SquareBatch63B4.cubeVec_add_add hs hblocks
      (C := cube X a b c) hz0X
    rw [if_pos hz0, hrowP z0 hz0, hrowQ z0 hz0,
      hrowR z0 hz0] at htotal
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨z0, hz0X⟩).ne'
    have hmul := congrArg (fun t : ℂ => t * X.card) htotal
    simp only [add_mul, div_mul_cancel₀ _ hN, one_mul] at hmul
    have hsum' : NP + NQ + NR = X.card := by
      push_cast at hmul
      exact_mod_cast hmul
    omega
  have hNPpos : 0 < NP := Nat.mul_pos hkpos habsP
  have hseq : cube X a b c = X.filter (fun w => lowQ w = b ∧
      lowR w = c ∧ lowP w = a) := by
    ext w
    simp only [cube, mem_filter]
    tauto
  rcases lambda_num_zero_or78 hs hblocks.rotate hseq
      ⟨z0, hz0⟩ hNPpos hsum hrowQ hrowR hrowP with h | h
  · have hfull := full_of_num_eq_zero78 hkpos ha1 hkq h
    refine ⟨Or.inl hfull, ?_, fun _ => hfull.2, fun hrq => ?_⟩
    · omega
    · omega
  · have hfull := full_of_num_eq_zero78 hkpos ha2 hkr h
    refine ⟨Or.inr hfull, ?_, fun hqr' => ?_, fun _ => hfull.2⟩
    · omega
    · omega

/-! ## §4 公共 P 实际形状（root B.3） -/

/-- **同立方异点对恰 PQ 或 PR 型**（公共 P、无 QR）：
顶差八情形——triple 由 01 mask 方程
`N = p·a₀+q·a₁` 与实际 mask
`N = p·a₀+q·a₁+r·a₂`（`a₂>0`）矛盾排除；QR 型即
`PairType12` 见证排除；单轴差即纯顶比较，由
`Peeled221Hyps` 纯顶 free 排除；三顶全同则两点相等。 -/
theorem pair_type_commonP78 {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hpureP : ¬ PureTopP X) (hpureQ : ¬ PureTopQ X)
    (hpureR : ¬ PureTopR X)
    (hmask01 : X.card = p *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (hnot12 : ¬ SquareBatch4C.PairType12 X)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hne : x ≠ x')
    (hlowP : lowP x = lowP x') (hlowQ : lowQ x = lowQ x')
    (hlowR : lowR x = lowR x') :
    (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
      topR x = topR x') ∨
    (topP x ≠ topP x' ∧ topR x ≠ topR x' ∧
      topQ x = topQ x') := by
  classical
  by_cases hP : topP x = topP x'
  · by_cases hQ : topQ x = topQ x'
    · by_cases hR : topR x = topR x'
      · exact absurd (eq_of_low_top hlowP hP hlowQ hQ hlowR hR)
          hne
      · -- 纯 R 顶
        exact absurd ⟨x, hx, x', hx',
          by rw [coordP_eq_cast x, coordP_eq_cast x', hlowP, hP],
          by rw [coordQ_eq_cast x, coordQ_eq_cast x', hlowQ, hQ],
          hlowR, hR⟩ hpureR
    · by_cases hR : topR x = topR x'
      · -- 纯 Q 顶
        exact absurd ⟨x, hx, x', hx',
          by rw [coordP_eq_cast x, coordP_eq_cast x', hlowP, hP],
          by rw [coordR_eq_cast x, coordR_eq_cast x', hlowR, hR],
          hlowQ, hQ⟩ hpureQ
      · -- QR 型
        exact absurd ⟨x, hx, x', hx', hlowP, hlowQ, hlowR, by
          ext i
          fin_cases i <;>
            simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR]⟩
          hnot12
  · by_cases hQ : topQ x = topQ x'
    · by_cases hR : topR x = topR x'
      · -- 纯 P 顶
        exact absurd ⟨x, hx, x', hx',
          by
            apply Prod.ext
            · rw [coordQ_eq_cast x, coordQ_eq_cast x', hlowQ, hQ]
            · rw [coordR_eq_cast x, coordR_eq_cast x', hlowR, hR],
          hlowP, hP⟩ hpureP
      · exact Or.inr ⟨hP, hR, hQ⟩
    · by_cases hR : topR x = topR x'
      · exact Or.inl ⟨hP, hQ, hR⟩
      · -- triple 型：mask 方程矛盾
        exfalso
        obtain ⟨-, -, hmask⟩ := SquareBatch2B.mask_sq hp hq hr
          hpq hpr hqr hs hY hx hx' hne hlowP hlowQ hlowR
        have hS : SquareBatch2B.topDiffSet x x' = {0, 1, 2} := by
          ext i
          fin_cases i <;>
            simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR]
        rw [hS] at hmask
        have ha2 := SquareBatch2B.aCount_pos_sq hp hq hr hY 2
        have hN : X.card = p *
              SquareStar.aCount (Y.image SquareStar.ePt) 0 +
            q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
            r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
          rw [hs.card_eq, hmask]
          simp [Finset.sum_insert, Finset.sum_singleton]
          ring
        have hrpos : 0 < r *
            SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
          Nat.mul_pos hr.pos ha2
        omega

/-- **公共 P 立方形状**：每立方（无需非空）顶 P 单射，
且 R 常数/Q 单射（PQ 型）或 Q 常数/R 单射（PR 型）。
某对差 Q 则该对 PQ 型（R 同），第三点与两端点各成
PQ/PR 型迫其 R 与该对相同 ⇒ R 全常数、Q 单射；
无对差 Q 则 Q 常数、R 单射。 -/
theorem commonP_cube_shape78 {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hpureP : ¬ PureTopP X) (hpureQ : ¬ PureTopQ X)
    (hpureR : ¬ PureTopR X)
    (hmask01 : X.card = p *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (hnot12 : ¬ SquareBatch4C.PairType12 X)
    {a b c : ℕ} :
    (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v) ∧
    (((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v)) ∨
     ((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v → u = v))) := by
  classical
  have hpair : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      u ≠ v →
      (topP u ≠ topP v ∧ topQ u ≠ topQ v ∧
        topR u = topR v) ∨
      (topP u ≠ topP v ∧ topR u ≠ topR v ∧
        topQ u = topQ v) := by
    intro u hu v hv hne
    obtain ⟨huX, hvX, hP, hQ, hR⟩ :=
      SquareBatch75B7.lows_eq_of_mem_cube hu hv
    exact pair_type_commonP78 hp hq hr hpq hpr hqr hs hY
      hpureP hpureQ hpureR hmask01 hnot12 huX hvX hne hP hQ hR
  have hinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v := by
    intro u hu v hv htop
    by_contra hne
    rcases hpair u hu v hv hne with h | h
    · exact h.1 htop
    · exact h.1 htop
  refine ⟨hinjP, ?_⟩
  by_cases hdiff : ∃ u ∈ cube X a b c, ∃ v ∈ cube X a b c,
      topQ u ≠ topQ v
  · obtain ⟨u, hu, v, hv, hQdiff⟩ := hdiff
    have huv : u ≠ v := fun e => hQdiff (by rw [e])
    have hRuv : topR u = topR v := by
      rcases hpair u hu v hv huv with h | h
      · exact h.2.2
      · exact absurd h.2.2 hQdiff
    have hRconst : ∀ w ∈ cube X a b c, topR w = topR u := by
      intro w hw
      by_cases hwu : w = u
      · rw [hwu]
      · by_cases hwv : w = v
        · rw [hwv, hRuv]
        · rcases hpair u hu w hw (Ne.symm hwu) with h | h
          · exact h.2.2.symm
          · rcases hpair v hv w hw (Ne.symm hwv) with h' | h'
            · exact h'.2.2.symm.trans hRuv.symm
            · exact absurd (h.2.2.trans h'.2.2.symm) hQdiff
    left
    refine ⟨fun w hw w' hw' => (hRconst w hw).trans
      (hRconst w' hw').symm, ?_⟩
    intro w hw w' hw' htop
    by_contra hne
    rcases hpair w hw w' hw' hne with h | h
    · exact h.2.1 htop
    · exact h.2.1 ((hRconst w hw).trans (hRconst w' hw').symm)
  · push_neg at hdiff
    right
    refine ⟨fun w hw w' hw' => hdiff w hw w' hw', ?_⟩
    intro w hw w' hw' htop
    by_contra hne
    rcases hpair w hw w' hw' hne with h | h
    · exact h.2.1 (hdiff w hw w' hw')
    · exact h.2.1 htop

/-! ## §5 组装接口（C1 hB3P / B2 hPQ 消费形） -/

/-- **公共 P 全立方包**（C1 直接消费）：hyps + 01 + 02
+ ¬12 ⇒ 存在同一吸收分拆，每非空立方 `≥2` 点、恰
PQ 或 PR 型、大小 = 较小活跃素数、较小活跃轴中心
质量零（含对侧型立方，无邻立方/global 条件）。 -/
theorem commonP_cubes_full78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X) :
    ∃ cP cQ cR : Finset (Sq p q r),
      CenterAbsorption Y cP cQ cR ∧
      ∀ a b c : ℕ, (cube X a b c).Nonempty →
        2 ≤ (cube X a b c).card ∧
        (((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
            topP u = topP v → u = v) ∧
          (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
            topQ u = topQ v → u = v) ∧
          (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
            topR u = topR v) ∧
          (cube X a b c).card = min p q ∧
          (p < q → cP.card = 0) ∧ (q < p → cQ.card = 0)) ∨
         ((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
            topP u = topP v → u = v) ∧
          (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
            topR u = topR v → u = v) ∧
          (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
            topQ u = topQ v) ∧
          (cube X a b c).card = min p r ∧
          (p < r → cP.card = 0) ∧ (r < p → cR.card = 0))) := by
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, hpureP,
    hpureQ, hpureR, hline, -⟩ := hhyps
  obtain ⟨cP, cQ, cR, habs⟩ :=
    SquareBatch62B4.exists_centerAbsorption hp hq hr hpq hpr hqr
      hline
  obtain ⟨huni0, huni1, harmP, harmQ, hmask01⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  obtain ⟨-, huni2, -, harmR, -⟩ :=
    SquareBatch76B4.pair02_mask_package76 hp hq hr hpq hpr hqr
      hs hY h02
  obtain ⟨hPpos, hQpos, hRpos⟩ :=
    SquareBatch75B5.abs_pos75 (cP := cP) (cQ := cQ)
      (cR := cR) hp hq hr hY
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have ha2 := SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  refine ⟨cP, cQ, cR, habs, fun a b c hne => ?_⟩
  have hge2 : 2 ≤ (cube X a b c).card :=
    cube_card_ge_two78 hhyps' hne
  obtain ⟨hinjP, hshape⟩ := commonP_cube_shape78 hp hq hr
    hpq hpr hqr hs hY hpureP hpureQ hpureR hmask01 hnot12
  refine ⟨hge2, ?_⟩
  rcases hshape with ⟨hconstR, hinjQ⟩ | ⟨hconstQ, hinjR⟩
  · have hfull := full_PQ_cube_local78 hp hq hr hpq hpr hqr
      hs hY habs huni0 huni1 harmP harmQ ha0 ha1 hRpos
      hinjP hinjQ hconstR hne
    exact Or.inl ⟨hinjP, hinjQ, hconstR, hfull.2.1,
      hfull.2.2.1, hfull.2.2.2⟩
  · have hfull := full_PR_cube_local78 hp hq hr hpq hpr hqr
      hs hY habs huni0 huni2 harmP harmR ha0 ha2 hQpos
      hinjP hinjR hconstQ hne
    exact Or.inr ⟨hinjP, hinjR, hconstQ, hfull.2.1,
      hfull.2.2.1, hfull.2.2.2⟩

/-- **一型 PQ 全立方包**（B2 hPQ 直接消费，输入形同
77B2 `hPQ`）：hyps + 01 + PQ 平面结构 ⇒ 存在同一
吸收分拆，每非空立方 `≥2` 点、顶 P/Q 单射、顶 R
常数、大小 = `min p q`、较小活跃轴中心质量零。 -/
theorem oneTypePQ_cubes_full78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q) :
    ∃ cP cQ cR : Finset (Sq p q r),
      CenterAbsorption Y cP cQ cR ∧
      ∀ a b c : ℕ, (cube X a b c).Nonempty →
        2 ≤ (cube X a b c).card ∧
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topP u = topP v → u = v) ∧
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topQ u = topQ v → u = v) ∧
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topR u = topR v) ∧
        (cube X a b c).card = min p q ∧
        (p < q → cP.card = 0) ∧ (q < p → cQ.card = 0) := by
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    hline, -⟩ := hhyps
  obtain ⟨cP, cQ, cR, habs⟩ :=
    SquareBatch62B4.exists_centerAbsorption hp hq hr hpq hpr hqr
      hline
  obtain ⟨huni0, huni1, harmP, harmQ, -⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  obtain ⟨-, -, hRpos⟩ :=
    SquareBatch75B5.abs_pos75 (cP := cP) (cQ := cQ)
      (cR := cR) hp hq hr hY
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  refine ⟨cP, cQ, cR, habs, fun a b c hne => ?_⟩
  have hge2 : 2 ≤ (cube X a b c).card :=
    cube_card_ge_two78 hhyps' hne
  have hpair := (hstruct a b c).1
  have hinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v := by
    intro u hu v hv htop
    by_contra hne'
    exact (hpair u hu v hv hne').1 htop
  have hinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v := by
    intro u hu v hv htop
    by_contra hne'
    exact (hpair u hu v hv hne').2.1 htop
  have hconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v := by
    intro u hu v hv
    by_cases hne' : u = v
    · rw [hne']
    · exact (hpair u hu v hv hne').2.2
  have hfull := full_PQ_cube_local78 hp hq hr hpq hpr hqr
    hs hY habs huni0 huni1 harmP harmQ ha0 ha1 hRpos
    hinjP hinjQ hconstR hne
  exact ⟨hge2, hinjP, hinjQ, hconstR, hfull.2.1,
    hfull.2.2.1, hfull.2.2.2⟩

/-! ## 回归例与验收 -/

/-- 回归：单点排除在 `(2,3,5)` 真调用。 -/
theorem example78b1_singleton_235 {X Y : Finset (Sq 2 3 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 2 3 5 X Y)
    {x : Sq 2 3 5} (hx : x ∈ X)
    (hsingle : cube X (lowP x) (lowQ x) (lowR x) = {x}) :
    False :=
  singleton_cube_false78 hhyps hx hsingle

/-- 回归：公共 P 全立方包在 `(2,3,5)` 真调用，
非空立方大小恰 `min 2 3 = 2` 或 `min 2 5 = 2`。 -/
theorem example78b1_commonP_235 {X Y : Finset (Sq 2 3 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 2 3 5 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X)
    {a b c : ℕ} (hne : (cube X a b c).Nonempty) :
    (cube X a b c).card = 2 := by
  obtain ⟨cP, cQ, cR, -, hfull⟩ :=
    commonP_cubes_full78 hhyps h01 h02 hnot12
  rcases (hfull a b c hne).2 with h | h
  · exact h.2.2.2.1
  · exact h.2.2.2.1

/-- 回归：一型 PQ 全立方包在 `(2,3,5)` 真调用，
非空立方大小恰 2 且 `cP.card = 0`（`2 < 3`）。 -/
theorem example78b1_onePQ_235 {X Y : Finset (Sq 2 3 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 2 3 5 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min 2 3)
    {a b c : ℕ} (hne : (cube X a b c).Nonempty) :
    ∃ cP cQ cR : Finset (Sq 2 3 5),
      CenterAbsorption Y cP cQ cR ∧
      (cube X a b c).card = 2 ∧ cP.card = 0 := by
  obtain ⟨cP, cQ, cR, habs, hfull⟩ :=
    oneTypePQ_cubes_full78 hhyps h01 hstruct
  obtain ⟨-, -, -, -, hcard, hcP, -⟩ := hfull a b c hne
  exact ⟨cP, cQ, cR, habs, hcard, hcP (by norm_num)⟩

#check @singleton_cube_false78
#check @cube_card_ge_two78
#check @cubeVec_eq_zero_of_edge78
#check @cubeVec_eq_zero_outside78
#check @lambda_num_zero_or78
#check @full_PQ_cube_local78
#check @full_PR_cube_local78
#check @full_QR_cube_local78
#check @pair_type_commonP78
#check @commonP_cube_shape78
#check @commonP_cubes_full78
#check @oneTypePQ_cubes_full78
#check @example78b1_singleton_235
#check @example78b1_commonP_235
#check @example78b1_onePQ_235
#print axioms singleton_cube_false78
#print axioms cube_card_ge_two78
#print axioms cubeVec_eq_zero_of_edge78
#print axioms cubeVec_eq_zero_outside78
#print axioms lambda_num_zero_or78
#print axioms full_PQ_cube_local78
#print axioms full_PR_cube_local78
#print axioms full_QR_cube_local78
#print axioms pair_type_commonP78
#print axioms commonP_cube_shape78
#print axioms commonP_cubes_full78
#print axioms oneTypePQ_cubes_full78
#print axioms example78b1_singleton_235
#print axioms example78b1_commonP_235
#print axioms example78b1_onePQ_235

end PaqBRC.SquareBatch78B1
