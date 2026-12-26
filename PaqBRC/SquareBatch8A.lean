module

public import PaqBRC.SquareBatch7A

@[expose] public section

/-!
# 三平方支线第八批 A 路：216 开关两核 + 215 图册两核攻坚

纸稿：`note-215.md` §5（错误一元排除、正确一元全局化、
unitless 片图册）、`note-216.md` §2（二元开关、scope check）。
分支图第七批节剩余：`SwitchPeriodCore216`、
`SwitchNoCrossCore216`、`AtlasPeriodCore215`、
`AtlasNoCrossCore215`。门槛线不动；只新建本文件。

## 本批结果

1. **`SwitchNoCrossCore216` 无条件闭合**
   （`switchNoCrossCore216_proved`）。纸稿 §2 本体：
   no-cross 锚片质量界逼 `d = 1`（`N = p²qr`）；`Y` 立方
   `P/Q` 线并的分数配对（`exists_fracPQ`）给锚片单位数
   偶性 ⇒ 第二单位；错误一元 cap 排除（`q = 2 < r`）、
   正确一元 cap 饱和、或同角单位图，三路都得到 `Y` 单位图
   （固定低位对、覆盖两 `B` 顶）；与异 `C` 低位真点比较，
   单位锚矩零经相对 `C²` 分离（`binMoment` 的 `v = 0` 支，
   两方程 `B₀ ± B₁ = 0`）给开关 bin 的
   `binMoment X a b c 0 w = 0`（`r ∤ w`），与开关合并权重
   两值 `k/p ≠ (p-k)/p`（`p` 奇）的矩非零矛盾。
2. **`SwitchPeriodCore216` 缩到无 `P` 线核**
   `SwitchPeriodNoLineCore216`：`Y` 有 `P` 线时或交叉锚
   （7A 已关）或 no-cross（本批已关）；剩余恰纸稿 scope
   check 的整顶二元周期出口（216 §3 小包），开关本体在
   此支无单位锚可用。合流：`SwitchCore216` 只剩该核。
3. **215 图册**：单位承载片三分真证（正确一元 ∨ 错误一元
   ∨ 单位图，`unitSlice_trichotomyX/Y`；单位数整除
   `q ∣ U_X`、`r ∣ U_Y` 由分数配对），正确一元片 cap
   饱和给单位图（`unitGraph_of_lowQ/R_unary`），错误一元
   cap 支一侧已排除（`q<r` 时 `X` 侧、`r<q` 时 `Y` 侧）。
   `AtlasNoCrossCore215` 缩到两更小核：
   `WrongUnaryHard215`（错误一元 dependency-removal，
   仅硬序一侧）+ `GraphUnitlessAtlas215`（单位图片全局化
   + unitless 片图册，对岸单位图作显式输入）。
   `AtlasPeriodCore215` 再缩到该两核 +
   `AtlasCrossPeriodCore215`（交叉锚 + 整顶周期支）。

含 2 真调用例：`example_switch_binMoment_zero_ne_325`
（`Sq 3 2 5` 开关 `v = 0` 矩非零）、
`example_fracPQ_univ_325`（全集分数配对）。
-/

namespace PaqBRC.SquareBatch8A

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch3A PaqBRC.SquareBatch4B PaqBRC.SquareBatch5A
  PaqBRC.SquareBatch6A PaqBRC.SquareBatch7A

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 分数配对（P/Q 线并）与单位计数整除 -/

/-- **分数配对（P/Q 线并，`exists_fracPR` 镜像）**：折叠权重
= 单位指示 + 只依赖 `C` 顶 `t` 的分数项。纸稿 216 §2：
「None of that cube is unit in the complementary fold」之外，
分数是字面 `B` 顶循环——同一 `t` 两 `B` 顶分数相等。 -/
theorem exists_fracPQ (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {S : Finset (Sq p q r)} {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r)
    (hLU : LineUnionPQ (cube S a b c)) :
    ∃ G : ℕ → ℚ, ∀ j < q, ∀ t < r,
      foldWeight S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd S a (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + G t := by
  have hLU' : LineUnionPR (cube (S.image swap23) a c b) := by
    rw [cube_image_swap23]
    exact lineUnionPR_image_swap23_of_lineUnionPQ hLU
  obtain ⟨F, hF⟩ := exists_fracPR (p := p) (q := r) (r := q)
    hp hr hq ha hc hb hLU'
  refine ⟨F, fun j hj t ht => ?_⟩
  have h := hF t ht j hj
  rwa [foldWeight_image_swap23, unitInd_image_swap23] at h

/-- 单位地址集：折叠权重为 `1`（整条 `A` 线）的 `H` 地址。 -/
def unitAddr (S : Finset (Sq p q r)) (u : ℕ) : Finset (Haddr q r) :=
  univ.filter fun h => foldWeight S u h = 1

theorem mem_unitAddr {S : Finset (Sq p q r)} {u : ℕ} {h : Haddr q r} :
    h ∈ unitAddr S u ↔ foldWeight S u h = 1 := by
  simp [unitAddr]

/-- 单位指示的自然数版。 -/
def unitNat (S : Finset (Sq p q r)) (u : ℕ) (h : Haddr q r) : ℕ :=
  if foldWeight S u h = 1 then 1 else 0

theorem unitInd_eq_unitNat (S : Finset (Sq p q r)) (u : ℕ)
    (h : Haddr q r) :
    unitInd S u h = (unitNat S u h : ℚ) := by
  by_cases hw : foldWeight S u h = 1 <;>
    simp [unitInd, unitNat, hw]

theorem foldCount_eq_p_of_unitNat_eq_one (hp : 0 < p)
    {S : Finset (Sq p q r)} {u : ℕ} {h : Haddr q r}
    (h1 : unitNat S u h = 1) : foldCount S u h = p := by
  have hw : foldWeight S u h = 1 := by
    unfold unitNat at h1
    split_ifs at h1 with hw
    exact hw
  unfold foldWeight at hw
  rw [div_eq_one_iff_eq (by exact_mod_cast hp.ne' : (p : ℚ) ≠ 0)] at hw
  exact_mod_cast hw

/-- `H` 地址求和的 bin 重指标（低位 × 顶位）。 -/
theorem sum_haddr_bins {M : Type*} [AddCommMonoid M]
    (f : Haddr q r → M) :
    ∑ h : Haddr q r, f h =
      ∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r, ∑ t ∈ range r,
        f (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
  rw [Fintype.sum_prod_type, sum_zmod_sq]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro j _
  exact sum_zmod_sq _

/-- **单位计数分解（P/Q 线并）**：片折叠计数总和
`= p · 单位数 + q · k`（分数项在 `B` 顶方向配对，
每 bin 分数贡献被 `q` 整除）。纸稿 215 §5：
「units divisible by B」。 -/
theorem exists_foldCount_eq_of_lineUnionPQ (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} {u : ℕ} (hu : u < p)
    (hLU : ∀ b < q, ∀ c < r, LineUnionPQ (cube S u b c)) :
    ∃ k : ℕ, (∑ h : Haddr q r, foldCount S u h) =
      p * (unitAddr S u).card + q * k := by
  classical
  -- 每 bin 的分数项 G 与自然数版 n = p·G
  have hbin : ∀ b < q, ∀ c < r, ∃ G : ℕ → ℚ, ∀ j < q, ∀ t < r,
      foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + G t :=
    fun b hb c hc => exists_fracPQ hp hq hr hu hb hc (hLU b hb c hc)
  have hbin' : ∀ b c, ∃ G : ℕ → ℚ, b < q → c < r → ∀ j < q,
      ∀ t < r, foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + G t := by
    intro b c
    by_cases h : b < q ∧ c < r
    · obtain ⟨G, hG⟩ := hbin b h.1 c h.2
      exact ⟨G, fun _ _ => hG⟩
    · exact ⟨fun _ => 0, fun hb hc => absurd ⟨hb, hc⟩ h⟩
  choose G hG using hbin'
  -- n b c t := foldCount(j=0) - p·unitNat(j=0)，满足 (n:ℚ) = p·G
  set n : ℕ → ℕ → ℕ → ℕ := fun b c t =>
    foldCount S u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) -
      p * unitNat S u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) with hn
  have hnQ : ∀ b < q, ∀ c < r, ∀ t < r,
      (n b c t : ℚ) = p * G b c t := by
    intro b hb c hc t ht
    have h0 := hG b c hb hc 0 hq t ht
    have hge : p * unitNat S u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) ≤
        foldCount S u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
      by_cases h1 : unitNat S u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1
      · rw [h1, mul_one, foldCount_eq_p_of_unitNat_eq_one hp h1]
      · have h0' : unitNat S u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
          unfold unitNat at h1 ⊢
          split_ifs at h1 ⊢
          · omega
          · rfl
        rw [h0', mul_zero]
        exact Nat.zero_le _
    rw [hn]
    simp only []
    rw [Nat.cast_sub hge, Nat.cast_mul]
    unfold foldWeight at h0
    rw [unitInd_eq_unitNat] at h0
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp at h0
    linear_combination h0
  have hcount : ∀ b < q, ∀ j < q, ∀ c < r, ∀ t < r,
      foldCount S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        p * unitNat S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + n b c t := by
    intro b hb j hj c hc t ht
    have h := hG b c hb hc j hj t ht
    unfold foldWeight at h
    rw [unitInd_eq_unitNat] at h
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hQ : (foldCount S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℚ) =
        (p * unitNat S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + n b c t : ℕ) := by
      have h2 := hnQ b hb c hc t ht
      have hpQ' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp at h
      rw [Nat.cast_add (p * unitNat S u _) _, Nat.cast_mul]
      linear_combination h - h2
    exact_mod_cast hQ
  refine ⟨∑ b ∈ range q, ∑ c ∈ range r, ∑ t ∈ range r, n b c t, ?_⟩
  rw [sum_haddr_bins]
  have hsplit : ∀ b ∈ range q, ∀ j ∈ range q, ∀ c ∈ range r,
      ∀ t ∈ range r,
      foldCount S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        p * unitNat S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + n b c t :=
    fun b hb j hj c hc t ht =>
      hcount b (mem_range.mp hb) j (mem_range.mp hj) c
        (mem_range.mp hc) t (mem_range.mp ht)
  rw [sum_congr rfl (fun b hb => sum_congr rfl (fun j hj =>
    sum_congr rfl (fun c hc => sum_congr rfl (fun t ht =>
      hsplit b hb j hj c hc t ht))))]
  -- 分开两部分求和
  simp only [Finset.sum_add_distrib]
  congr 1
  · -- p * 单位数
    simp only [← Finset.mul_sum]
    congr 1
    rw [← sum_haddr_bins (unitNat S u), unitAddr, Finset.card_filter]
    apply sum_congr rfl
    intro h _
    rfl
  · -- q * k：对 j 求和给出 q 倍
    have hswap : ∀ b : ℕ,
        (∑ j ∈ range q, ∑ c ∈ range r, ∑ t ∈ range r, n b c t) =
          ∑ c ∈ range r, ∑ t ∈ range r, ∑ _j ∈ range q, n b c t := by
      intro b
      rw [Finset.sum_comm (f := fun j c => ∑ t ∈ range r, n b c t)]
      apply sum_congr rfl
      intro c _
      exact Finset.sum_comm
    rw [sum_congr rfl (fun b _ => hswap b)]
    simp only [Finset.sum_const, card_range, smul_eq_mul]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro c _
    rw [Finset.mul_sum]

/-- **单位计数分解（P/R 线并镜像）**：`= p · 单位数 + r · k`
（分数项在 `C` 顶方向配对）。 -/
theorem exists_foldCount_eq_of_lineUnionPR (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} {u : ℕ} (hu : u < p)
    (hLU : ∀ b < q, ∀ c < r, LineUnionPR (cube S u b c)) :
    ∃ k : ℕ, (∑ h : Haddr q r, foldCount S u h) =
      p * (unitAddr S u).card + r * k := by
  classical
  have hbin : ∀ b < q, ∀ c < r, ∃ F : ℕ → ℚ, ∀ j < q, ∀ t < r,
      foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + F j :=
    fun b hb c hc => exists_fracPR hp hq hr hu hb hc (hLU b hb c hc)
  have hbin' : ∀ b c, ∃ F : ℕ → ℚ, b < q → c < r → ∀ j < q,
      ∀ t < r, foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + F j := by
    intro b c
    by_cases h : b < q ∧ c < r
    · obtain ⟨F, hF⟩ := hbin b h.1 c h.2
      exact ⟨F, fun _ _ => hF⟩
    · exact ⟨fun _ => 0, fun hb hc => absurd ⟨hb, hc⟩ h⟩
  choose F hF using hbin'
  set n : ℕ → ℕ → ℕ → ℕ := fun b c j =>
    foldCount S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * 0 : ℕ) : ZMod (r ^ 2))) -
      p * unitNat S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * 0 : ℕ) : ZMod (r ^ 2))) with hn
  have hnQ : ∀ b < q, ∀ c < r, ∀ j < q,
      (n b c j : ℚ) = p * F b c j := by
    intro b hb c hc j hj
    have h0 := hF b c hb hc j hj 0 hr
    have hge : p * unitNat S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * 0 : ℕ) : ZMod (r ^ 2))) ≤
        foldCount S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * 0 : ℕ) : ZMod (r ^ 2))) := by
      by_cases h1 : unitNat S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * 0 : ℕ) : ZMod (r ^ 2))) = 1
      · rw [h1, mul_one, foldCount_eq_p_of_unitNat_eq_one hp h1]
      · have h0' : unitNat S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * 0 : ℕ) : ZMod (r ^ 2))) = 0 := by
          unfold unitNat at h1 ⊢
          split_ifs at h1 ⊢
          · omega
          · rfl
        rw [h0', mul_zero]
        exact Nat.zero_le _
    rw [hn]
    simp only []
    rw [Nat.cast_sub hge, Nat.cast_mul]
    unfold foldWeight at h0
    rw [unitInd_eq_unitNat] at h0
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp at h0
    linear_combination h0
  have hcount : ∀ b < q, ∀ j < q, ∀ c < r, ∀ t < r,
      foldCount S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        p * unitNat S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + n b c j := by
    intro b hb j hj c hc t ht
    have h := hF b c hb hc j hj t ht
    unfold foldWeight at h
    rw [unitInd_eq_unitNat] at h
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hQ : (foldCount S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℚ) =
        (p * unitNat S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + n b c j : ℕ) := by
      have h2 := hnQ b hb c hc j hj
      have hpQ' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp at h
      rw [Nat.cast_add (p * unitNat S u _) _, Nat.cast_mul]
      linear_combination h - h2
    exact_mod_cast hQ
  refine ⟨∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r, n b c j, ?_⟩
  rw [sum_haddr_bins]
  have hsplit : ∀ b ∈ range q, ∀ j ∈ range q, ∀ c ∈ range r,
      ∀ t ∈ range r,
      foldCount S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        p * unitNat S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + n b c j :=
    fun b hb j hj c hc t ht =>
      hcount b (mem_range.mp hb) j (mem_range.mp hj) c
        (mem_range.mp hc) t (mem_range.mp ht)
  rw [sum_congr rfl (fun b hb => sum_congr rfl (fun j hj =>
    sum_congr rfl (fun c hc => sum_congr rfl (fun t ht =>
      hsplit b hb j hj c hc t ht))))]
  simp only [Finset.sum_add_distrib]
  congr 1
  · simp only [← Finset.mul_sum]
    congr 1
    rw [← sum_haddr_bins (unitNat S u), unitAddr, Finset.card_filter]
    apply sum_congr rfl
    intro h _
    rfl
  · rw [Finset.mul_sum]
    apply sum_congr rfl
    intro b hb
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro c hc
    simp [Finset.sum_const, card_range, smul_eq_mul]

/-- 片质量 `qr` ⇒ 折叠计数总和 `pqr`。 -/
theorem sum_foldCount_eq_of_mass (hp : 0 < p)
    {S : Finset (Sq p q r)} {u : ℕ}
    (hmass : ∑ h : Haddr q r, foldWeight S u h = (q : ℚ) * r) :
    (∑ h : Haddr q r, foldCount S u h) = p * q * r := by
  have hQ : ((∑ h : Haddr q r, foldCount S u h : ℕ) : ℚ) =
      (p * q * r : ℕ) := by
    rw [Nat.cast_sum]
    have heq : ∀ h : Haddr q r,
        (foldCount S u h : ℚ) = p * foldWeight S u h := by
      intro h
      unfold foldWeight
      field_simp
    rw [sum_congr rfl (fun h _ => heq h), ← Finset.mul_sum, hmass]
    push_cast
    ring
  exact_mod_cast hQ

/-- **单位数被 `q` 整除（P/Q 线并片，质量 `qr`）**。 -/
theorem dvd_unitAddr_card_of_lineUnionPQ (hp : p.Prime)
    (hq : q.Prime) (hr : 0 < r) (hpq : p ≠ q)
    {S : Finset (Sq p q r)} {u : ℕ} (hu : u < p)
    (hLU : ∀ b < q, ∀ c < r, LineUnionPQ (cube S u b c))
    (hmass : ∑ h : Haddr q r, foldWeight S u h = (q : ℚ) * r) :
    q ∣ (unitAddr S u).card := by
  obtain ⟨k, hk⟩ := exists_foldCount_eq_of_lineUnionPQ hp.pos hq.pos
    hr hu hLU
  rw [sum_foldCount_eq_of_mass hp.pos hmass] at hk
  have hdvd : q ∣ p * (unitAddr S u).card := by
    use p * r - k
    have hle : q * k ≤ p * q * r := by omega
    have : q * (p * r - k) = p * q * r - q * k := by
      rw [Nat.mul_sub]
      ring_nf
    omega
  exact (Nat.Coprime.dvd_of_dvd_mul_left
    ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq)) hdvd)

/-- **单位数被 `r` 整除（P/R 线并片，质量 `qr`）**。 -/
theorem dvd_unitAddr_card_of_lineUnionPR (hp : p.Prime)
    (hq : 0 < q) (hr : r.Prime) (hpr : p ≠ r)
    {S : Finset (Sq p q r)} {u : ℕ} (hu : u < p)
    (hLU : ∀ b < q, ∀ c < r, LineUnionPR (cube S u b c))
    (hmass : ∑ h : Haddr q r, foldWeight S u h = (q : ℚ) * r) :
    r ∣ (unitAddr S u).card := by
  obtain ⟨k, hk⟩ := exists_foldCount_eq_of_lineUnionPR hp.pos hq
    hr.pos hu hLU
  rw [sum_foldCount_eq_of_mass hp.pos hmass] at hk
  have hdvd : r ∣ p * (unitAddr S u).card := by
    use p * q - k
    have hle : r * k ≤ p * q * r := by omega
    have : r * (p * q - k) = p * q * r - r * k := by
      rw [Nat.mul_sub]
      ring_nf
    omega
  exact (Nat.Coprime.dvd_of_dvd_mul_left
    ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)) hdvd)


/-! ## 1. 开关 bin 矩（`v = 0` 支）与相对 `C²` 分离 -/

/-- `binMoment` 的 `w` 周期性（模 `r`）。 -/
theorem binMoment_congr_w {S : Finset (Sq p q r)} {a b c v w w' : ℕ}
    (h : w ≡ w' [MOD r]) :
    binMoment S a b c v w = binMoment S a b c v w' := by
  have hpow : (ZMod.stdAddChar (1 : ZMod r)) ^ w =
      (ZMod.stdAddChar (1 : ZMod r)) ^ w' := by
    have e : ∀ n : ℕ, (ZMod.stdAddChar (1 : ZMod r)) ^ n =
        (ZMod.stdAddChar (1 : ZMod r)) ^ (n % r) := by
      intro n
      conv_lhs => rw [← Nat.mod_add_div n r]
      rw [pow_add, pow_mul, (CoarseChar.prim r).pow_eq_one, one_pow,
        mul_one]
    rw [e w, e w', h]
  unfold binMoment
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro t _
  rw [hpow]

/-- `q = 2`、`v` 偶 ⇒ `binMoment` 的 `v` 支平凡。 -/
theorem binMoment_even_v (hq2 : q = 2) {S : Finset (Sq p q r)}
    {a b c v w : ℕ} (hv : Even v) :
    binMoment S a b c v w = binMoment S a b c 0 w := by
  obtain ⟨k, rfl⟩ := hv
  have hpow : (ZMod.stdAddChar (1 : ZMod q)) ^ (k + k) = 1 := by
    subst hq2
    rw [show k + k = 2 * k by ring, pow_mul,
      (CoarseChar.prim 2).pow_eq_one, one_pow]
  unfold binMoment
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro t _
  rw [hpow]
  simp

/-- **开关 bin 矩非零（`v = 0` 支）**：合并权重在 `V / Vᶜ`
两侧取 `k/p` 与 `(p-k)/p`，`p` 奇时不等，故
`binMoment S a b c 0 w = ±(2k-p)/p · ∑_{V} ζ_r^{wt} ≠ 0`
（`r ∤ w`）。纸稿 216 §2：「merged weights k/A and
(A−k)/A violate this」。 -/
theorem binMoment_switchCube_zero_ne_zero {S : Finset (Sq p q r)}
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r)
    (hq2 : q = 2) (hp : p.Prime) (hpq : p ≠ q) (hr : r.Prime)
    {U : Finset (Fin p)} {V : Finset (Fin r)}
    (hV : V.Nonempty) (hV' : V ≠ Finset.univ)
    (hcube : cube S a b c = switchSetQ a b c U V ∨
      cube S a b c = switchSetQ a b c Uᶜ Vᶜ)
    {w : ℕ} (hw : ¬ r ∣ w) :
    binMoment S a b c 0 w ≠ 0 := by
  classical
  have hpodd : ¬ Even p := by
    intro hev
    have : p = 2 := (Nat.Prime.even_iff hp).mp hev
    exact hpq (by rw [this, hq2])
  have hsum : ∀ (U' : Finset (Fin p)) (V' : Finset (Fin r)),
      ∑ x ∈ switchSetQ (q := q) a b c U' V',
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x =
        ((2 * (U'.card : ℤ) - p : ℤ) : ℂ) *
          ∑ t ∈ V', (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val := by
    intro U' V'
    have hdisj : Disjoint
        ((U' ×ˢ V').image fun ij =>
          mkTop (p := p) (q := q) (r := r) a b c ij.1.val 0 ij.2.val)
        ((U'ᶜ ×ˢ V'ᶜ).image fun ij =>
          mkTop (p := p) (q := q) (r := r) a b c ij.1.val 1 ij.2.val) := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨⟨i, t⟩, -, rfl⟩ := mem_image.mp hy
      obtain ⟨⟨i', t'⟩, -, hy'⟩ := mem_image.mp hy'
      have htop := congrArg topQ hy'
      rw [topQ_mkTop hb (by omega) a c i.val t.val,
        topQ_mkTop hb (by omega) a c i'.val t'.val] at htop
      omega
    have hinj : ∀ (j : ℕ) (hj : j < q) (U'' : Finset (Fin p))
        (V'' : Finset (Fin r)),
        Set.InjOn (fun ij : Fin p × Fin r =>
          mkTop (p := p) (q := q) (r := r) a b c ij.1.val j ij.2.val)
          (((U'' ×ˢ V'') : Finset (Fin p × Fin r)) :
            Set (Fin p × Fin r)) := by
      intro j hj U'' V'' ij _ ij' _ h
      have hP := congrArg topP h
      have hR := congrArg topR h
      rw [topP_mkTop ha ij.1.isLt b c j ij.2.val,
        topP_mkTop ha ij'.1.isLt b c j ij'.2.val] at hP
      rw [topR_mkTop hc ij.2.isLt a b ij.1.val j,
        topR_mkTop hc ij'.2.isLt a b ij'.1.val j] at hR
      exact Prod.ext (Fin.ext hP) (Fin.ext hR)
    have hsum_img : ∀ (j : ℕ) (hj : j < q) (U'' : Finset (Fin p))
        (V'' : Finset (Fin r)),
        (∑ x ∈ (U'' ×ˢ V'').image (fun ij =>
            mkTop (p := p) (q := q) (r := r) a b c ij.1.val j ij.2.val),
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x) =
        (U''.card : ℂ) *
          ∑ t ∈ V'', (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val := by
      intro j hj U'' V''
      rw [sum_image (hinj j hj U'' V''), Finset.sum_product]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      rw [sum_congr rfl (g := fun _ =>
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val)
        (fun i _ => by
          rw [topR_mkTop hc t.isLt a b i.val j])]
      rw [sum_const, nsmul_eq_mul]
    have hVc : ∑ t ∈ V'ᶜ, (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val =
        -∑ t ∈ V', (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val := by
      have h := sum_zeta_fin_eq_zero hr hw
      rw [← Finset.sum_add_sum_compl V'
        (fun t : Fin r => (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val)]
        at h
      linear_combination h
    have hcardUc : (U'ᶜ.card : ℂ) = p - U'.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      have hle : U'.card ≤ p := by
        have h := Finset.card_le_univ U'
        rwa [Fintype.card_fin] at h
      rw [Nat.cast_sub hle]
    unfold switchSetQ
    rw [sum_union hdisj, hsum_img 0 (by omega) U' V',
      hsum_img 1 (by omega) U'ᶜ V'ᶜ, hVc, hcardUc]
    push_cast
    ring
  rw [binMoment_eq_cube_sum hp.pos ha hb hc]
  have hterm : ∀ x : Sq p q r,
      (ZMod.stdAddChar (1 : ZMod q) ^ 0) ^ topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x =
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x := by
    intro x
    simp
  rw [sum_congr rfl (fun x _ => hterm x)]
  have hpC : (1 / p : ℂ) ≠ 0 :=
    one_div_ne_zero (by exact_mod_cast hp.ne_zero)
  apply mul_ne_zero hpC
  rcases hcube with hcube | hcube
  · rw [hcube, hsum U V]
    apply mul_ne_zero _ (sum_zeta_subset_ne_zero hr hV hV' hw)
    have hne : (2 * (U.card : ℤ) - p) ≠ 0 := by
      intro h0
      apply hpodd
      use U.card
      omega
    exact_mod_cast hne
  · rw [hcube, hsum Uᶜ Vᶜ]
    have hVc : ∑ t ∈ Vᶜ, (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val =
        -∑ t ∈ V, (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val := by
      have h := sum_zeta_fin_eq_zero hr hw
      rw [← Finset.sum_add_sum_compl V
        (fun t : Fin r => (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t.val)]
        at h
      linear_combination h
    rw [hVc]
    apply mul_ne_zero _ (neg_ne_zero.mpr
      (sum_zeta_subset_ne_zero hr hV hV' hw))
    have hne : (2 * (Uᶜ.card : ℤ) - p) ≠ 0 := by
      intro h0
      apply hpodd
      use Uᶜ.card
      omega
    exact_mod_cast hne

/-- totient 比：`φ(lcm(r², q²r)) = r·φ(q²r)`（`q ≠ r` 素数）。 -/
theorem totient_lcm_prime_sq_mul_sq {s t : ℕ} (hs : s.Prime)
    (ht : t.Prime) (hst : s ≠ t) :
    (Nat.lcm (s ^ 2) (t ^ 2 * s)).totient =
      s * (t ^ 2 * s).totient := by
  have hcop_sq : Nat.Coprime (s ^ 2) (t ^ 2) :=
    ((Nat.coprime_primes hs ht).mpr hst).pow 2 2
  have hcop : Nat.Coprime (t ^ 2) s :=
    ((Nat.coprime_primes ht hs).mpr (Ne.symm hst)).pow_left 2
  have hlcm : Nat.lcm (s ^ 2) (t ^ 2 * s) = t ^ 2 * s ^ 2 := by
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · use t ^ 2; ring
      · use s; ring
    · exact hcop_sq.symm.mul_dvd_of_dvd_of_dvd
        (dvd_trans (dvd_mul_right (t ^ 2) s) (Nat.dvd_lcm_right _ _))
        (Nat.dvd_lcm_left _ _)
  rw [hlcm, Nat.totient_mul hcop_sq.symm, Nat.totient_mul hcop,
    Nat.totient_prime_pow hs (by norm_num : 0 < 2),
    Nat.totient_prime hs]
  ring

/-- **相对 `C²` 分离（单轴版）**：折叠矩在 `C` 轴满阶频率
为零 ⇒ 每 `C` 低位 `c` 的系数
`∑_{b'} χ(k₁)^{b'} · binMoment a b' c k₁.val k₂.val = 0`。
216 §2 单位图比较的分离步：`B` 顶差只给 `χ(k₁) = ±1`
两方程，`C²` 满阶经相对基分离 bin。 -/
theorem sum_binMoment_eq_zero_of_foldMoment_eq_zero (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) {S : Finset (Sq p q r)} {a : ℕ}
    {k : Haddr q r} (hkr : k.2.val % r ≠ 0)
    (hz : foldMoment S a k = 0) {c : ℕ} (hc : c < r) :
    ∑ b' ∈ range q, ZMod.stdAddChar k.1 ^ b' *
      binMoment S a b' c k.1.val k.2.val = 0 := by
  classical
  set ω' : ℂ := ZMod.stdAddChar k.2 with hω'def
  have hω'prim : IsPrimitiveRoot ω' (r ^ 2) :=
    prim_stdAddChar_of_val_mod_ne hr hkr
  have hgroup : ∑ c' ∈ range r,
      (∑ b' ∈ range q, ZMod.stdAddChar k.1 ^ b' *
        binMoment S a b' c' k.1.val k.2.val) * ω' ^ c' = 0 := by
    have hterm : ∀ b' j c' t : ℕ,
        (foldWeight S a (((b' + q * j : ℕ) : ZMod (q ^ 2)),
          ((c' + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          charH k (((b' + q * j : ℕ) : ZMod (q ^ 2)),
            ((c' + r * t : ℕ) : ZMod (r ^ 2))) =
        ((foldWeight S a (((b' + q * j : ℕ) : ZMod (q ^ 2)),
          ((c' + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q) ^ k.1.val) ^ j *
          (ZMod.stdAddChar (1 : ZMod r) ^ k.2.val) ^ t) *
          (ZMod.stdAddChar k.1 ^ b' * ω' ^ c') := by
      intro b' j c' t
      have e1 : ZMod.stdAddChar (k.1 * ((b' + q * j : ℕ) :
            ZMod (q ^ 2))) =
          ZMod.stdAddChar k.1 ^ b' *
            (ZMod.stdAddChar (1 : ZMod q) ^ k.1.val) ^ j := by
        rw [stdAddChar_mul_natCast_pow, pow_add, pow_mul,
          stdAddChar_pow_prime]
      have e2 : ZMod.stdAddChar (k.2 * ((c' + r * t : ℕ) :
            ZMod (r ^ 2))) =
          ω' ^ c' *
            (ZMod.stdAddChar (1 : ZMod r) ^ k.2.val) ^ t := by
        rw [stdAddChar_mul_natCast_pow, pow_add, pow_mul,
          stdAddChar_pow_prime]
      unfold charH
      rw [e1, e2]
      ring
    have hexpand : foldMoment S a k =
        ∑ b' ∈ range q, ∑ j ∈ range q, ∑ c' ∈ range r,
          ∑ t ∈ range r,
          (foldWeight S a (((b' + q * j : ℕ) : ZMod (q ^ 2)),
            ((c' + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            charH k (((b' + q * j : ℕ) : ZMod (q ^ 2)),
              ((c' + r * t : ℕ) : ZMod (r ^ 2))) := by
      unfold foldMoment
      rw [Fintype.sum_prod_type, sum_zmod_sq]
      apply sum_congr rfl
      intro b' _
      apply sum_congr rfl
      intro j _
      exact sum_zmod_sq _
    rw [← hz, hexpand]
    -- 重排求和：b',j,c',t → c',b',j,t
    set F : ℕ → ℕ → ℕ → ℕ → ℂ := fun b' j c' t =>
      (foldWeight S a (((b' + q * j : ℕ) : ZMod (q ^ 2)),
        ((c' + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
        charH k (((b' + q * j : ℕ) : ZMod (q ^ 2)),
          ((c' + r * t : ℕ) : ZMod (r ^ 2))) with hFdef
    have hswap : (∑ b' ∈ range q, ∑ j ∈ range q, ∑ c' ∈ range r,
          ∑ t ∈ range r, F b' j c' t) =
        ∑ c' ∈ range r, ∑ b' ∈ range q, ∑ j ∈ range q,
          ∑ t ∈ range r, F b' j c' t := by
      rw [sum_congr rfl (fun b' _ => Finset.sum_comm
        (f := fun j c' => ∑ t ∈ range r, F b' j c' t))]
      exact Finset.sum_comm
    rw [hswap]
    apply sum_congr rfl
    intro c' _
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro b' _
    unfold binMoment
    rw [Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro t _
    simp only [hFdef]
    rw [hterm b' j c' t]
    ring
  haveI : NeZero (q ^ 2 * r) :=
    ⟨mul_ne_zero (pow_ne_zero 2 hq.ne_zero) hr.ne_zero⟩
  have hCmem : ∀ c' < r,
      (∑ b' ∈ range q, ZMod.stdAddChar k.1 ^ b' *
        binMoment S a b' c' k.1.val k.2.val) ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (q ^ 2 * r))} : Set ℂ) := by
    intro c' _
    apply sum_mem
    intro b' _
    apply mul_mem
    · exact pow_mem (CoarseChar.memField
        (dvd_mul_right (q ^ 2) r) k.1) b'
    · exact binMoment_mem_adjoin
        (⟨q * r, by ring⟩ : q ∣ q ^ 2 * r)
        (dvd_mul_left r (q ^ 2)) S a b' c' k.1.val k.2.val
  exact coeff_eq_zero_of_prime_sq_sum hr hω'prim
    (CoarseChar.prim (q ^ 2 * r))
    (totient_lcm_prime_sq_mul_sq hr hq (Ne.symm hqr)) _ hCmem
    hgroup hc

/-! ## 2. 正确一元片 cap 饱和 ⇒ 单位图 -/

/-- **正确一元片单位图（X 侧）**：`B` 低一元片质量 `qr`、
无纯 `C` 顶、bin `(b₀,c₀)` 有单位 ⇒ 每 `B` 顶 `j` 在该 bin
有单位（cap 饱和 + 分数配对 `G ≡ 0`）。纸稿 215 §5：
「a true B-unit graph at some low pair exists」。 -/
theorem unitGraph_of_lowQ_unary (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {S : Finset (Sq p q r)} {u b₀ c₀ j₀ t₀ : ℕ}
    (hu : u < p) (hb₀ : b₀ < q) (hc₀ : c₀ < r) (hj₀ : j₀ < q)
    (ht₀ : t₀ < r) (hnot : ¬ PureTopR S)
    (hunary : SliceLowQUnary S u b₀)
    (hmass : ∑ h : Haddr q r, foldWeight S u h = (q : ℚ) * r)
    (hLU : LineUnionPQ (cube S u b₀ c₀))
    (hunit : foldWeight S u (((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)),
      ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2))) = 1) :
    ∀ j < q, ∃ t < r, foldWeight S u (((b₀ + q * j : ℕ) :
      ZMod (q ^ 2)), ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  obtain ⟨G, hG⟩ := exists_fracPQ hp hq hr hu hb₀ hc₀ hLU
  have hcap : ∀ j < q, ∑ t ∈ range r,
      foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 :=
    fun j hj => capR_eq_one_of_lowQ_unary hp hq hr hnot hb₀ hunary
      hmass hj hc₀
  have hG0 : ∀ t < r, G t = 0 := by
    intro t ht
    have h := hG j₀ hj₀ t ht
    by_cases hteq : t = t₀
    · subst hteq
      rw [hunit, unitInd_eq_one_of_foldWeight_eq_one hunit] at h
      linarith
    · have hw0 : foldWeight S u (((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
        have hle : (1 : ℚ) +
            foldWeight S u (((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)),
              ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) ≤ 1 := by
          calc (1 : ℚ) + foldWeight S u
                (((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)),
                  ((c₀ + r * t : ℕ) : ZMod (r ^ 2)))
              = ∑ t' ∈ ({t₀, t} : Finset ℕ),
                  foldWeight S u (((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)),
                    ((c₀ + r * t' : ℕ) : ZMod (r ^ 2))) := by
                rw [Finset.sum_pair (Ne.symm hteq), hunit]
            _ ≤ ∑ t' ∈ range r,
                  foldWeight S u (((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)),
                    ((c₀ + r * t' : ℕ) : ZMod (r ^ 2))) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun t' ht' => by
                    simp only [mem_insert, mem_singleton] at ht'
                    rcases ht' with rfl | rfl
                    · exact mem_range.mpr ht₀
                    · exact mem_range.mpr ht)
                  (fun t' _ _ => foldWeight_nonneg S u _)
            _ = 1 := hcap j₀ hj₀
        have hnn := foldWeight_nonneg S u
          (((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2)))
        linarith
      have hui : unitInd S u (((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
        unfold unitInd
        rw [if_neg (by rw [hw0]; norm_num)]
      rw [hw0, hui] at h
      linarith
  intro j hj
  have hsum : ∑ t ∈ range r,
      unitInd S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
    rw [← hcap j hj]
    apply sum_congr rfl
    intro t ht
    rw [hG j hj t (mem_range.mp ht), hG0 t (mem_range.mp ht),
      add_zero]
  by_contra hcon
  push Not at hcon
  have hall : ∀ t ∈ range r,
      unitInd S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
    intro t ht
    rcases unitInd_eq_zero_or_one S u
      (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) with h | h
    · exact h
    · exact absurd (foldWeight_eq_one_of_unitInd_eq_one h)
        (hcon t (mem_range.mp ht))
  rw [sum_congr rfl hall, Finset.sum_const_zero] at hsum
  norm_num at hsum

/-- **正确一元片单位图（Y 侧镜像）**：`C` 低一元片 ⇒ 每
`C` 顶 `t` 在单位 bin 有单位。 -/
theorem unitGraph_of_lowR_unary (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {S : Finset (Sq p q r)} {u b₀ c₀ j₀ t₀ : ℕ}
    (hu : u < p) (hb₀ : b₀ < q) (hc₀ : c₀ < r) (hj₀ : j₀ < q)
    (ht₀ : t₀ < r) (hnot : ¬ PureTopQ S)
    (hunary : SliceLowRUnary S u c₀)
    (hmass : ∑ h : Haddr q r, foldWeight S u h = (q : ℚ) * r)
    (hLU : LineUnionPR (cube S u b₀ c₀))
    (hunit : foldWeight S u (((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)),
      ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2))) = 1) :
    ∀ t < r, ∃ j < q, foldWeight S u (((b₀ + q * j : ℕ) :
      ZMod (q ^ 2)), ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  obtain ⟨F, hF⟩ := exists_fracPR hp hq hr hu hb₀ hc₀ hLU
  have hcap : ∀ t < r, ∑ j ∈ range q,
      foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 :=
    fun t ht => capQ_eq_one_of_lowR_unary hp hq hr hnot hc₀ hunary
      hmass hb₀ ht
  have hF0 : ∀ j < q, F j = 0 := by
    intro j hj
    have h := hF j hj t₀ ht₀
    by_cases hjeq : j = j₀
    · subst hjeq
      rw [hunit, unitInd_eq_one_of_foldWeight_eq_one hunit] at h
      linarith
    · have hw0 : foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2))) = 0 := by
        have hle : (1 : ℚ) +
            foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
              ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2))) ≤ 1 := by
          calc (1 : ℚ) + foldWeight S u
                (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                  ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2)))
              = ∑ j' ∈ ({j₀, j} : Finset ℕ),
                  foldWeight S u (((b₀ + q * j' : ℕ) : ZMod (q ^ 2)),
                    ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2))) := by
                rw [Finset.sum_pair (Ne.symm hjeq), hunit]
            _ ≤ ∑ j' ∈ range q,
                  foldWeight S u (((b₀ + q * j' : ℕ) : ZMod (q ^ 2)),
                    ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2))) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun j' hj' => by
                    simp only [mem_insert, mem_singleton] at hj'
                    rcases hj' with rfl | rfl
                    · exact mem_range.mpr hj₀
                    · exact mem_range.mpr hj)
                  (fun j' _ _ => foldWeight_nonneg S u _)
            _ = 1 := hcap t₀ ht₀
        have hnn := foldWeight_nonneg S u
          (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2)))
        linarith
      have hui : unitInd S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2))) = 0 := by
        unfold unitInd
        rw [if_neg (by rw [hw0]; norm_num)]
      rw [hw0, hui] at h
      linarith
  intro t ht
  have hsum : ∑ j ∈ range q,
      unitInd S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
    rw [← hcap t ht]
    apply sum_congr rfl
    intro j hj
    rw [hF j (mem_range.mp hj) t ht, hF0 j (mem_range.mp hj),
      add_zero]
  by_contra hcon
  push Not at hcon
  have hall : ∀ j ∈ range q,
      unitInd S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
    intro j hj
    rcases unitInd_eq_zero_or_one S u
      (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) with h | h
    · exact h
    · exact absurd (foldWeight_eq_one_of_unitInd_eq_one h)
        (hcon j (mem_range.mp hj))
  rw [sum_congr rfl hall, Finset.sum_const_zero] at hsum
  norm_num at hsum

/-! ## 3. 216 §2 开关 no-cross 核本体 -/

/-- 差的低位模公式：`(v-u).val % r` 只依赖低位。 -/
theorem sub_val_mod_eq {r : ℕ} [NeZero r] (v u : ZMod (r ^ 2)) :
    (v - u).val % r = (v.val % r + r - u.val % r) % r := by
  have hr : 0 < r := NeZero.pos r
  have h := ZMod.val_add (v - u) u
  rw [sub_add_cancel] at h
  have hmod : v.val % r = ((v - u).val + u.val) % r := by
    conv_lhs => rw [h]
    exact Nat.mod_mod_of_dvd _ (by use r; ring)
  have h1 : (v - u).val % r < r := Nat.mod_lt _ hr
  have h2 : v.val % r < r := Nat.mod_lt _ hr
  have h3 : u.val % r < r := Nat.mod_lt _ hr
  rw [Nat.add_mod] at hmod
  by_cases h5 : (v - u).val % r + u.val % r < r
  · rw [Nat.mod_eq_of_lt h5] at hmod
    rw [show v.val % r + r - u.val % r = (v - u).val % r + r by
      omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
  · have h6 : (v - u).val % r + u.val % r - r < r := by omega
    rw [show ((v - u).val % r + u.val % r) % r =
        ((v - u).val % r + u.val % r - r) % r from
        Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt h6] at hmod
    rw [show v.val % r + r - u.val % r = (v - u).val % r by omega,
      Nat.mod_eq_of_lt h1]

/-- **`SwitchNoCrossCore216` 无条件闭合**（216 §2 本体）：
no-cross 单位锚 + 无交叉锚 ⇒ 开关不可能。`d = 1`、
单位数偶性、第二单位三分（错误一元 cap 排除 / 正确一元
饱和单位图 / 同角单位图）、异 `C` 低位真点比较经相对
`C²` 分离给 `binMoment X a b c 0 w = 0`，与开关矩非零
矛盾。 -/
theorem switchNoCrossCore216_proved : SwitchNoCrossCore216 := by
  classical
  intro p q r _ _ _ hp hq hr hpq hpr hqr hq2 X Y hs _hfmX _hfmY
    hfpX _hfpY hPX hPY hRX _hnQX hQY hnRY hncY hncrossY
    a ha b hb c hc U V hV hV' hcube
  exfalso
  subst hq2
  have hr2 : 2 < r := by
    have h1 := hr.two_le
    omega
  have hpodd : ¬ Even p := by
    intro hev
    have : p = 2 := (Nat.Prime.even_iff hp).mp hev
    exact hpq this
  obtain ⟨y₀, hy₀, hline₀, hcross₀⟩ := hncY
  set s₀ := lowP y₀ with hs₀def
  set b₀ := lowQ y₀ with hb₀def
  set c₀ := lowR y₀ with hc₀def
  have hs₀ : s₀ < p := lowP_lt hp.pos y₀
  have hb₀ : b₀ < 2 := lowQ_lt (by norm_num) y₀
  have hc₀ : c₀ < r := lowR_lt hr.pos y₀
  -- N = p²·2·r·d，no-cross 片界逼 d = 1
  have hdvd : p ^ 2 * 2 * r ∣ X.card := by
    have h1 := sq_dvd_card_of_common_pureTopP hp (by norm_num) hr
      hpq hpr hs hPX hPY
    have h2 : 2 ∣ X.card := by
      have h := dvd_card_of_pureTopQ (by norm_num) hs.symm hQY
      rwa [← hs.card_eq] at h
    have h3 : r ∣ X.card := dvd_card_of_pureTopR hr hs hRX
    have hcop1 : Nat.Coprime (p ^ 2) 2 :=
      ((Nat.coprime_primes hp (by norm_num)).mpr hpq).pow_left 2
    have h12 := hcop1.mul_dvd_of_dvd_of_dvd h1 h2
    have hcop2 : Nat.Coprime (p ^ 2 * 2) r :=
      Nat.Coprime.mul_left
        (((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)).pow_right 2).symm
        ((Nat.coprime_primes (by norm_num) hr).mpr hqr)
    exact hcop2.mul_dvd_of_dvd_of_dvd h12 h3
  obtain ⟨d, hd⟩ := hdvd
  have hsliceY := slice_card_le_of_noCrossR hp.pos (by norm_num)
    hr.pos hnRY (x₀ := y₀) hcross₀
  have hYcard : p * (Y.filter fun y => lowP y = s₀).card = Y.card :=
    slice_card_mul_eq hp hs.symm hPX hs₀
  have hd1 : d = 1 := by
    have hle : p * (Y.filter fun y => lowP y = s₀).card ≤
        p * (p * (2 ^ 2 + 2 * r)) :=
      Nat.mul_le_mul_left p hsliceY
    rw [hYcard, ← hs.card_eq, hd] at hle
    have hle2 : 2 * r * d ≤ 4 + 2 * r := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos 2)
      have h := hle
      ring_nf at h ⊢
      omega
    have hdpos : 0 < d := by
      by_contra h0
      push Not at h0
      interval_cases d
      simp at hd
      obtain ⟨x, hx, -⟩ := hPX
      rw [hd] at hx
      exact absurd hx (by simp)
    nlinarith [hle2, hr2, hdpos]
  have hcardX : X.card = p ^ 2 * 2 * r := by
    rw [hd, hd1]
    ring
  have hcardY : Y.card = p ^ 2 * 2 * r := by
    rw [← hs.card_eq, hcardX]
  have hmassY : ∑ h : Haddr 2 r, foldWeight Y s₀ h = (2 : ℚ) * r :=
    slice_mass_eq_of_card hp hs.symm hPX hcardY hs₀
  have hLUy : ∀ a' < p, ∀ b' < 2, ∀ c' < r,
      LineUnionPQ (cube Y a' b' c') :=
    lineUnionPQ_cube_Y_of_switch_context hp (by norm_num) hr hpq hpr
      hqr rfl hs hfpX hnRY
  -- 锚片单位数偶且 ≥ 2
  have hUeven : Even (unitAddr Y s₀).card := by
    obtain ⟨k, hk⟩ := exists_foldCount_eq_of_lineUnionPQ hp.pos
      (by norm_num) hr.pos hs₀
      (fun b' hb' c' hc' => hLUy s₀ hs₀ b' hb' c' hc')
    rw [sum_foldCount_eq_of_mass hp.pos hmassY] at hk
    have hev : Even (p * (unitAddr Y s₀).card) := by
      use p * r - k
      have h := hk
      ring_nf at h ⊢
      omega
    rcases Nat.even_mul.mp hev with h | h
    · exact absurd h hpodd
    · exact h
  have hy₀unit : y₀.2 ∈ unitAddr Y s₀ :=
    mem_unitAddr.mpr ((foldWeight_eq_one_iff_line hp.pos hy₀).mpr
      hline₀)
  have hUge : 2 ≤ (unitAddr Y s₀).card := by
    have h1 : 1 ≤ (unitAddr Y s₀).card :=
      card_pos.mpr ⟨y₀.2, hy₀unit⟩
    obtain ⟨m, hm⟩ := hUeven
    omega
  obtain ⟨h₁, hh₁mem, hh₁ne⟩ :
      ∃ h ∈ unitAddr Y s₀, h ≠ y₀.2 := by
    by_contra hcon
    push Not at hcon
    have hsub : unitAddr Y s₀ ⊆ {y₀.2} := by
      intro h hh
      simp only [mem_singleton]
      exact hcon h hh
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  obtain ⟨y₁, hy₁, hy₁low, hy₁addr, hline₁⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos (mem_unitAddr.mp hh₁mem)
  have hcross₁ : ∀ y' ∈ Y, lowP y' = s₀ →
      lowQ y' = lowQ y₁ ∨ lowR y' = lowR y₁ := by
    intro y' hy' hlow
    by_contra hcon
    push Not at hcon
    exact hncrossY ⟨y₁, hy₁, y', hy', hline₁,
      by rw [hlow, hy₁low], hcon.1, hcon.2⟩
  have hnotWrong : ¬ SliceLowRUnary Y s₀ c₀ :=
    not_lowR_unary_of_mass hp.pos (by norm_num) hr.pos hnRY hc₀
      hmassY hr2
  have hy₀w : foldWeight Y s₀
      (((b₀ + 2 * topQ y₀ : ℕ) : ZMod (2 ^ 2)),
        ((c₀ + r * topR y₀ : ℕ) : ZMod (r ^ 2))) = 1 := by
    have h := (foldWeight_eq_one_iff_line hp.pos hy₀).mpr hline₀
    have haddr : y₀.2 = (((b₀ + 2 * topQ y₀ : ℕ) : ZMod (2 ^ 2)),
        ((c₀ + r * topR y₀ : ℕ) : ZMod (r ^ 2))) :=
      Prod.ext (coordQ_eq_cast y₀) (coordR_eq_cast y₀)
    rwa [haddr] at h
  -- 单位图：固定低位对 (b₀,c₀)，覆盖两 B 顶
  have hgraph : ∀ j < 2, ∃ t < r, foldWeight Y s₀
      (((b₀ + 2 * j : ℕ) : ZMod (2 ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
    by_cases hQ₁ : lowQ y₁ = b₀
    · by_cases hR₁ : lowR y₁ = c₀
      · by_cases htop : topQ y₁ = topQ y₀
        · -- 同角同顶：cap 矛盾
          exfalso
          have htopR : topR y₁ ≠ topR y₀ := by
            intro htr
            apply hh₁ne
            rw [← hy₁addr]
            apply Prod.ext
            · rw [coordQ_eq_cast y₁, coordQ_eq_cast y₀, hQ₁, htop]
            · rw [coordR_eq_cast y₁, coordR_eq_cast y₀, hR₁, htr]
          have hy₁w : foldWeight Y s₀
              (((b₀ + 2 * topQ y₀ : ℕ) : ZMod (2 ^ 2)),
                ((c₀ + r * topR y₁ : ℕ) : ZMod (r ^ 2))) = 1 := by
            have h := mem_unitAddr.mp hh₁mem
            have haddr : h₁ = (((b₀ + 2 * topQ y₀ : ℕ) :
                ZMod (2 ^ 2)),
                ((c₀ + r * topR y₁ : ℕ) : ZMod (r ^ 2))) := by
              rw [← hy₁addr]
              apply Prod.ext
              · rw [coordQ_eq_cast y₁, hQ₁, htop]
              · rw [coordR_eq_cast y₁, hR₁]
            rwa [haddr] at h
          have hcap := foldWeight_capR hp.pos hr.pos hnRY s₀
            (((b₀ + 2 * topQ y₀ : ℕ) : ZMod (2 ^ 2))) hc₀
          have hle : (1 : ℚ) + 1 ≤ ∑ t ∈ range r,
              foldWeight Y s₀ (((b₀ + 2 * topQ y₀ : ℕ) :
                ZMod (2 ^ 2)), ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
            calc (1 : ℚ) + 1
                = ∑ t ∈ ({topR y₀, topR y₁} : Finset ℕ),
                    foldWeight Y s₀ (((b₀ + 2 * topQ y₀ : ℕ) :
                      ZMod (2 ^ 2)),
                      ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
                  rw [Finset.sum_pair (Ne.symm htopR), hy₀w, hy₁w]
              _ ≤ ∑ t ∈ range r,
                    foldWeight Y s₀ (((b₀ + 2 * topQ y₀ : ℕ) :
                      ZMod (2 ^ 2)),
                      ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun t ht => by
                      simp only [mem_insert, mem_singleton] at ht
                      rcases ht with rfl | rfl
                      · exact mem_range.mpr (topR_lt hr.pos y₀)
                      · exact mem_range.mpr (topR_lt hr.pos y₁))
                    (fun t _ _ => foldWeight_nonneg Y s₀ _)
          linarith
        · -- 两顶覆盖
          intro j hj
          by_cases hj0 : j = topQ y₀
          · exact ⟨topR y₀, topR_lt hr.pos y₀, by rwa [hj0]⟩
          · have hj1 : j = topQ y₁ := by
              have h1 := topQ_lt (by norm_num : 0 < 2) y₀
              have h2 := topQ_lt (by norm_num : 0 < 2) y₁
              omega
            refine ⟨topR y₁, topR_lt hr.pos y₁, ?_⟩
            have h := mem_unitAddr.mp hh₁mem
            have haddr : h₁ = (((b₀ + 2 * j : ℕ) : ZMod (2 ^ 2)),
                ((c₀ + r * topR y₁ : ℕ) : ZMod (r ^ 2))) := by
              rw [← hy₁addr]
              apply Prod.ext
              · rw [coordQ_eq_cast y₁, hQ₁, hj1]
              · rw [coordR_eq_cast y₁, hR₁]
            rwa [haddr] at h
      · -- 正确一元 ⇒ 饱和单位图
        have hunary : SliceLowQUnary Y s₀ b₀ := by
          intro y' hy' hlow
          rcases hcross₀ y' hy' hlow with h | h
          · exact h
          · rcases hcross₁ y' hy' hlow with h' | h'
            · rwa [hQ₁] at h'
            · exfalso
              exact hR₁ (by rw [← h', h])
        exact unitGraph_of_lowQ_unary hp.pos (by norm_num) hr.pos
          hs₀ hb₀ hc₀ (topQ_lt (by norm_num) y₀)
          (topR_lt hr.pos y₀) hnRY hunary hmassY
          (hLUy s₀ hs₀ b₀ hb₀ c₀ hc₀) hy₀w
    · -- 错误一元，cap 排除
      exfalso
      apply hnotWrong
      have hR₁ : lowR y₁ = c₀ := by
        rcases hcross₀ y₁ hy₁ hy₁low with h | h
        · exact absurd h hQ₁
        · exact h
      intro y' hy' hlow
      rcases hcross₀ y' hy' hlow with h | h
      · rcases hcross₁ y' hy' hlow with h' | h'
        · exfalso
          exact hQ₁ (by rw [← h', h])
        · rw [h', hR₁]
      · exact h
  -- 异 C 低位真点
  obtain ⟨y', hy', hy'low, hy'Q, hy'R⟩ :
      ∃ y' ∈ Y, lowP y' = s₀ ∧ lowQ y' = b₀ ∧ lowR y' ≠ c₀ := by
    by_contra hcon
    push Not at hcon
    apply hnotWrong
    intro y'' hy'' hlow
    rcases hcross₀ y'' hy'' hlow with h | h
    · exact hcon y'' hy'' hlow h
    · exact h
  -- 单位图真点
  have hunitPt : ∀ j < 2, ∃ u ∈ Y, (∀ i < p, shiftTopP u i ∈ Y) ∧
      lowP u = s₀ ∧ lowQ u = b₀ ∧ lowR u = c₀ ∧ topQ u = j := by
    intro j hj
    obtain ⟨t, ht, hw⟩ := hgraph j hj
    obtain ⟨u, hu, hulow, huaddr, hline⟩ :=
      exists_mem_of_foldWeight_eq_one hp.pos hw
    have huQcoord : u.2.1 = ((b₀ + 2 * j : ℕ) : ZMod (2 ^ 2)) :=
      congrArg Prod.fst huaddr
    have huRcoord : u.2.2 = ((c₀ + r * t : ℕ) : ZMod (r ^ 2)) :=
      congrArg Prod.snd huaddr
    refine ⟨u, hu, hline, hulow, ?_, ?_, ?_⟩
    · show u.2.1.val % 2 = b₀
      rw [huQcoord, val_mkCoord hb₀ hj, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hb₀]
    · show u.2.2.val % r = c₀
      rw [huRcoord, val_mkCoord hc₀ ht, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hc₀]
    · show u.2.1.val / 2 = j
      rw [huQcoord, val_mkCoord hb₀ hj,
        Nat.add_mul_div_left _ _ (by norm_num : 0 < 2),
        Nat.div_eq_of_lt hb₀, zero_add]
  obtain ⟨u₀, hu₀, hlineu₀, hu₀low, hu₀Q, hu₀R, hu₀top⟩ :=
    hunitPt (topQ y') (topQ_lt (by norm_num) y')
  obtain ⟨u₁, hu₁, hlineu₁, hu₁low, hu₁Q, hu₁R, hu₁top⟩ :=
    hunitPt (1 - topQ y') (by
      have h := topQ_lt (by norm_num : 0 < 2) y'
      omega)
  -- 两比较方程
  have heq : ∀ u ∈ Y, (∀ i < p, shiftTopP u i ∈ Y) →
      lowP u = s₀ → lowR u = c₀ →
      ∑ b' ∈ range 2, ZMod.stdAddChar (y'.2 - u.2).1 ^ b' *
        binMoment X a b' c (y'.2 - u.2).1.val
          (y'.2 - u.2).2.val = 0 := by
    intro u hu hline hulow huR
    apply sum_binMoment_eq_zero_of_foldMoment_eq_zero (by norm_num)
      hr hqr _ _ hc
    · apply sub_val_mod_ne_zero
      show u.2.2.val % r ≠ y'.2.2.val % r
      show lowR u ≠ lowR y'
      rw [huR]
      exact Ne.symm hy'R
    · exact foldMoment_eq_zero_of_unit_anchor hp (by norm_num) hr
        hpq hpr hs.symm hy' (by rw [hy'low, hulow]) hline
        (fun h => hy'R (by
          have h2 := congrArg (fun z : Haddr 2 r => z.2.val % r) h
          show lowR y' = c₀
          rw [← huR]
          exact h2)) ha
  have e₀ := heq u₀ hu₀ hlineu₀ hu₀low hu₀R
  have e₁ := heq u₁ hu₁ hlineu₁ hu₁low hu₁R
  -- 化简方程：χ = ±1，v 偶，w 同余
  set w := (y'.2 - u₀.2).2.val with hwdef
  have hw : ¬ r ∣ w := by
    intro hdvd
    have hmod : w % r = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hwdef] at hmod
    change (y'.2.2 - u₀.2.2).val % r = 0 at hmod
    rw [sub_val_mod_eq] at hmod
    have h1 : y'.2.2.val % r = lowR y' := rfl
    have h2 : u₀.2.2.val % r = c₀ := hu₀R
    rw [h1, h2] at hmod
    have h3 := lowR_lt hr.pos y'
    have hne := hy'R
    rcases lt_trichotomy (lowR y') c₀ with hlt | heq | hgt
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · exact hne heq
    · rw [show lowR y' + r - c₀ = (lowR y' - c₀) + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  have hχ₀ : (y'.2 - u₀.2).1 = 0 := by
    show y'.2.1 - u₀.2.1 = 0
    rw [coordQ_eq_cast y', coordQ_eq_cast u₀, hy'Q, hu₀Q, hu₀top,
      sub_self]
  have hχ₁ : (y'.2 - u₁.2).1 = ((2 : ℕ) : ZMod (2 ^ 2)) := by
    show y'.2.1 - u₁.2.1 = ((2 : ℕ) : ZMod (2 ^ 2))
    rw [coordQ_eq_cast y', coordQ_eq_cast u₁, hy'Q, hu₁Q, hu₁top]
    have hj' := topQ_lt (by norm_num : 0 < 2) y'
    interval_cases htop' : topQ y' <;> interval_cases hb₀' : b₀ <;>
      decide
  have hstd2 : ZMod.stdAddChar ((2 : ℕ) : ZMod (2 ^ 2)) = -1 := by
    rw [stdAddChar_natCast_pow, zeta_sq_pow]
    have hprim := CoarseChar.prim 2
    have hsq : (ZMod.stdAddChar (1 : ZMod 2)) ^ 2 = 1 :=
      hprim.pow_eq_one
    have hne : ZMod.stdAddChar (1 : ZMod 2) ≠ 1 :=
      hprim.ne_one (by norm_num)
    have hfact : (ZMod.stdAddChar (1 : ZMod 2) - 1) *
        (ZMod.stdAddChar (1 : ZMod 2) + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfact with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact eq_neg_of_add_eq_zero_left h
  have hw₁ : (y'.2 - u₁.2).2.val ≡ w [MOD r] := by
    show (y'.2.2 - u₁.2.2).val % r = (y'.2.2 - u₀.2.2).val % r
    rw [sub_val_mod_eq, sub_val_mod_eq]
    have h1 : u₁.2.2.val % r = c₀ := hu₁R
    have h2 : u₀.2.2.val % r = c₀ := hu₀R
    rw [h1, h2]
  have hv₁ : Even ((2 : ℕ) : ZMod (2 ^ 2)).val := by
    decide
  -- 两方程化为 B₀ + B₁ = 0 与 B₀ - B₁ = 0
  have hB : ∀ b' < 2, binMoment X a b' c 0 w = 0 := by
    intro b' hb'
    have hsum2 : ∀ (χ : ℂ) (v w' : ℕ),
        (∑ b'' ∈ range 2, χ ^ b'' * binMoment X a b'' c v w') =
          binMoment X a 0 c v w' + χ * binMoment X a 1 c v w' := by
      intro χ v w'
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp
    rw [hsum2] at e₀ e₁
    rw [hχ₀] at e₀
    simp only [AddChar.map_zero_eq_one, one_pow, one_mul,
      ZMod.val_zero] at e₀
    rw [hχ₁, hstd2] at e₁
    simp only [binMoment_even_v rfl hv₁, binMoment_congr_w hw₁] at e₁
    interval_cases b'
    · linear_combination (e₀ + e₁) / 2
    · linear_combination (e₀ - e₁) / 2
  exact binMoment_switchCube_zero_ne_zero ha hb hc rfl hp hpq hr
    hV hV' hcube hw (hB b hb)

/-! ## 4. 216 §2 开关周期核缩到无 `P` 线核 -/

/-- **最小卡点（216 §2 周期支剩余，未证）**：开关型 +
`PeriodQ Y` + `Y` 无字面 `A` 线 ⇒ 合并权重周期。纸稿
scope check 的整顶二元周期出口（216 §3 小包）：此支
`Y` 无单位锚，开关排除须走二元周期折叠 + 小包，
不在 §2 单位图论证范围内。 -/
def SwitchPeriodNoLineCore216 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → q = 2 →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      PureTopP X → PureTopP Y → PureTopR X → ¬ PureTopQ X →
      PureTopQ Y → ¬ PureTopR Y → PeriodQ Y →
      (¬ ∃ y ∈ Y, ∀ i < p, shiftTopP y i ∈ Y) →
      ∀ a < p, ∀ b < q, ∀ c < r, ∀ U : Finset (Fin p),
        ∀ V : Finset (Fin r), V.Nonempty → V ≠ Finset.univ →
        (cube X a b c = switchSetQ a b c U V ∨
          cube X a b c = switchSetQ a b c Uᶜ Vᶜ) →
        ∀ j < q, ∀ t < r, ∀ t' < r,
          foldWeight X a (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) =
          foldWeight X a (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t' : ℕ) : ZMod (r ^ 2)))

/-- **缩减蕴含（216 周期支）**：无 `P` 线核
⇒ `SwitchPeriodCore216`。`Y` 有 `P` 线时或交叉锚
（7A 关闭）或 no-cross（本批本体关闭）。 -/
theorem switchPeriodCore216_of_noLineCore
    (hcore : SwitchPeriodNoLineCore216) : SwitchPeriodCore216 := by
  classical
  intro p q r _ _ _ hp hq hr hpq hpr hqr hq2 X Y hs hfmX hfmY
    hfpX hfpY hPX hPY hRX hnQX hQY hnRY hperY
    a ha b hb c hc U V hV hV' hcube
  by_cases hline : ∃ y ∈ Y, ∀ i < p, shiftTopP y i ∈ Y
  · obtain ⟨y₀, hy₀, hline₀⟩ := hline
    by_cases hcross : CrossAnchor Y
    · exact switchMergedPeriodic_of_crossAnchorY hp hq hr hpq hpr
        hqr hq2 hs hcross ha hb hc hV hV' hcube
    · have hncY : NoCrossAnchor Y := by
        refine ⟨y₀, hy₀, hline₀, fun y' hy' hlow => ?_⟩
        by_contra hcon
        push Not at hcon
        exact hcross ⟨y₀, hy₀, y', hy', hline₀, hlow, hcon.1,
          hcon.2⟩
      exact switchNoCrossCore216_proved hp hq hr hpq hpr hqr hq2 hs
        hfmX hfmY hfpX hfpY hPX hPY hRX hnQX hQY hnRY hncY hcross
        a ha b hb c hc U V hV hV' hcube
  · exact hcore hp hq hr hpq hpr hqr hq2 hs hfmX hfmY hfpX hfpY
      hPX hPY hRX hnQX hQY hnRY hperY hline a ha b hb c hc U V
      hV hV' hcube

/-- **216 开关核心只剩无 `P` 线周期核**：
`SwitchPeriodNoLineCore216 ⇒ SwitchCore216`。 -/
theorem switchCore216_of_noLineCore
    (hcore : SwitchPeriodNoLineCore216) : SwitchCore216 :=
  switchCore216_of_cores (switchPeriodCore216_of_noLineCore hcore)
    switchNoCrossCore216_proved

/-! ## 5. 215 §5 单位承载片三分 -/

/-- 同 bin 同 `B` 顶两单位地址必相等（cap `∑_t ≤ 1`）。 -/
theorem eq_of_unitAddr_same_bin_topQ (hp : 0 < p) (hr : 0 < r)
    {S : Finset (Sq p q r)} (hnot : ¬ PureTopR S)
    {u b₀ c₀ j : ℕ} (hb₀ : b₀ < q) (hc₀ : c₀ < r) (hj : j < q)
    {h h' : Haddr q r} (hh : foldWeight S u h = 1)
    (hh' : foldWeight S u h' = 1)
    (h1 : h.1 = ((b₀ + q * j : ℕ) : ZMod (q ^ 2)))
    (h1' : h'.1 = ((b₀ + q * j : ℕ) : ZMod (q ^ 2)))
    (h2 : h.2.val % r = c₀) (h2' : h'.2.val % r = c₀) :
    h = h' := by
  classical
  have hcoord : ∀ γ : ZMod (r ^ 2), γ.val % r = c₀ →
      γ = ((c₀ + r * (γ.val / r) : ℕ) : ZMod (r ^ 2)) := by
    intro γ hγ
    conv_lhs => rw [← ZMod.natCast_zmod_val γ]
    rw [← hγ, Nat.mod_add_div]
  have ht : h.2.val / r < r := by
    rw [Nat.div_lt_iff_lt_mul hr]
    have := ZMod.val_lt h.2
    nlinarith [this]
  have ht' : h'.2.val / r < r := by
    rw [Nat.div_lt_iff_lt_mul hr]
    have := ZMod.val_lt h'.2
    nlinarith [this]
  by_cases hteq : h.2.val / r = h'.2.val / r
  · apply Prod.ext
    · rw [h1, h1']
    · rw [hcoord h.2 h2, hcoord h'.2 h2', hteq]
  · exfalso
    have hw : foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * (h.2.val / r) : ℕ) : ZMod (r ^ 2))) = 1 := by
      have : h = (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * (h.2.val / r) : ℕ) : ZMod (r ^ 2))) :=
        Prod.ext h1 (hcoord h.2 h2)
      rwa [this] at hh
    have hw' : foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * (h'.2.val / r) : ℕ) : ZMod (r ^ 2))) = 1 := by
      have : h' = (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * (h'.2.val / r) : ℕ) : ZMod (r ^ 2))) :=
        Prod.ext h1' (hcoord h'.2 h2')
      rwa [this] at hh'
    have hcap := foldWeight_capR hp hr hnot u
      (((b₀ + q * j : ℕ) : ZMod (q ^ 2))) hc₀
    have hle : (1 : ℚ) + 1 ≤ ∑ t ∈ range r,
        foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
      calc (1 : ℚ) + 1
          = ∑ t ∈ ({h.2.val / r, h'.2.val / r} : Finset ℕ),
              foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
            rw [Finset.sum_pair hteq, hw, hw']
        _ ≤ ∑ t ∈ range r,
              foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun t ht' => by
                simp only [mem_insert, mem_singleton] at ht'
                rcases ht' with rfl | rfl
                · exact mem_range.mpr ht
                · exact mem_range.mpr ht')
              (fun t _ _ => foldWeight_nonneg S u _)
    linarith

/-- 同 bin 同 `C` 顶两单位地址必相等（镜像）。 -/
theorem eq_of_unitAddr_same_bin_topR (hp : 0 < p) (hq : 0 < q)
    {S : Finset (Sq p q r)} (hnot : ¬ PureTopQ S)
    {u b₀ c₀ t : ℕ} (hb₀ : b₀ < q) (hc₀ : c₀ < r) (ht : t < r)
    {h h' : Haddr q r} (hh : foldWeight S u h = 1)
    (hh' : foldWeight S u h' = 1)
    (h2 : h.2 = ((c₀ + r * t : ℕ) : ZMod (r ^ 2)))
    (h2' : h'.2 = ((c₀ + r * t : ℕ) : ZMod (r ^ 2)))
    (h1 : h.1.val % q = b₀) (h1' : h'.1.val % q = b₀) :
    h = h' := by
  classical
  have hcoord : ∀ β : ZMod (q ^ 2), β.val % q = b₀ →
      β = ((b₀ + q * (β.val / q) : ℕ) : ZMod (q ^ 2)) := by
    intro β hβ
    conv_lhs => rw [← ZMod.natCast_zmod_val β]
    rw [← hβ, Nat.mod_add_div]
  have hj : h.1.val / q < q := by
    rw [Nat.div_lt_iff_lt_mul hq]
    have := ZMod.val_lt h.1
    nlinarith [this]
  have hj' : h'.1.val / q < q := by
    rw [Nat.div_lt_iff_lt_mul hq]
    have := ZMod.val_lt h'.1
    nlinarith [this]
  by_cases hjeq : h.1.val / q = h'.1.val / q
  · apply Prod.ext
    · rw [hcoord h.1 h1, hcoord h'.1 h1', hjeq]
    · rw [h2, h2']
  · exfalso
    have hw : foldWeight S u
        (((b₀ + q * (h.1.val / q) : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
      have : h = (((b₀ + q * (h.1.val / q) : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) :=
        Prod.ext (hcoord h.1 h1) h2
      rwa [this] at hh
    have hw' : foldWeight S u
        (((b₀ + q * (h'.1.val / q) : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
      have : h' = (((b₀ + q * (h'.1.val / q) : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) :=
        Prod.ext (hcoord h'.1 h1') h2'
      rwa [this] at hh'
    have hcap := foldWeight_capQ hp hq hnot u
      (((c₀ + r * t : ℕ) : ZMod (r ^ 2))) hb₀
    have hle : (1 : ℚ) + 1 ≤ ∑ j ∈ range q,
        foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
      calc (1 : ℚ) + 1
          = ∑ j ∈ ({h.1.val / q, h'.1.val / q} : Finset ℕ),
              foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
            rw [Finset.sum_pair hjeq, hw, hw']
        _ ≤ ∑ j ∈ range q,
              foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj'' => by
                simp only [mem_insert, mem_singleton] at hj''
                rcases hj'' with rfl | rfl
                · exact mem_range.mpr hj
                · exact mem_range.mpr hj')
              (fun j _ _ => foldWeight_nonneg S u _)
    linarith

/-- **单位承载片三分（X 侧，215 §5）**：无交叉锚、片质量
`qr`、片中有单位锚 ⇒ 正确一元 ∨ 错误一元 ∨ 单位图
（固定低位对覆盖每 `B` 顶）。单位数被 `q` 整除
（分数配对）+ 两锚十字交 + cap 同顶唯一。 -/
theorem unitSlice_trichotomyX (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUx : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c))
    (hnRX : ¬ PureTopR X) (hcard : X.card = p ^ 2 * q * r)
    (hPY : PureTopP Y) (hncrossX : ¬ CrossAnchor X)
    {u : ℕ} (hu : u < p) {x₀ : Sq p q r} (hx₀ : x₀ ∈ X)
    (hx₀low : lowP x₀ = u)
    (hline₀ : ∀ i < p, shiftTopP x₀ i ∈ X) :
    SliceLowQUnary X u (lowQ x₀) ∨ SliceLowRUnary X u (lowR x₀) ∨
      ∀ j < q, ∃ t < r, foldWeight X u
        (((lowQ x₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((lowR x₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  have hmass : ∑ h : Haddr q r, foldWeight X u h = (q : ℚ) * r :=
    slice_mass_eq_of_card hp hs hPY hcard hu
  have hcross : ∀ x₁ ∈ X, (∀ i < p, shiftTopP x₁ i ∈ X) →
      lowP x₁ = u → ∀ x' ∈ X, lowP x' = u →
      lowQ x' = lowQ x₁ ∨ lowR x' = lowR x₁ := by
    intro x₁ hx₁ hline₁ hlow₁ x' hx' hlow'
    by_contra hcon
    push Not at hcon
    exact hncrossX ⟨x₁, hx₁, x', hx', hline₁,
      by rw [hlow', hlow₁], hcon.1, hcon.2⟩
  by_cases hcase1 : ∃ x₁ ∈ X, (∀ i < p, shiftTopP x₁ i ∈ X) ∧
      lowP x₁ = u ∧ lowQ x₁ ≠ lowQ x₀
  · obtain ⟨x₁, hx₁, hline₁, hlow₁, hQ₁⟩ := hcase1
    have hR₁ : lowR x₁ = lowR x₀ := by
      rcases hcross x₀ hx₀ hline₀ hx₀low x₁ hx₁ hlow₁ with h | h
      · exact absurd h hQ₁
      · exact h
    refine Or.inr (Or.inl ?_)
    intro x' hx' hlow'
    rcases hcross x₀ hx₀ hline₀ hx₀low x' hx' hlow' with h | h
    · rcases hcross x₁ hx₁ hline₁ hlow₁ x' hx' hlow' with h' | h'
      · exfalso
        exact hQ₁ (by rw [← h', h])
      · rw [h', hR₁]
    · exact h
  by_cases hcase2 : ∃ x₁ ∈ X, (∀ i < p, shiftTopP x₁ i ∈ X) ∧
      lowP x₁ = u ∧ lowQ x₁ = lowQ x₀ ∧ lowR x₁ ≠ lowR x₀
  · obtain ⟨x₁, hx₁, hline₁, hlow₁, hQ₁, hR₁⟩ := hcase2
    refine Or.inl ?_
    intro x' hx' hlow'
    rcases hcross x₀ hx₀ hline₀ hx₀low x' hx' hlow' with h | h
    · exact h
    · rcases hcross x₁ hx₁ hline₁ hlow₁ x' hx' hlow' with h' | h'
      · rwa [hQ₁] at h'
      · exfalso
        exact hR₁ (by rw [← h', h])
  -- 所有单位在锚 bin；单位数 ≥ q，cap 同顶唯一 ⇒ 覆盖每顶
  refine Or.inr (Or.inr ?_)
  have hdvd : q ∣ (unitAddr X u).card :=
    dvd_unitAddr_card_of_lineUnionPQ hp hq hr.pos hpq hu
      (fun b hb c hc => hLUx u hu b hb c hc) hmass
  have hx₀unit : x₀.2 ∈ unitAddr X u := by
    apply mem_unitAddr.mpr
    have h := (foldWeight_eq_one_iff_line hp.pos hx₀).mpr hline₀
    rwa [hx₀low] at h
  have hUge : q ≤ (unitAddr X u).card :=
    Nat.le_of_dvd (card_pos.mpr ⟨x₀.2, hx₀unit⟩) hdvd
  -- 单位地址的低位对皆为锚低位对
  have hbin : ∀ h ∈ unitAddr X u,
      h.1.val % q = lowQ x₀ ∧ h.2.val % r = lowR x₀ := by
    intro h hh
    obtain ⟨x₁, hx₁, hlow₁, haddr₁, hline₁⟩ :=
      exists_mem_of_foldWeight_eq_one hp.pos (mem_unitAddr.mp hh)
    have hQ₁ : lowQ x₁ = lowQ x₀ := by
      by_contra hne
      exact hcase1 ⟨x₁, hx₁, hline₁, hlow₁, hne⟩
    have hR₁ : lowR x₁ = lowR x₀ := by
      by_contra hne
      exact hcase2 ⟨x₁, hx₁, hline₁, hlow₁, hQ₁, hne⟩
    constructor
    · show h.1.val % q = lowQ x₀
      rw [← haddr₁]
      show lowQ x₁ = lowQ x₀
      exact hQ₁
    · show h.2.val % r = lowR x₀
      rw [← haddr₁]
      show lowR x₁ = lowR x₀
      exact hR₁
  intro j hj
  by_contra hcon
  push Not at hcon
  -- φ h = h.1.val / q 单射映入 range q \ {j}
  have hcardle : (unitAddr X u).card ≤ q - 1 := by
    have hle := card_le_card_of_injOn
      (s := unitAddr X u) (t := (range q).erase j)
      (f := fun h : Haddr q r => h.1.val / q)
      (fun h hh => by
        show h.1.val / q ∈ (range q).erase j
        rw [mem_erase]
        have hj' : h.1.val / q < q := by
          rw [Nat.div_lt_iff_lt_mul hq.pos]
          have := ZMod.val_lt h.1
          nlinarith [this]
        refine ⟨?_, mem_range.mpr hj'⟩
        intro hjeq
        apply hcon (h.2.val / r)
        · rw [Nat.div_lt_iff_lt_mul hr.pos]
          have := ZMod.val_lt h.2
          nlinarith [this]
        · have hh1 : foldWeight X u h = 1 := mem_unitAddr.mp hh
          have hcoord1 : h.1 =
              ((lowQ x₀ + q * j : ℕ) : ZMod (q ^ 2)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val h.1]
            rw [← (hbin h hh).1, ← hjeq, Nat.mod_add_div]
          have hcoord2 : h.2 =
              ((lowR x₀ + r * (h.2.val / r) : ℕ) : ZMod (r ^ 2)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val h.2]
            rw [← (hbin h hh).2, Nat.mod_add_div]
          have : h = (((lowQ x₀ + q * j : ℕ) : ZMod (q ^ 2)),
              ((lowR x₀ + r * (h.2.val / r) : ℕ) : ZMod (r ^ 2))) :=
            Prod.ext hcoord1 hcoord2
          rwa [this] at hh1)
      (fun h hh h' hh' hEq => by
        apply eq_of_unitAddr_same_bin_topQ hp.pos hr.pos hnRX
          (lowQ_lt hq.pos x₀) (lowR_lt hr.pos x₀)
          (by
            rw [Nat.div_lt_iff_lt_mul hq.pos]
            have := ZMod.val_lt h.1
            nlinarith [this])
          (mem_unitAddr.mp hh) (mem_unitAddr.mp hh')
        · conv_lhs => rw [← ZMod.natCast_zmod_val h.1]
          rw [← (hbin h hh).1, Nat.mod_add_div]
        · conv_lhs => rw [← ZMod.natCast_zmod_val h'.1]
          rw [← (hbin h' hh').1, (show h.1.val / q = h'.1.val / q from hEq), Nat.mod_add_div]
        · exact (hbin h hh).2
        · exact (hbin h' hh').2)
    rwa [card_erase_of_mem (mem_range.mpr hj), card_range] at hle
  omega

/-- **单位承载片三分（Y 侧镜像）**：正确一元 ∨ 错误一元
∨ 单位图（覆盖每 `C` 顶）。 -/
theorem unitSlice_trichotomyY (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUy : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c))
    (hnQY : ¬ PureTopQ Y) (hcard : X.card = p ^ 2 * q * r)
    (hPX : PureTopP X) (hncrossY : ¬ CrossAnchor Y)
    {s : ℕ} (hslt : s < p) {y₀ : Sq p q r} (hy₀ : y₀ ∈ Y)
    (hy₀low : lowP y₀ = s)
    (hline₀ : ∀ i < p, shiftTopP y₀ i ∈ Y) :
    SliceLowRUnary Y s (lowR y₀) ∨ SliceLowQUnary Y s (lowQ y₀) ∨
      ∀ t < r, ∃ j < q, foldWeight Y s
        (((lowQ y₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((lowR y₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  have hmass : ∑ h : Haddr q r, foldWeight Y s h = (q : ℚ) * r :=
    slice_mass_eq_of_card hp hs.symm hPX hcardY hslt
  have hcross : ∀ y₁ ∈ Y, (∀ i < p, shiftTopP y₁ i ∈ Y) →
      lowP y₁ = s → ∀ y' ∈ Y, lowP y' = s →
      lowQ y' = lowQ y₁ ∨ lowR y' = lowR y₁ := by
    intro y₁ hy₁ hline₁ hlow₁ y' hy' hlow'
    by_contra hcon
    push Not at hcon
    exact hncrossY ⟨y₁, hy₁, y', hy', hline₁,
      by rw [hlow', hlow₁], hcon.1, hcon.2⟩
  by_cases hcase1 : ∃ y₁ ∈ Y, (∀ i < p, shiftTopP y₁ i ∈ Y) ∧
      lowP y₁ = s ∧ lowR y₁ ≠ lowR y₀
  · obtain ⟨y₁, hy₁, hline₁, hlow₁, hR₁⟩ := hcase1
    have hQ₁ : lowQ y₁ = lowQ y₀ := by
      rcases hcross y₀ hy₀ hline₀ hy₀low y₁ hy₁ hlow₁ with h | h
      · exact h
      · exact absurd h hR₁
    refine Or.inr (Or.inl ?_)
    intro y' hy' hlow'
    rcases hcross y₀ hy₀ hline₀ hy₀low y' hy' hlow' with h | h
    · exact h
    · rcases hcross y₁ hy₁ hline₁ hlow₁ y' hy' hlow' with h' | h'
      · rwa [hQ₁] at h'
      · exfalso
        exact hR₁ (by rw [← h', h])
  by_cases hcase2 : ∃ y₁ ∈ Y, (∀ i < p, shiftTopP y₁ i ∈ Y) ∧
      lowP y₁ = s ∧ lowR y₁ = lowR y₀ ∧ lowQ y₁ ≠ lowQ y₀
  · obtain ⟨y₁, hy₁, hline₁, hlow₁, hR₁, hQ₁⟩ := hcase2
    refine Or.inl ?_
    intro y' hy' hlow'
    rcases hcross y₀ hy₀ hline₀ hy₀low y' hy' hlow' with h | h
    · rcases hcross y₁ hy₁ hline₁ hlow₁ y' hy' hlow' with h' | h'
      · exfalso
        exact hQ₁ (by rw [← h', h])
      · rwa [hR₁] at h'
    · exact h
  refine Or.inr (Or.inr ?_)
  have hdvd : r ∣ (unitAddr Y s).card :=
    dvd_unitAddr_card_of_lineUnionPR hp hq.pos hr hpr hslt
      (fun b hb c hc => hLUy s hslt b hb c hc) hmass
  have hy₀unit : y₀.2 ∈ unitAddr Y s := by
    apply mem_unitAddr.mpr
    have h := (foldWeight_eq_one_iff_line hp.pos hy₀).mpr hline₀
    rwa [hy₀low] at h
  have hUge : r ≤ (unitAddr Y s).card :=
    Nat.le_of_dvd (card_pos.mpr ⟨y₀.2, hy₀unit⟩) hdvd
  have hbin : ∀ h ∈ unitAddr Y s,
      h.1.val % q = lowQ y₀ ∧ h.2.val % r = lowR y₀ := by
    intro h hh
    obtain ⟨y₁, hy₁, hlow₁, haddr₁, hline₁⟩ :=
      exists_mem_of_foldWeight_eq_one hp.pos (mem_unitAddr.mp hh)
    have hR₁ : lowR y₁ = lowR y₀ := by
      by_contra hne
      exact hcase1 ⟨y₁, hy₁, hline₁, hlow₁, hne⟩
    have hQ₁ : lowQ y₁ = lowQ y₀ := by
      by_contra hne
      exact hcase2 ⟨y₁, hy₁, hline₁, hlow₁, hR₁, hne⟩
    constructor
    · show h.1.val % q = lowQ y₀
      rw [← haddr₁]
      show lowQ y₁ = lowQ y₀
      exact hQ₁
    · show h.2.val % r = lowR y₀
      rw [← haddr₁]
      show lowR y₁ = lowR y₀
      exact hR₁
  intro t ht
  by_contra hcon
  push Not at hcon
  have hcardle : (unitAddr Y s).card ≤ r - 1 := by
    have hle := card_le_card_of_injOn
      (s := unitAddr Y s) (t := (range r).erase t)
      (f := fun h : Haddr q r => h.2.val / r)
      (fun h hh => by
        show h.2.val / r ∈ (range r).erase t
        rw [mem_erase]
        have ht' : h.2.val / r < r := by
          rw [Nat.div_lt_iff_lt_mul hr.pos]
          have := ZMod.val_lt h.2
          nlinarith [this]
        refine ⟨?_, mem_range.mpr ht'⟩
        intro hteq
        apply hcon (h.1.val / q)
        · rw [Nat.div_lt_iff_lt_mul hq.pos]
          have := ZMod.val_lt h.1
          nlinarith [this]
        · have hh1 : foldWeight Y s h = 1 := mem_unitAddr.mp hh
          have hcoord1 : h.1 =
              ((lowQ y₀ + q * (h.1.val / q) : ℕ) : ZMod (q ^ 2)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val h.1]
            rw [← (hbin h hh).1, Nat.mod_add_div]
          have hcoord2 : h.2 =
              ((lowR y₀ + r * t : ℕ) : ZMod (r ^ 2)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val h.2]
            rw [← (hbin h hh).2, ← hteq, Nat.mod_add_div]
          have : h = (((lowQ y₀ + q * (h.1.val / q) : ℕ) :
              ZMod (q ^ 2)),
              ((lowR y₀ + r * t : ℕ) : ZMod (r ^ 2))) :=
            Prod.ext hcoord1 hcoord2
          rwa [this] at hh1)
      (fun h hh h' hh' hEq => by
        apply eq_of_unitAddr_same_bin_topR hp.pos hq.pos hnQY
          (lowQ_lt hq.pos y₀) (lowR_lt hr.pos y₀)
          (by
            rw [Nat.div_lt_iff_lt_mul hr.pos]
            have := ZMod.val_lt h.2
            nlinarith [this])
          (mem_unitAddr.mp hh) (mem_unitAddr.mp hh')
        · conv_lhs => rw [← ZMod.natCast_zmod_val h.2]
          rw [← (hbin h hh).2, Nat.mod_add_div]
        · conv_lhs => rw [← ZMod.natCast_zmod_val h'.2]
          rw [← (hbin h' hh').2, (show h.2.val / r = h'.2.val / r from hEq), Nat.mod_add_div]
        · exact (hbin h hh).1
        · exact (hbin h' hh').1)
    rwa [card_erase_of_mem (mem_range.mpr ht), card_range] at hle
  omega

/-! ## 6. 215 图册两核缩减 -/

/-- **最小卡点（215 §5 错误一元 dependency-removal，
未证）**：交叉型 + 两岸 no-cross + 无交叉锚 ⇒ 硬序一侧
错误一元片无单位（`q<r` 时 `Y` 非 `B` 低一元、
`r<q` 时 `X` 非 `C` 低一元；另一侧 cap 已排除）。
纸稿 §5 dependency-removal 段：对岸单位图比较 +
相对分离迫使错误一元片普通化后矛盾。 -/
def WrongUnaryHard215 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c)) →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c)) →
      PureTopP X → PureTopP Y → PureTopQ X → PureTopR Y →
      ¬ PureTopR X → ¬ PureTopQ Y →
      X.card = p ^ 2 * q * r →
      NoCrossAnchor X → NoCrossAnchor Y →
      ¬ CrossAnchor X → ¬ CrossAnchor Y →
      (q < r → ∀ s < p, ∀ b₀ : ℕ, SliceLowQUnary Y s b₀ →
        ∀ y ∈ Y, lowP y = s → ¬ ∀ i < p, shiftTopP y i ∈ Y) ∧
      (r < q → ∀ u < p, ∀ c₀ : ℕ, SliceLowRUnary X u c₀ →
        ∀ x ∈ X, lowP x = u → ¬ ∀ i < p, shiftTopP x i ∈ X)

/-- **最小卡点（215 §5 全局化 + §6 unitless 图册，未证）**：
交叉型 + 两岸 no-cross + 无交叉锚 + 两岸各一单位图
（显式输入，锚片三分 + 错误一元排除后由本文件导出）
⇒ 每单位图片或 unitless 片或正确一元或图册形。
纸稿：rank-one 配对全局化（§5）+ 对岸比较迫使
`A` 顶标签全覆盖（§6）。 -/
def GraphUnitlessAtlas215 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c)) →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c)) →
      PureTopP X → PureTopP Y → PureTopQ X → PureTopR Y →
      ¬ PureTopR X → ¬ PureTopQ Y →
      X.card = p ^ 2 * q * r →
      NoCrossAnchor X → NoCrossAnchor Y →
      ¬ CrossAnchor X → ¬ CrossAnchor Y →
      (∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q, ∃ t < r,
        foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) →
      (∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r, ∃ j < q,
        foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) →
      (∀ u < p, ((∃ b₀ < q, ∃ c₀ < r, ∀ j < q, ∃ t < r,
          foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) ∨
        (∀ h : Haddr q r, foldWeight X u h ≠ 1)) →
        (∃ b₀ < q, SliceLowQUnary X u b₀) ∨ AtlasSliceX X u) ∧
      (∀ s < p, ((∃ b₀ < q, ∃ c₀ < r, ∀ t < r, ∃ j < q,
          foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) ∨
        (∀ h : Haddr q r, foldWeight Y s h ≠ 1)) →
        (∃ c₀ < r, SliceLowRUnary Y s c₀) ∨ AtlasSliceY Y s)

/-- **缩减蕴含（215 图册 no-cross 支）**：
`WrongUnaryHard215 + GraphUnitlessAtlas215`
⇒ `AtlasNoCrossCore215`。锚片三分导出两岸单位图
（正确一元 cap 饱和 / 错误一元 cap+硬核排除 / 单位图），
每片三分或 unitless 后走全局化核。 -/
theorem atlasNoCrossCore215_of_cores (hW : WrongUnaryHard215)
    (hG : GraphUnitlessAtlas215) : AtlasNoCrossCore215 := by
  classical
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
  obtain ⟨hW1, hW2⟩ := hW hp hq hr hpq hpr hqr hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  have hmassX : ∀ u < p, ∑ h : Haddr q r, foldWeight X u h =
      (q : ℚ) * r :=
    fun u hu => slice_mass_eq_of_card hp hs hPY hcard hu
  have hmassY : ∀ s < p, ∑ h : Haddr q r, foldWeight Y s h =
      (q : ℚ) * r :=
    fun s hslt => slice_mass_eq_of_card hp hs.symm hPX hcardY hslt
  -- 错误一元片无单位（cap 支 + 硬核）
  have hwrongX : ∀ u < p, ∀ c₀ : ℕ, SliceLowRUnary X u c₀ →
      ∀ x ∈ X, lowP x = u → ¬ ∀ i < p, shiftTopP x i ∈ X := by
    intro u hu c₀ hunary x hx hlow hline
    rcases lt_trichotomy q r with hlt | heq | hgt
    · have hunary' : SliceLowRUnary X u (lowR x) := by
        rwa [← hunary x hx hlow] at hunary
      exact not_lowR_unary_of_mass hp.pos hq.pos hr.pos hnRX
        (lowR_lt hr.pos x) (hmassX u hu) hlt hunary'
    · exact hqr heq
    · exact hW2 hgt u hu c₀ hunary x hx hlow hline
  have hwrongY : ∀ s < p, ∀ b₀ : ℕ, SliceLowQUnary Y s b₀ →
      ∀ y ∈ Y, lowP y = s → ¬ ∀ i < p, shiftTopP y i ∈ Y := by
    intro s hslt b₀ hunary y hy hlow hline
    rcases lt_trichotomy q r with hlt | heq | hgt
    · exact hW1 hlt s hslt b₀ hunary y hy hlow hline
    · exact hqr heq
    · have hunary' : SliceLowQUnary Y s (lowQ y) := by
        rwa [← hunary y hy hlow] at hunary
      exact not_lowQ_unary_of_mass hp.pos hq.pos hr.pos hnQY
        (lowQ_lt hq.pos y) (hmassY s hslt) hgt hunary'
  -- 两岸单位图（锚片）
  have hncX' := hncX
  have hncY' := hncY
  obtain ⟨x₀, hx₀, hlinex₀, -⟩ := hncX'
  obtain ⟨y₀, hy₀, hliney₀, -⟩ := hncY'
  have hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q, ∃ t < r,
      foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
    rcases unitSlice_trichotomyX hp hq hr hpq hpr hs hLUx hnRX
        hcard hPY hncrossX (lowP_lt hp.pos x₀) hx₀ rfl hlinex₀ with
      hunary | hwrong | hgraph
    · refine ⟨lowP x₀, lowP_lt hp.pos x₀, lowQ x₀,
        lowQ_lt hq.pos x₀, lowR x₀, lowR_lt hr.pos x₀, ?_⟩
      have hx₀w : foldWeight X (lowP x₀)
          (((lowQ x₀ + q * topQ x₀ : ℕ) : ZMod (q ^ 2)),
            ((lowR x₀ + r * topR x₀ : ℕ) : ZMod (r ^ 2))) = 1 := by
        have h := (foldWeight_eq_one_iff_line hp.pos hx₀).mpr
          hlinex₀
        have haddr : x₀.2 = (((lowQ x₀ + q * topQ x₀ : ℕ) :
            ZMod (q ^ 2)),
            ((lowR x₀ + r * topR x₀ : ℕ) : ZMod (r ^ 2))) :=
          Prod.ext (coordQ_eq_cast x₀) (coordR_eq_cast x₀)
        rwa [haddr] at h
      exact unitGraph_of_lowQ_unary hp.pos hq.pos hr.pos
        (lowP_lt hp.pos x₀) (lowQ_lt hq.pos x₀)
        (lowR_lt hr.pos x₀) (topQ_lt hq.pos x₀)
        (topR_lt hr.pos x₀) hnRX hunary
        (hmassX _ (lowP_lt hp.pos x₀))
        (hLUx _ (lowP_lt hp.pos x₀) _ (lowQ_lt hq.pos x₀) _
          (lowR_lt hr.pos x₀)) hx₀w
    · exact absurd hlinex₀
        (hwrongX _ (lowP_lt hp.pos x₀) _ hwrong x₀ hx₀ rfl)
    · exact ⟨lowP x₀, lowP_lt hp.pos x₀, lowQ x₀,
        lowQ_lt hq.pos x₀, lowR x₀, lowR_lt hr.pos x₀, hgraph⟩
  have hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r, ∃ j < q,
      foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
    rcases unitSlice_trichotomyY hp hq hr hpq hpr hs hLUy hnQY
        hcard hPX hncrossY (lowP_lt hp.pos y₀) hy₀ rfl hliney₀ with
      hunary | hwrong | hgraph
    · refine ⟨lowP y₀, lowP_lt hp.pos y₀, lowQ y₀,
        lowQ_lt hq.pos y₀, lowR y₀, lowR_lt hr.pos y₀, ?_⟩
      have hy₀w : foldWeight Y (lowP y₀)
          (((lowQ y₀ + q * topQ y₀ : ℕ) : ZMod (q ^ 2)),
            ((lowR y₀ + r * topR y₀ : ℕ) : ZMod (r ^ 2))) = 1 := by
        have h := (foldWeight_eq_one_iff_line hp.pos hy₀).mpr
          hliney₀
        have haddr : y₀.2 = (((lowQ y₀ + q * topQ y₀ : ℕ) :
            ZMod (q ^ 2)),
            ((lowR y₀ + r * topR y₀ : ℕ) : ZMod (r ^ 2))) :=
          Prod.ext (coordQ_eq_cast y₀) (coordR_eq_cast y₀)
        rwa [haddr] at h
      exact unitGraph_of_lowR_unary hp.pos hq.pos hr.pos
        (lowP_lt hp.pos y₀) (lowQ_lt hq.pos y₀)
        (lowR_lt hr.pos y₀) (topQ_lt hq.pos y₀)
        (topR_lt hr.pos y₀) hnQY hunary
        (hmassY _ (lowP_lt hp.pos y₀))
        (hLUy _ (lowP_lt hp.pos y₀) _ (lowQ_lt hq.pos y₀) _
          (lowR_lt hr.pos y₀)) hy₀w
    · exact absurd hliney₀
        (hwrongY _ (lowP_lt hp.pos y₀) _ hwrong y₀ hy₀ rfl)
    · exact ⟨lowP y₀, lowP_lt hp.pos y₀, lowQ y₀,
        lowQ_lt hq.pos y₀, lowR y₀, lowR_lt hr.pos y₀, hgraph⟩
  obtain ⟨hGX, hGY⟩ := hG hp hq hr hpq hpr hqr hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
    hgraphX hgraphY
  constructor
  · intro u hu
    by_cases hunit : ∃ x ∈ X, lowP x = u ∧
        ∀ i < p, shiftTopP x i ∈ X
    · obtain ⟨x, hx, hlow, hline⟩ := hunit
      rcases unitSlice_trichotomyX hp hq hr hpq hpr hs hLUx hnRX
          hcard hPY hncrossX hu hx hlow hline with
        hunary | hwrong | hgraph
      · exact Or.inl ⟨lowQ x, lowQ_lt hq.pos x, hunary⟩
      · exact absurd hline (hwrongX u hu _ hwrong x hx hlow)
      · exact hGX u hu (Or.inl ⟨lowQ x, lowQ_lt hq.pos x,
          lowR x, lowR_lt hr.pos x, hgraph⟩)
    · refine hGX u hu (Or.inr ?_)
      intro h hw
      obtain ⟨x, hx, hlow, -, hline⟩ :=
        exists_mem_of_foldWeight_eq_one hp.pos hw
      exact hunit ⟨x, hx, hlow, hline⟩
  · intro s hslt
    by_cases hunit : ∃ y ∈ Y, lowP y = s ∧
        ∀ i < p, shiftTopP y i ∈ Y
    · obtain ⟨y, hy, hlow, hline⟩ := hunit
      rcases unitSlice_trichotomyY hp hq hr hpq hpr hs hLUy hnQY
          hcard hPX hncrossY hslt hy hlow hline with
        hunary | hwrong | hgraph
      · exact Or.inl ⟨lowR y, lowR_lt hr.pos y, hunary⟩
      · exact absurd hline (hwrongY s hslt _ hwrong y hy hlow)
      · exact hGY s hslt (Or.inl ⟨lowQ y, lowQ_lt hq.pos y,
          lowR y, lowR_lt hr.pos y, hgraph⟩)
    · refine hGY s hslt (Or.inr ?_)
      intro h hw
      obtain ⟨y, hy, hlow, -, hline⟩ :=
        exists_mem_of_foldWeight_eq_one hp.pos hw
      exact hunit ⟨y, hy, hlow, hline⟩

/-- **最小卡点（215 图册交叉锚 + 整顶周期支，未证）**：
交叉型 + 两岸 no-cross + 整顶周期 + 任一岸交叉锚
⇒ 每片正确一元或图册形。纸稿 §3 ⇒ §6 周期出口
（207 canonical / 二元小包）+ 图册形导出。 -/
def AtlasCrossPeriodCore215 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c)) →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c)) →
      PureTopP X → PureTopP Y → PureTopQ X → PureTopR Y →
      ¬ PureTopR X → ¬ PureTopQ Y →
      X.card = p ^ 2 * q * r →
      NoCrossAnchor X → NoCrossAnchor Y →
      (PeriodQ X ∨ PeriodR Y) →
      (CrossAnchor X ∨ CrossAnchor Y) →
      (∀ u < p, (∃ b₀ < q, SliceLowQUnary X u b₀) ∨
        AtlasSliceX X u) ∧
      (∀ s < p, (∃ c₀ < r, SliceLowRUnary Y s c₀) ∨
        AtlasSliceY Y s)

/-- **缩减蕴含（215 图册周期支）**：错误一元硬核 +
全局化/unitless 核 + 交叉周期核 ⇒ `AtlasPeriodCore215`
（无交叉锚走 no-cross 缩减，周期假设不用）。 -/
theorem atlasPeriodCore215_of_cores (hW : WrongUnaryHard215)
    (hG : GraphUnitlessAtlas215)
    (hC : AtlasCrossPeriodCore215) : AtlasPeriodCore215 := by
  classical
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hper
  by_cases hcross : CrossAnchor X ∨ CrossAnchor Y
  · exact hC hp hq hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY
      hnRX hnQY hcard hncX hncY hper hcross
  · push Not at hcross
    exact atlasNoCrossCore215_of_cores hW hG hp hq hr hpq hpr hqr
      hs hLUx hLUy hPX hPY hQX hRY hnRX hnQY hcard hncX hncY
      hcross.1 hcross.2

/-- **215 图册供给只剩三核**：错误一元硬核 +
全局化/unitless 核 + 交叉周期核 ⇒ `AtlasSupply215`。 -/
theorem atlasSupply215_of_cores8 (hW : WrongUnaryHard215)
    (hG : GraphUnitlessAtlas215)
    (hC : AtlasCrossPeriodCore215) : AtlasSupply215 :=
  atlasSupply215_of_cores (atlasPeriodCore215_of_cores hW hG hC)
    (atlasNoCrossCore215_of_cores hW hG)

/-! ## 7. 真调用例（含 2）与验收 -/

/-- 例（含 2，`Sq 3 2 5`）：字面开关集自身立方
`v = 0` bin 矩非零，经新入口。 -/
theorem example_switch_binMoment_zero_ne_325 :
    binMoment (switchSetQ (p := 3) (q := 2) (r := 5) 0 0 0
      {0} {0, 1}) 0 0 0 0 1 ≠ 0 := by
  apply binMoment_switchCube_zero_ne_zero (p := 3) (q := 2) (r := 5)
    (U := {0}) (V := {0, 1})
    (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num)
  · exact ⟨0, by simp⟩
  · intro h
    have : (2 : Fin 5) ∈ ({0, 1} : Finset (Fin 5)) := by
      rw [h]
      exact mem_univ 2
    revert this
    decide
  · left
    exact cube_switchSetQ_self (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) _ _
  · norm_num

/-- 全集每立方 `P/Q` 线并（`P` 线分划，例用）。 -/
theorem lineUnionPQ_cube_univ (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (a : ℕ) (ha : a < p)
    (b : ℕ) (hb : b < q) (c : ℕ) (hc : c < r) :
    LineUnionPQ (cube (Finset.univ : Finset (Sq p q r)) a b c) := by
  classical
  refine ⟨(range q ×ˢ range r).image
      (fun jt => lineP (mkTop (p := p) (q := q) (r := r)
        a b c 0 jt.1 jt.2)), ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨jt, -, rfl⟩ := mem_image.mp hℓ
    exact Or.inl ⟨_, rfl⟩
  · intro ℓ hℓ ℓ' hℓ' hne
    obtain ⟨jt, hjt, rfl⟩ := mem_image.mp (mem_coe.mp hℓ)
    obtain ⟨jt', hjt', rfl⟩ := mem_image.mp (mem_coe.mp hℓ')
    show Disjoint (lineP (mkTop (p := p) (q := q) (r := r)
        a b c 0 jt.1 jt.2))
      (lineP (mkTop (p := p) (q := q) (r := r) a b c 0 jt'.1 jt'.2))
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i, hi, hzi⟩ := mem_image.mp hz
    obtain ⟨i', hi', hzi'⟩ := mem_image.mp hz'
    rw [mem_range] at hi hi'
    have htopQ : jt.1 = jt'.1 := by
      have h1 : topQ z = jt.1 := by
        rw [← hzi]
        show topQ (shiftTopP (mkTop (p := p) (q := q) (r := r)
          a b c 0 jt.1 jt.2) i) = jt.1
        rw [mem_product] at hjt
        exact topQ_mkTop hb (mem_range.mp hjt.1) _ _ _ _
      have h2 : topQ z = jt'.1 := by
        rw [← hzi']
        show topQ (shiftTopP (mkTop (p := p) (q := q) (r := r)
          a b c 0 jt'.1 jt'.2) i') = jt'.1
        rw [mem_product] at hjt'
        exact topQ_mkTop hb (mem_range.mp hjt'.1) _ _ _ _
      rw [h1] at h2
      exact h2
    have htopR : jt.2 = jt'.2 := by
      have h1 : topR z = jt.2 := by
        rw [← hzi]
        show topR (shiftTopP (mkTop (p := p) (q := q) (r := r)
          a b c 0 jt.1 jt.2) i) = jt.2
        rw [mem_product] at hjt
        exact topR_mkTop hc (mem_range.mp hjt.2) _ _ _ _
      have h2 : topR z = jt'.2 := by
        rw [← hzi']
        show topR (shiftTopP (mkTop (p := p) (q := q) (r := r)
          a b c 0 jt'.1 jt'.2) i') = jt'.2
        rw [mem_product] at hjt'
        exact topR_mkTop hc (mem_range.mp hjt'.2) _ _ _ _
      rw [h1] at h2
      exact h2
    exact hne (by rw [Prod.ext htopQ htopR])
  · ext z
    constructor
    · intro hz
      have hza : lowP z = a := (mem_filter.mp hz).2.1
      have hzb : lowQ z = b := (mem_filter.mp hz).2.2.1
      have hzc : lowR z = c := (mem_filter.mp hz).2.2.2
      rw [mem_biUnion]
      refine ⟨lineP (mkTop (p := p) (q := q) (r := r)
          a b c 0 (topQ z) (topR z)),
        mem_image.mpr ⟨(topQ z, topR z),
          mem_product.mpr ⟨mem_range.mpr (topQ_lt hq z),
            mem_range.mpr (topR_lt hr z)⟩, rfl⟩, ?_⟩
      show z ∈ lineP (mkTop (p := p) (q := q) (r := r)
        a b c 0 (topQ z) (topR z))
      apply mem_image.mpr
      refine ⟨topP z, mem_range.mpr (topP_lt hp z), ?_⟩
      apply eq_of_low_top
      · rw [lowP_shiftTopP hp _ (topP_lt hp z),
          lowP_mkTop ha hp, hza]
      · rw [topP_shiftTopP hp _ (topP_lt hp z)]
      · show lowQ (mkTop (p := p) (q := q) (r := r)
            a b c 0 (topQ z) (topR z)) = lowQ z
        rw [lowQ_mkTop hb (topQ_lt hq z), hzb]
      · show topQ (mkTop (p := p) (q := q) (r := r)
            a b c 0 (topQ z) (topR z)) = topQ z
        rw [topQ_mkTop hb (topQ_lt hq z)]
      · show lowR (mkTop (p := p) (q := q) (r := r)
            a b c 0 (topQ z) (topR z)) = lowR z
        rw [lowR_mkTop hc (topR_lt hr z), hzc]
      · show topR (mkTop (p := p) (q := q) (r := r)
            a b c 0 (topQ z) (topR z)) = topR z
        rw [topR_mkTop hc (topR_lt hr z)]
    · intro hz
      obtain ⟨ℓ, hℓ, hzℓ⟩ := mem_biUnion.mp hz
      obtain ⟨jt, hjt, rfl⟩ := mem_image.mp hℓ
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hzℓ
      rw [mem_range] at hi
      rw [mem_product] at hjt
      rw [shiftTopP_mkTop' ha hp hi]
      apply mem_filter.mpr
      exact ⟨mem_univ _, lowP_mkTop ha hi _ _ _ _,
        lowQ_mkTop hb (mem_range.mp hjt.1) _ _ _ _,
        lowR_mkTop hc (mem_range.mp hjt.2) _ _ _ _⟩

/-- 例（含 2，`Sq 3 2 5`）：全集立方 `P/Q` 线并的分数配对。 -/
theorem example_fracPQ_univ_325 :
    ∃ G : ℕ → ℚ, ∀ j < 2, ∀ t < 5,
      foldWeight (Finset.univ : Finset (Sq 3 2 5)) 0
        (((0 + 2 * j : ℕ) : ZMod (2 ^ 2)),
          ((0 + 5 * t : ℕ) : ZMod (5 ^ 2))) =
        unitInd (Finset.univ : Finset (Sq 3 2 5)) 0
          (((0 + 2 * j : ℕ) : ZMod (2 ^ 2)),
            ((0 + 5 * t : ℕ) : ZMod (5 ^ 2))) + G t :=
  exists_fracPQ (p := 3) (q := 2) (r := 5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (lineUnionPQ_cube_univ (by norm_num) (by norm_num) (by norm_num)
      0 (by norm_num) 0 (by norm_num) 0 (by norm_num))

#check @exists_fracPQ
#check @dvd_unitAddr_card_of_lineUnionPQ
#check @dvd_unitAddr_card_of_lineUnionPR
#check @binMoment_switchCube_zero_ne_zero
#check @sum_binMoment_eq_zero_of_foldMoment_eq_zero
#check @unitGraph_of_lowQ_unary
#check @unitGraph_of_lowR_unary
#check @switchNoCrossCore216_proved
#check @switchPeriodCore216_of_noLineCore
#check @switchCore216_of_noLineCore
#check @unitSlice_trichotomyX
#check @unitSlice_trichotomyY
#check @atlasNoCrossCore215_of_cores
#check @atlasPeriodCore215_of_cores
#check @atlasSupply215_of_cores8
#check @example_switch_binMoment_zero_ne_325
#check @example_fracPQ_univ_325
#print axioms exists_fracPQ
#print axioms dvd_unitAddr_card_of_lineUnionPQ
#print axioms dvd_unitAddr_card_of_lineUnionPR
#print axioms binMoment_switchCube_zero_ne_zero
#print axioms sum_binMoment_eq_zero_of_foldMoment_eq_zero
#print axioms unitGraph_of_lowQ_unary
#print axioms unitGraph_of_lowR_unary
#print axioms switchNoCrossCore216_proved
#print axioms switchPeriodCore216_of_noLineCore
#print axioms switchCore216_of_noLineCore
#print axioms unitSlice_trichotomyX
#print axioms unitSlice_trichotomyY
#print axioms atlasNoCrossCore215_of_cores
#print axioms atlasPeriodCore215_of_cores
#print axioms atlasSupply215_of_cores8
#print axioms example_switch_binMoment_zero_ne_325
#print axioms example_fracPQ_univ_325

end PaqBRC.SquareBatch8A
