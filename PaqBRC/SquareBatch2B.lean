module

public import PaqBRC.SquareBranches
public import PaqBRC.SquareStar
public import PaqBRC.SquareMissing

@[expose] public section

/-!
# 三平方支线第二批 B 路：note-217–221 本体（恰一侧满阶差）

纸稿：`~/workspace/fuglede_square/纸稿/note-217.md` … `note-221.md`，
分支图 `note-222.md` §3。环境恒为三平方
`Sq p q r = ZMod (p^2) × ZMod (q^2) × ZMod (r^2)`，`p q r` 两两不同素数
（允许 2）；`X` 有满阶差一侧、`Y` 为中心已平移到 0 的完整低位星形
（`SquareBranches.FullLowStar`）。第四批 A 路模块化迁移（2026-12-19）：
由项目根目录移入 `PaqBRC/`，经 `PaqBRC.lean` 默认导入；证明内容未改。
门槛目录只读。

本文件真证（无 `sorry`、无占位、无加假设冒充闭合）：

1. **mask 桥与偏线**（note-217/218 §1 第一步）：`SquareStar.mask` 搬到
   原坐标 `mask_sq`；纯顶 p 比较 ⇒ 每同低位立方是偏 p 线
   （`topQR_eq_of_pureTopP`、`cube_subset_lineP`），中心可空可正。
2. **投影块标量机器**（note-217 步骤 1–4 的标量化）：三块
   `block X A λ μ = ⟨1_λ, P_A 1_μ⟩` 的支撑、和、组合律
   （`P_A P_B = P_{A∩B}` 在块标量上）、对角值；抽象定理
   `cube_card_eq_p_of_partition`：满足支撑/核常数/计数界的三块分拆
   ⇒ 每占立方恰 p 点且吸收中心 p 线质量为零。
3. **note-217 本体闭合**：无中心完整星形 + 纯顶 p ⇒ `PeriodP X`
   （`periodP_of_centerless_star_pureTopP`，不需满阶差见证），从而
   `exactlyOne_period_fold` 的 `PeriodP` 供给在无中心情形无条件接通
   （`exactlyOne_centerless_complete`，并复用 `exactlyOne_local`）。
4. **note-218 全剥离中心闭合**：中心全剥离为字面顶线时吸收进三臂，
   同一机器给出 `PeriodP X` 且中心 p 线质量必为零
   （`periodP_of_peeled_center`）。残余非空情形是显式卡点供给
   `Residual218Supply`（中位引理/正则网格未形式化），条件组装单列。
5. **note-219/220/221 的 mask 型分类**：纯顶-free 时同低位对顶差型
   恰二元（无中心时三型不能全出现、立方有公共轴界）；三重型出现
   ⇒ 全三重型且中心计数 `m = a+b+c`（note-220 §1 二分）；三对型全
   出现 ⇒ `p·a = q·b = r·c` 与中心计数方程（note-221 §1 算术）。
   投影/铺砌本体（219 不可能、220 正则网格铺砌、221 一型铺砌与
   二型否决）为显式卡点供给，条件组装单列，不冒充闭合。

未证 / 卡点（精确签名见文末供给定义）：218 残余中位引理与
`D² ∣ N` 共指标支、219 平面匹配投影不可能、220 正则网格与
product-shear 铺砌（含二元 `N = D²F` 例外）、221 全剥离一型铺砌/
二型否决、周期折叠公共补集与提回、顶层组装与 CRT 桥、反向。
-/

namespace PaqBRC.SquareBatch2B

open Finset
open PaqBRC.SquareBranches PaqBRC.SquareStar

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 坐标桥：`Sq p q r` ↔ `Pt ![p, q, r]` -/

theorem lowZ_ePt_val' (i : Fin 3) (y : Sq p q r) :
    (lowZ i (ePt y)).val = ![lowP y, lowQ y, lowR y] i := by
  rw [lowZ_ePt_val]
  fin_cases i <;> simp [coordLow_zero, coordLow_one, coordLow_two, lowTriple,
    lowLab, lowP, lowQ, lowR]

theorem topF_ePt_val (i : Fin 3) (y : Sq p q r) :
    (topF i (ePt y)).val = ![topP y, topQ y, topR y] i := by
  fin_cases i <;> rfl

theorem lowZ_ePt_eq_zero_iff (i : Fin 3) (y : Sq p q r) :
    lowZ i (ePt y) = 0 ↔ ![lowP y, lowQ y, lowR y] i = 0 := by
  constructor
  · intro h
    have := congrArg ZMod.val h
    rwa [lowZ_ePt_val', ZMod.val_zero] at this
  · intro h
    apply ZMod.val_injective
    rw [lowZ_ePt_val', h, ZMod.val_zero]

/-- 完整低位星形（中心 0）搬到轴对称模型。 -/
theorem fullStarPi_image_ePt {Y : Finset (Sq p q r)} (hY : FullLowStar Y) :
    FullStarPi (Y.image ePt) := by
  classical
  have hstar : ∀ y ∈ Y, TwoEq (0 : Fin p × Fin q × Fin r) (lowTriple y) := by
    intro y hy
    rcases hY.1 y hy with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨Fin.ext (by simpa [lowTriple, lowLab, lowP] using h1.symm),
        Fin.ext (by simpa [lowTriple, lowLab, lowQ] using h2.symm)⟩
    · exact Or.inr (Or.inl ⟨Fin.ext (by simpa [lowTriple, lowLab, lowP] using h1.symm),
        Fin.ext (by simpa [lowTriple, lowLab, lowR] using h3.symm)⟩)
    · exact Or.inr (Or.inr ⟨Fin.ext (by simpa [lowTriple, lowLab, lowQ] using h2.symm),
        Fin.ext (by simpa [lowTriple, lowLab, lowR] using h3.symm)⟩)
  have harm : ∀ i : Fin 3, ∀ a : Fin (![p, q, r] i),
      a ≠ coordLow i (0 : Fin p × Fin q × Fin r) →
      ∃ y ∈ Y, coordLow i (lowTriple y) = a ∧
        ∀ j : Fin 3, j ≠ i → coordLow j (lowTriple y) =
          coordLow j (0 : Fin p × Fin q × Fin r) := by
    intro i a ha
    have ha0 : a.val ≠ 0 := by
      intro h0
      apply ha
      apply Fin.ext
      rw [h0]
      fin_cases i <;> simp [coordLow_zero, coordLow_one, coordLow_two]
    fin_cases i
    · obtain ⟨y, hy, h1, h2, h3⟩ := hY.2.1 a.val a.isLt ha0
      refine ⟨y, hy, ?_, ?_⟩
      · exact Fin.ext (by simpa [coordLow_zero, lowTriple, lowLab, lowP] using h1)
      · intro j hj
        fin_cases j
        · exact absurd rfl hj
        · exact Fin.ext (by simpa [coordLow_one, lowTriple, lowLab, lowQ] using h2)
        · exact Fin.ext (by simpa [coordLow_two, lowTriple, lowLab, lowR] using h3)
    · obtain ⟨y, hy, h1, h2, h3⟩ := hY.2.2.1 a.val a.isLt ha0
      refine ⟨y, hy, ?_, ?_⟩
      · exact Fin.ext (by simpa [coordLow_one, lowTriple, lowLab, lowQ] using h2)
      · intro j hj
        fin_cases j
        · exact Fin.ext (by simpa [coordLow_zero, lowTriple, lowLab, lowP] using h1)
        · exact absurd rfl hj
        · exact Fin.ext (by simpa [coordLow_two, lowTriple, lowLab, lowR] using h3)
    · obtain ⟨y, hy, h1, h2, h3⟩ := hY.2.2.2 a.val a.isLt ha0
      refine ⟨y, hy, ?_, ?_⟩
      · exact Fin.ext (by simpa [coordLow_two, lowTriple, lowLab, lowR] using h3)
      · intro j hj
        fin_cases j
        · exact Fin.ext (by simpa [coordLow_zero, lowTriple, lowLab, lowP] using h1)
        · exact Fin.ext (by simpa [coordLow_one, lowTriple, lowLab, lowQ] using h2)
        · exact absurd rfl hj
  have h := fullStarPi_translated hstar harm
  have hd : dOf (0 : Fin p × Fin q × Fin r) = 0 := by
    funext i
    fin_cases i <;> simp only [dOf, coordLow_zero, coordLow_one, coordLow_two] <;> exact Nat.cast_zero
  rw [hd] at h
  simpa using h

/-- 谱对搬到轴对称模型（中心平移取 0）。 -/
theorem spectralPi_image_ePt {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) : SpectralPi (X.image ePt) (Y.image ePt) := by
  have h := spectralPi_translated hs (0 : Fin p × Fin q × Fin r) 0
  have hd : dOf (0 : Fin p × Fin q × Fin r) = 0 := by
    funext i
    fin_cases i <;> simp only [dOf, coordLow_zero, coordLow_one, coordLow_two] <;> exact Nat.cast_zero
  rw [hd] at h
  simpa using h

theorem primes_vec (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    ∀ i : Fin 3, (![p, q, r] i).Prime := by
  intro i
  fin_cases i
  · simpa using hp
  · simpa using hq
  · simpa using hr

theorem injective_vec (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Function.Injective ![p, q, r] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-! ## mask 搬到原坐标 -/

/-- 同低位对的顶差型：顶位不同的轴集。 -/
def topDiffSet (x x' : Sq p q r) : Finset (Fin 3) :=
  univ.filter fun i => ![topP x, topQ x, topR x] i ≠ ![topP x', topQ x', topR x'] i

theorem mem_topDiffSet {x x' : Sq p q r} {i : Fin 3} :
    i ∈ topDiffSet x x' ↔
      ![topP x, topQ x, topR x] i ≠ ![topP x', topQ x', topR x'] i := by
  simp [topDiffSet]

/-- **mask（原坐标）**（note-212 §4 / 217–221 输入）：`Y` 完整低位星形时，
同低位真实对 `x ≠ x'` 的顶差型非空、型内轴臂均匀、且
`Y.card = ∑ i ∈ 型, ℓ i * aCount (Y.image ePt) i`。 -/
theorem mask_sq (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X) (hne : x ≠ x')
    (hlowP : lowP x = lowP x') (hlowQ : lowQ x = lowQ x')
    (hlowR : lowR x = lowR x') :
    (topDiffSet x x').Nonempty ∧
    (∀ i ∈ topDiffSet x x', Uniform (Y.image ePt) i) ∧
    Y.card = ∑ i ∈ topDiffSet x x', ![p, q, r] i * aCount (Y.image ePt) i := by
  classical
  have hmask := mask (primes_vec hp hq hr) (injective_vec hpq hpr hqr)
    (spectralPi_image_ePt hs) (fullStarPi_image_ePt hY)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hx')
    (fun h => hne (ePt_injective h))
    (by
      intro i
      apply ZMod.val_injective
      rw [lowZ_ePt_val', lowZ_ePt_val']
      fin_cases i <;> simp [hlowP, hlowQ, hlowR])
  have hset : univ.filter (fun i => topF i (ePt x) ≠ topF i (ePt x')) =
      topDiffSet x x' := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_topDiffSet]
    constructor
    · intro h hcon
      apply h
      apply Fin.ext
      rw [topF_ePt_val, topF_ePt_val, hcon]
    · intro h hcon
      apply h
      have := congrArg Fin.val hcon
      rwa [topF_ePt_val, topF_ePt_val] at this
  rw [hset] at hmask
  refine ⟨hmask.1, hmask.2.1, ?_⟩
  rw [← hmask.2.2, card_image_of_injective _ ePt_injective]

/-- 星形点数分解（原坐标计数 + 轴对称臂计数）。 -/
theorem card_partition_sq {Y : Finset (Sq p q r)} (hY : FullLowStar Y) :
    Y.card = centerCount (Y.image ePt) + armTot (Y.image ePt) 0 +
      armTot (Y.image ePt) 1 + armTot (Y.image ePt) 2 := by
  have h := card_star_partition (fullStarPi_image_ePt hY).1
  rw [card_image_of_injective _ ePt_injective, Fin.sum_univ_three] at h
  omega

theorem aCount_pos_sq (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {Y : Finset (Sq p q r)} (hY : FullLowStar Y) (i : Fin 3) :
    0 < aCount (Y.image ePt) i :=
  aCount_pos (primes_vec hp hq hr) (fullStarPi_image_ePt hY) i

theorem aCount_le_armTot (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {Y : Finset (Sq p q r)} (i : Fin 3) :
    aCount (Y.image ePt) i ≤ armTot (Y.image ePt) i := by
  rw [armTot_eq_card_armCell]
  apply card_le_card
  intro y hy
  rw [mem_armCell]
  obtain ⟨hyY, hyi, hyother⟩ := mem_cell.mp hy
  refine ⟨hyY, ?_, hyother⟩
  rw [hyi]
  exact one_ne_axis (primes_vec hp hq hr) i

/-! ## mask 算术核心 -/

/-- 不同素数关键不等式：`v·b + b ≤ u·((v-1)·b)`（即 `(u-1)(v-1) ≥ 2`）。 -/
theorem prime_mul_sub_one {u v b : ℕ} (hu : u.Prime) (hv : v.Prime)
    (huv : u ≠ v) : v * b + b ≤ u * ((v - 1) * b) := by
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 2 := ⟨u - 2, by have := hu.two_le; omega⟩
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 2 := ⟨v - 2, by have := hv.two_le; omega⟩
  have hne : u' ≠ v' := fun h => huv (by rw [h])
  have key : v' + 3 ≤ (u' + 2) * (v' + 1) := by
    rcases Nat.eq_zero_or_pos u' with hu0 | hu0
    · have hv0 : 1 ≤ v' := by omega
      rw [hu0]; simp; omega
    · have hle : v' ≤ u' * v' := Nat.le_mul_of_pos_left v' hu0
      have hexp : (u' + 2) * (v' + 1) = u' * v' + u' + 2 * v' + 2 := by ring
      omega
  calc (v' + 2) * b + b = (v' + 3) * b := by ring
    _ ≤ (u' + 2) * (v' + 1) * b := Nat.mul_le_mul_right b key
    _ = (u' + 2) * ((v' + 2 - 1) * b) := by rw [show v' + 2 - 1 = v' + 1 from by omega]; ring

theorem sum_fin3_ite (S : Finset (Fin 3)) (u v w : ℕ) :
    ∑ i ∈ S, ![u, v, w] i =
      (if 0 ∈ S then u else 0) + (if 1 ∈ S then v else 0) +
        (if 2 ∈ S then w else 0) := by
  classical
  calc ∑ i ∈ S, ![u, v, w] i
      = ∑ i ∈ S, (if i ∈ S then ![u, v, w] i else 0) :=
        sum_congr rfl (fun i hi => (if_pos hi).symm)
    _ = ∑ i, (if i ∈ S then ![u, v, w] i else 0) :=
        sum_subset (subset_univ S) (fun i _ hi => if_neg hi)
    _ = _ := by rw [Fin.sum_univ_three]; simp

theorem mask_sum_eq {Y : Finset (Sq p q r)} (S : Finset (Fin 3)) :
    ∑ i ∈ S, ![p, q, r] i * aCount (Y.image ePt) i =
      (if 0 ∈ S then p * aCount (Y.image ePt) 0 else 0) +
        (if 1 ∈ S then q * aCount (Y.image ePt) 1 else 0) +
        (if 2 ∈ S then r * aCount (Y.image ePt) 2 else 0) := by
  classical
  rw [← sum_fin3_ite S (p * aCount (Y.image ePt) 0)
    (q * aCount (Y.image ePt) 1) (r * aCount (Y.image ePt) 2)]
  apply sum_congr rfl
  intro i _
  fin_cases i <;> simp

/-- **纯顶 mask 算术**（note-217/218 §1）：`N = p·a` 且星形分解下，
任何 mask 型 `S` 只能是 `{0}`；含其它轴的型或多加正计数、或
非中心质量至多 `a` 而修正因子 `< p`，均矛盾。中心质量 `m` 任意。 -/
theorem mask_arith_pure {p q r a b c m Tq Tr N : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hb : 0 < b) (hc : 0 < c)
    (hN : N = p * a) (hpart : N = m + (p - 1) * a + Tq + Tr)
    (hbT : b ≤ Tq) (hcT : c ≤ Tr)
    (S : Finset (Fin 3)) (hSne : S.Nonempty)
    (hsum : N = ∑ i ∈ S, ![p * a, q * b, r * c] i)
    (huniQ : 1 ∈ S → Tq = (q - 1) * b)
    (huniR : 2 ∈ S → Tr = (r - 1) * c) : S = {0} := by
  classical
  have hpa : p * a = a + (p - 1) * a := mul_eq_add_sub_one_mul hp.pos
  have ha_eq : a = m + Tq + Tr := by omega
  have hsum' := hsum
  rw [sum_fin3_ite] at hsum'
  have h1 : (1 : Fin 3) ∉ S := by
    intro h1S
    rw [if_pos h1S] at hsum'
    have hTq : Tq = (q - 1) * b := huniQ h1S
    have hkey := prime_mul_sub_one hp hq hpq (b := b)
    by_cases h0S : (0 : Fin 3) ∈ S
    · rw [if_pos h0S] at hsum'
      have : 0 < q * b := Nat.mul_pos hq.pos hb
      omega
    · rw [if_neg h0S] at hsum'
      by_cases h2S : (2 : Fin 3) ∈ S
      · rw [if_pos h2S] at hsum'
        have hTr : Tr = (r - 1) * c := huniR h2S
        have hkey2 := prime_mul_sub_one hp hr hpr (b := c)
        have hle : p * ((q - 1) * b + (r - 1) * c) ≤ p * a :=
          Nat.mul_le_mul_left p (by omega)
        rw [Nat.left_distrib] at hle
        omega
      · rw [if_neg h2S] at hsum'
        have hle : p * ((q - 1) * b + c) ≤ p * a :=
          Nat.mul_le_mul_left p (by omega)
        rw [Nat.left_distrib] at hle
        have hpc : 0 < p * c := Nat.mul_pos hp.pos hc
        omega
  have h2 : (2 : Fin 3) ∉ S := by
    intro h2S
    rw [if_pos h2S, if_neg h1] at hsum'
    have hTr : Tr = (r - 1) * c := huniR h2S
    have hkey := prime_mul_sub_one hp hr hpr (b := c)
    by_cases h0S : (0 : Fin 3) ∈ S
    · rw [if_pos h0S] at hsum'
      have : 0 < r * c := Nat.mul_pos hr.pos hc
      omega
    · rw [if_neg h0S] at hsum'
      have hle : p * (b + (r - 1) * c) ≤ p * a :=
        Nat.mul_le_mul_left p (by omega)
      rw [Nat.left_distrib] at hle
      have hpb : 0 < p * b := Nat.mul_pos hp.pos hb
      omega
  obtain ⟨i, hi⟩ := hSne
  have hi0 : i = 0 := by
    fin_cases i
    · rfl
    · exact absurd hi h1
    · exact absurd hi h2
  ext j
  fin_cases j
  · simp [hi0 ▸ hi]
  · simp [h1]
  · simp [h2]

/-! ## 臂/中心计数翻译 -/

theorem armTot_image_ePt_zero {Y : Finset (Sq p q r)} :
    armTot (Y.image ePt) 0 = (armP Y).card := by
  classical
  rw [armTot_eq_card_armCell, ← card_image_of_injective (armP Y) ePt_injective]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨hzY, hz0, hzother⟩ := mem_armCell.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hzY
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hy, ?_, ?_, ?_⟩)
    · have := hzother 1 (by decide)
      rw [lowZ_ePt_eq_zero_iff] at this
      simpa using this
    · have := hzother 2 (by decide)
      rw [lowZ_ePt_eq_zero_iff] at this
      simpa using this
    · intro h0
      apply hz0
      rw [lowZ_ePt_eq_zero_iff]
      simpa using h0
  · intro hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hyY, hQ, hR, hP⟩ := mem_filter.mp hy
    refine mem_armCell.mpr ⟨mem_image_of_mem _ hyY, ?_, ?_⟩
    · simp only [ne_eq, lowZ_ePt_eq_zero_iff]
      simpa using hP
    · intro j hj
      rw [lowZ_ePt_eq_zero_iff]
      fin_cases j
      · exact absurd rfl hj
      · simpa using hQ
      · simpa using hR

theorem armTot_image_ePt_one {Y : Finset (Sq p q r)} :
    armTot (Y.image ePt) 1 = (armQ Y).card := by
  classical
  rw [armTot_eq_card_armCell, ← card_image_of_injective (armQ Y) ePt_injective]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨hzY, hz1, hzother⟩ := mem_armCell.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hzY
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hy, ?_, ?_, ?_⟩)
    · have := hzother 0 (by decide)
      rw [lowZ_ePt_eq_zero_iff] at this
      simpa using this
    · have := hzother 2 (by decide)
      rw [lowZ_ePt_eq_zero_iff] at this
      simpa using this
    · intro h0
      apply hz1
      rw [lowZ_ePt_eq_zero_iff]
      simpa using h0
  · intro hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hyY, hP, hR, hQ⟩ := mem_filter.mp hy
    refine mem_armCell.mpr ⟨mem_image_of_mem _ hyY, ?_, ?_⟩
    · simp only [ne_eq, lowZ_ePt_eq_zero_iff]
      simpa using hQ
    · intro j hj
      rw [lowZ_ePt_eq_zero_iff]
      fin_cases j
      · simpa using hP
      · exact absurd rfl hj
      · simpa using hR

theorem armTot_image_ePt_two {Y : Finset (Sq p q r)} :
    armTot (Y.image ePt) 2 = (armR Y).card := by
  classical
  rw [armTot_eq_card_armCell, ← card_image_of_injective (armR Y) ePt_injective]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨hzY, hz2, hzother⟩ := mem_armCell.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hzY
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hy, ?_, ?_, ?_⟩)
    · have := hzother 0 (by decide)
      rw [lowZ_ePt_eq_zero_iff] at this
      simpa using this
    · have := hzother 1 (by decide)
      rw [lowZ_ePt_eq_zero_iff] at this
      simpa using this
    · intro h0
      apply hz2
      rw [lowZ_ePt_eq_zero_iff]
      simpa using h0
  · intro hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hyY, hP, hQ, hR⟩ := mem_filter.mp hy
    refine mem_armCell.mpr ⟨mem_image_of_mem _ hyY, ?_, ?_⟩
    · simp only [ne_eq, lowZ_ePt_eq_zero_iff]
      simpa using hR
    · intro j hj
      rw [lowZ_ePt_eq_zero_iff]
      fin_cases j
      · simpa using hP
      · simpa using hQ
      · exact absurd rfl hj

theorem centerCount_image_ePt {Y : Finset (Sq p q r)} :
    centerCount (Y.image ePt) = (centerCube Y).card := by
  classical
  unfold centerCount
  rw [← card_image_of_injective (centerCube Y) ePt_injective]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨hzY, hzlow⟩ := mem_centerCell.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hzY
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hy, ?_, ?_, ?_⟩)
    · have := hzlow 0
      rw [lowZ_ePt_eq_zero_iff] at this
      simpa using this
    · have := hzlow 1
      rw [lowZ_ePt_eq_zero_iff] at this
      simpa using this
    · have := hzlow 2
      rw [lowZ_ePt_eq_zero_iff] at this
      simpa using this
  · intro hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hyY, hP, hQ, hR⟩ := mem_filter.mp hy
    refine mem_centerCell.mpr ⟨mem_image_of_mem _ hyY, ?_⟩
    intro j
    rw [lowZ_ePt_eq_zero_iff]
    fin_cases j
    · simpa using hP
    · simpa using hQ
    · simpa using hR

/-- 臂非空：完整星形每臂有真实点。 -/
theorem armP_pos {Y : Finset (Sq p q r)} (hp : p.Prime) (hY : FullLowStar Y) :
    0 < (armP Y).card := by
  obtain ⟨y, hy, h1, h2, h3⟩ := hY.2.1 1 hp.one_lt one_ne_zero
  apply card_pos.mpr
  exact ⟨y, mem_filter.mpr ⟨hy, h2, h3, by rw [h1]; exact one_ne_zero⟩⟩

theorem armQ_pos {Y : Finset (Sq p q r)} (hq : q.Prime) (hY : FullLowStar Y) :
    0 < (armQ Y).card := by
  obtain ⟨y, hy, h1, h2, h3⟩ := hY.2.2.1 1 hq.one_lt one_ne_zero
  apply card_pos.mpr
  exact ⟨y, mem_filter.mpr ⟨hy, h1, h3, by rw [h2]; exact one_ne_zero⟩⟩

theorem armR_pos {Y : Finset (Sq p q r)} (hr : r.Prime) (hY : FullLowStar Y) :
    0 < (armR Y).card := by
  obtain ⟨y, hy, h1, h2, h3⟩ := hY.2.2.2 1 hr.one_lt one_ne_zero
  apply card_pos.mpr
  exact ⟨y, mem_filter.mpr ⟨hy, h1, h2, by rw [h3]; exact one_ne_zero⟩⟩

/-! ## 纯顶 p ⇒ 偏 p 线（note-217/218 §1） -/

/-- 纯顶 p 比较的 mask 结论：`Y.card = p · aCount 0`、p 臂均匀、
且 `aCount 0 = 中心 + q 臂 + r 臂`（中心片计数）。 -/
theorem pureTopP_mask_data (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hPure : PureTopP X) :
    Y.card = p * aCount (Y.image ePt) 0 ∧
    Uniform (Y.image ePt) 0 ∧
    aCount (Y.image ePt) 0 =
      (centerCube Y).card + (armQ Y).card + (armR Y).card := by
  classical
  obtain ⟨u, hu, u', hu', hother, hlowP, htopP⟩ := hPure
  have hlowQ : lowQ u = lowQ u' := by
    show u.2.1.val % q = u'.2.1.val % q
    rw [hother]
  have hlowR : lowR u = lowR u' := by
    show u.2.2.val % r = u'.2.2.val % r
    rw [hother]
  have hne : u ≠ u' := fun h => htopP (by rw [h])
  obtain ⟨-, huni, hcard⟩ :=
    mask_sq hp hq hr hpq hpr hqr hs hY hu hu' hne hlowP hlowQ hlowR
  have hS : topDiffSet u u' = {0} := by
    ext i
    fin_cases i
    · simp [mem_topDiffSet, htopP]
    · have htopQ : topQ u = topQ u' := by
        show u.2.1.val / q = u'.2.1.val / q
        rw [hother]
      simp [mem_topDiffSet, htopQ]
    · have htopR : topR u = topR u' := by
        show u.2.2.val / r = u'.2.2.val / r
        rw [hother]
      simp [mem_topDiffSet, htopR]
  rw [hS] at huni hcard
  simp only [sum_singleton, Matrix.cons_val_zero] at hcard
  have huni0 : Uniform (Y.image ePt) 0 := huni 0 (by simp)
  refine ⟨hcard, huni0, ?_⟩
  have hpart := card_partition_sq hY
  have harm0 : armTot (Y.image ePt) 0 = (p - 1) * aCount (Y.image ePt) 0 := by
    have h := armTot_uniform huni0
    simpa using h
  rw [armTot_image_ePt_one, armTot_image_ePt_two, centerCount_image_ePt,
    harm0] at hpart
  have hpa : p * aCount (Y.image ePt) 0 =
      aCount (Y.image ePt) 0 + (p - 1) * aCount (Y.image ePt) 0 :=
    mul_eq_add_sub_one_mul hp.pos
  omega

/-- **偏 p 线**（note-217/218 §1）：完整星形对面有纯顶 p 比较时，
每同低位对只差 p 顶位；即每占立方是偏 p 线，其余顶坐标固定。 -/
theorem topQR_eq_of_pureTopP (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hPure : PureTopP X)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hlowP : lowP x = lowP x') (hlowQ : lowQ x = lowQ x')
    (hlowR : lowR x = lowR x') :
    topQ x = topQ x' ∧ topR x = topR x' := by
  classical
  by_cases hne : x = x'
  · rw [hne]; exact ⟨rfl, rfl⟩
  obtain ⟨hN, -, -⟩ := pureTopP_mask_data hp hq hr hpq hpr hqr hs hY hPure
  obtain ⟨hSne, huni, hcard⟩ :=
    mask_sq hp hq hr hpq hpr hqr hs hY hx hx' hne hlowP hlowQ hlowR
  have hpart := card_partition_sq hY
  have harm0 : armTot (Y.image ePt) 0 = (p - 1) * aCount (Y.image ePt) 0 := by
    have h := armTot_uniform
      (pureTopP_mask_data hp hq hr hpq hpr hqr hs hY hPure).2.1
    simpa using h
  have hS : topDiffSet x x' = {0} := by
    apply mask_arith_pure hp hq hr hpq hpr
      (aCount_pos_sq hp hq hr hY 1) (aCount_pos_sq hp hq hr hY 2)
      hN (by rw [hpart, harm0])
      (aCount_le_armTot hp hq hr 1) (aCount_le_armTot hp hq hr 2)
      _ hSne
    · rw [hcard]
      apply sum_congr rfl
      intro i _
      fin_cases i <;> simp
    · intro h1S
      have h := armTot_uniform (huni 1 h1S)
      simpa using h
    · intro h2S
      have h := armTot_uniform (huni 2 h2S)
      simpa using h
  constructor
  · by_contra hcon
    have : (1 : Fin 3) ∈ topDiffSet x x' := by
      rw [mem_topDiffSet]; simpa using hcon
    rw [hS] at this
    simp at this
  · by_contra hcon
    have : (2 : Fin 3) ∈ topDiffSet x x' := by
      rw [mem_topDiffSet]; simpa using hcon
    rw [hS] at this
    simp at this

/-- 占立方含于其任一点的整 p 顶线。 -/
theorem cube_subset_lineP (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hPure : PureTopP X) {x : Sq p q r} (hx : x ∈ X) :
    cube X (lowP x) (lowQ x) (lowR x) ⊆ lineP x := by
  intro y hy
  obtain ⟨hyX, h1, h2, h3⟩ := mem_filter.mp hy
  obtain ⟨htQ, htR⟩ := topQR_eq_of_pureTopP hp hq hr hpq hpr hqr hs hY hPure
    hyX hx h1 h2 h3
  refine mem_image.mpr ⟨topP y, mem_range.mpr (topP_lt hp.pos y), ?_⟩
  unfold shiftTopP
  apply Prod.ext
  · simp only
    rw [← h1, ← coordP_eq_cast y]
  · apply Prod.ext
    · simp only
      rw [coordQ_eq_cast y, coordQ_eq_cast x, h2, htQ]
    · simp only
      rw [coordR_eq_cast y, coordR_eq_cast x, h3, htR]

theorem card_cube_le_p (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hPure : PureTopP X) (a b c : ℕ) :
    (cube X a b c).card ≤ p := by
  classical
  by_cases hempty : (cube X a b c).Nonempty
  · obtain ⟨x, hx⟩ := hempty
    obtain ⟨hxX, h1, h2, h3⟩ := mem_filter.mp hx
    have hsub : cube X a b c ⊆ lineP x := by
      rw [← h1, ← h2, ← h3]
      exact cube_subset_lineP hp hq hr hpq hpr hqr hs hY hPure hxX
    calc (cube X a b c).card ≤ (lineP x).card := card_le_card hsub
      _ = p := card_lineP hp.pos x
  · rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty]
    simp [hp.pos]

/-! ## 型分类（note-219 §1 / 220 §1 / 221 §1 算术） -/

/-- 三重顶差对的 mask 数据：三臂全均匀、中心计数 `m = a+b+c`。 -/
theorem triple_mask_data (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hlowP : lowP x = lowP x') (hlowQ : lowQ x = lowQ x')
    (hlowR : lowR x = lowR x')
    (htP : topP x ≠ topP x') (htQ : topQ x ≠ topQ x')
    (htR : topR x ≠ topR x') :
    Y.card = p * aCount (Y.image ePt) 0 + q * aCount (Y.image ePt) 1 +
        r * aCount (Y.image ePt) 2 ∧
    Uniform (Y.image ePt) 0 ∧ Uniform (Y.image ePt) 1 ∧
    Uniform (Y.image ePt) 2 ∧
    centerCount (Y.image ePt) = aCount (Y.image ePt) 0 +
      aCount (Y.image ePt) 1 + aCount (Y.image ePt) 2 := by
  classical
  have hne : x ≠ x' := fun h => htP (by rw [h])
  obtain ⟨-, huni, hcard⟩ :=
    mask_sq hp hq hr hpq hpr hqr hs hY hx hx' hne hlowP hlowQ hlowR
  have hS : topDiffSet x x' = {0, 1, 2} := by
    ext i
    fin_cases i <;> simp [mem_topDiffSet, htP, htQ, htR]
  rw [hS] at huni hcard
  rw [mask_sum_eq] at hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, or_true, true_or,
    if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hcard
  have huni0 := huni 0 (by simp)
  have huni1 := huni 1 (by simp)
  have huni2 := huni 2 (by simp)
  refine ⟨hcard, huni0, huni1, huni2, ?_⟩
  have hpart := card_partition_sq hY
  have harm0 : armTot (Y.image ePt) 0 = (p - 1) * aCount (Y.image ePt) 0 := by
    simpa using armTot_uniform huni0
  have harm1 : armTot (Y.image ePt) 1 = (q - 1) * aCount (Y.image ePt) 1 := by
    simpa using armTot_uniform huni1
  have harm2 : armTot (Y.image ePt) 2 = (r - 1) * aCount (Y.image ePt) 2 := by
    simpa using armTot_uniform huni2
  rw [harm0, harm1, harm2] at hpart
  have e0 : p * aCount (Y.image ePt) 0 =
      aCount (Y.image ePt) 0 + (p - 1) * aCount (Y.image ePt) 0 :=
    mul_eq_add_sub_one_mul hp.pos
  have e1 : q * aCount (Y.image ePt) 1 =
      aCount (Y.image ePt) 1 + (q - 1) * aCount (Y.image ePt) 1 :=
    mul_eq_add_sub_one_mul hq.pos
  have e2 : r * aCount (Y.image ePt) 2 =
      aCount (Y.image ePt) 2 + (r - 1) * aCount (Y.image ePt) 2 :=
    mul_eq_add_sub_one_mul hr.pos
  omega

/-- 三对型全出现的 mask 算术（note-219 §1 / 221 §1）：
`p·a = q·b = r·c` 且中心计数方程
`m·pqr + (p·a)·pqr = (p·a)·(qr+pr+pq)`。 -/
theorem all_pair_types_data (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (h01 : ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧ topDiffSet x x' = {0, 1})
    (h02 : ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧ topDiffSet x x' = {0, 2})
    (h12 : ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧ topDiffSet x x' = {1, 2}) :
    p * aCount (Y.image ePt) 0 = q * aCount (Y.image ePt) 1 ∧
    p * aCount (Y.image ePt) 0 = r * aCount (Y.image ePt) 2 ∧
    centerCount (Y.image ePt) * (p * q * r) +
        (p * aCount (Y.image ePt) 0) * (p * q * r) =
      (p * aCount (Y.image ePt) 0) * (q * r + p * r + p * q) := by
  classical
  have hpair : ∀ S : Finset (Fin 3), S.Nonempty →
      (∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' ∧ topDiffSet x x' = S) →
      Y.card = ∑ i ∈ S, ![p, q, r] i * aCount (Y.image ePt) i ∧
      ∀ i ∈ S, Uniform (Y.image ePt) i := by
    intro S hSne ⟨x, hx, x', hx', h1, h2, h3, hS⟩
    have hne : x ≠ x' := by
      intro h
      rw [h] at hS
      have : topDiffSet x' x' = ∅ := by
        ext i
        simp [mem_topDiffSet]
      rw [this] at hS
      obtain ⟨i, hi⟩ := hSne
      rw [← hS] at hi
      simp at hi
    obtain ⟨-, huni, hcard⟩ :=
      mask_sq hp hq hr hpq hpr hqr hs hY hx hx' hne h1 h2 h3
    rw [hS] at huni hcard
    exact ⟨hcard, huni⟩
  obtain ⟨hcard01, huni01⟩ := hpair _ (by simp) h01
  obtain ⟨hcard02, huni02⟩ := hpair _ (by simp) h02
  obtain ⟨hcard12, huni12⟩ := hpair _ (by simp) h12
  rw [mask_sum_eq] at hcard01 hcard02 hcard12
  simp at hcard01 hcard02 hcard12
  have hpaqb : p * aCount (Y.image ePt) 0 = q * aCount (Y.image ePt) 1 := by
    omega
  have hparc : p * aCount (Y.image ePt) 0 = r * aCount (Y.image ePt) 2 := by
    omega
  refine ⟨hpaqb, hparc, ?_⟩
  have huni0 := huni01 0 (by simp)
  have huni1 := huni01 1 (by simp)
  have huni2 := huni02 2 (by simp)
  have hpart := card_partition_sq hY
  have harm0 : armTot (Y.image ePt) 0 = (p - 1) * aCount (Y.image ePt) 0 := by
    simpa using armTot_uniform huni0
  have harm1 : armTot (Y.image ePt) 1 = (q - 1) * aCount (Y.image ePt) 1 := by
    simpa using armTot_uniform huni1
  have harm2 : armTot (Y.image ePt) 2 = (r - 1) * aCount (Y.image ePt) 2 := by
    simpa using armTot_uniform huni2
  rw [harm0, harm1, harm2] at hpart
  have e0 : p * aCount (Y.image ePt) 0 =
      aCount (Y.image ePt) 0 + (p - 1) * aCount (Y.image ePt) 0 :=
    mul_eq_add_sub_one_mul hp.pos
  have e1 : q * aCount (Y.image ePt) 1 =
      aCount (Y.image ePt) 1 + (q - 1) * aCount (Y.image ePt) 1 :=
    mul_eq_add_sub_one_mul hq.pos
  have e2 : r * aCount (Y.image ePt) 2 =
      aCount (Y.image ePt) 2 + (r - 1) * aCount (Y.image ePt) 2 :=
    mul_eq_add_sub_one_mul hr.pos
  have hm : centerCount (Y.image ePt) + p * aCount (Y.image ePt) 0 =
      aCount (Y.image ePt) 0 + aCount (Y.image ePt) 1 +
        aCount (Y.image ePt) 2 := by omega
  have hmul := congrArg (· * (p * q * r)) hm
  rw [Nat.add_mul] at hmul
  rw [hmul]
  have f0 : aCount (Y.image ePt) 0 * (p * q * r) =
      (p * aCount (Y.image ePt) 0) * (q * r) := by ring
  have f1 : aCount (Y.image ePt) 1 * (p * q * r) =
      (p * aCount (Y.image ePt) 0) * (p * r) := by
    have : aCount (Y.image ePt) 1 * (p * q * r) =
        (q * aCount (Y.image ePt) 1) * (p * r) := by ring
    rw [this, ← hpaqb]
  have f2 : aCount (Y.image ePt) 2 * (p * q * r) =
      (p * aCount (Y.image ePt) 0) * (p * q) := by
    have : aCount (Y.image ePt) 2 * (p * q * r) =
        (r * aCount (Y.image ePt) 2) * (p * q) := by ring
    rw [this, ← hparc]
  rw [Nat.add_mul, Nat.add_mul, f0, f1, f2]
  ring

/-- 无中心时三对型不能全出现（note-219 §1）：否则
`pqr = qr+pr+pq`，模 p 得 `p ∣ qr`，与不同素数矛盾。 -/
theorem centerless_not_all_pair_types (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (h01 : ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧ topDiffSet x x' = {0, 1})
    (h02 : ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧ topDiffSet x x' = {0, 2})
    (h12 : ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧ topDiffSet x x' = {1, 2}) : False := by
  obtain ⟨-, -, heq⟩ :=
    all_pair_types_data hp hq hr hpq hpr hqr hs hY h01 h02 h12
  rw [centerCount_image_ePt, hcenter, Nat.zero_mul, zero_add] at heq
  have ht : 0 < p * aCount (Y.image ePt) 0 :=
    Nat.mul_pos hp.pos (aCount_pos_sq hp hq hr hY 0)
  have hcancel : p * q * r = q * r + p * r + p * q :=
    Nat.mul_left_cancel ht heq
  have hdvd : p ∣ q * r := by
    have h1 : p ∣ p * q * r := ⟨q * r, by ring⟩
    have h2 : p ∣ p * r + p * q := ⟨r + q, by ring⟩
    rw [hcancel] at h1
    have h3 : q * r = (q * r + p * r + p * q) - (p * r + p * q) := by
      omega
    rw [h3]
    exact Nat.dvd_sub h1 h2
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)

/-- 正中心三对型全出现 ⇒ `pqr < qr+pr+pq`（note-221 §1 中心质量符号）。 -/
theorem all_pair_types_center_pos_lt (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : 0 < (centerCube Y).card)
    (h01 : ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧ topDiffSet x x' = {0, 1})
    (h02 : ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧ topDiffSet x x' = {0, 2})
    (h12 : ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧ topDiffSet x x' = {1, 2}) :
    p * q * r < q * r + p * r + p * q := by
  obtain ⟨-, -, heq⟩ :=
    all_pair_types_data hp hq hr hpq hpr hqr hs hY h01 h02 h12
  rw [centerCount_image_ePt] at heq
  have ht : 0 < p * aCount (Y.image ePt) 0 :=
    Nat.mul_pos hp.pos (aCount_pos_sq hp hq hr hY 0)
  have hlt : (p * aCount (Y.image ePt) 0) * (p * q * r) <
      (p * aCount (Y.image ePt) 0) * (q * r + p * r + p * q) := by
    rw [← heq]
    have : 0 < (centerCube Y).card * (p * q * r) :=
      Nat.mul_pos hcenter (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- 纯顶-free 时同低位对型恰二元或三重型（note-219/220 §1）。 -/
theorem pureFree_card_two_or_triple (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X) (hne : x ≠ x')
    (hlowP : lowP x = lowP x') (hlowQ : lowQ x = lowQ x')
    (hlowR : lowR x = lowR x') :
    (topDiffSet x x').card = 2 ∨
      (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x ≠ topR x') := by
  classical
  by_cases htriple : topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x ≠ topR x'
  · exact Or.inr htriple
  left
  obtain ⟨hSne, -, -⟩ :=
    mask_sq hp hq hr hpq hpr hqr hs hY hx hx' hne hlowP hlowQ hlowR
  have hcard_le : (topDiffSet x x').card ≤ 3 := by
    calc (topDiffSet x x').card ≤ (univ : Finset (Fin 3)).card :=
          card_le_card (subset_univ _)
      _ = 3 := by simp
  have hcard_pos : 0 < (topDiffSet x x').card := card_pos.mpr hSne
  have hcard_ne_three : (topDiffSet x x').card ≠ 3 := by
    intro h3
    apply htriple
    have hS : topDiffSet x x' = univ := eq_univ_of_card _ (by rw [h3]; simp)
    refine ⟨?_, ?_, ?_⟩
    · have : (0 : Fin 3) ∈ topDiffSet x x' := by rw [hS]; exact mem_univ 0
      rwa [mem_topDiffSet] at this
    · have : (1 : Fin 3) ∈ topDiffSet x x' := by rw [hS]; exact mem_univ 1
      rwa [mem_topDiffSet] at this
    · have : (2 : Fin 3) ∈ topDiffSet x x' := by rw [hS]; exact mem_univ 2
      rwa [mem_topDiffSet] at this
  have hcard_ne_one : (topDiffSet x x').card ≠ 1 := by
    intro h1
    obtain ⟨i, hi⟩ := card_eq_one.mp h1
    have hmem : ∀ j : Fin 3, j ∈ topDiffSet x x' ↔ j = i := by
      intro j
      rw [hi]
      simp
    fin_cases i
    · apply hnoP
      have htP : topP x ≠ topP x' := by
        have := (hmem 0).mpr rfl
        rwa [mem_topDiffSet] at this
      have htQ : topQ x = topQ x' := by
        by_contra hcon
        have : (1 : Fin 3) ∈ topDiffSet x x' := by
          rw [mem_topDiffSet]; simpa using hcon
        have := (hmem 1).mp this
        simp at this
      have htR : topR x = topR x' := by
        by_contra hcon
        have : (2 : Fin 3) ∈ topDiffSet x x' := by
          rw [mem_topDiffSet]; simpa using hcon
        have := (hmem 2).mp this
        simp at this
      refine ⟨x, hx, x', hx', ?_, hlowP, htP⟩
      apply Prod.ext
      · rw [coordQ_eq_cast x, coordQ_eq_cast x', hlowQ, htQ]
      · rw [coordR_eq_cast x, coordR_eq_cast x', hlowR, htR]
    · apply hnoQ
      have htQ : topQ x ≠ topQ x' := by
        have := (hmem 1).mpr rfl
        rwa [mem_topDiffSet] at this
      have htP : topP x = topP x' := by
        by_contra hcon
        have : (0 : Fin 3) ∈ topDiffSet x x' := by
          rw [mem_topDiffSet]; simpa using hcon
        have := (hmem 0).mp this
        simp at this
      have htR : topR x = topR x' := by
        by_contra hcon
        have : (2 : Fin 3) ∈ topDiffSet x x' := by
          rw [mem_topDiffSet]; simpa using hcon
        have := (hmem 2).mp this
        simp at this
      refine ⟨x, hx, x', hx', ?_, ?_, hlowQ, htQ⟩
      · rw [coordP_eq_cast x, coordP_eq_cast x', hlowP, htP]
      · rw [coordR_eq_cast x, coordR_eq_cast x', hlowR, htR]
    · apply hnoR
      have htR : topR x ≠ topR x' := by
        have := (hmem 2).mpr rfl
        rwa [mem_topDiffSet] at this
      have htP : topP x = topP x' := by
        by_contra hcon
        have : (0 : Fin 3) ∈ topDiffSet x x' := by
          rw [mem_topDiffSet]; simpa using hcon
        have := (hmem 0).mp this
        simp at this
      have htQ : topQ x = topQ x' := by
        by_contra hcon
        have : (1 : Fin 3) ∈ topDiffSet x x' := by
          rw [mem_topDiffSet]; simpa using hcon
        have := (hmem 1).mp this
        simp at this
      refine ⟨x, hx, x', hx', ?_, ?_, hlowR, htR⟩
      · rw [coordP_eq_cast x, coordP_eq_cast x', hlowP, htP]
      · rw [coordQ_eq_cast x, coordQ_eq_cast x', hlowQ, htQ]
  omega

/-- 三重型出现 ⇒ 全三重型（note-220 §1 triple-only）：任一同低位对
三顶位全不同；故每立方三顶位皆单射。 -/
theorem triple_only (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (htriple : ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧ topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
      topR x ≠ topR x')
    {u u' : Sq p q r} (hu : u ∈ X) (hu' : u' ∈ X) (hne : u ≠ u')
    (hlowP : lowP u = lowP u') (hlowQ : lowQ u = lowQ u')
    (hlowR : lowR u = lowR u') :
    topP u ≠ topP u' ∧ topQ u ≠ topQ u' ∧ topR u ≠ topR u' := by
  classical
  obtain ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ := htriple
  obtain ⟨hcardY, -, -, -, -⟩ :=
    triple_mask_data hp hq hr hpq hpr hqr hs hY hx hx' h1 h2 h3 ht1 ht2 ht3
  obtain ⟨-, -, hcard⟩ :=
    mask_sq hp hq hr hpq hpr hqr hs hY hu hu' hne hlowP hlowQ hlowR
  rw [mask_sum_eq] at hcard
  have hpos0 : 0 < p * aCount (Y.image ePt) 0 :=
    Nat.mul_pos hp.pos (aCount_pos_sq hp hq hr hY 0)
  have hpos1 : 0 < q * aCount (Y.image ePt) 1 :=
    Nat.mul_pos hq.pos (aCount_pos_sq hp hq hr hY 1)
  have hpos2 : 0 < r * aCount (Y.image ePt) 2 :=
    Nat.mul_pos hr.pos (aCount_pos_sq hp hq hr hY 2)
  have hmem0 : (0 : Fin 3) ∈ topDiffSet u u' := by
    by_contra hcon
    rw [if_neg hcon] at hcard
    split at hcard <;> (try split at hcard) <;> omega
  have hmem1 : (1 : Fin 3) ∈ topDiffSet u u' := by
    by_contra hcon
    rw [if_neg hcon] at hcard
    split at hcard <;> (try split at hcard) <;> omega
  have hmem2 : (2 : Fin 3) ∈ topDiffSet u u' := by
    by_contra hcon
    rw [if_neg hcon] at hcard
    split at hcard <;> (try split at hcard) <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [mem_topDiffSet] at hmem0
  · rwa [mem_topDiffSet] at hmem1
  · rwa [mem_topDiffSet] at hmem2

/-- 立方顶位单射 ⇒ 立方大小界（p 轴）。 -/
theorem card_cube_le_of_topP_inj (hp : p.Prime) {X : Finset (Sq p q r)}
    (hinj : ∀ x ∈ X, ∀ x' ∈ X, lowP x = lowP x' → lowQ x = lowQ x' →
      lowR x = lowR x' → x ≠ x' → topP x ≠ topP x')
    (a b c : ℕ) : (cube X a b c).card ≤ p := by
  classical
  have hinjOn : Set.InjOn topP (cube X a b c : Set (Sq p q r)) := by
    intro x hx x' hx' htop
    by_contra hne
    obtain ⟨hxX, h1, h2, h3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, h1', h2', h3'⟩ := mem_filter.mp hx'
    exact hinj x hxX x' hx'X (by rw [h1, h1']) (by rw [h2, h2'])
      (by rw [h3, h3']) hne htop
  calc (cube X a b c).card = ((cube X a b c).image topP).card :=
        (card_image_of_injOn hinjOn).symm
    _ ≤ (range p).card := card_le_card (by
        intro i hi
        obtain ⟨x, -, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (topP_lt hp.pos x))
    _ = p := card_range p

theorem card_cube_le_of_topQ_inj (hq : q.Prime) {X : Finset (Sq p q r)}
    (hinj : ∀ x ∈ X, ∀ x' ∈ X, lowP x = lowP x' → lowQ x = lowQ x' →
      lowR x = lowR x' → x ≠ x' → topQ x ≠ topQ x')
    (a b c : ℕ) : (cube X a b c).card ≤ q := by
  classical
  have hinjOn : Set.InjOn topQ (cube X a b c : Set (Sq p q r)) := by
    intro x hx x' hx' htop
    by_contra hne
    obtain ⟨hxX, h1, h2, h3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, h1', h2', h3'⟩ := mem_filter.mp hx'
    exact hinj x hxX x' hx'X (by rw [h1, h1']) (by rw [h2, h2'])
      (by rw [h3, h3']) hne htop
  calc (cube X a b c).card = ((cube X a b c).image topQ).card :=
        (card_image_of_injOn hinjOn).symm
    _ ≤ (range q).card := card_le_card (by
        intro i hi
        obtain ⟨x, -, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (topQ_lt hq.pos x))
    _ = q := card_range q

theorem card_cube_le_of_topR_inj (hr : r.Prime) {X : Finset (Sq p q r)}
    (hinj : ∀ x ∈ X, ∀ x' ∈ X, lowP x = lowP x' → lowQ x = lowQ x' →
      lowR x = lowR x' → x ≠ x' → topR x ≠ topR x')
    (a b c : ℕ) : (cube X a b c).card ≤ r := by
  classical
  have hinjOn : Set.InjOn topR (cube X a b c : Set (Sq p q r)) := by
    intro x hx x' hx' htop
    by_contra hne
    obtain ⟨hxX, h1, h2, h3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, h1', h2', h3'⟩ := mem_filter.mp hx'
    exact hinj x hxX x' hx'X (by rw [h1, h1']) (by rw [h2, h2'])
      (by rw [h3, h3']) hne htop
  calc (cube X a b c).card = ((cube X a b c).image topR).card :=
        (card_image_of_injOn hinjOn).symm
    _ ≤ (range r).card := card_le_card (by
        intro i hi
        obtain ⟨x, -, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (topR_lt hr.pos x))
    _ = r := card_range r

/-- 无中心纯顶-free（note-219 §1）：每同低位对型恰二元，且有一
公共轴使每立方大小 ≤ 该素数（平面匹配的公共轴）。 -/
theorem centerless_pureFree_cube_bound (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X) :
    (∀ a b c, (cube X a b c).card ≤ p) ∨
    (∀ a b c, (cube X a b c).card ≤ q) ∨
    (∀ a b c, (cube X a b c).card ≤ r) := by
  classical
  have hcard_two : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
      lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
      (topDiffSet x x').card = 2 := by
    intro x hx x' hx' hne h1 h2 h3
    rcases pureFree_card_two_or_triple hp hq hr hpq hpr hqr hs hY
        hnoP hnoQ hnoR hx hx' hne h1 h2 h3 with h | ⟨ht1, ht2, ht3⟩
    · exact h
    · obtain ⟨-, -, -, -, hm⟩ :=
        triple_mask_data hp hq hr hpq hpr hqr hs hY hx hx' h1 h2 h3 ht1 ht2 ht3
      rw [centerCount_image_ePt, hcenter] at hm
      have hpos := aCount_pos_sq hp hq hr hY 0
      omega
  -- 三型不能全出现 ⇒ 一型缺失 ⇒ 公共轴
  by_cases h12 : ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧ topDiffSet x x' = {1, 2}
  · by_cases h02 : ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' ∧ topDiffSet x x' = {0, 2}
    · -- 缺 {0,1} 型（否则三型全出现），公共轴 r
      right; right
      apply card_cube_le_of_topR_inj hr
      intro x hx x' hx' h1 h2 h3 hne htR
      have hcard := hcard_two x hx x' hx' hne h1 h2 h3
      have h2not : (2 : Fin 3) ∉ topDiffSet x x' := by
        rw [mem_topDiffSet]
        simpa using htR
      have hS : topDiffSet x x' = {0, 1} := by
        apply Finset.eq_of_subset_of_card_le _ (by rw [hcard]; simp)
        intro i hi
        fin_cases i
        · simp
        · simp
        · exact absurd hi h2not
      exact centerless_not_all_pair_types hp hq hr hpq hpr hqr hs hY hcenter
        ⟨x, hx, x', hx', h1, h2, h3, hS⟩ h02 h12
    · -- 缺 {0,2} 型，公共轴 q
      right; left
      apply card_cube_le_of_topQ_inj hq
      intro x hx x' hx' h1 h2 h3 hne htQ
      have hcard := hcard_two x hx x' hx' hne h1 h2 h3
      have h1not : (1 : Fin 3) ∉ topDiffSet x x' := by
        rw [mem_topDiffSet]
        simpa using htQ
      have hS : topDiffSet x x' = {0, 2} := by
        apply Finset.eq_of_subset_of_card_le _ (by rw [hcard]; simp)
        intro i hi
        fin_cases i
        · simp
        · exact absurd hi h1not
        · simp
      exact h02 ⟨x, hx, x', hx', h1, h2, h3, hS⟩
  · -- 缺 {1,2} 型，公共轴 p
    left
    apply card_cube_le_of_topP_inj hp
    intro x hx x' hx' h1 h2 h3 hne htP
    have hcard := hcard_two x hx x' hx' hne h1 h2 h3
    have h0not : (0 : Fin 3) ∉ topDiffSet x x' := by
      rw [mem_topDiffSet]
      simpa using htP
    have hS : topDiffSet x x' = {1, 2} := by
      apply Finset.eq_of_subset_of_card_le _ (by rw [hcard]; simp)
      intro i hi
      fin_cases i
      · exact absurd hi h0not
      · simp
      · simp
    exact h12 ⟨x, hx, x', hx', h1, h2, h3, hS⟩

/-! ## 投影块标量机器（note-217 步骤 1–4 标量化） -/

/-- 低位三元组指标。 -/
def cellOf (x : Sq p q r) : Fin p × Fin q × Fin r :=
  (⟨lowP x, lowP_lt (NeZero.pos p) x⟩, ⟨lowQ x, lowQ_lt (NeZero.pos q) x⟩,
    ⟨lowR x, lowR_lt (NeZero.pos r) x⟩)

/-- 指标 lam 的保留立方。 -/
def cellX (X : Finset (Sq p q r)) (lam : Fin p × Fin q × Fin r) :
    Finset (Sq p q r) :=
  cube X lam.1.val lam.2.1.val lam.2.2.val

theorem mem_cellX {X : Finset (Sq p q r)} {lam : Fin p × Fin q × Fin r}
    {x : Sq p q r} :
    x ∈ cellX X lam ↔ x ∈ X ∧ lowP x = lam.1.val ∧ lowQ x = lam.2.1.val ∧
      lowR x = lam.2.2.val := by
  simp [cellX, cube]

theorem cellX_subset (X : Finset (Sq p q r)) (lam : Fin p × Fin q × Fin r) :
    cellX X lam ⊆ X :=
  fun _ hx => (mem_cellX.mp hx).1

theorem cellOf_mem_cellX {X : Finset (Sq p q r)} {x : Sq p q r} (hx : x ∈ X) :
    x ∈ cellX X (cellOf x) :=
  mem_cellX.mpr ⟨hx, rfl, rfl, rfl⟩

theorem sum_cellX (X : Finset (Sq p q r)) (f : Sq p q r → ℂ) :
    ∑ x' ∈ X, f x' = ∑ nu, ∑ x' ∈ cellX X nu, f x' := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := cellOf) (t := univ)
    (fun x _ => mem_univ (cellOf x))]
  apply sum_congr rfl
  intro nu _
  rfl

/-- 指示函数。 -/
def ind (S : Finset (Sq p q r)) (x : Sq p q r) : ℂ :=
  if x ∈ S then 1 else 0

theorem ind_sum {X S : Finset (Sq p q r)} (hS : S ⊆ X) (f : Sq p q r → ℂ) :
    ∑ x' ∈ X, f x' * ind S x' = ∑ x' ∈ S, f x' := by
  classical
  rw [← sum_subset hS (fun x _ hxS => by simp [ind, hxS])]
  apply sum_congr rfl
  intro x hx
  simp [ind, hx]

/-- 源块 `A` 的列投影算子（行空间 `X` 上）。 -/
noncomputable def proj (X A : Finset (Sq p q r)) (v : Sq p q r → ℂ)
    (x : Sq p q r) : ℂ :=
  (X.card : ℂ)⁻¹ * ∑ y ∈ A, productChar x y *
    ∑ x' ∈ X, star (productChar x' y) * v x'

/-- 块标量 `⟨1_lam, P_A 1_mu⟩`。 -/
noncomputable def block (X A : Finset (Sq p q r))
    (lam mu : Fin p × Fin q × Fin r) : ℂ :=
  ∑ x ∈ cellX X lam, proj X A (ind (cellX X mu)) x

theorem block_eq (X A : Finset (Sq p q r)) (lam mu : Fin p × Fin q × Fin r) :
    block X A lam mu = (X.card : ℂ)⁻¹ * ∑ x ∈ cellX X lam, ∑ y ∈ A,
      productChar x y * ∑ x' ∈ cellX X mu, star (productChar x' y) := by
  classical
  unfold block proj
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  congr 1
  apply sum_congr rfl
  intro y _
  congr 1
  rw [← ind_sum (cellX_subset X mu) (fun x' => star (productChar x' y))]

theorem star_productChar_self (x y : Sq p q r) :
    star (productChar x y) * productChar x y = 1 := by
  unfold productChar
  simp only [star_mul]
  have h1 := star_stdAddChar_mul_self (x.1 * y.1)
  have h2 := star_stdAddChar_mul_self (x.2.1 * y.2.1)
  have h3 := star_stdAddChar_mul_self (x.2.2 * y.2.2)
  rw [show star (ZMod.stdAddChar (x.2.2 * y.2.2)) *
        (star (ZMod.stdAddChar (x.2.1 * y.2.1)) *
          star (ZMod.stdAddChar (x.1 * y.1))) *
        (ZMod.stdAddChar (x.1 * y.1) * ZMod.stdAddChar (x.2.1 * y.2.1) *
          ZMod.stdAddChar (x.2.2 * y.2.2)) =
      (star (ZMod.stdAddChar (x.1 * y.1)) * ZMod.stdAddChar (x.1 * y.1)) *
        (star (ZMod.stdAddChar (x.2.1 * y.2.1)) *
          ZMod.stdAddChar (x.2.1 * y.2.1)) *
        (star (ZMod.stdAddChar (x.2.2 * y.2.2)) *
          ZMod.stdAddChar (x.2.2 * y.2.2)) by ring, h1, h2, h3]
  ring

theorem proj_congr {X A : Finset (Sq p q r)} {v v' : Sq p q r → ℂ}
    (h : ∀ x' ∈ X, v x' = v' x') (x : Sq p q r) :
    proj X A v x = proj X A v' x := by
  unfold proj
  congr 1
  apply sum_congr rfl
  intro y _
  congr 1
  apply sum_congr rfl
  intro x' hx'
  rw [h x' hx']

theorem proj_eq_of_char_eq {X A : Finset (Sq p q r)} {v : Sq p q r → ℂ}
    {x x' : Sq p q r} (h : ∀ y ∈ A, productChar x y = productChar x' y) :
    proj X A v x = proj X A v x' := by
  unfold proj
  congr 1
  apply sum_congr rfl
  intro y hy
  rw [h y hy]

theorem proj_union {X A B : Finset (Sq p q r)} (hdisj : Disjoint A B)
    (v : Sq p q r → ℂ) (x : Sq p q r) :
    proj X (A ∪ B) v x = proj X A v x + proj X B v x := by
  unfold proj
  rw [sum_union hdisj, mul_add]

/-- 投影定义方程（定点展开，避免误伤内层投影）。 -/
theorem proj_eq {X A : Finset (Sq p q r)} {v : Sq p q r → ℂ}
    {x : Sq p q r} :
    proj X A v x = (X.card : ℂ)⁻¹ * ∑ y ∈ A, productChar x y *
      ∑ x' ∈ X, star (productChar x' y) * v x' := rfl

/-- 全源投影是恒等（行空间上）。 -/
theorem proj_Y {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (v : Sq p q r → ℂ) {x : Sq p q r} (hx : x ∈ X) :
    proj X Y v x = v x := by
  classical
  have hN : (X.card : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨x, hx⟩).ne'
  have hswap : ∑ y ∈ Y, productChar x y *
        ∑ x' ∈ X, star (productChar x' y) * v x' =
      ∑ x' ∈ X, v x' * ∑ y ∈ Y, star (productChar x' y) * productChar x y := by
    calc ∑ y ∈ Y, productChar x y *
          ∑ x' ∈ X, star (productChar x' y) * v x'
        = ∑ y ∈ Y, ∑ x' ∈ X,
            v x' * (star (productChar x' y) * productChar x y) := by
          apply sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro x' _
          ring
      _ = ∑ x' ∈ X, ∑ y ∈ Y,
            v x' * (star (productChar x' y) * productChar x y) :=
          Finset.sum_comm
      _ = ∑ x' ∈ X, v x' *
            ∑ y ∈ Y, star (productChar x' y) * productChar x y := by
          apply sum_congr rfl
          intro x' _
          rw [Finset.mul_sum]
  have hinner : ∀ x' ∈ X,
      ∑ y ∈ Y, star (productChar x' y) * productChar x y =
        if x' = x then (X.card : ℂ) else 0 := by
    intro x' hx'
    by_cases hxx : x' = x
    · rw [if_pos hxx, hxx]
      rw [sum_congr rfl (g := fun _ => (1 : ℂ))
        (fun y _ => star_productChar_self x y), sum_const, nsmul_eq_mul,
        mul_one, hs.card_eq]
    · rw [if_neg hxx]
      have hgram : Selector.gram productChar Y x' x = 0 :=
        hs.symm.orthogonal x' hx' x hx hxx
      unfold Selector.gram at hgram
      rw [← hgram]
      apply sum_congr rfl
      intro y _
      rw [productChar_comm y x', productChar_comm y x]
  unfold proj
  rw [hswap, sum_congr rfl (fun x' hx' => by rw [hinner x' hx'])]
  have hterm : ∀ x' ∈ X, v x' * (if x' = x then (X.card : ℂ) else 0) =
      if x' = x then (X.card : ℂ) * v x' else 0 := by
    intro x' _
    split
    · ring
    · ring
  rw [sum_congr rfl hterm, Finset.sum_ite_eq' X x (fun x' => (X.card : ℂ) * v x'),
    if_pos hx, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

/-- 投影组合律：`P_A P_B = P_{A∩B}`（源块正交）。 -/
theorem proj_proj_inter {X Y A B : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hA : A ⊆ Y) (hB : B ⊆ Y)
    (v : Sq p q r → ℂ) (x : Sq p q r) :
    proj X A (proj X B v) x = proj X (A ∩ B) v x := by
  classical
  have hN : (X.card : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr hX).ne'
  set w : Sq p q r → ℂ := fun z => ∑ x'' ∈ X, star (productChar x'' z) * v x''
    with hwdef
  have horth : ∀ y ∈ Y, ∀ z ∈ Y,
      ∑ x' ∈ X, star (productChar x' y) * productChar x' z =
        if y = z then (X.card : ℂ) else 0 := by
    intro y hy z hz
    by_cases hyz : y = z
    · rw [if_pos hyz, hyz]
      rw [sum_congr rfl (g := fun _ => (1 : ℂ))
        (fun x' _ => star_productChar_self x' z), sum_const, nsmul_eq_mul,
        mul_one]
    · rw [if_neg hyz]
      exact hs.orthogonal y hy z hz hyz
  have hinner : ∀ y ∈ A,
      ∑ x' ∈ X, star (productChar x' y) * proj X B v x' =
        if y ∈ B then w y else 0 := by
    intro y hyA
    have hyY : y ∈ Y := hA hyA
    have hprojB : ∀ x' : Sq p q r, proj X B v x' =
        (X.card : ℂ)⁻¹ * ∑ z ∈ B, productChar x' z * w z := fun x' => rfl
    calc ∑ x' ∈ X, star (productChar x' y) * proj X B v x'
        = (X.card : ℂ)⁻¹ * ∑ x' ∈ X, ∑ z ∈ B,
            (star (productChar x' y) * productChar x' z) * w z := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro x' _
          rw [hprojB x', mul_comm (star (productChar x' y))
            ((X.card : ℂ)⁻¹ * ∑ z ∈ B, productChar x' z * w z),
            mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          apply sum_congr rfl
          intro z _
          ring
      _ = (X.card : ℂ)⁻¹ * ∑ z ∈ B, ∑ x' ∈ X,
            (star (productChar x' y) * productChar x' z) * w z := by
          rw [Finset.sum_comm]
      _ = (X.card : ℂ)⁻¹ * ∑ z ∈ B,
            (if y = z then (X.card : ℂ) else 0) * w z := by
          congr 1
          apply sum_congr rfl
          intro z hzB
          rw [← Finset.sum_mul, horth y hyY z (hB hzB)]
      _ = if y ∈ B then w y else 0 := by
          have hcollapse : ∑ z ∈ B, (if y = z then (X.card : ℂ) else 0) * w z =
              if y ∈ B then (X.card : ℂ) * w y else 0 := by
            rw [sum_congr rfl (g := fun z =>
              if z = y then (X.card : ℂ) * w z else 0)
              (fun z _ => by
                by_cases h : z = y
                · subst h; simp
                · have h' : y ≠ z := fun e => h e.symm
                  simp [h, h']),
              Finset.sum_ite_eq' B y (fun z => (X.card : ℂ) * w z)]
          rw [hcollapse]
          split
          · rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]
          · ring
  rw [proj_eq (A := A) (v := proj X B v),
    sum_congr rfl (fun y hyA => by rw [hinner y hyA])]
  congr 1
  rw [sum_congr rfl (g := fun y =>
    if y ∈ B then productChar x y * w y else 0)
    (fun y _ => by split <;> simp), ← Finset.sum_filter]
  have hfilter : A.filter (· ∈ B) = A ∩ B := by
    ext y
    simp [and_comm]
  rw [hfilter]

theorem eq_of_mem_cellX_mem {X : Finset (Sq p q r)}
    {lam mu : Fin p × Fin q × Fin r} {x : Sq p q r}
    (hlam : x ∈ cellX X lam) (hmu : x ∈ cellX X mu) : lam = mu := by
  obtain ⟨-, h1, h2, h3⟩ := mem_cellX.mp hlam
  obtain ⟨-, h1', h2', h3'⟩ := mem_cellX.mp hmu
  apply Prod.ext
  · apply Fin.ext
    rw [← h1, h1']
  · apply Prod.ext
    · apply Fin.ext
      rw [← h2, h2']
    · apply Fin.ext
      rw [← h3, h3']

/-- 核在立方内常数 ⇒ 投影在立方上常数，值即块标量除以立方大小。 -/
theorem proj_const_on_cell_of_ker {X A : Finset (Sq p q r)}
    {nu mu : Fin p × Fin q × Fin r}
    (hker : ∀ y ∈ A, ∀ x ∈ cellX X nu, ∀ x' ∈ cellX X nu,
      productChar x y = productChar x' y)
    {x : Sq p q r} (hx : x ∈ cellX X nu) :
    proj X A (ind (cellX X mu)) x =
      block X A nu mu / ((cellX X nu).card : ℂ) := by
  classical
  have hk : ((cellX X nu).card : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨x, hx⟩).ne'
  rw [eq_div_iff hk]
  unfold block
  rw [sum_congr rfl (g := fun _ => proj X A (ind (cellX X mu)) x)
    (fun x' hx' => proj_eq_of_char_eq (fun y hy => hker y hy x' hx' x hx)),
    sum_const, nsmul_eq_mul, mul_comm]

/-- **块组合律**：`∑_nu C_A(lam,nu)·C_B(nu,mu)/k_nu = C_{A∩B}(lam,mu)`，
前提 `P_B 1_mu` 在每立方上常数（归约性）。 -/
theorem block_comp {X Y A B : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hA : A ⊆ Y) (hB : B ⊆ Y)
    {lam mu : Fin p × Fin q × Fin r}
    (hconst : ∀ nu, ∀ x ∈ cellX X nu,
      proj X B (ind (cellX X mu)) x =
        block X B nu mu / ((cellX X nu).card : ℂ)) :
    ∑ nu, block X A lam nu *
        (block X B nu mu / ((cellX X nu).card : ℂ)) =
      block X (A ∩ B) lam mu := by
  classical
  set c : Fin p × Fin q × Fin r → ℂ :=
    fun nu => block X B nu mu / ((cellX X nu).card : ℂ) with hcdef
  have hveq : ∀ x' ∈ X, proj X B (ind (cellX X mu)) x' =
      ∑ nu, c nu * ind (cellX X nu) x' := by
    intro x' hx'
    rw [Finset.sum_eq_single (cellOf x')]
    · rw [hconst (cellOf x') x' (cellOf_mem_cellX hx')]
      simp only [ind, if_pos (cellOf_mem_cellX hx'), mul_one]
      rfl
    · intro nu _ hnu
      have hnot : x' ∉ cellX X nu := by
        intro hmem
        exact hnu (eq_of_mem_cellX_mem (cellOf_mem_cellX hx') hmem).symm
      simp [ind, hnot]
    · simp
  have hproj : ∀ x : Sq p q r,
      proj X A (proj X B (ind (cellX X mu))) x =
        ∑ nu, c nu * proj X A (ind (cellX X nu)) x := by
    intro x
    rw [proj_congr hveq, proj_eq (A := A)
      (v := fun x' => ∑ nu, c nu * ind (cellX X nu) x')]
    have hinner : ∀ y : Sq p q r,
        ∑ x' ∈ X, star (productChar x' y) *
            (∑ nu, c nu * ind (cellX X nu) x') =
          ∑ nu, c nu * ∑ x' ∈ X,
            star (productChar x' y) * ind (cellX X nu) x' := by
      intro y
      calc ∑ x' ∈ X, star (productChar x' y) *
            (∑ nu, c nu * ind (cellX X nu) x')
          = ∑ x' ∈ X, ∑ nu, c nu *
              (star (productChar x' y) * ind (cellX X nu) x') := by
            apply sum_congr rfl
            intro x' _
            rw [Finset.mul_sum]
            apply sum_congr rfl
            intro nu _
            ring
        _ = ∑ nu, ∑ x' ∈ X, c nu *
              (star (productChar x' y) * ind (cellX X nu) x') :=
            Finset.sum_comm
        _ = ∑ nu, c nu * ∑ x' ∈ X,
              star (productChar x' y) * ind (cellX X nu) x' := by
            apply sum_congr rfl
            intro nu _
            rw [Finset.mul_sum]
    rw [sum_congr rfl (fun y _ => by rw [hinner y])]
    calc (X.card : ℂ)⁻¹ * ∑ y ∈ A, productChar x y *
          ∑ nu, c nu * ∑ x' ∈ X,
            star (productChar x' y) * ind (cellX X nu) x'
        = ∑ y ∈ A, ∑ nu, c nu * ((X.card : ℂ)⁻¹ *
            (productChar x y * ∑ x' ∈ X,
              star (productChar x' y) * ind (cellX X nu) x')) := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro y _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply sum_congr rfl
          intro nu _
          ring
      _ = ∑ nu, ∑ y ∈ A, c nu * ((X.card : ℂ)⁻¹ *
            (productChar x y * ∑ x' ∈ X,
              star (productChar x' y) * ind (cellX X nu) x')) :=
          Finset.sum_comm
      _ = ∑ nu, c nu * proj X A (ind (cellX X nu)) x := by
          apply sum_congr rfl
          intro nu _
          rw [proj_eq (A := A) (v := ind (cellX X nu)), Finset.mul_sum,
            Finset.mul_sum]
  calc ∑ nu, block X A lam nu * c nu
      = ∑ nu, c nu * block X A lam nu :=
        sum_congr rfl (fun nu _ => mul_comm _ _)
    _ = ∑ x ∈ cellX X lam, proj X A (proj X B (ind (cellX X mu))) x := by
        rw [sum_congr rfl (g := fun nu => ∑ x ∈ cellX X lam,
          c nu * proj X A (ind (cellX X nu)) x)
          (fun nu _ => by unfold block; rw [Finset.mul_sum]),
          Finset.sum_comm]
        apply sum_congr rfl
        intro x _
        rw [hproj x]
    _ = block X (A ∩ B) lam mu := by
        unfold block
        apply sum_congr rfl
        intro x _
        rw [proj_proj_inter hs hX hA hB]

/-- 三块分拆的块和 = 对角指示（`P_0+P_1+P_2 = I`）。 -/
theorem block_sum_partition {X Y A0 A1 A2 : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hYeq : A0 ∪ A1 ∪ A2 = Y)
    (hdisj01 : Disjoint A0 A1) (hdisj2 : Disjoint (A0 ∪ A1) A2)
    (lam mu : Fin p × Fin q × Fin r) :
    block X A0 lam mu + block X A1 lam mu + block X A2 lam mu =
      if lam = mu then ((cellX X lam).card : ℂ) else 0 := by
  classical
  unfold block
  rw [← sum_add_distrib, ← sum_add_distrib]
  have hterm : ∀ x ∈ cellX X lam,
      proj X A0 (ind (cellX X mu)) x + proj X A1 (ind (cellX X mu)) x +
          proj X A2 (ind (cellX X mu)) x = ind (cellX X mu) x := by
    intro x hx
    have h1 : proj X A0 (ind (cellX X mu)) x +
        proj X A1 (ind (cellX X mu)) x =
        proj X (A0 ∪ A1) (ind (cellX X mu)) x :=
      (proj_union hdisj01 _ x).symm
    have h2 : proj X (A0 ∪ A1) (ind (cellX X mu)) x +
        proj X A2 (ind (cellX X mu)) x =
        proj X Y (ind (cellX X mu)) x := by
      rw [← proj_union hdisj2, hYeq]
    rw [h1, h2]
    exact proj_Y hs _ (cellX_subset X lam hx)
  rw [sum_congr rfl hterm]
  by_cases hlammu : lam = mu
  · rw [if_pos hlammu, ← hlammu]
    rw [sum_congr rfl (g := fun _ => (1 : ℂ))
      (fun x hx => by simp [ind, hx]), sum_const, nsmul_eq_mul, mul_one]
  · rw [if_neg hlammu]
    apply sum_eq_zero
    intro x hx
    have hnot : x ∉ cellX X mu := fun hmem =>
      hlammu (eq_of_mem_cellX_mem hx hmem)
    simp [ind, hnot]

/-- 核在立方内常数 ⇒ 对角块 `k²|A|/N`。 -/
theorem block_diag_of_ker {X A : Finset (Sq p q r)}
    {lam : Fin p × Fin q × Fin r}
    (hker : ∀ y ∈ A, ∀ x ∈ cellX X lam, ∀ x' ∈ cellX X lam,
      productChar x y = productChar x' y) :
    block X A lam lam =
      ((cellX X lam).card ^ 2 * A.card : ℂ) / (X.card : ℂ) := by
  classical
  rw [block_eq]
  have hterm : ∀ x ∈ cellX X lam, ∀ y ∈ A,
      productChar x y * ∑ x' ∈ cellX X lam, star (productChar x' y) =
        ((cellX X lam).card : ℂ) := by
    intro x hx y hy
    rw [sum_congr rfl (g := fun _ => star (productChar x y))
      (fun x' hx' => by rw [hker y hy x hx x' hx'])]
    rw [sum_const, nsmul_eq_mul,
      show productChar x y * (((cellX X lam).card : ℂ) *
          star (productChar x y)) =
        ((cellX X lam).card : ℂ) *
          (productChar x y * star (productChar x y)) by ring,
      show productChar x y * star (productChar x y) = 1 from by
        rw [mul_comm]; exact star_productChar_self x y, mul_one]
  rw [sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => hterm x hx y hy))]
  rw [sum_congr rfl (g := fun _ => (A.card : ℂ) * (cellX X lam).card)
    (fun x _ => by rw [sum_const, nsmul_eq_mul])]
  rw [sum_const, nsmul_eq_mul]
  field_simp

/-- 核逐点消失 ⇒ 块消失（支撑）。 -/
theorem block_eq_zero_of_kernel {X A : Finset (Sq p q r)}
    {lam mu : Fin p × Fin q × Fin r}
    (hker : ∀ x ∈ cellX X lam, ∀ x' ∈ cellX X mu,
      ∑ y ∈ A, productChar x y * star (productChar x' y) = 0) :
    block X A lam mu = 0 := by
  classical
  rw [block_eq]
  rw [sum_eq_zero (fun x hx => ?_), mul_zero]
  calc ∑ y ∈ A, productChar x y *
        ∑ x' ∈ cellX X mu, star (productChar x' y)
      = ∑ y ∈ A, ∑ x' ∈ cellX X mu,
          productChar x y * star (productChar x' y) := by
        apply sum_congr rfl
        intro y _
        rw [Finset.mul_sum]
    _ = ∑ x' ∈ cellX X mu, ∑ y ∈ A,
          productChar x y * star (productChar x' y) := Finset.sum_comm
    _ = 0 := sum_eq_zero (fun x' hx' => hker x hx x' hx')

theorem block_empty_right {X A : Finset (Sq p q r)}
    {lam mu : Fin p × Fin q × Fin r} (hmu : cellX X mu = ∅) :
    block X A lam mu = 0 := by
  classical
  unfold block proj ind
  simp [hmu]

/-- 块自伴：`conj C_A(lam,mu) = C_A(mu,lam)`。 -/
theorem star_block {X A : Finset (Sq p q r)}
    (lam mu : Fin p × Fin q × Fin r) :
    star (block X A lam mu) = block X A mu lam := by
  classical
  rw [block_eq, block_eq]
  simp only [star_mul, star_sum, star_star, star_inv, star_natCast]
  rw [mul_comm]
  congr 1
  · simp
  · rw [sum_congr rfl (fun x _ => sum_congr rfl (fun y _ =>
      Finset.sum_mul _ _ _))]
    calc ∑ x ∈ cellX X lam, ∑ y ∈ A, ∑ x' ∈ cellX X mu,
          productChar x' y * star (productChar x y)
        = ∑ y ∈ A, ∑ x ∈ cellX X lam, ∑ x' ∈ cellX X mu,
            productChar x' y * star (productChar x y) := Finset.sum_comm
      _ = ∑ y ∈ A, ∑ x' ∈ cellX X mu, ∑ x ∈ cellX X lam,
            productChar x' y * star (productChar x y) := by
          apply sum_congr rfl
          intro y _
          exact Finset.sum_comm
      _ = ∑ x' ∈ cellX X mu, ∑ y ∈ A, ∑ x ∈ cellX X lam,
            productChar x' y * star (productChar x y) := Finset.sum_comm
      _ = ∑ x' ∈ cellX X mu, ∑ y ∈ A, productChar x' y *
            ∑ x ∈ cellX X lam, star (productChar x y) :=
          sum_congr rfl (fun x' _ => sum_congr rfl (fun y _ =>
            (Finset.mul_sum _ _ _).symm))

/-- 投影在立方上常数（值相等版）⇒ 值即块标量除以立方大小。 -/
theorem proj_const_on_cell_of_eq {X A : Finset (Sq p q r)}
    {nu mu : Fin p × Fin q × Fin r}
    (heq : ∀ x ∈ cellX X nu, ∀ x' ∈ cellX X nu,
      proj X A (ind (cellX X mu)) x = proj X A (ind (cellX X mu)) x')
    {x : Sq p q r} (hx : x ∈ cellX X nu) :
    proj X A (ind (cellX X mu)) x =
      block X A nu mu / ((cellX X nu).card : ℂ) := by
  classical
  have hk : ((cellX X nu).card : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨x, hx⟩).ne'
  rw [eq_div_iff hk]
  unfold block
  rw [sum_congr rfl (g := fun _ => proj X A (ind (cellX X mu)) x)
    (fun x' hx' => heq x' hx' x hx), sum_const, nsmul_eq_mul, mul_comm]

theorem block_empty_arm {X : Finset (Sq p q r)}
    (lam mu : Fin p × Fin q × Fin r) :
    block X (∅ : Finset (Sq p q r)) lam mu = 0 := by
  classical
  unfold block proj
  simp

/-- 三块指标的块标量。 -/
noncomputable def blockOf (X A0 A1 A2 : Finset (Sq p q r)) (D : Fin 3)
    (lam mu : Fin p × Fin q × Fin r) : ℂ :=
  block X (![A0, A1, A2] D) lam mu

/-- 低位指标的第 D 坐标。 -/
def coordOf (lam : Fin p × Fin q × Fin r) (D : Fin 3) : ℕ :=
  ![lam.1.val, lam.2.1.val, lam.2.2.val] D

theorem eq_of_coordOf_eq {lam mu : Fin p × Fin q × Fin r}
    (h : ∀ D, coordOf lam D = coordOf mu D) : lam = mu := by
  apply Prod.ext
  · apply Fin.ext
    exact h 0
  · apply Prod.ext
    · apply Fin.ext
      exact h 1
    · apply Fin.ext
      exact h 2

set_option maxHeartbeats 1600000 in
/-- **抽象三块分拆定理**（note-217 步骤 1–4 / 218 §1 吸收中心）：
源集分拆为三块 `A0,A1,A2`，满足
* 支撑：`A_D` 核在低位 D 不同时消失；
* 核常数：`A1,A2` 核在每立方内常数（`A0` 由分拆和归约）；
* 计数：`N = p·a`、`|A0| = (p-1)a + c0`、`0 < |A1|,|A2| < a`；
* 立方大小 `k ≤ p`（偏 p 线）。
则每占立方恰 `p` 点且 `c0 = 0`（整 p 周期）。 -/
theorem cube_card_eq_p_of_partition (hp : p.Prime)
    {X Y A0 A1 A2 : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hA0 : A0 ⊆ Y) (hA1 : A1 ⊆ Y) (hA2 : A2 ⊆ Y)
    (hYeq : A0 ∪ A1 ∪ A2 = Y)
    (hdisj01 : Disjoint A0 A1) (hdisj02 : Disjoint A0 A2)
    (hdisj12 : Disjoint A1 A2)
    (hsupp0 : ∀ x ∈ X, ∀ x' ∈ X, lowP x ≠ lowP x' →
      ∑ y ∈ A0, productChar x y * star (productChar x' y) = 0)
    (hsupp1 : ∀ x ∈ X, ∀ x' ∈ X, lowQ x ≠ lowQ x' →
      ∑ y ∈ A1, productChar x y * star (productChar x' y) = 0)
    (hsupp2 : ∀ x ∈ X, ∀ x' ∈ X, lowR x ≠ lowR x' →
      ∑ y ∈ A2, productChar x y * star (productChar x' y) = 0)
    (hker1 : ∀ y ∈ A1, ∀ x ∈ X, ∀ x' ∈ X,
      lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
      productChar x y = productChar x' y)
    (hker2 : ∀ y ∈ A2, ∀ x ∈ X, ∀ x' ∈ X,
      lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
      productChar x y = productChar x' y)
    {a c0 : ℕ} (ha : 0 < a) (hN : X.card = p * a)
    (hA0card : A0.card = (p - 1) * a + c0)
    (hA1pos : 0 < A1.card) (hA2pos : 0 < A2.card)
    (hA1lt : A1.card < a) (hA2lt : A2.card < a)
    (hkle : ∀ lam, (cellX X lam).card ≤ p)
    {lam : Fin p × Fin q × Fin r} (hlam : 0 < (cellX X lam).card) :
    (cellX X lam).card = p ∧ c0 = 0 := by
  classical
  -- 归约性：三块投影在每立方上常数
  have hconst1 : ∀ mu nu, ∀ x ∈ cellX X nu,
      proj X A1 (ind (cellX X mu)) x =
        block X A1 nu mu / ((cellX X nu).card : ℂ) := by
    intro mu nu x hx
    apply proj_const_on_cell_of_ker _ hx
    intro y hy x1 hx1 x2 hx2
    obtain ⟨hx1X, h11, h12, h13⟩ := mem_cellX.mp hx1
    obtain ⟨hx2X, h21, h22, h23⟩ := mem_cellX.mp hx2
    exact hker1 y hy x1 hx1X x2 hx2X (by rw [h11, h21]) (by rw [h12, h22])
      (by rw [h13, h23])
  have hconst2 : ∀ mu nu, ∀ x ∈ cellX X nu,
      proj X A2 (ind (cellX X mu)) x =
        block X A2 nu mu / ((cellX X nu).card : ℂ) := by
    intro mu nu x hx
    apply proj_const_on_cell_of_ker _ hx
    intro y hy x1 hx1 x2 hx2
    obtain ⟨hx1X, h11, h12, h13⟩ := mem_cellX.mp hx1
    obtain ⟨hx2X, h21, h22, h23⟩ := mem_cellX.mp hx2
    exact hker2 y hy x1 hx1X x2 hx2X (by rw [h11, h21]) (by rw [h12, h22])
      (by rw [h13, h23])
  have hproj_sum : ∀ mu, ∀ x ∈ X,
      proj X A0 (ind (cellX X mu)) x + proj X A1 (ind (cellX X mu)) x +
          proj X A2 (ind (cellX X mu)) x = ind (cellX X mu) x := by
    intro mu x hx
    have hdisj2 : Disjoint (A0 ∪ A1) A2 := by
      rw [Finset.disjoint_union_left]
      exact ⟨hdisj02, hdisj12⟩
    have h1 : proj X A0 (ind (cellX X mu)) x +
        proj X A1 (ind (cellX X mu)) x =
        proj X (A0 ∪ A1) (ind (cellX X mu)) x :=
      (proj_union hdisj01 _ x).symm
    have h2 : proj X (A0 ∪ A1) (ind (cellX X mu)) x +
        proj X A2 (ind (cellX X mu)) x =
        proj X Y (ind (cellX X mu)) x := by
      rw [← proj_union hdisj2, hYeq]
    rw [h1, h2]
    exact proj_Y hs _ hx
  have hconst0 : ∀ mu nu, ∀ x ∈ cellX X nu,
      proj X A0 (ind (cellX X mu)) x =
        block X A0 nu mu / ((cellX X nu).card : ℂ) := by
    intro mu nu x hx
    apply proj_const_on_cell_of_eq _ hx
    intro x1 hx1 x2 hx2
    have e1 := hproj_sum mu x1 (cellX_subset X nu hx1)
    have e2 := hproj_sum mu x2 (cellX_subset X nu hx2)
    rw [hconst1 mu nu x1 hx1, hconst2 mu nu x1 hx1] at e1
    rw [hconst1 mu nu x2 hx2, hconst2 mu nu x2 hx2] at e2
    have hind : ind (cellX X mu) x1 = ind (cellX X mu) x2 := by
      by_cases hnumu : nu = mu
      · rw [hnumu] at hx1 hx2
        simp [ind, hx1, hx2]
      · have hnot1 : x1 ∉ cellX X mu := fun hmem =>
          hnumu (eq_of_mem_cellX_mem hx1 hmem)
        have hnot2 : x2 ∉ cellX X mu := fun hmem =>
          hnumu (eq_of_mem_cellX_mem hx2 hmem)
        simp [ind, hnot1, hnot2]
    rw [hind] at e1
    linear_combination e1 - e2
  -- 支撑
  have hsupp : ∀ D lam' mu', coordOf lam' D ≠ coordOf mu' D →
      blockOf X A0 A1 A2 D lam' mu' = 0 := by
    intro D lam' mu' hcoord
    fin_cases D
    · apply block_eq_zero_of_kernel
      intro x hx x' hx'
      obtain ⟨hxX, h1, -, -⟩ := mem_cellX.mp hx
      obtain ⟨hx'X, h1', -, -⟩ := mem_cellX.mp hx'
      apply hsupp0 x hxX x' hx'X
      rw [h1, h1']
      exact hcoord
    · apply block_eq_zero_of_kernel
      intro x hx x' hx'
      obtain ⟨hxX, -, h2, -⟩ := mem_cellX.mp hx
      obtain ⟨hx'X, -, h2', -⟩ := mem_cellX.mp hx'
      apply hsupp1 x hxX x' hx'X
      rw [h2, h2']
      exact hcoord
    · apply block_eq_zero_of_kernel
      intro x hx x' hx'
      obtain ⟨hxX, -, -, h3⟩ := mem_cellX.mp hx
      obtain ⟨hx'X, -, -, h3'⟩ := mem_cellX.mp hx'
      apply hsupp2 x hxX x' hx'X
      rw [h3, h3']
      exact hcoord
  -- 块和
  have hsum : ∀ lam' mu',
      blockOf X A0 A1 A2 0 lam' mu' + blockOf X A0 A1 A2 1 lam' mu' +
          blockOf X A0 A1 A2 2 lam' mu' =
        if lam' = mu' then ((cellX X lam').card : ℂ) else 0 := by
    intro lam' mu'
    have hdisj2 : Disjoint (A0 ∪ A1) A2 := by
      rw [Finset.disjoint_union_left]
      exact ⟨hdisj02, hdisj12⟩
    exact block_sum_partition hs hYeq hdisj01 hdisj2 lam' mu'
  -- 块组合律
  have hcomp : ∀ D E lam' mu',
      ∑ nu, blockOf X A0 A1 A2 D lam' nu *
          (blockOf X A0 A1 A2 E nu mu' / ((cellX X nu).card : ℂ)) =
        if D = E then blockOf X A0 A1 A2 D lam' mu' else 0 := by
    intro D E lam' mu'
    have hconstE : ∀ nu, ∀ x ∈ cellX X nu,
        proj X (![A0, A1, A2] E) (ind (cellX X mu')) x =
          block X (![A0, A1, A2] E) nu mu' / ((cellX X nu).card : ℂ) := by
      fin_cases E
      · exact hconst0 mu'
      · exact hconst1 mu'
      · exact hconst2 mu'
    have hsubD : ![A0, A1, A2] D ⊆ Y := by
      fin_cases D
      · exact hA0
      · exact hA1
      · exact hA2
    have hsubE : ![A0, A1, A2] E ⊆ Y := by
      fin_cases E
      · exact hA0
      · exact hA1
      · exact hA2
    have h := block_comp (lam := lam') (mu := mu') hs hX hsubD hsubE hconstE
    unfold blockOf
    rw [h]
    by_cases hDE : D = E
    · rw [if_pos hDE, hDE, Finset.inter_self]
    · rw [if_neg hDE]
      have hdisj : Disjoint (![A0, A1, A2] D) (![A0, A1, A2] E) := by
        fin_cases D <;> fin_cases E
        · exact absurd rfl hDE
        · exact hdisj01
        · exact hdisj02
        · exact hdisj01.symm
        · exact absurd rfl hDE
        · exact hdisj12
        · exact hdisj02.symm
        · exact hdisj12.symm
        · exact absurd rfl hDE
      rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
      rw [hdisj]
      exact block_empty_arm lam' mu'
  -- 两坐标不同 ⇒ 无耦合
  have hdiff2 : ∀ lam' mu', mu' ≠ lam' →
      (∃ D E, D ≠ E ∧ coordOf lam' D ≠ coordOf mu' D ∧
        coordOf lam' E ≠ coordOf mu' E) →
      ∀ F, blockOf X A0 A1 A2 F lam' mu' = 0 := by
    intro lam' mu' hmu ⟨D, E, hDE, hD, hE⟩ F
    have hsum0 := hsum lam' mu'
    rw [if_neg (Ne.symm hmu)] at hsum0
    have hsD := hsupp D lam' mu' hD
    have hsE := hsupp E lam' mu' hE
    have hDc : D = 0 ∨ D = 1 ∨ D = 2 := by fin_cases D <;> simp
    have hEc : E = 0 ∨ E = 1 ∨ E = 2 := by fin_cases E <;> simp
    have hFc : F = 0 ∨ F = 1 ∨ F = 2 := by fin_cases F <;> simp
    rcases hDc with rfl | rfl | rfl <;> rcases hEc with rfl | rfl | rfl <;>
      rcases hFc with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hDE
        | exact hsD
        | exact hsE
        | linear_combination hsum0 - hsD - hsE
  -- 符号配对：沿 D 耦合 ⇒ 另两块皆非零
  have hsign : ∀ lam' mu' D, mu' ≠ lam' →
      (∀ E, E ≠ D → coordOf lam' E = coordOf mu' E) →
      (∃ F, blockOf X A0 A1 A2 F lam' mu' ≠ 0) →
      ∀ E, E ≠ D → blockOf X A0 A1 A2 E lam' mu' ≠ 0 := by
    intro lam' mu' D hmu honly ⟨F, hF⟩ E hED hE0
    have hcoordD : coordOf lam' D ≠ coordOf mu' D := by
      intro hcon
      apply hmu
      apply eq_of_coordOf_eq
      intro G
      by_cases hGD : G = D
      · rw [hGD]; exact hcon.symm
      · exact (honly G hGD).symm
    have hsD := hsupp D lam' mu' hcoordD
    have hsum0 := hsum lam' mu'
    rw [if_neg (Ne.symm hmu)] at hsum0
    have hDc : D = 0 ∨ D = 1 ∨ D = 2 := by fin_cases D <;> simp
    have hEc : E = 0 ∨ E = 1 ∨ E = 2 := by fin_cases E <;> simp
    have hFc : F = 0 ∨ F = 1 ∨ F = 2 := by fin_cases F <;> simp
    rcases hDc with rfl | rfl | rfl <;> rcases hEc with rfl | rfl | rfl <;>
      rcases hFc with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hED
        | exact hF hsD
        | exact hF hE0
        | (apply hF; linear_combination hsum0 - hsD - hE0)
  -- 耦合方向唯一（单中间立方）
  have hdir_unique : ∀ mu' nu' D E, mu' ≠ lam → nu' ≠ lam → D ≠ E →
      (∀ G, G ≠ D → coordOf lam G = coordOf mu' G) →
      (∀ G, G ≠ E → coordOf lam G = coordOf nu' G) →
      (∃ F, blockOf X A0 A1 A2 F lam mu' ≠ 0) →
      (∃ F, blockOf X A0 A1 A2 F lam nu' ≠ 0) → False := by
    intro mu' nu' D E hmu hnu hDE honlyD honlyE hcoupD hcoupE
    have hcompED := hcomp E D mu' nu'
    rw [if_neg (Ne.symm hDE)] at hcompED
    have hterm_lam : blockOf X A0 A1 A2 E mu' lam *
        (blockOf X A0 A1 A2 D lam nu' / ((cellX X lam).card : ℂ)) ≠ 0 := by
      apply mul_ne_zero
      · have h1 : blockOf X A0 A1 A2 E lam mu' ≠ 0 :=
          hsign lam mu' D hmu honlyD hcoupD E (Ne.symm hDE)
        have h2 : star (blockOf X A0 A1 A2 E lam mu') =
            blockOf X A0 A1 A2 E mu' lam := star_block lam mu'
        intro h0
        apply h1
        have : star (blockOf X A0 A1 A2 E lam mu') = 0 := by
          rw [h2]; exact h0
        simpa using congrArg star this
      · apply div_ne_zero
        · exact hsign lam nu' E hnu honlyE hcoupE D hDE
        · exact_mod_cast hlam.ne'
    have hterm_other : ∀ tau ∈ univ, tau ≠ lam →
        blockOf X A0 A1 A2 E mu' tau *
          (blockOf X A0 A1 A2 D tau nu' / ((cellX X tau).card : ℂ)) = 0 := by
      intro tau _ htau
      by_contra hcon
      have hEne : blockOf X A0 A1 A2 E mu' tau ≠ 0 :=
        fun h0 => hcon (by rw [h0, zero_mul])
      have hDne : blockOf X A0 A1 A2 D tau nu' ≠ 0 := by
        intro h0
        apply hcon
        rw [h0]
        simp
      have hcoordE : coordOf mu' E = coordOf tau E := by
        by_contra hcon2
        exact hEne (hsupp E mu' tau hcon2)
      have hcoordD : coordOf tau D = coordOf nu' D := by
        by_contra hcon2
        exact hDne (hsupp D tau nu' hcon2)
      have hcoordDlam : coordOf tau D = coordOf lam D := by
        rw [hcoordD]
        exact (honlyE D hDE).symm
      have hcoordElam : coordOf tau E = coordOf lam E := by
        rw [← hcoordE]
        exact (honlyD E (Ne.symm hDE)).symm
      apply htau
      apply eq_of_coordOf_eq
      intro G
      by_cases hGD : G = D
      · rw [hGD]; exact hcoordDlam
      by_cases hGE : G = E
      · rw [hGE]; exact hcoordElam
      · by_contra hconG
        -- mu', tau 在 D 与 G 两坐标不同 ⇒ E 块消失，矛盾
        have hmuD : coordOf mu' D ≠ coordOf lam D := by
          intro hcon2
          apply hmu
          apply eq_of_coordOf_eq
          intro G'
          by_cases hG'D : G' = D
          · rw [hG'D]; exact hcon2
          · exact (honlyD G' hG'D).symm
        have hdiffD : coordOf mu' D ≠ coordOf tau D := by
          rw [hcoordDlam]; exact hmuD
        have hdiffG : coordOf mu' G ≠ coordOf tau G := by
          rw [← honlyD G hGD]
          exact fun h => hconG h.symm
        have htaumu : tau ≠ mu' := fun h => hdiffD (by rw [h])
        exact hEne (hdiff2 mu' tau htaumu ⟨D, G, Ne.symm hGD, hdiffD, hdiffG⟩ E)
    rw [Finset.sum_eq_single lam hterm_other
      (fun h => absurd (mem_univ lam) h)] at hcompED
    exact hterm_lam hcompED
    -- 对角值
  have hdiag1 : blockOf X A0 A1 A2 1 lam lam =
      ((cellX X lam).card : ℂ) ^ 2 * (A1.card : ℂ) / (X.card : ℂ) := by
    apply block_diag_of_ker
    intro y hy x hx x' hx'
    obtain ⟨hxX, h11, h12, h13⟩ := mem_cellX.mp hx
    obtain ⟨hx'X, h21, h22, h23⟩ := mem_cellX.mp hx'
    exact hker1 y hy x hxX x' hx'X (by rw [h11, h21]) (by rw [h12, h22])
      (by rw [h13, h23])
  have hdiag2 : blockOf X A0 A1 A2 2 lam lam =
      ((cellX X lam).card : ℂ) ^ 2 * (A2.card : ℂ) / (X.card : ℂ) := by
    apply block_diag_of_ker
    intro y hy x hx x' hx'
    obtain ⟨hxX, h11, h12, h13⟩ := mem_cellX.mp hx
    obtain ⟨hx'X, h21, h22, h23⟩ := mem_cellX.mp hx'
    exact hker2 y hy x hxX x' hx'X (by rw [h11, h21]) (by rw [h12, h22])
      (by rw [h13, h23])
  have hdiag0 : blockOf X A0 A1 A2 0 lam lam =
      ((cellX X lam).card : ℂ) - blockOf X A0 A1 A2 1 lam lam -
        blockOf X A0 A1 A2 2 lam lam := by
    have h := hsum lam lam
    rw [if_pos rfl] at h
    linear_combination h
  -- 对角幂等（无耦合方向）
  have hidem : ∀ D, (∀ mu', mu' ≠ lam → blockOf X A0 A1 A2 D lam mu' = 0) →
      blockOf X A0 A1 A2 D lam lam *
          (blockOf X A0 A1 A2 D lam lam / ((cellX X lam).card : ℂ)) =
        blockOf X A0 A1 A2 D lam lam := by
    intro D hzero
    have h := hcomp D D lam lam
    rw [if_pos rfl, Finset.sum_eq_single lam
      (fun nu _ hnu => by rw [hzero nu hnu, zero_mul])
      (fun h => absurd (mem_univ lam) h)] at h
    exact h
  -- 耦合必沿单一方向
  have hdiffer_only : ∀ mu', mu' ≠ lam →
      (∃ F, blockOf X A0 A1 A2 F lam mu' ≠ 0) →
      ∃ D, ∀ E, E ≠ D → coordOf lam E = coordOf mu' E := by
    intro mu' hmu hcoup
    have hd0 : coordOf lam 1 = coordOf mu' 1 →
        coordOf lam 2 = coordOf mu' 2 →
        ∃ D, ∀ E, E ≠ D → coordOf lam E = coordOf mu' E := by
      intro h1 h2
      exact ⟨0, by
        intro E hE
        have hEc : E = 0 ∨ E = 1 ∨ E = 2 := by fin_cases E <;> simp
        rcases hEc with rfl | rfl | rfl
        · exact absurd rfl hE
        · exact h1
        · exact h2⟩
    have hd1 : coordOf lam 0 = coordOf mu' 0 →
        coordOf lam 2 = coordOf mu' 2 →
        ∃ D, ∀ E, E ≠ D → coordOf lam E = coordOf mu' E := by
      intro h0 h2
      exact ⟨1, by
        intro E hE
        have hEc : E = 0 ∨ E = 1 ∨ E = 2 := by fin_cases E <;> simp
        rcases hEc with rfl | rfl | rfl
        · exact h0
        · exact absurd rfl hE
        · exact h2⟩
    have hd2 : coordOf lam 0 = coordOf mu' 0 →
        coordOf lam 1 = coordOf mu' 1 →
        ∃ D, ∀ E, E ≠ D → coordOf lam E = coordOf mu' E := by
      intro h0 h1
      exact ⟨2, by
        intro E hE
        have hEc : E = 0 ∨ E = 1 ∨ E = 2 := by fin_cases E <;> simp
        rcases hEc with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact absurd rfl hE⟩
    have hc01 : coordOf lam 0 ≠ coordOf mu' 0 →
        coordOf lam 1 ≠ coordOf mu' 1 →
        ∃ D, ∀ E, E ≠ D → coordOf lam E = coordOf mu' E := by
      intro h0 h1
      obtain ⟨F, hF⟩ := hcoup
      exact absurd (hdiff2 lam mu' hmu ⟨0, 1, by decide, h0, h1⟩ F) hF
    have hc02 : coordOf lam 0 ≠ coordOf mu' 0 →
        coordOf lam 2 ≠ coordOf mu' 2 →
        ∃ D, ∀ E, E ≠ D → coordOf lam E = coordOf mu' E := by
      intro h0 h2
      obtain ⟨F, hF⟩ := hcoup
      exact absurd (hdiff2 lam mu' hmu ⟨0, 2, by decide, h0, h2⟩ F) hF
    have hc12 : coordOf lam 1 ≠ coordOf mu' 1 →
        coordOf lam 2 ≠ coordOf mu' 2 →
        ∃ D, ∀ E, E ≠ D → coordOf lam E = coordOf mu' E := by
      intro h1 h2
      obtain ⟨F, hF⟩ := hcoup
      exact absurd (hdiff2 lam mu' hmu ⟨1, 2, by decide, h1, h2⟩ F) hF
    by_cases h0 : coordOf lam 0 = coordOf mu' 0 <;>
      by_cases h1 : coordOf lam 1 = coordOf mu' 1 <;>
      by_cases h2 : coordOf lam 2 = coordOf mu' 2 <;>
      first
        | exact hd0 h1 h2
        | exact hd1 h0 h2
        | exact hd2 h0 h1
        | exact hc01 h0 h1
        | exact hc02 h0 h2
        | exact hc12 h1 h2
  -- 沿 D∈{1,2} 有耦合 ⇒ D 块无耦合（方向唯一）
  have hzero_of_dir : ∀ D, D = 1 ∨ D = 2 →
      (∃ mu', mu' ≠ lam ∧ (∃ F, blockOf X A0 A1 A2 F lam mu' ≠ 0) ∧
        ∀ E, E ≠ D → coordOf lam E = coordOf mu' E) →
      ∀ mu', mu' ≠ lam → blockOf X A0 A1 A2 D lam mu' = 0 := by
    intro D _ ⟨mu0, hmu0, hcoup0, honly0⟩ mu' hmu'
    by_cases hcoup : ∃ F, blockOf X A0 A1 A2 F lam mu' ≠ 0
    · obtain ⟨D', honly'⟩ := hdiffer_only mu' hmu' hcoup
      by_cases hDD' : D' = D
      · subst hDD'
        apply hsupp D' lam mu'
        intro hcon
        apply hmu'
        apply eq_of_coordOf_eq
        intro G
        by_cases hGD : G = D'
        · rw [hGD]; exact hcon.symm
        · exact (honly' G hGD).symm
      · exact absurd (hdir_unique mu0 mu' D D' hmu0 hmu' (Ne.symm hDD')
          honly0 honly' hcoup0 hcoup) (by simp)
    · push_neg at hcoup
      exact hcoup D
  -- 对角实分析
  set k : ℕ := (cellX X lam).card with hkdef
  have hkpos : 0 < k := hlam
  have hkle' : k ≤ p := hkle lam
  have hpa_pos : (0 : ℝ) < p * a :=
    mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast ha)
  have hb01_of_idem : ∀ b : ℝ,
      ((k * b : ℝ) : ℂ) * (((k * b : ℝ) : ℂ) / (k : ℂ)) =
        ((k * b : ℝ) : ℂ) → b = 0 ∨ b = 1 := by
    intro b hb
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
    have hbR : (k * b) * ((k * b) / k) = k * b := by
      have h := hb
      push_cast at h
      exact_mod_cast h
    have h2 : b ^ 2 = b := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hkR)
      have h3 : (k : ℝ) ^ 2 * b ^ 2 = (k : ℝ) ^ 2 * b := by
        field_simp at hbR
        nlinarith [hbR]
      calc (k : ℝ) ^ 2 * b ^ 2 = (k : ℝ) ^ 2 * b := h3
        _ = (k : ℝ) ^ 2 * b := rfl
    have h3 : b * (b - 1) = 0 := by
      have : b * (b - 1) = b ^ 2 - b := by ring
      rw [this, h2, sub_self]
    rcases mul_eq_zero.mp h3 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hdiag1_real : blockOf X A0 A1 A2 1 lam lam =
      ((k * (k * A1.card / (p * a)) : ℝ) : ℂ) := by
    rw [hdiag1, hN]
    push_cast
    field_simp
  have hdiag2_real : blockOf X A0 A1 A2 2 lam lam =
      ((k * (k * A2.card / (p * a)) : ℝ) : ℂ) := by
    rw [hdiag2, hN]
    push_cast
    field_simp
  have hb1_bounds : 0 < (k : ℝ) * A1.card / (p * a) ∧
      (k : ℝ) * A1.card / (p * a) < 1 := by
    constructor
    · apply div_pos _ hpa_pos
      positivity
    · rw [div_lt_one hpa_pos]
      have hnat : k * A1.card < p * a :=
        lt_of_le_of_lt (Nat.mul_le_mul_right A1.card hkle')
          ((Nat.mul_lt_mul_left hp.pos).mpr hA1lt)
      exact_mod_cast hnat
  have hb2_bounds : 0 < (k : ℝ) * A2.card / (p * a) ∧
      (k : ℝ) * A2.card / (p * a) < 1 := by
    constructor
    · apply div_pos _ hpa_pos
      positivity
    · rw [div_lt_one hpa_pos]
      have hnat : k * A2.card < p * a :=
        lt_of_le_of_lt (Nat.mul_le_mul_right A2.card hkle')
          ((Nat.mul_lt_mul_left hp.pos).mpr hA2lt)
      exact_mod_cast hnat
  by_cases hdir1 : ∃ mu', mu' ≠ lam ∧
      (∃ F, blockOf X A0 A1 A2 F lam mu' ≠ 0) ∧
      ∀ E, E ≠ 1 → coordOf lam E = coordOf mu' E
  · have hid := hidem 1 (hzero_of_dir 1 (Or.inl rfl) hdir1)
    rw [hdiag1_real] at hid
    rcases hb01_of_idem _ hid with h | h <;> linarith [hb1_bounds.1, hb1_bounds.2]
  by_cases hdir2 : ∃ mu', mu' ≠ lam ∧
      (∃ F, blockOf X A0 A1 A2 F lam mu' ≠ 0) ∧
      ∀ E, E ≠ 2 → coordOf lam E = coordOf mu' E
  · have hid := hidem 2 (hzero_of_dir 2 (Or.inr rfl) hdir2)
    rw [hdiag2_real] at hid
    rcases hb01_of_idem _ hid with h | h <;> linarith [hb2_bounds.1, hb2_bounds.2]
  -- 无 1/2 方向耦合 ⇒ 0 块无耦合 ⇒ 对角幂等给出 k = p, c0 = 0
  have hzero0 : ∀ mu', mu' ≠ lam → blockOf X A0 A1 A2 0 lam mu' = 0 := by
    intro mu' hmu'
    by_cases hcoup : ∃ F, blockOf X A0 A1 A2 F lam mu' ≠ 0
    · obtain ⟨D, honly⟩ := hdiffer_only mu' hmu' hcoup
      have hDc : D = 0 ∨ D = 1 ∨ D = 2 := by fin_cases D <;> simp
      rcases hDc with rfl | rfl | rfl
      · apply hsupp 0 lam mu'
        intro hcon
        apply hmu'
        apply eq_of_coordOf_eq
        intro G
        by_cases hG0 : G = 0
        · rw [hG0]; exact hcon.symm
        · exact (honly G hG0).symm
      · exact absurd ⟨mu', hmu', hcoup, honly⟩ hdir1
      · exact absurd ⟨mu', hmu', hcoup, honly⟩ hdir2
    · push_neg at hcoup
      exact hcoup 0
  have hid := hidem 0 hzero0
  have hdiag0_real : blockOf X A0 A1 A2 0 lam lam =
      ((k * (1 - ((k : ℝ) * A1.card / (p * a) +
        (k : ℝ) * A2.card / (p * a))) : ℝ) : ℂ) := by
    rw [hdiag0, hdiag1_real, hdiag2_real]
    push_cast
    ring
  rw [hdiag0_real] at hid
  have hcardpart : A0.card + A1.card + A2.card = X.card := by
    have hdisj2 : Disjoint (A0 ∪ A1) A2 := by
      rw [Finset.disjoint_union_left]
      exact ⟨hdisj02, hdisj12⟩
    have h1 : (A0 ∪ A1 ∪ A2).card = A0.card + A1.card + A2.card := by
      rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj01]
    rw [hYeq] at h1
    rw [← h1, hs.card_eq]
  have hsum_a : A1.card + A2.card + c0 = a := by
    rw [hA0card, hN] at hcardpart
    have hpa : p * a = a + (p - 1) * a := mul_eq_add_sub_one_mul hp.pos
    omega
  rcases hb01_of_idem _ hid with hb0 | hb0
  · -- b0 = 0 ⇒ k·(A1+A2) = p·a ⇒ k = p, c0 = 0
    have hbsum : (k : ℝ) * A1.card / (p * a) +
        (k : ℝ) * A2.card / (p * a) = 1 := by linear_combination -hb0
    have hknat : k * (A1.card + A2.card) = p * a := by
      have hreal : (k : ℝ) * (A1.card + A2.card) = p * a := by
        have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
        have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
        have hpa_ne : (p : ℝ) * a ≠ 0 := mul_ne_zero hpR haR
        calc (k : ℝ) * (A1.card + A2.card)
            = ((k : ℝ) * A1.card / (p * a) +
                (k : ℝ) * A2.card / (p * a)) * (p * a) := by
              field_simp
          _ = p * a := by rw [hbsum]; ring
      exact_mod_cast hreal
    have hk_eq_p : k = p := by
      by_contra hne
      have hklt : k < p := lt_of_le_of_ne hkle' hne
      have hle : k * (A1.card + A2.card) ≤ k * a :=
        Nat.mul_le_mul_left k (by omega)
      have hlt : k * a < p * a := (Nat.mul_lt_mul_right ha).mpr hklt
      omega
    refine ⟨hk_eq_p, ?_⟩
    rw [hk_eq_p] at hknat
    have hsum_eq : A1.card + A2.card = a :=
      Nat.mul_left_cancel hp.pos hknat
    omega
  · -- b0 = 1 ⇒ b1 + b2 = 0，与 b1 > 0 矛盾
    have : (k : ℝ) * A1.card / (p * a) +
        (k : ℝ) * A2.card / (p * a) = 0 := by linear_combination -hb0
    linarith [hb1_bounds.1, hb2_bounds.1]

/-! ## 核常数与支撑（臂 / 中心线） -/

theorem factorP_eq_of_lowP_zero {x x' y : Sq p q r}
    (hy : lowP y = 0) (hx : lowP x = lowP x') :
    ZMod.stdAddChar (x.1 * y.1) = ZMod.stdAddChar (x'.1 * y.1) := by
  have hy1 : y.1 = ((p * topP y : ℕ) : ZMod (p ^ 2)) := by
    rw [coordP_eq_cast y, hy]
    simp
  rw [hy1, mul_comm x.1, mul_comm x'.1, stdAddChar_top_mul,
    stdAddChar_top_mul, show x.1.val % p = lowP x from rfl,
    show x'.1.val % p = lowP x' from rfl, hx]

theorem factorQ_eq_of_lowQ_zero {x x' y : Sq p q r}
    (hy : lowQ y = 0) (hx : lowQ x = lowQ x') :
    ZMod.stdAddChar (x.2.1 * y.2.1) = ZMod.stdAddChar (x'.2.1 * y.2.1) := by
  have hy1 : y.2.1 = ((q * topQ y : ℕ) : ZMod (q ^ 2)) := by
    rw [coordQ_eq_cast y, hy]
    simp
  rw [hy1, mul_comm x.2.1, mul_comm x'.2.1, stdAddChar_top_mul,
    stdAddChar_top_mul, show x.2.1.val % q = lowQ x from rfl,
    show x'.2.1.val % q = lowQ x' from rfl, hx]

theorem factorR_eq_of_lowR_zero {x x' y : Sq p q r}
    (hy : lowR y = 0) (hx : lowR x = lowR x') :
    ZMod.stdAddChar (x.2.2 * y.2.2) = ZMod.stdAddChar (x'.2.2 * y.2.2) := by
  have hy1 : y.2.2 = ((r * topR y : ℕ) : ZMod (r ^ 2)) := by
    rw [coordR_eq_cast y, hy]
    simp
  rw [hy1, mul_comm x.2.2, mul_comm x'.2.2, stdAddChar_top_mul,
    stdAddChar_top_mul, show x.2.2.val % r = lowR x from rfl,
    show x'.2.2.val % r = lowR x' from rfl, hx]

/-- 中心点核只依赖低位。 -/
theorem productChar_eq_of_center {x x' y : Sq p q r}
    (hyP : lowP y = 0) (hyQ : lowQ y = 0) (hyR : lowR y = 0)
    (hxP : lowP x = lowP x') (hxQ : lowQ x = lowQ x')
    (hxR : lowR x = lowR x') :
    productChar x y = productChar x' y := by
  unfold productChar
  rw [factorP_eq_of_lowP_zero hyP hxP, factorQ_eq_of_lowQ_zero hyQ hxQ,
    factorR_eq_of_lowR_zero hyR hxR]

/-- q 臂核在偏 p 线立方内常数。 -/
theorem productChar_eq_of_armQ {x x' y : Sq p q r}
    (hyP : lowP y = 0) (hyR : lowR y = 0)
    (hxP : lowP x = lowP x') (hxQ : lowQ x = lowQ x')
    (hxR : lowR x = lowR x') (htQ : topQ x = topQ x') :
    productChar x y = productChar x' y := by
  unfold productChar
  have hQ : x.2.1 = x'.2.1 := by
    rw [coordQ_eq_cast x, coordQ_eq_cast x', hxQ, htQ]
  rw [factorP_eq_of_lowP_zero hyP hxP, hQ,
    factorR_eq_of_lowR_zero hyR hxR]

/-- r 臂核在偏 p 线立方内常数。 -/
theorem productChar_eq_of_armR {x x' y : Sq p q r}
    (hyP : lowP y = 0) (hyQ : lowQ y = 0)
    (hxP : lowP x = lowP x') (hxQ : lowQ x = lowQ x')
    (hxR : lowR x = lowR x') (htR : topR x = topR x') :
    productChar x y = productChar x' y := by
  unfold productChar
  have hR : x.2.2 = x'.2.2 := by
    rw [coordR_eq_cast x, coordR_eq_cast x', hxR, htR]
  rw [factorP_eq_of_lowP_zero hyP hxP, factorQ_eq_of_lowQ_zero hyQ hxQ, hR]

/-- p 臂核支撑：低位 p 不同 ⇒ 核和消失（相对基 + 星形片识别）。 -/
theorem kernel_armP_zero (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hlow : lowP x ≠ lowP x') :
    ∑ y ∈ armP Y, productChar x y * star (productChar x' y) = 0 := by
  classical
  have hne : x' ≠ x := fun h => hlow (by rw [h])
  have hz : Selector.gram productChar Y x' x = 0 :=
    hs.symm.orthogonal x' hx' x hx hne
  rw [← sum_fiberwise_of_maps_to (g := lowP) (t := range p)
    (fun y _ => mem_range.mpr (lowP_lt hp.pos y))]
  apply sum_eq_zero
  intro a ha
  rw [mem_range] at ha
  by_cases ha0 : a = 0
  · subst ha0
    have hempty : (armP Y).filter (fun y => lowP y = 0) = ∅ := by
      ext y
      simp only [mem_filter, armP, Finset.notMem_empty, iff_false]
      rintro ⟨⟨-, -, -, hne0⟩, h0⟩
      exact hne0 h0
    rw [hempty]
    simp
  · have hfilter : (armP Y).filter (fun y => lowP y = a) =
        Y.filter (fun y => lowP y = a) := by
      ext y
      simp only [mem_filter, armP]
      constructor
      · rintro ⟨⟨hy, -, -, -⟩, hlow'⟩
        exact ⟨hy, hlow'⟩
      · rintro ⟨hy, hlow'⟩
        refine ⟨⟨hy, ?_, ?_, by rw [hlow']; exact ha0⟩, hlow'⟩
        · rcases hY y hy with ⟨hP, -⟩ | ⟨hP, -⟩ | ⟨hQ, -⟩
          · exact absurd (hlow' ▸ hP) ha0
          · exact absurd (hlow' ▸ hP) ha0
          · exact hQ
        · rcases hY y hy with ⟨hP, -⟩ | ⟨hP, -⟩ | ⟨-, hR⟩
          · exact absurd (hlow' ▸ hP) ha0
          · exact absurd (hlow' ▸ hP) ha0
          · exact hR
    rw [hfilter]
    have hgram := gram_filter_lowP hp hq hr hpq hpr hz
      (fun h => hlow h.symm) ha
    unfold Selector.gram at hgram
    rw [← hgram]
    apply sum_congr rfl
    intro y _
    rw [productChar_comm y x', productChar_comm y x, mul_comm]

theorem kernel_armQ_zero (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hlow : lowQ x ≠ lowQ x') :
    ∑ y ∈ armQ Y, productChar x y * star (productChar x' y) = 0 := by
  classical
  have hne : x' ≠ x := fun h => hlow (by rw [h])
  have hz : Selector.gram productChar Y x' x = 0 :=
    hs.symm.orthogonal x' hx' x hx hne
  rw [← sum_fiberwise_of_maps_to (g := lowQ) (t := range q)
    (fun y _ => mem_range.mpr (lowQ_lt hq.pos y))]
  apply sum_eq_zero
  intro a ha
  rw [mem_range] at ha
  by_cases ha0 : a = 0
  · subst ha0
    have hempty : (armQ Y).filter (fun y => lowQ y = 0) = ∅ := by
      ext y
      simp only [mem_filter, armQ, Finset.notMem_empty, iff_false]
      rintro ⟨⟨-, -, -, hne0⟩, h0⟩
      exact hne0 h0
    rw [hempty]
    simp
  · have hfilter : (armQ Y).filter (fun y => lowQ y = a) =
        Y.filter (fun y => lowQ y = a) := by
      ext y
      simp only [mem_filter, armQ]
      constructor
      · rintro ⟨⟨hy, -, -, -⟩, hlow'⟩
        exact ⟨hy, hlow'⟩
      · rintro ⟨hy, hlow'⟩
        refine ⟨⟨hy, ?_, ?_, by rw [hlow']; exact ha0⟩, hlow'⟩
        · rcases hY y hy with ⟨hP, hQ⟩ | ⟨hP, -⟩ | ⟨hQ, -⟩
          · exact absurd (hlow' ▸ hQ) ha0
          · exact hP
          · exact absurd (hlow' ▸ hQ) ha0
        · rcases hY y hy with ⟨-, hQ⟩ | ⟨-, hR⟩ | ⟨hQ, -⟩
          · exact absurd (hlow' ▸ hQ) ha0
          · exact hR
          · exact absurd (hlow' ▸ hQ) ha0
    rw [hfilter]
    have hgram := gram_filter_lowQ hp hq hr hpq hqr hz
      (fun h => hlow h.symm) ha
    unfold Selector.gram at hgram
    rw [← hgram]
    apply sum_congr rfl
    intro y _
    rw [productChar_comm y x', productChar_comm y x, mul_comm]

theorem kernel_armR_zero (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hlow : lowR x ≠ lowR x') :
    ∑ y ∈ armR Y, productChar x y * star (productChar x' y) = 0 := by
  classical
  have hne : x' ≠ x := fun h => hlow (by rw [h])
  have hz : Selector.gram productChar Y x' x = 0 :=
    hs.symm.orthogonal x' hx' x hx hne
  rw [← sum_fiberwise_of_maps_to (g := lowR) (t := range r)
    (fun y _ => mem_range.mpr (lowR_lt hr.pos y))]
  apply sum_eq_zero
  intro a ha
  rw [mem_range] at ha
  by_cases ha0 : a = 0
  · subst ha0
    have hempty : (armR Y).filter (fun y => lowR y = 0) = ∅ := by
      ext y
      simp only [mem_filter, armR, Finset.notMem_empty, iff_false]
      rintro ⟨⟨-, -, -, hne0⟩, h0⟩
      exact hne0 h0
    rw [hempty]
    simp
  · have hfilter : (armR Y).filter (fun y => lowR y = a) =
        Y.filter (fun y => lowR y = a) := by
      ext y
      simp only [mem_filter, armR]
      constructor
      · rintro ⟨⟨hy, -, -, -⟩, hlow'⟩
        exact ⟨hy, hlow'⟩
      · rintro ⟨hy, hlow'⟩
        refine ⟨⟨hy, ?_, ?_, by rw [hlow']; exact ha0⟩, hlow'⟩
        · rcases hY y hy with ⟨hP, -⟩ | ⟨hP, hR⟩ | ⟨-, hR⟩
          · exact hP
          · exact absurd (hlow' ▸ hR) ha0
          · exact absurd (hlow' ▸ hR) ha0
        · rcases hY y hy with ⟨-, hQ⟩ | ⟨-, hR⟩ | ⟨hQ, hR⟩
          · exact hQ
          · exact absurd (hlow' ▸ hR) ha0
          · exact absurd (hlow' ▸ hR) ha0
    rw [hfilter]
    have hgram := gram_filter_lowR hp hq hr hpr hqr hz
      (fun h => hlow h.symm) ha
    unfold Selector.gram at hgram
    rw [← hgram]
    apply sum_congr rfl
    intro y _
    rw [productChar_comm y x', productChar_comm y x, mul_comm]

/-- 几何和因子消失：不同低位标签的顶线相位和为零。 -/
theorem geom_factor_zero {ell a b : ℕ} [NeZero ell] (hell : ell.Prime)
    (ha : a < ell) (hb : b < ell) (hne : a ≠ b) (C : ℂ) :
    ∑ i ∈ range ell, C * ((ZMod.stdAddChar (1 : ZMod ell)) ^ (i * a) *
      star ((ZMod.stdAddChar (1 : ZMod ell)) ^ (i * b))) = 0 := by
  classical
  set zeta : ℂ := ZMod.stdAddChar (1 : ZMod ell) with hzetadef
  set e : ℕ := a + (ell - b) with hedef
  have he_pos : 0 < e := by omega
  have he_lt : e < 2 * ell := by omega
  have he_ne : e ≠ ell := by
    intro h
    apply hne
    omega
  have hcop : Nat.Coprime e ell := by
    apply Nat.Coprime.symm
    rw [hell.coprime_iff_not_dvd]
    rintro ⟨t, ht⟩
    have ht1 : t = 1 := by
      rcases t with _ | _ | t
      · simp at ht
        omega
      · rfl
      · have hle : 2 * ell ≤ ell * (t + 2) := by
          rw [mul_comm 2 ell]
          exact Nat.mul_le_mul_left ell (by omega)
        exact absurd (ht ▸ he_lt) (not_lt.mpr hle)
    rw [ht1, mul_one] at ht
    exact he_ne ht
  have hprim : IsPrimitiveRoot (zeta ^ e) ell :=
    (CoarseChar.prim ell).pow_of_coprime e hcop
  have hfactor : ∀ i : ℕ, zeta ^ (i * a) * star (zeta ^ (i * b)) =
      (zeta ^ e) ^ i := by
    intro i
    have hstar : star (zeta ^ (i * b)) = (zeta ^ (i * b))⁻¹ := by
      have h1 : zeta ^ (i * b) = ZMod.stdAddChar ((i * b : ℕ) : ZMod ell) := by
        rw [stdAddChar_natCast_pow]
      rw [h1]
      exact eq_inv_of_mul_eq_one_left (star_stdAddChar_mul_self _)
    have hpow : zeta ^ (i * (ell - b)) = (zeta ^ (i * b))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add]
      have hsum : i * (ell - b) + i * b = i * ell := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have hzeta_pow : zeta ^ ell = 1 := (CoarseChar.prim ell).pow_eq_one
      rw [hsum, mul_comm i ell, pow_mul, hzeta_pow, one_pow]
    calc zeta ^ (i * a) * star (zeta ^ (i * b))
        = zeta ^ (i * a) * zeta ^ (i * (ell - b)) := by rw [hstar, ← hpow]
      _ = (zeta ^ e) ^ i := by
          rw [← pow_add, ← pow_mul]
          congr 2
          rw [hedef]
          ring
  rw [sum_congr rfl (g := fun i => C * (zeta ^ e) ^ i)
    (fun i _ => by rw [hfactor i]), ← Finset.mul_sum,
    hprim.geom_sum_eq_zero hell.one_lt, mul_zero]

/-- 中心 p 线核支撑：低位 p 不同 ⇒ 核和消失。 -/
theorem kernel_lineP_zero (hp : p.Prime) {z x x' : Sq p q r}
    (hz : lowP z = 0) (hlow : lowP x ≠ lowP x') :
    ∑ y ∈ lineP z, productChar x y * star (productChar x' y) = 0 := by
  classical
  unfold lineP
  rw [sum_image (fun i hi j hj h => by
    simp only [Finset.mem_coe, mem_range] at hi hj
    have htop := congrArg topP h
    rwa [topP_shiftTopP hp.pos z hi, topP_shiftTopP hp.pos z hj] at htop)]
  have hterm : ∀ i : ℕ, productChar x (shiftTopP z i) *
        star (productChar x' (shiftTopP z i)) =
      (ZMod.stdAddChar (x.2.1 * z.2.1) * ZMod.stdAddChar (x.2.2 * z.2.2) *
        (star (ZMod.stdAddChar (x'.2.1 * z.2.1)) *
          star (ZMod.stdAddChar (x'.2.2 * z.2.2)))) *
        ((ZMod.stdAddChar (1 : ZMod p)) ^ (i * lowP x) *
          star ((ZMod.stdAddChar (1 : ZMod p)) ^ (i * lowP x'))) := by
    intro i
    have hP : ∀ w : Sq p q r, ZMod.stdAddChar (w.1 * ((lowP z + p * i : ℕ) : ZMod (p ^ 2))) =
        (ZMod.stdAddChar (1 : ZMod p)) ^ (i * lowP w) := by
      intro w
      show ZMod.stdAddChar (w.1 * ((lowP z + p * i : ℕ) : ZMod (p ^ 2))) = _
      rw [hz]
      simp only [zero_add]
      rw [mul_comm, stdAddChar_top_mul]
      rfl
    unfold productChar shiftTopP
    simp only []
    rw [hP x, hP x']
    simp only [star_mul]
    ring
  rw [sum_congr rfl (fun i _ => hterm i)]
  exact geom_factor_zero hp (lowP_lt hp.pos x) (lowP_lt hp.pos x') hlow _

theorem kernel_lineQ_zero (hq : q.Prime) {z x x' : Sq p q r}
    (hz : lowQ z = 0) (hlow : lowQ x ≠ lowQ x') :
    ∑ y ∈ lineQ z, productChar x y * star (productChar x' y) = 0 := by
  classical
  unfold lineQ
  rw [sum_image (fun i hi j hj h => by
    simp only [Finset.mem_coe, mem_range] at hi hj
    have htop := congrArg topQ h
    rwa [topQ_shiftTopQ hq.pos z hi, topQ_shiftTopQ hq.pos z hj] at htop)]
  have hterm : ∀ i : ℕ, productChar x (shiftTopQ z i) *
        star (productChar x' (shiftTopQ z i)) =
      (ZMod.stdAddChar (x.1 * z.1) * ZMod.stdAddChar (x.2.2 * z.2.2) *
        (star (ZMod.stdAddChar (x'.1 * z.1)) *
          star (ZMod.stdAddChar (x'.2.2 * z.2.2)))) *
        ((ZMod.stdAddChar (1 : ZMod q)) ^ (i * lowQ x) *
          star ((ZMod.stdAddChar (1 : ZMod q)) ^ (i * lowQ x'))) := by
    intro i
    have hQ : ∀ w : Sq p q r, ZMod.stdAddChar (w.2.1 * ((lowQ z + q * i : ℕ) : ZMod (q ^ 2))) =
        (ZMod.stdAddChar (1 : ZMod q)) ^ (i * lowQ w) := by
      intro w
      show ZMod.stdAddChar (w.2.1 * ((lowQ z + q * i : ℕ) : ZMod (q ^ 2))) = _
      rw [hz]
      simp only [zero_add]
      rw [mul_comm, stdAddChar_top_mul]
      rfl
    unfold productChar shiftTopQ
    simp only []
    rw [hQ x, hQ x']
    simp only [star_mul]
    ring
  rw [sum_congr rfl (fun i _ => hterm i)]
  exact geom_factor_zero hq (lowQ_lt hq.pos x) (lowQ_lt hq.pos x') hlow _

theorem kernel_lineR_zero (hr : r.Prime) {z x x' : Sq p q r}
    (hz : lowR z = 0) (hlow : lowR x ≠ lowR x') :
    ∑ y ∈ lineR z, productChar x y * star (productChar x' y) = 0 := by
  classical
  unfold lineR
  rw [sum_image (fun i hi j hj h => by
    simp only [Finset.mem_coe, mem_range] at hi hj
    have htop := congrArg topR h
    rwa [topR_shiftTopR hr.pos z hi, topR_shiftTopR hr.pos z hj] at htop)]
  have hterm : ∀ i : ℕ, productChar x (shiftTopR z i) *
        star (productChar x' (shiftTopR z i)) =
      (ZMod.stdAddChar (x.1 * z.1) * ZMod.stdAddChar (x.2.1 * z.2.1) *
        (star (ZMod.stdAddChar (x'.1 * z.1)) *
          star (ZMod.stdAddChar (x'.2.1 * z.2.1)))) *
        ((ZMod.stdAddChar (1 : ZMod r)) ^ (i * lowR x) *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^ (i * lowR x'))) := by
    intro i
    have hR : ∀ w : Sq p q r, ZMod.stdAddChar (w.2.2 * ((lowR z + r * i : ℕ) : ZMod (r ^ 2))) =
        (ZMod.stdAddChar (1 : ZMod r)) ^ (i * lowR w) := by
      intro w
      show ZMod.stdAddChar (w.2.2 * ((lowR z + r * i : ℕ) : ZMod (r ^ 2))) = _
      rw [hz]
      simp only [zero_add]
      rw [mul_comm, stdAddChar_top_mul]
      rfl
    unfold productChar shiftTopR
    simp only []
    rw [hR x, hR x']
    simp only [star_mul]
    ring
  rw [sum_congr rfl (fun i _ => hterm i)]
  exact geom_factor_zero hr (lowR_lt hr.pos x) (lowR_lt hr.pos x') hlow _

/-! ## note-217 本体：无中心星形 + 纯顶 p ⇒ 整 p 周期 -/

/-- 星形三臂两两不交。 -/
theorem disjoint_armP_armQ {Y : Finset (Sq p q r)} :
    Disjoint (armP Y) (armQ Y) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨-, -, -, hP⟩ := mem_filter.mp hy
  obtain ⟨-, hP0, -, -⟩ := mem_filter.mp hy'
  exact hP hP0

theorem disjoint_armP_armR {Y : Finset (Sq p q r)} :
    Disjoint (armP Y) (armR Y) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨-, -, -, hP⟩ := mem_filter.mp hy
  obtain ⟨-, hP0, -, -⟩ := mem_filter.mp hy'
  exact hP hP0

theorem disjoint_armQ_armR {Y : Finset (Sq p q r)} :
    Disjoint (armQ Y) (armR Y) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨-, -, -, hQ⟩ := mem_filter.mp hy
  obtain ⟨-, -, hQ0, -⟩ := mem_filter.mp hy'
  exact hQ hQ0

/-- **note-217 本体**：完整低位星形中心空、对面有纯顶 p 比较
⇒ 原 `X` 整 p 顶周期。不需满阶差见证。 -/
theorem periodP_of_centerless_star_pureTopP (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hPure : PureTopP X) (hcenter : (centerCube Y).card = 0) :
    PeriodP X := by
  classical
  obtain ⟨hYcard, -, haCount⟩ :=
    pureTopP_mask_data hp hq hr hpq hpr hqr hs hY hPure
  set a : ℕ := (armQ Y).card + (armR Y).card with hadef
  have haCount' : aCount (Y.image ePt) 0 = a := by
    rw [haCount, hcenter]
    simp [hadef]
  have ha_pos : 0 < a := by
    rw [hadef]
    have := armQ_pos hq hY
    omega
  have hN : X.card = p * a := by
    rw [hs.card_eq, hYcard, haCount']
  have hYeq : armP Y ∪ armQ Y ∪ armR Y = Y := by
    ext y
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact (mem_filter.mp h).1
        · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    · intro hy
      by_cases hP : lowP y = 0
      · by_cases hQ : lowQ y = 0
        · by_cases hR : lowR y = 0
          · exfalso
            have hymem : y ∈ centerCube Y :=
              mem_filter.mpr ⟨hy, hP, hQ, hR⟩
            rw [card_eq_zero] at hcenter
            rw [hcenter] at hymem
            exact absurd hymem (Finset.notMem_empty y)
          · apply mem_union.mpr
            right
            exact mem_filter.mpr ⟨hy, hP, hQ, hR⟩
        · apply mem_union.mpr
          left
          apply mem_union.mpr
          right
          have hR : lowR y = 0 := by
            rcases hY.1 y hy with ⟨-, hQ0⟩ | ⟨-, hR0⟩ | ⟨hQ0, -⟩
            · exact absurd hQ0 hQ
            · exact hR0
            · exact absurd hQ0 hQ
          exact mem_filter.mpr ⟨hy, hP, hR, hQ⟩
      · apply mem_union.mpr
        left
        apply mem_union.mpr
        left
        have hQ : lowQ y = 0 := by
          rcases hY.1 y hy with ⟨hP0, -⟩ | ⟨hP0, -⟩ | ⟨hQ0, -⟩
          · exact absurd hP0 hP
          · exact absurd hP0 hP
          · exact hQ0
        have hR : lowR y = 0 := by
          rcases hY.1 y hy with ⟨hP0, -⟩ | ⟨hP0, -⟩ | ⟨-, hR0⟩
          · exact absurd hP0 hP
          · exact absurd hP0 hP
          · exact hR0
        exact mem_filter.mpr ⟨hy, hQ, hR, hP⟩
  have hA0card : (armP Y).card = (p - 1) * a + 0 := by
    have hcardY : Y.card = (armP Y).card + a := by
      have hdisj2 : Disjoint (armP Y ∪ armQ Y) (armR Y) := by
        rw [Finset.disjoint_union_left]
        exact ⟨disjoint_armP_armR, disjoint_armQ_armR⟩
      have h1 : (armP Y ∪ armQ Y ∪ armR Y).card =
          (armP Y).card + (armQ Y).card + (armR Y).card := by
        rw [card_union_of_disjoint hdisj2,
          card_union_of_disjoint disjoint_armP_armQ]
      rw [hYeq] at h1
      omega
    rw [hYcard, haCount'] at hcardY
    have hpa : p * a = a + (p - 1) * a := mul_eq_add_sub_one_mul hp.pos
    omega
  have hcard_all : ∀ lam, 0 < (cellX X lam).card →
      (cellX X lam).card = p := by
    intro lam hlam
    have hXne : X.Nonempty := by
      obtain ⟨u, hu, -⟩ := hPure
      exact ⟨u, hu⟩
    exact (cube_card_eq_p_of_partition hp hs hXne
      (fun y hy => (mem_filter.mp hy).1)
      (fun y hy => (mem_filter.mp hy).1)
      (fun y hy => (mem_filter.mp hy).1)
      hYeq disjoint_armP_armQ disjoint_armP_armR disjoint_armQ_armR
      (fun x hx x' hx' hlow => kernel_armP_zero hp hq hr hpq hpr hs hY.1
        hx hx' hlow)
      (fun x hx x' hx' hlow => kernel_armQ_zero hp hq hr hpq hqr hs hY.1
        hx hx' hlow)
      (fun x hx x' hx' hlow => kernel_armR_zero hp hq hr hpr hqr hs hY.1
        hx hx' hlow)
      (by
        intro y hy x hx x' hx' h1 h2 h3
        obtain ⟨-, hyP, hyR, -⟩ := mem_filter.mp hy
        exact productChar_eq_of_armQ hyP hyR h1 h2 h3
          (topQR_eq_of_pureTopP hp hq hr hpq hpr hqr hs hY hPure
            hx hx' h1 h2 h3).1)
      (by
        intro y hy x hx x' hx' h1 h2 h3
        obtain ⟨-, hyP, hyQ, -⟩ := mem_filter.mp hy
        exact productChar_eq_of_armR hyP hyQ h1 h2 h3
          (topQR_eq_of_pureTopP hp hq hr hpq hpr hqr hs hY hPure
            hx hx' h1 h2 h3).2)
      ha_pos hN hA0card (armQ_pos hq hY) (armR_pos hr hY)
      (by rw [hadef]; exact Nat.lt_add_of_pos_right (armR_pos hr hY))
      (by rw [hadef]; exact Nat.lt_add_of_pos_left (armQ_pos hq hY))
      (fun lam' => card_cube_le_p hp hq hr hpq hpr hqr hs hY hPure
        lam'.1.val lam'.2.1.val lam'.2.2.val)
      hlam).1
  intro x hx i hi
  have hcell_card : (cube X (lowP x) (lowQ x) (lowR x)).card = p :=
    hcard_all (cellOf x) (card_pos.mpr ⟨x, cellOf_mem_cellX hx⟩)
  have hsub := cube_subset_lineP hp hq hr hpq hpr hqr hs hY hPure hx
  have heq : cube X (lowP x) (lowQ x) (lowR x) = lineP x :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_lineP hp.pos, hcell_card])
  have hmem : shiftTopP x i ∈ lineP x :=
    mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
  rw [← heq] at hmem
  exact (mem_filter.mp hmem).1

/-- **恰一侧无中心完整组装**：`exactlyOne_local` 局部结论 +
note-217 周期供给 + `exactlyOne_period_fold` 周期商真谱对，
`PeriodP` 不再是条件输入。 -/
theorem exactlyOne_centerless_complete (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    (hcenter : (centerCube Y).card = 0) {s : ℕ} (hslt : s < p) :
    (¬ FullPrimPair Y ∧
      (∀ a < p, ∀ b < p, (Y.filter fun y => lowP y = a).card =
        (Y.filter fun y => lowP y = b).card) ∧
      CRTBox.PureZero (p := p) (q := q) (r := r) (A := 2) (B := 2) (C := 2)
        Y 0 1 ∧
      p ∣ X.card ∧
      (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧ R ⊆ centerCube Y ∧
        Disjoint L R ∧ L ∪ R = centerCube Y ∧ LineUnion L ∧
        (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
        topMoment R = 0) ∧
      (Y.filter fun y => lowP y = 0).card =
        (centerCube Y).card + (armQ Y).card + (armR Y).card ∧
      (armP Y).card = (p - 1) * (Y.filter fun y => lowP y = 0).card) ∧
    PeriodP X ∧
    (IsSpectralPair (X.image quotP) ((lowSliceP Y s).image resetP) ∧
      X.card = (X.image quotP).card * p ∧
      Y.card = p * (lowSliceP Y s).card ∧
      (lowSliceP Y s).card = (X.image quotP).card) := by
  have hper : PeriodP X :=
    periodP_of_centerless_star_pureTopP hp hq hr hpq hpr hqr hs hY hPure
      hcenter
  exact ⟨exactlyOne_local hp hq hr hpq hpr hqr hs hX hY hPure, hper,
    exactlyOne_period_fold hp hs hX hper hslt⟩

/-! ## note-218 全剥离中心：吸收中心线进三臂 -/

/-- 中心线按轴吸收：p 型中心线之并。 -/
def centerLinesP (lines : Finset (Finset (Sq p q r))) : Finset (Sq p q r) :=
  (lines.filter fun ℓ => ∃ z, ℓ = lineP z).biUnion id

def centerLinesQ (lines : Finset (Finset (Sq p q r))) : Finset (Sq p q r) :=
  (lines.filter fun ℓ => ∃ z, ℓ = lineQ z).biUnion id

def centerLinesR (lines : Finset (Finset (Sq p q r))) : Finset (Sq p q r) :=
  (lines.filter fun ℓ => ∃ z, ℓ = lineR z).biUnion id

theorem disjoint_of_lowP {S T : Finset (Sq p q r)}
    (hS : ∀ y ∈ S, lowP y ≠ 0) (hT : ∀ y ∈ T, lowP y = 0) :
    Disjoint S T := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  exact hS y hy (hT y hy')

theorem disjoint_of_lowQ {S T : Finset (Sq p q r)}
    (hS : ∀ y ∈ S, lowQ y ≠ 0) (hT : ∀ y ∈ T, lowQ y = 0) :
    Disjoint S T := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  exact hS y hy (hT y hy')

theorem disjoint_of_lowR {S T : Finset (Sq p q r)}
    (hS : ∀ y ∈ S, lowR y ≠ 0) (hT : ∀ y ∈ T, lowR y = 0) :
    Disjoint S T := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  exact hS y hy (hT y hy')

theorem disjoint_centerLinesPQ (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    {lines : Finset (Finset (Sq p q r))}
    (hdisj : (lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) :
    Disjoint (centerLinesP lines) (centerLinesQ lines) := by
  classical
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨ℓ1, hℓ1, hy1⟩ := mem_biUnion.mp hy
  obtain ⟨ℓ2, hℓ2, hy2⟩ := mem_biUnion.mp hy'
  obtain ⟨hℓ1lines, z, rfl⟩ := mem_filter.mp hℓ1
  obtain ⟨hℓ2lines, w, rfl⟩ := mem_filter.mp hℓ2
  have hne : lineP z ≠ lineQ w := by
    intro h
    apply hpq
    have hcard := congrArg Finset.card h
    rw [card_lineP hp, card_lineQ hq] at hcard
    exact hcard
  have hdisj' := hdisj (Finset.mem_coe.mpr hℓ1lines)
    (Finset.mem_coe.mpr hℓ2lines) hne
  exact Finset.disjoint_left.mp hdisj' hy1 hy2

theorem disjoint_centerLinesPR (hp : 0 < p) (hr : 0 < r) (hpr : p ≠ r)
    {lines : Finset (Finset (Sq p q r))}
    (hdisj : (lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) :
    Disjoint (centerLinesP lines) (centerLinesR lines) := by
  classical
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨ℓ1, hℓ1, hy1⟩ := mem_biUnion.mp hy
  obtain ⟨ℓ2, hℓ2, hy2⟩ := mem_biUnion.mp hy'
  obtain ⟨hℓ1lines, z, rfl⟩ := mem_filter.mp hℓ1
  obtain ⟨hℓ2lines, w, rfl⟩ := mem_filter.mp hℓ2
  have hne : lineP z ≠ lineR w := by
    intro h
    apply hpr
    have hcard := congrArg Finset.card h
    rw [card_lineP hp, card_lineR hr] at hcard
    exact hcard
  have hdisj' := hdisj (Finset.mem_coe.mpr hℓ1lines)
    (Finset.mem_coe.mpr hℓ2lines) hne
  exact Finset.disjoint_left.mp hdisj' hy1 hy2

theorem disjoint_centerLinesQR (hq : 0 < q) (hr : 0 < r) (hqr : q ≠ r)
    {lines : Finset (Finset (Sq p q r))}
    (hdisj : (lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) :
    Disjoint (centerLinesQ lines) (centerLinesR lines) := by
  classical
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨ℓ1, hℓ1, hy1⟩ := mem_biUnion.mp hy
  obtain ⟨ℓ2, hℓ2, hy2⟩ := mem_biUnion.mp hy'
  obtain ⟨hℓ1lines, z, rfl⟩ := mem_filter.mp hℓ1
  obtain ⟨hℓ2lines, w, rfl⟩ := mem_filter.mp hℓ2
  have hne : lineQ z ≠ lineR w := by
    intro h
    apply hqr
    have hcard := congrArg Finset.card h
    rw [card_lineQ hq, card_lineR hr] at hcard
    exact hcard
  have hdisj' := hdisj (Finset.mem_coe.mpr hℓ1lines)
    (Finset.mem_coe.mpr hℓ2lines) hne
  exact Finset.disjoint_left.mp hdisj' hy1 hy2

/-- 每占立方恰 p 点 ⇒ 整 p 周期（偏 p 线 + 基数）。 -/
theorem periodP_of_cube_card (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hPure : PureTopP X)
    (hcard : ∀ lam, 0 < (cellX X lam).card → (cellX X lam).card = p) :
    PeriodP X := by
  intro x hx i hi
  have hcell_card : (cube X (lowP x) (lowQ x) (lowR x)).card = p :=
    hcard (cellOf x) (card_pos.mpr ⟨x, cellOf_mem_cellX hx⟩)
  have hsub := cube_subset_lineP hp hq hr hpq hpr hqr hs hY hPure hx
  have heq : cube X (lowP x) (lowQ x) (lowR x) = lineP x :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_lineP hp.pos, hcell_card])
  have hmem : shiftTopP x i ∈ lineP x :=
    mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
  rw [← heq] at hmem
  exact (mem_filter.mp hmem).1

/-- **note-218 全剥离支**：完整低位星形、纯顶 p、中心全剥离
（`LineUnion (centerCube Y)`）⇒ 整 p 周期。中心线按轴吸收进三臂，
抽象三块定理同时迫使中心 p 线质量为零。 -/
theorem periodP_of_peeled_center (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hPure : PureTopP X) (hpeel : LineUnion (centerCube Y)) :
    PeriodP X := by
  classical
  obtain ⟨lines, hline, hdisj, hcenterEq⟩ := hpeel
  obtain ⟨hYcard, -, haCount⟩ :=
    pureTopP_mask_data hp hq hr hpq hpr hqr hs hY hPure
  set a : ℕ := (centerCube Y).card + (armQ Y).card + (armR Y).card with hadef
  have haCount' : aCount (Y.image ePt) 0 = a := haCount
  have ha_pos : 0 < a := by
    rw [hadef]
    have := armQ_pos hq hY
    omega
  have hN : X.card = p * a := by
    rw [hs.card_eq, hYcard, haCount']
  -- 中心线块含于中心立方，低位全零
  have hcPsub : centerLinesP lines ⊆ centerCube Y := by
    intro y hy
    obtain ⟨ℓ, hℓ, hyℓ⟩ := mem_biUnion.mp hy
    rw [hcenterEq]
    exact mem_biUnion.mpr ⟨ℓ, (mem_filter.mp hℓ).1, hyℓ⟩
  have hcQsub : centerLinesQ lines ⊆ centerCube Y := by
    intro y hy
    obtain ⟨ℓ, hℓ, hyℓ⟩ := mem_biUnion.mp hy
    rw [hcenterEq]
    exact mem_biUnion.mpr ⟨ℓ, (mem_filter.mp hℓ).1, hyℓ⟩
  have hcRsub : centerLinesR lines ⊆ centerCube Y := by
    intro y hy
    obtain ⟨ℓ, hℓ, hyℓ⟩ := mem_biUnion.mp hy
    rw [hcenterEq]
    exact mem_biUnion.mpr ⟨ℓ, (mem_filter.mp hℓ).1, hyℓ⟩
  have hcP_lows : ∀ y ∈ centerLinesP lines,
      lowP y = 0 ∧ lowQ y = 0 ∧ lowR y = 0 := by
    intro y hy
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp (hcPsub hy)
    exact ⟨h1, h2, h3⟩
  have hcQ_lows : ∀ y ∈ centerLinesQ lines,
      lowP y = 0 ∧ lowQ y = 0 ∧ lowR y = 0 := by
    intro y hy
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp (hcQsub hy)
    exact ⟨h1, h2, h3⟩
  have hcR_lows : ∀ y ∈ centerLinesR lines,
      lowP y = 0 ∧ lowQ y = 0 ∧ lowR y = 0 := by
    intro y hy
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp (hcRsub hy)
    exact ⟨h1, h2, h3⟩
  have hcenter_part : centerLinesP lines ∪ centerLinesQ lines ∪
      centerLinesR lines = centerCube Y := by
    ext y
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact hcPsub h
        · exact hcQsub h
      · exact hcRsub h
    · intro hy
      rw [hcenterEq] at hy
      obtain ⟨ℓ, hℓ, hyℓ⟩ := mem_biUnion.mp hy
      rcases hline ℓ hℓ with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
      · apply mem_union.mpr; left; apply mem_union.mpr; left
        exact mem_biUnion.mpr ⟨lineP z,
          mem_filter.mpr ⟨hℓ, z, rfl⟩, hyℓ⟩
      · apply mem_union.mpr; left; apply mem_union.mpr; right
        exact mem_biUnion.mpr ⟨lineQ z,
          mem_filter.mpr ⟨hℓ, z, rfl⟩, hyℓ⟩
      · apply mem_union.mpr; right
        exact mem_biUnion.mpr ⟨lineR z,
          mem_filter.mpr ⟨hℓ, z, rfl⟩, hyℓ⟩
  have hdisj_cPQ := disjoint_centerLinesPQ hp.pos hq.pos hpq hdisj
  have hdisj_cPR := disjoint_centerLinesPR hp.pos hr.pos hpr hdisj
  have hdisj_cQR := disjoint_centerLinesQR hq.pos hr.pos hqr hdisj
  -- 吸收块
  set A0 : Finset (Sq p q r) := armP Y ∪ centerLinesP lines with hA0def
  set A1 : Finset (Sq p q r) := armQ Y ∪ centerLinesQ lines with hA1def
  set A2 : Finset (Sq p q r) := armR Y ∪ centerLinesR lines with hA2def
  have hAeq : A0 ∪ A1 ∪ A2 = Y := by
    ext y
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · rcases mem_union.mp h with h | h
          · exact (mem_filter.mp h).1
          · exact (mem_filter.mp (hcPsub h)).1
        · rcases mem_union.mp h with h | h
          · exact (mem_filter.mp h).1
          · exact (mem_filter.mp (hcQsub h)).1
      · rcases mem_union.mp h with h | h
        · exact (mem_filter.mp h).1
        · exact (mem_filter.mp (hcRsub h)).1
    · intro hy
      by_cases hP : lowP y = 0
      · by_cases hQ : lowQ y = 0
        · by_cases hR : lowR y = 0
          · have hymem : y ∈ centerCube Y :=
              mem_filter.mpr ⟨hy, hP, hQ, hR⟩
            rw [← hcenter_part] at hymem
            rcases mem_union.mp hymem with h | h
            · rcases mem_union.mp h with h | h
              · apply mem_union.mpr; left; apply mem_union.mpr; left
                apply mem_union.mpr; right; exact h
              · apply mem_union.mpr; left; apply mem_union.mpr; right
                apply mem_union.mpr; right; exact h
            · apply mem_union.mpr; right
              apply mem_union.mpr; right; exact h
          · apply mem_union.mpr; right; apply mem_union.mpr; left
            exact mem_filter.mpr ⟨hy, hP, hQ, hR⟩
        · apply mem_union.mpr; left; apply mem_union.mpr; right
          apply mem_union.mpr; left
          have hR : lowR y = 0 := by
            rcases hY.1 y hy with ⟨-, hQ0⟩ | ⟨-, hR0⟩ | ⟨hQ0, -⟩
            · exact absurd hQ0 hQ
            · exact hR0
            · exact absurd hQ0 hQ
          exact mem_filter.mpr ⟨hy, hP, hR, hQ⟩
      · apply mem_union.mpr; left; apply mem_union.mpr; left
        apply mem_union.mpr; left
        have hQ : lowQ y = 0 := by
          rcases hY.1 y hy with ⟨hP0, -⟩ | ⟨hP0, -⟩ | ⟨hQ0, -⟩
          · exact absurd hP0 hP
          · exact absurd hP0 hP
          · exact hQ0
        have hR : lowR y = 0 := by
          rcases hY.1 y hy with ⟨hP0, -⟩ | ⟨hP0, -⟩ | ⟨-, hR0⟩
          · exact absurd hP0 hP
          · exact absurd hP0 hP
          · exact hR0
        exact mem_filter.mpr ⟨hy, hQ, hR, hP⟩
  have hdisjA01 : Disjoint A0 A1 := by
    rw [hA0def, hA1def, Finset.disjoint_union_left,
      Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨disjoint_armP_armQ, ?_⟩, ?_, ?_⟩
    · exact disjoint_of_lowP
        (fun y hy => (mem_filter.mp hy).2.2.2)
        (fun y hy => (hcQ_lows y hy).1)
    · exact (disjoint_of_lowQ
        (fun y hy => (mem_filter.mp hy).2.2.2)
        (fun y hy => (hcP_lows y hy).2.1)).symm
    · exact hdisj_cPQ
  have hdisjA02 : Disjoint A0 A2 := by
    rw [hA0def, hA2def, Finset.disjoint_union_left,
      Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨disjoint_armP_armR, ?_⟩, ?_, ?_⟩
    · exact disjoint_of_lowP
        (fun y hy => (mem_filter.mp hy).2.2.2)
        (fun y hy => (hcR_lows y hy).1)
    · exact (disjoint_of_lowR
        (fun y hy => (mem_filter.mp hy).2.2.2)
        (fun y hy => (hcP_lows y hy).2.2)).symm
    · exact hdisj_cPR
  have hdisjA12 : Disjoint A1 A2 := by
    rw [hA1def, hA2def, Finset.disjoint_union_left,
      Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨disjoint_armQ_armR, ?_⟩, ?_, ?_⟩
    · exact disjoint_of_lowQ
        (fun y hy => (mem_filter.mp hy).2.2.2)
        (fun y hy => (hcR_lows y hy).2.1)
    · exact (disjoint_of_lowR
        (fun y hy => (mem_filter.mp hy).2.2.2)
        (fun y hy => (hcQ_lows y hy).2.2)).symm
    · exact hdisj_cQR
  -- 计数
  have hcardA0 : A0.card = (armP Y).card + (centerLinesP lines).card := by
    rw [hA0def, card_union_of_disjoint]
    exact disjoint_of_lowP (fun y hy => (mem_filter.mp hy).2.2.2)
      (fun y hy => (hcP_lows y hy).1)
  have hcardA1 : A1.card = (armQ Y).card + (centerLinesQ lines).card := by
    rw [hA1def, card_union_of_disjoint]
    exact disjoint_of_lowQ (fun y hy => (mem_filter.mp hy).2.2.2)
      (fun y hy => (hcQ_lows y hy).2.1)
  have hcardA2 : A2.card = (armR Y).card + (centerLinesR lines).card := by
    rw [hA2def, card_union_of_disjoint]
    exact disjoint_of_lowR (fun y hy => (mem_filter.mp hy).2.2.2)
      (fun y hy => (hcR_lows y hy).2.2)
  have hcard_center : (centerCube Y).card = (centerLinesP lines).card +
      (centerLinesQ lines).card + (centerLinesR lines).card := by
    rw [← hcenter_part, card_union_of_disjoint, card_union_of_disjoint
      hdisj_cPQ]
    rw [Finset.disjoint_union_left]
    exact ⟨hdisj_cPR, hdisj_cQR⟩
  have hcardY : Y.card = A0.card + A1.card + A2.card := by
    rw [← hAeq, card_union_of_disjoint, card_union_of_disjoint hdisjA01]
    rw [Finset.disjoint_union_left]
    exact ⟨hdisjA02, hdisjA12⟩
  have hA0card : A0.card = (p - 1) * a + (centerLinesP lines).card := by
    rw [hYcard, haCount'] at hcardY
    have hpa : p * a = a + (p - 1) * a := mul_eq_add_sub_one_mul hp.pos
    omega
  have hA1lt : A1.card < a := by
    rw [hcardA1, hadef]
    have hle : (centerLinesQ lines).card ≤ (centerCube Y).card :=
      card_le_card hcQsub
    have := armR_pos hr hY
    omega
  have hA2lt : A2.card < a := by
    rw [hcardA2, hadef]
    have hle : (centerLinesR lines).card ≤ (centerCube Y).card :=
      card_le_card hcRsub
    have := armQ_pos hq hY
    omega
  have hA1pos : 0 < A1.card := by
    rw [hcardA1]
    have := armQ_pos hq hY
    omega
  have hA2pos : 0 < A2.card := by
    rw [hcardA2]
    have := armR_pos hr hY
    omega
  -- 支撑
  have hsupp0 : ∀ x ∈ X, ∀ x' ∈ X, lowP x ≠ lowP x' →
      ∑ y ∈ A0, productChar x y * star (productChar x' y) = 0 := by
    intro x hx x' hx' hlow
    rw [hA0def, sum_union (disjoint_of_lowP
      (fun y hy => (mem_filter.mp hy).2.2.2)
      (fun y hy => (hcP_lows y hy).1)),
      kernel_armP_zero hp hq hr hpq hpr hs hY.1 hx hx' hlow, zero_add]
    unfold centerLinesP
    rw [sum_biUnion (fun ℓ1 hℓ1 ℓ2 hℓ2 hne =>
      hdisj (Finset.mem_coe.mpr (mem_filter.mp hℓ1).1)
        (Finset.mem_coe.mpr (mem_filter.mp hℓ2).1) hne)]
    apply sum_eq_zero
    intro ℓ hℓ
    obtain ⟨-, z, rfl⟩ := mem_filter.mp hℓ
    have hzmem : shiftTopP z 0 ∈ centerCube Y := by
      apply hcPsub
      exact mem_biUnion.mpr ⟨lineP z, hℓ,
        mem_image.mpr ⟨0, mem_range.mpr hp.pos, rfl⟩⟩
    have hz : lowP z = 0 := by
      have h := (mem_filter.mp hzmem).2.1
      rwa [lowP_shiftTopP hp.pos z hp.pos] at h
    exact kernel_lineP_zero hp hz hlow
  have hsupp1 : ∀ x ∈ X, ∀ x' ∈ X, lowQ x ≠ lowQ x' →
      ∑ y ∈ A1, productChar x y * star (productChar x' y) = 0 := by
    intro x hx x' hx' hlow
    rw [hA1def, sum_union (disjoint_of_lowQ
      (fun y hy => (mem_filter.mp hy).2.2.2)
      (fun y hy => (hcQ_lows y hy).2.1)),
      kernel_armQ_zero hp hq hr hpq hqr hs hY.1 hx hx' hlow, zero_add]
    unfold centerLinesQ
    rw [sum_biUnion (fun ℓ1 hℓ1 ℓ2 hℓ2 hne =>
      hdisj (Finset.mem_coe.mpr (mem_filter.mp hℓ1).1)
        (Finset.mem_coe.mpr (mem_filter.mp hℓ2).1) hne)]
    apply sum_eq_zero
    intro ℓ hℓ
    obtain ⟨-, z, rfl⟩ := mem_filter.mp hℓ
    have hzmem : shiftTopQ z 0 ∈ centerCube Y := by
      apply hcQsub
      exact mem_biUnion.mpr ⟨lineQ z, hℓ,
        mem_image.mpr ⟨0, mem_range.mpr hq.pos, rfl⟩⟩
    have hz : lowQ z = 0 := by
      have h := (mem_filter.mp hzmem).2.2.1
      rwa [lowQ_shiftTopQ hq.pos z hq.pos] at h
    exact kernel_lineQ_zero hq hz hlow
  have hsupp2 : ∀ x ∈ X, ∀ x' ∈ X, lowR x ≠ lowR x' →
      ∑ y ∈ A2, productChar x y * star (productChar x' y) = 0 := by
    intro x hx x' hx' hlow
    rw [hA2def, sum_union (disjoint_of_lowR
      (fun y hy => (mem_filter.mp hy).2.2.2)
      (fun y hy => (hcR_lows y hy).2.2)),
      kernel_armR_zero hp hq hr hpr hqr hs hY.1 hx hx' hlow, zero_add]
    unfold centerLinesR
    rw [sum_biUnion (fun ℓ1 hℓ1 ℓ2 hℓ2 hne =>
      hdisj (Finset.mem_coe.mpr (mem_filter.mp hℓ1).1)
        (Finset.mem_coe.mpr (mem_filter.mp hℓ2).1) hne)]
    apply sum_eq_zero
    intro ℓ hℓ
    obtain ⟨-, z, rfl⟩ := mem_filter.mp hℓ
    have hzmem : shiftTopR z 0 ∈ centerCube Y := by
      apply hcRsub
      exact mem_biUnion.mpr ⟨lineR z, hℓ,
        mem_image.mpr ⟨0, mem_range.mpr hr.pos, rfl⟩⟩
    have hz : lowR z = 0 := by
      have h := (mem_filter.mp hzmem).2.2.2
      rwa [lowR_shiftTopR hr.pos z hr.pos] at h
    exact kernel_lineR_zero hr hz hlow
  -- 核常数
  have hker1 : ∀ y ∈ A1, ∀ x ∈ X, ∀ x' ∈ X,
      lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
      productChar x y = productChar x' y := by
    intro y hy x hx x' hx' h1 h2 h3
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨-, hyP, hyR, -⟩ := mem_filter.mp hy
      exact productChar_eq_of_armQ hyP hyR h1 h2 h3
        (topQR_eq_of_pureTopP hp hq hr hpq hpr hqr hs hY hPure
          hx hx' h1 h2 h3).1
    · obtain ⟨hyP, hyQ, hyR⟩ := hcQ_lows y hy
      exact productChar_eq_of_center hyP hyQ hyR h1 h2 h3
  have hker2 : ∀ y ∈ A2, ∀ x ∈ X, ∀ x' ∈ X,
      lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
      productChar x y = productChar x' y := by
    intro y hy x hx x' hx' h1 h2 h3
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨-, hyP, hyQ, -⟩ := mem_filter.mp hy
      exact productChar_eq_of_armR hyP hyQ h1 h2 h3
        (topQR_eq_of_pureTopP hp hq hr hpq hpr hqr hs hY hPure
          hx hx' h1 h2 h3).2
    · obtain ⟨hyP, hyQ, hyR⟩ := hcR_lows y hy
      exact productChar_eq_of_center hyP hyQ hyR h1 h2 h3
  have hcard_all : ∀ lam, 0 < (cellX X lam).card →
      (cellX X lam).card = p := by
    intro lam hlam
    have hXne : X.Nonempty := by
      obtain ⟨u, hu, -⟩ := hPure
      exact ⟨u, hu⟩
    exact (cube_card_eq_p_of_partition hp hs hXne
      (fun y hy => by
        rcases mem_union.mp hy with hy | hy
        · exact (mem_filter.mp hy).1
        · exact (mem_filter.mp (hcPsub hy)).1)
      (fun y hy => by
        rcases mem_union.mp hy with hy | hy
        · exact (mem_filter.mp hy).1
        · exact (mem_filter.mp (hcQsub hy)).1)
      (fun y hy => by
        rcases mem_union.mp hy with hy | hy
        · exact (mem_filter.mp hy).1
        · exact (mem_filter.mp (hcRsub hy)).1)
      hAeq hdisjA01 hdisjA02 hdisjA12 hsupp0 hsupp1 hsupp2 hker1 hker2
      ha_pos hN hA0card hA1pos hA2pos hA1lt hA2lt
      (fun lam' => card_cube_le_p hp hq hr hpq hpr hqr hs hY hPure
        lam'.1.val lam'.2.1.val lam'.2.2.val)
      hlam).1
  exact periodP_of_cube_card hp hq hr hpq hpr hqr hs hY hPure hcard_all

/-- 中心剥离残余空 ⇒ 中心全剥离。 -/
theorem lineUnion_center_of_peeling_empty (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    (hR : ∀ L R : Finset (Sq p q r), L ⊆ centerCube Y → R ⊆ centerCube Y →
      Disjoint L R → L ∪ R = centerCube Y → LineUnion L →
      (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) →
      topMoment R = 0 → R = ∅) :
    LineUnion (centerCube Y) := by
  obtain ⟨-, -, -, -, ⟨L, R, hL, hRsub, hdisj, hunion, hline, hfree,
    htop⟩, -, -⟩ := exactlyOne_local hp hq hr hpq hpr hqr hs hX hY hPure
  have hRempty : R = ∅ :=
    hR L R hL hRsub hdisj hunion hline hfree htop
  have hLcenter : L = centerCube Y := by
    rw [hRempty, Finset.union_empty] at hunion
    exact hunion
  rw [← hLcenter]
  exact hline

/-- **恰一侧全剥离完整组装**：局部结论 + note-218 周期供给 +
周期商真谱对。 -/
theorem exactlyOne_peeled_complete (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    (hpeel : LineUnion (centerCube Y)) {s : ℕ} (hslt : s < p) :
    PeriodP X ∧
    (IsSpectralPair (X.image quotP) ((lowSliceP Y s).image resetP) ∧
      X.card = (X.image quotP).card * p ∧
      Y.card = p * (lowSliceP Y s).card ∧
      (lowSliceP Y s).card = (X.image quotP).card) := by
  have hper : PeriodP X :=
    periodP_of_peeled_center hp hq hr hpq hpr hqr hs hY hPure hpeel
  exact ⟨hper, exactlyOne_period_fold hp hs hX hper hslt⟩

/-! ## 卡点供给与条件组装（218 残余 / 219 / 220 / 221）

以下供给是**未证核心的精确签名**，不是已证结论：供给把已证的
mask 型分类/计数作为输入假设，只留下纸稿中尚未形式化的投影、
中位引理、正则网格与铺砌构造。条件定理只做组装，不冒充闭合。 -/

/-- note-218 残余非空卡点：中位引理 + 残余循环投影 + refined
top moment ⇒ 整周期或共指标平方整除（逐奇轴表述）。 -/
def Residual218Supply : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → PureTopP X →
    ∀ L R : Finset (Sq p q r), L ⊆ centerCube Y → R ⊆ centerCube Y →
    Disjoint L R → L ∪ R = centerCube Y → LineUnion L →
    (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) →
    topMoment R = 0 → R.Nonempty →
    (PeriodP X ∨ q ^ 2 ∣ X.card) ∧ (PeriodP X ∨ r ^ 2 ∣ X.card) ∧
      (p = 2 ∨ PeriodP X ∨ p ^ 2 ∣ X.card)

/-- 218 残余条件组装：供给成立时，或周期折叠接通，
或两奇轴平方共指标（且 p=2 或 p² 共指标）。 -/
theorem exactlyOne_residual218_conditional (hsupply : Residual218Supply)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty)
    {s : ℕ} (hslt : s < p) :
    (PeriodP X ∧
      (IsSpectralPair (X.image quotP) ((lowSliceP Y s).image resetP) ∧
        X.card = (X.image quotP).card * p ∧
        Y.card = p * (lowSliceP Y s).card ∧
        (lowSliceP Y s).card = (X.image quotP).card)) ∨
    ((q ^ 2 ∣ X.card ∧ r ^ 2 ∣ X.card) ∧ (p = 2 ∨ p ^ 2 ∣ X.card)) := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop, hRne⟩ := hres
  obtain ⟨h1, h2, h3⟩ := hsupply hp hq hr hpq hpr hqr hs hX hY hPure
    L R hL hR hdisj hunion hline hfree htop hRne
  by_cases hper : PeriodP X
  · exact Or.inl ⟨hper, exactlyOne_period_fold hp hs hX hper hslt⟩
  · right
    have hq2 : q ^ 2 ∣ X.card := h1.resolve_left hper
    have hr2 : r ^ 2 ∣ X.card := h2.resolve_left hper
    refine ⟨⟨hq2, hr2⟩, ?_⟩
    rcases h3 with h | h | h
    · exact Or.inl h
    · exact absurd h hper
    · exact Or.inr h

/-- note-219 卡点：无中心纯顶-free、型恰二元、公共轴立方界、
三对型不全出现（均已证并作为输入）⇒ 平面匹配投影不可能。 -/
def PureFreeCenterlessSupply : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → (centerCube Y).card = 0 →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → lowP x = lowP x' →
      lowQ x = lowQ x' → lowR x = lowR x' →
      (topDiffSet x x').card = 2) →
    ((∀ a b c, (cube X a b c).card ≤ p) ∨
      (∀ a b c, (cube X a b c).card ≤ q) ∨
      (∀ a b c, (cube X a b c).card ≤ r)) →
    ¬ ((∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' ∧ topDiffSet x x' = {0, 1}) ∧
      (∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' ∧ topDiffSet x x' = {0, 2}) ∧
      (∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' ∧ topDiffSet x x' = {1, 2})) →
    False

/-- 219 条件组装：已证型分类输入由本文件引理供给。 -/
theorem pureFree_centerless_conditional
    (hsupply : PureFreeCenterlessSupply)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X) :
    False := by
  apply hsupply hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
  · intro x hx x' hx' hne h1 h2 h3
    rcases pureFree_card_two_or_triple hp hq hr hpq hpr hqr hs hY
      hnoP hnoQ hnoR hx hx' hne h1 h2 h3 with h | ⟨ht1, ht2, ht3⟩
    · exact h
    · -- 三重型与无中心矛盾：mask 中心计数 m = a+b+c > 0
      exfalso
      obtain ⟨-, -, -, -, hcent⟩ := triple_mask_data hp hq hr hpq hpr hqr
        hs hY hx hx' h1 h2 h3 ht1 ht2 ht3
      rw [centerCount_image_ePt, hcenter] at hcent
      have hpos : 0 < aCount (Y.image ePt) 0 :=
        aCount_pos_sq hp hq hr hY 0
      omega
  · exact centerless_pureFree_cube_bound hp hq hr hpq hpr hqr hs hY
      hcenter hnoP hnoQ hnoR
  · rintro ⟨h01, h02, h12⟩
    exact centerless_not_all_pair_types hp hq hr hpq hpr hqr hs hY
      hcenter h01 h02 h12

/-- note-220 卡点：纯顶-free、正中心残余非空，型二分与
triple-only（已证输入）⇒ 正则网格 / product-shear 铺砌
（含二元 `N = D²F` 例外）。 -/
def PureFreeResidualSupply : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → lowP x = lowP x' →
      lowQ x = lowQ x' → lowR x = lowR x' →
      (topDiffSet x x').card = 2 ∨
        (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x ≠ topR x')) →
    ((∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' ∧ topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
        topR x ≠ topR x') →
      ∀ u ∈ X, ∀ u' ∈ X, u ≠ u' → lowP u = lowP u' →
        lowQ u = lowQ u' → lowR u = lowR u' →
        topP u ≠ topP u' ∧ topQ u ≠ topQ u' ∧ topR u ≠ topR u') →
    PaqBRC.SquareMissing.TilesG X ∧ PaqBRC.SquareMissing.TilesG Y

/-- 220 条件组装。 -/
theorem pureFree_residual_conditional (hsupply : PureFreeResidualSupply)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) :
    PaqBRC.SquareMissing.TilesG X ∧ PaqBRC.SquareMissing.TilesG Y := by
  apply hsupply hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres
  · intro x hx x' hx' hne h1 h2 h3
    exact pureFree_card_two_or_triple hp hq hr hpq hpr hqr hs hY
      hnoP hnoQ hnoR hx hx' hne h1 h2 h3
  · intro htriple u hu u' hu' hne h1 h2 h3
    exact triple_only hp hq hr hpq hpr hqr hs hY htriple hu hu' hne
      h1 h2 h3

/-- note-221 卡点：纯顶-free、中心全剥离，型二分与三对型
计数方程（已证输入）⇒ 一型显式铺砌 / spectator 归约、
二型否决、三型与三重型排除后的双边铺砌。 -/
def PureFreePeeledSupply : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    LineUnion (centerCube Y) → 0 < (centerCube Y).card →
    (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → lowP x = lowP x' →
      lowQ x = lowQ x' → lowR x = lowR x' →
      (topDiffSet x x').card = 2 ∨
        (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x ≠ topR x')) →
    ((∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' ∧ topDiffSet x x' = {0, 1}) →
      (∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' ∧ topDiffSet x x' = {0, 2}) →
      (∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' ∧ topDiffSet x x' = {1, 2}) →
      p * aCount (Y.image ePt) 0 = q * aCount (Y.image ePt) 1 ∧
        p * aCount (Y.image ePt) 0 = r * aCount (Y.image ePt) 2 ∧
        centerCount (Y.image ePt) * (p * q * r) +
            (p * aCount (Y.image ePt) 0) * (p * q * r) =
          (p * aCount (Y.image ePt) 0) * (q * r + p * r + p * q)) →
    PaqBRC.SquareMissing.TilesG X ∧ PaqBRC.SquareMissing.TilesG Y

/-- 221 条件组装。 -/
theorem pureFree_peeled_conditional (hsupply : PureFreePeeledSupply)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hpeel : LineUnion (centerCube Y))
    (hcenter : 0 < (centerCube Y).card) :
    PaqBRC.SquareMissing.TilesG X ∧ PaqBRC.SquareMissing.TilesG Y := by
  apply hsupply hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hpeel hcenter
  · intro x hx x' hx' hne h1 h2 h3
    exact pureFree_card_two_or_triple hp hq hr hpq hpr hqr hs hY
      hnoP hnoQ hnoR hx hx' hne h1 h2 h3
  · intro h01 h02 h12
    exact all_pair_types_data hp hq hr hpq hpr hqr hs hY h01 h02 h12

/-! ## 真调用例

无满足完整星形 + 纯顶的小谱对可作端到端例子（最小参数
`p=2,q=3,r=5` 无中心完整星形已迫使点数 ≳12，构造非平凡），
故两例分别真调用本文件新证的 mask 算术与顶线相位机器，
不冒充端到端谱对验收。 -/

/-- 例 1：`mask_arith_pure` 具体数调用（p=2,q=3,r=5），
mask 型只能是 `{0}`。 -/
example : ∀ S : Finset (Fin 3), S.Nonempty →
    10 = ∑ i ∈ S, ![2 * 5, 3 * 2, 5 * 3] i →
    (1 ∈ S → 2 = (3 - 1) * 2) → (2 ∈ S → 3 = (5 - 1) * 3) →
    S = {0} := by
  intro S hS hsum h1 h2
  exact mask_arith_pure (p := 2) (q := 3) (r := 5) (a := 5) (b := 2)
    (c := 3) (m := 0) (Tq := 2) (Tr := 3) (N := 10)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) S hS hsum h1 h2

/-- 例 2：`geom_factor_zero` 具体调用（ℓ=5，低位 1≠3），
顶线相位几何和消失。 -/
example : ∑ i ∈ range 5, (2 : ℂ) *
    ((ZMod.stdAddChar (1 : ZMod 5)) ^ (i * 1) *
      star ((ZMod.stdAddChar (1 : ZMod 5)) ^ (i * 3))) = 0 :=
  geom_factor_zero (by decide) (by norm_num) (by norm_num)
    (by norm_num) 2

/-! ## 验收 -/

#check @mask_sq
#check @cube_card_eq_p_of_partition
#check @periodP_of_centerless_star_pureTopP
#check @exactlyOne_centerless_complete
#check @periodP_of_peeled_center
#check @exactlyOne_peeled_complete
#check @exactlyOne_residual218_conditional
#check @pureFree_centerless_conditional
#check @pureFree_residual_conditional
#check @pureFree_peeled_conditional

#print axioms cube_card_eq_p_of_partition
#print axioms periodP_of_centerless_star_pureTopP
#print axioms exactlyOne_centerless_complete
#print axioms periodP_of_peeled_center
#print axioms exactlyOne_peeled_complete

end PaqBRC.SquareBatch2B
