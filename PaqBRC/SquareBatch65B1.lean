module

public import PaqBRC.SquareBatch64B1
public import PaqBRC.SquareBatch64A2
public import PaqBRC.SquareBatch64A1

@[expose] public section

/-!
# 三平方 batch65 项 65B1：three actual inputs 的实际 Fourier 切片层

派单 batch65 B1（基线 `88016d1`，消费 64B1 receiver）。
65A1（通用 CM selected tuple / no-both）与 65A2（weighted
two-primary full rank / singleton fold）为同批并行线，撰写时
其文件尚未推送到本工作区（只有 65D2/D3 在场），故本文件
不假设其签名；在此把三支 receiver 中**不依赖 A1/A2 的实际
内容**真证，并把剩余缺口精确缩到 A1/A2 的产出形状：

* **§1 切片 Gram 分解（真证）**：`Red a b t` 谱对
  `S,Y`，`y z ∈ Y` 时
  `∑ l, stdAddChar (l*(z₃-y₃)) * Hgram (sliceH S l) y_H z_H
   = if y = z then |S| else 0`，
  其中 `Hgram` 是横向 `C_{a²}×C_{b²}` 的实际 Gram。
  这是 fold / binary 两支共同的实际 Fourier 输入层。
* **§2 binary 实际后果（真证）**：同 tag 不同点 ⇒
  两片 Gram 和为零（even 支 weighted `μ=A₀+A₁` 正交的
  实际来源，`M=2`）；异 tag ⇒ 两片 Gram 相等。
  由此 **odd `qr` 两岸横向投影单射无条件**（co-H 重复
  迫使 `S` 两片等基数、`|S|` 偶，与 `qr` 奇矛盾）——
  这正是派单 odd 支的第一步，不再是假设。
  `BinaryOddInput64` 的单射半边由此消去，只剩
  `D_H` 铺砌投影像半边（A1 profile 相等产出）。
* **§3 odd singleton 切片层（真证）**：同 tag 正交和、
  同 H 纯 `p` 矩 `∑ l, ω^{l·d}|S_l| = 0`（`d≠0` 的
  共 H 对存在时）；整条竖线在 mate 中 ⇒ `S` 各片等
  基数（经 64A2 `const_of_conj_vanish64` 真消费）。
  fold 本体（每片同为 `A₀` 的谱）仍需 A2 full fold +
  A1 CM 切片，精确登记。
* **§4 receiver 化简（真证）**：三支输入各自化到
  「有 mate」情形（无 mate 空真已在 64B1）；odd 支
  化到纯铺砌半边。原签名 `Odd23Residual63` /
  `FKMSOdd23` / binary 共补集经 64B1 真消费不变。

不声称 `FoldInput64` / `BinaryEvenInput64` /
`BinaryOddInput64` 本体无条件闭合；缺口见文末登记。
STOP Bell/Uyar（未用）；六点不重做。

* **§6 接口组装层（真证 + 显式命名接口假设）**：A1/A2
  平行线未 import；其派单结论以定理签名中的显式假设
  出现（逐字对应、待核销），三 receiver 由之**推出**，
  不新造 supply Prop：
  (1) A2 odd full singleton fold（mate 形 cross H 谱）
  ⇒ `FoldInput64` 两朝向 ⇒ `Odd23Residual63` ⇒
  `FKMSOdd23`（63B1 C4×C9 supply、`D×{0}`）；
  mate 时 `|A₀|∈{3,6}` + smallpack 双岸铺砌。
  (2) A2 balance（两片等基数）⇒ 每片 `qr`；weighted
  no-both `M=2` 小乘子有限收尾（#49 核真消费）+
  pure pooled `q∤2r^k`；A1 同一 `D_H`/selected cover
  `φ` 两色同 marks ⇒ `BinaryEvenInput64`（不推 full）。
  (3) A1 exact profile（同一 `D_H`+cover 服务投影像）
  + §2 单射真证 ⇒ `BinaryOddInput64`；同向 rook
  （#50 核）与反向迫 `q∣r` 算术核真证。
  selected cover ⇒ 铺砌判据（§6 首）经 64A1 差集
  分离真消费。A1 CM 本体仓内无定义，只消费其后果形
  接口（cover/`D_H`），登记为 A1 最小卡点。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch65B1

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1

/-! ## §1 横向 Gram 与切片分解 -/

section SliceGram

variable {a b t : ℕ} [NeZero a] [NeZero b] [NeZero t]

/-- 横向 Gram：`A ⊂ C_{a²}×C_{b²}` 上两横向频率的实际
正交和（`CRTBridge.productChar₂` 核）。 -/
noncomputable def Hgram (A : Finset (ZMod (a ^ 2) × ZMod (b ^ 2)))
    (u v : ZMod (a ^ 2) × ZMod (b ^ 2)) : ℂ :=
  ∑ x ∈ A, star (CRTBridge.productChar₂ x u) *
    CRTBridge.productChar₂ x v

theorem Hgram_self (A : Finset (ZMod (a ^ 2) × ZMod (b ^ 2)))
    (u : ZMod (a ^ 2) × ZMod (b ^ 2)) :
    Hgram A u u = (A.card : ℂ) := by
  unfold Hgram
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) ?_]
  · simp
  · intro x _
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    simp [CRTBridge.productChar₂, ZMod.stdAddChar_apply,
      Circle.norm_coe]

/-- 单项因子分解：全 Gram 项 = 横向项 × 第三坐标相位。 -/
theorem term_factor (s y z : Red a b t) :
    star (productChar s y) * productChar s z =
      (star (CRTBridge.productChar₂ (s.1, s.2.1) (y.1, y.2.1)) *
        CRTBridge.productChar₂ (s.1, s.2.1) (z.1, z.2.1)) *
      ZMod.stdAddChar (s.2.2 * (z.2.2 - y.2.2)) := by
  have h3 : s.2.2 * z.2.2 - s.2.2 * y.2.2 =
      s.2.2 * (z.2.2 - y.2.2) := by ring
  have hp := phase (s.2.2 * y.2.2) (s.2.2 * z.2.2)
  rw [h3] at hp
  unfold productChar CRTBridge.productChar₂
  simp only [star_mul]
  linear_combination
    (star (ZMod.stdAddChar (s.2.1 * y.2.1)) *
      star (ZMod.stdAddChar (s.1 * y.1)) *
      (ZMod.stdAddChar (s.1 * z.1) *
        ZMod.stdAddChar (s.2.1 * z.2.1))) * hp

/-- 切片 Gram = 纤维上的横向项和（切片投影单射）。 -/
theorem Hgram_sliceH (S : Finset (Red a b t)) (l : ZMod t)
    (u v : ZMod (a ^ 2) × ZMod (b ^ 2)) :
    Hgram (sliceH S l) u v =
      ∑ s ∈ S.filter (fun s => s.2.2 = l),
        star (CRTBridge.productChar₂ (s.1, s.2.1) u) *
          CRTBridge.productChar₂ (s.1, s.2.1) v := by
  classical
  unfold Hgram sliceH
  rw [Finset.sum_image]
  intro s hs s' hs' he
  simp only [Finset.coe_filter, Finset.mem_coe,
    Set.mem_setOf_eq] at hs hs'
  have he2 : (s.1, s.2.1) = (s'.1, s'.2.1) := he
  apply Prod.ext
  · exact congrArg (Prod.fst :
      ZMod (a ^ 2) × ZMod (b ^ 2) → ZMod (a ^ 2)) he2
  · apply Prod.ext
    · exact congrArg (Prod.snd :
        ZMod (a ^ 2) × ZMod (b ^ 2) → ZMod (b ^ 2)) he2
    · rw [hs.2, hs'.2]

/-- **切片 Gram 分解（实际 Fourier 输入层）**：谱对
`S,Y` 的 Gram 按固定岸第三坐标切片分解。 -/
theorem slice_gram_decomp {S Y : Finset (Red a b t)}
    (hs : IsSpectralPair S Y) {y z : Red a b t}
    (hy : y ∈ Y) (hz : z ∈ Y) :
    ∑ l : ZMod t, ZMod.stdAddChar (l * (z.2.2 - y.2.2)) *
        Hgram (sliceH S l) (y.1, y.2.1) (z.1, z.2.1) =
      if y = z then (S.card : ℂ) else 0 := by
  classical
  have hgram : Selector.gram productChar S y z =
      if y = z then (S.card : ℂ) else 0 := by
    by_cases he : y = z
    · subst he
      rw [if_pos rfl]
      unfold Selector.gram
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) ?_]
      · simp
      · intro s _
        rw [Complex.star_def,
          ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, productChar_norm]
        simp
    · rw [if_neg he]
      exact hs.orthogonal y hy z hz he
  rw [← hgram]
  unfold Selector.gram
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := S) (t := Finset.univ) (g := fun s => s.2.2)
    (fun s _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro l _
  rw [Hgram_sliceH, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨hsS, hsl⟩ := Finset.mem_filter.mp hs
  rw [term_factor s y z, hsl]
  ring

end SliceGram

/-! ## §2 binary 实际后果：同/异 tag 与 odd 投影单射 -/

section Binary65

variable {q r : ℕ} [NeZero q] [NeZero r]

theorem sum_zmod_two65 {M : Type*} [AddCommMonoid M]
    (f : ZMod 2 → M) :
    ∑ l : ZMod 2, f l = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    decide
  rw [h]
  simp [Finset.sum_insert, Finset.sum_singleton]

theorem stdAddChar_one_two65 :
    ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  set x := ZMod.stdAddChar (1 : ZMod 2) with hx
  have hsq : x * x = 1 := by
    rw [hx, ← AddChar.map_add_eq_mul,
      show (1 : ZMod 2) + 1 = 0 from by decide,
      AddChar.map_zero_eq_one]
  have hne : x ≠ 1 := by
    intro h
    have h2 : ZMod.stdAddChar (1 : ZMod 2) =
        ZMod.stdAddChar (0 : ZMod 2) := by
      rw [← hx, h, AddChar.map_zero_eq_one]
    have := ZMod.injective_stdAddChar h2
    exact one_ne_zero this
  have : (x - 1) * (x + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact eq_neg_of_add_eq_zero_left h

/-- **同 tag 正交（even 支 weighted 来源）**：mate 两点
同 binary tag、不同点 ⇒ `μ = 1_{S₀}+1_{S₁}` 的横向
Gram 为零。 -/
theorem binary_same_tag65 {S Y : Finset (Red q r 2)}
    (hs : IsSpectralPair S Y) {y z : Red q r 2}
    (hy : y ∈ Y) (hz : z ∈ Y) (hne : y ≠ z)
    (htag : z.2.2 = y.2.2) :
    Hgram (sliceH S 0) (y.1, y.2.1) (z.1, z.2.1) +
      Hgram (sliceH S 1) (y.1, y.2.1) (z.1, z.2.1) = 0 := by
  have h := slice_gram_decomp hs hy hz
  rw [if_neg hne, sum_zmod_two65] at h
  have hd : z.2.2 - y.2.2 = 0 := sub_eq_zero.mpr htag
  rw [hd] at h
  simpa using h

/-- **异 tag Gram 相等**：mate 两点 binary tag 不同 ⇒
两片横向 Gram 相等。 -/
theorem binary_cross_tag65 {S Y : Finset (Red q r 2)}
    (hs : IsSpectralPair S Y) {y z : Red q r 2}
    (hy : y ∈ Y) (hz : z ∈ Y) (hne : y ≠ z)
    (htag : z.2.2 ≠ y.2.2) :
    Hgram (sliceH S 0) (y.1, y.2.1) (z.1, z.2.1) =
      Hgram (sliceH S 1) (y.1, y.2.1) (z.1, z.2.1) := by
  have h := slice_gram_decomp hs hy hz
  rw [if_neg hne, sum_zmod_two65] at h
  have hd : z.2.2 - y.2.2 = 1 := by
    have hcases : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
    rcases hcases y.2.2 with hy2 | hy2 <;>
      rcases hcases z.2.2 with hz2 | hz2
    · exact absurd (hz2.trans hy2.symm) htag
    · rw [hz2, hy2]; decide
    · rw [hz2, hy2]; decide
    · exact absurd (hz2.trans hy2.symm) htag
  rw [hd] at h
  simp only [zero_mul, one_mul, AddChar.map_zero_eq_one,
    one_mul] at h
  rw [stdAddChar_one_two65] at h
  linear_combination h

/-- co-H 重复（同横向、异 tag）迫使固定岸两片等基数。 -/
theorem slice_card_eq_of_coH_dup65
    {S Y : Finset (Red q r 2)} (hs : IsSpectralPair S Y)
    {y z : Red q r 2} (hy : y ∈ Y) (hz : z ∈ Y)
    (hne : y ≠ z) (hH : (z.1, z.2.1) = (y.1, y.2.1)) :
    (sliceH S 0).card = (sliceH S 1).card := by
  have htag : z.2.2 ≠ y.2.2 := by
    intro ht
    apply hne
    apply Prod.ext
    · exact (congrArg (Prod.fst :
        ZMod (q ^ 2) × ZMod (r ^ 2) → ZMod (q ^ 2))
        hH).symm
    · apply Prod.ext
      · exact (congrArg (Prod.snd :
          ZMod (q ^ 2) × ZMod (r ^ 2) → ZMod (r ^ 2))
          hH).symm
      · exact ht.symm
  have h := binary_cross_tag65 hs hy hz hne htag
  rw [hH, Hgram_self, Hgram_self] at h
  exact_mod_cast h

/-- **odd 基数 ⇒ mate 横向投影单射（无条件）**：
派单 odd 支第一步。co-H 重复 ⇒ `|S|` 偶，矛盾。 -/
theorem injOn_proj_of_odd65 {S Y : Finset (Red q r 2)}
    (hs : IsSpectralPair S Y) (hodd : Odd S.card) :
    Set.InjOn (fun y : Red q r 2 => (y.1, y.2.1))
      (↑Y : Set (Red q r 2)) := by
  intro y hy z hz hH
  by_contra hne
  have hcard := slice_card_eq_of_coH_dup65 hs hy hz hne hH.symm
  have hsum := sum_sliceH_card (a := q) (b := r) (t := 2) S
  rw [sum_zmod_two65] at hsum
  obtain ⟨k, hk⟩ := hodd
  omega

/-- **odd `qr` 两岸投影皆单射**（`q r` 奇素数、
`|S| = q*r`）：派单「both H projections injective」。 -/
theorem binary_odd_injOn65 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    {S Y : Finset (Red q r 2)} (hs : IsSpectralPair S Y)
    (hcard : S.card = q * r) :
    Set.InjOn (fun y : Red q r 2 => (y.1, y.2.1))
        (↑Y : Set (Red q r 2)) ∧
      Set.InjOn (fun y : Red q r 2 => (y.1, y.2.1))
        (↑S : Set (Red q r 2)) ∧
      (projH Y).card = q * r ∧ (projH S).card = q * r := by
  have hodd : Odd (q * r) :=
    (hq.odd_of_ne_two hq2).mul (hr.odd_of_ne_two hr2)
  have hoddS : Odd S.card := hcard ▸ hodd
  have hoddY : Odd Y.card := by
    rw [← hs.card_eq]; exact hoddS
  have hinjY := injOn_proj_of_odd65 hs hoddS
  have hinjS := injOn_proj_of_odd65 hs.symm hoddY
  refine ⟨hinjY, hinjS, ?_, ?_⟩
  · unfold projH
    rw [Finset.card_image_of_injOn hinjY, ← hs.card_eq, hcard]
  · unfold projH
    rw [Finset.card_image_of_injOn hinjS, hcard]

/-- weighted Gram 展开：同 tag 正交即 `μ=1_{S₀}+1_{S₁}`
加权正交（even 支 `M=2` 的实际 weighted 输入形状）。 -/
theorem weighted_gram_eq65 (S : Finset (Red q r 2))
    (u v : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    (∑ x : ZMod (q ^ 2) × ZMod (r ^ 2),
      ((if x ∈ sliceH S 0 then (1 : ℂ) else 0) +
        (if x ∈ sliceH S 1 then (1 : ℂ) else 0)) *
        (star (CRTBridge.productChar₂ x u) *
          CRTBridge.productChar₂ x v)) =
      Hgram (sliceH S 0) u v + Hgram (sliceH S 1) u v := by
  classical
  unfold Hgram
  rw [Finset.sum_congr rfl (g := fun x =>
    (if x ∈ sliceH S 0 then
      star (CRTBridge.productChar₂ x u) *
        CRTBridge.productChar₂ x v else 0) +
    (if x ∈ sliceH S 1 then
      star (CRTBridge.productChar₂ x u) *
        CRTBridge.productChar₂ x v else 0)) ?_]
  · rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.sum_ite_mem, Finset.univ_inter,
      Finset.univ_inter]
  · intro x _
    by_cases h0 : x ∈ sliceH S 0 <;>
      by_cases h1 : x ∈ sliceH S 1 <;> simp [h0, h1] <;> ring

end Binary65

/-! ## §3 odd singleton 切片层 -/

section Fold65

variable {a b p : ℕ} [NeZero a] [NeZero b] [NeZero p]

/-- 同 tag 不同 mate 点 ⇒ 全部 `p` 片 Gram 和为零。 -/
theorem fold_same_tag65 {S Y : Finset (Red a b p)}
    (hs : IsSpectralPair S Y) {y z : Red a b p}
    (hy : y ∈ Y) (hz : z ∈ Y) (hne : y ≠ z)
    (htag : z.2.2 = y.2.2) :
    ∑ l : ZMod p, Hgram (sliceH S l) (y.1, y.2.1)
      (z.1, z.2.1) = 0 := by
  have h := slice_gram_decomp hs hy hz
  rw [if_neg hne] at h
  have hd : z.2.2 - y.2.2 = 0 := sub_eq_zero.mpr htag
  rw [hd] at h
  simpa using h

/-- 同横向、tag 差 `d ≠ 0` 的 mate 对 ⇒ 纯 `p` 矩
`∑ l, stdAddChar (l*d) * |S_l| = 0`（实际 moment，
非假设）。 -/
theorem fold_pure_moment65 {S Y : Finset (Red a b p)}
    (hs : IsSpectralPair S Y) {y z : Red a b p}
    (hy : y ∈ Y) (hz : z ∈ Y) (hne : y ≠ z)
    (hH : (z.1, z.2.1) = (y.1, y.2.1)) :
    ∑ l : ZMod p, ZMod.stdAddChar (l * (z.2.2 - y.2.2)) *
        ((sliceH S l).card : ℂ) = 0 := by
  have h := slice_gram_decomp hs hy hz
  rw [if_neg hne] at h
  rw [Finset.sum_congr rfl (g := fun l : ZMod p =>
    ZMod.stdAddChar (l * (z.2.2 - y.2.2)) *
      ((sliceH S l).card : ℂ)) ?_] at h
  · exact h
  · intro l _
    rw [hH, Hgram_self]

/-- mate 含整条竖线（同一横向点全部 `p` 个 tag）⇒
固定岸各片等基数：纯矩对一切 `d ≠ 0` 成立，经 64A2
`const_of_conj_vanish64` 分离。这是 A2 balance 在
竖线情形的实际特例，不冒充无条件 balance。 -/
theorem slice_card_const_of_vertical65 (hp : p.Prime)
    {S Y : Finset (Red a b p)} (hs : IsSpectralPair S Y)
    {u : ZMod (a ^ 2) × ZMod (b ^ 2)}
    (hvert : ∀ j : ZMod p, (u.1, u.2, j) ∈ Y) :
    ∀ l : ZMod p, (sliceH S l).card = (sliceH S 0).card := by
  classical
  have hζ : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := by
    simpa only [ZMod.addOrderOf_one] using
      SupportTiling.stdAddChar_isPrimitiveRoot_addOrder
        (1 : ZMod p)
  have hpow : ∀ n : ℕ, ZMod.stdAddChar ((n : ℕ) : ZMod p) =
      (ZMod.stdAddChar (1 : ZMod p)) ^ n := by
    intro n
    rw [← AddChar.map_nsmul_eq_pow]
    congr 1
    simp [nsmul_eq_mul]
  have hconst := SquareBatch64A2.const_of_conj_vanish64 hp hζ
    (fun i : Fin p => ((sliceH S (i.val : ZMod p)).card : ℂ))
    (by
      intro u' hu'
      have hd : (u'.val : ZMod p) ≠ 0 := by
        intro h0
        apply hu'
        apply Fin.ext
        have hval : u'.val % p = 0 := by
          have h := congrArg ZMod.val h0
          simpa [ZMod.val_natCast, ZMod.val_zero] using h
        rw [Nat.mod_eq_of_lt u'.isLt] at hval
        simp [hval]
      have hne : (u.1, u.2, (0 : ZMod p)) ≠
          (u.1, u.2, (u'.val : ZMod p)) := by
        intro he
        apply hd
        have h := congrArg (fun w : Red a b p => w.2.2) he
        simpa using h.symm
      have hmom := fold_pure_moment65 hs (hvert 0)
        (hvert (u'.val : ZMod p)) hne rfl
      simp only [sub_zero] at hmom
      rw [← hmom]
      apply Finset.sum_bij (fun i _ => (i.val : ZMod p))
      · intro i _
        exact Finset.mem_univ _
      · intro i _ i' _ he
        apply Fin.ext
        have h := congrArg ZMod.val he
        rwa [ZMod.val_natCast_of_lt i.isLt,
          ZMod.val_natCast_of_lt i'.isLt] at h
      · intro l _
        exact ⟨⟨l.val, ZMod.val_lt l⟩, Finset.mem_univ _,
          by simp⟩
      · intro i _
        have hcast : (i.val : ZMod p) * (u'.val : ZMod p) =
            ((i.val * u'.val : ℕ) : ZMod p) := by
          push_cast
          ring
        rw [hcast, hpow]
        ring_nf)
  intro l
  have h := hconst ⟨l.val, ZMod.val_lt l⟩
  simp only [ZMod.natCast_zmod_val, Fin.val_zero,
    Nat.cast_zero, ZMod.natCast_self] at h
  exact_mod_cast h

end Fold65

/-! ## §4 receiver 化简：单射半边消去 / 有 mate 情形 -/

section Reduce65

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **`BinaryOddInput64` 化简**：单射半边已无条件
（§2），只剩 `D_H` 铺砌一切 mate 投影像的半边
（A1 profile 相等 `S=T` 的产出形状）。 -/
theorem binaryOddInput_of_tiles65 (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hD : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ D : Set (ZMod (q ^ 2) × ZMod (r ^ 2)),
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          TilesWith (projH Y) D) :
    BinaryOddInput64 q r := by
  intro S hS hcard
  obtain ⟨D, hD'⟩ := hD S hS hcard
  refine ⟨D, fun Y hY => ⟨hD' Y hY, ?_⟩⟩
  exact (binary_odd_injOn65 hq hr hq2 hr2 hY hcard).1

/-- `BinaryEvenInput64` 化到有 mate 情形（无 mate 时
任意 `D` 空真）。 -/
theorem binaryEvenInput_of_mate65
    (h : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      (∃ Y : Finset (Red q r 2), IsSpectralPair S Y) →
      ∃ D : Set (ZMod (q ^ 2) × ZMod (r ^ 2)),
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          ∀ j : ZMod 2, TilesWith (sliceH Y j) D) :
    BinaryEvenInput64 q r := by
  intro S hS hcard
  by_cases hmate : ∃ Y, IsSpectralPair S Y
  · exact h S hS hcard hmate
  · exact ⟨∅, fun Y hY => absurd ⟨Y, hY⟩ hmate⟩

/-- `FoldInput64` 化到有 mate 情形（无 mate 时
`A₀ = {0}` 空真，64B1 `fold_exists_of_no_mate` 形）。 -/
theorem foldInput_of_mate65 {a b : ℕ} [NeZero a] [NeZero b]
    (h : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red a b p), S.Nonempty →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        (∃ Y : Finset (Red a b p), IsSpectralPair S Y) →
        ∃ A₀ : Finset (ZMod (a ^ 2) × ZMod (b ^ 2)),
          A₀.Nonempty ∧
          ∀ Y : Finset (Red a b p), IsSpectralPair S Y →
            ∀ j : ZMod p,
              SquareBatch4D.IsSpectralPair₂₂ A₀ (sliceH Y j)) :
    FoldInput64 a b := by
  intro p _ hp hp2 hp3 S hS hcard
  by_cases hmate : ∃ Y, IsSpectralPair S Y
  · exact h p hp hp2 hp3 S hS hcard hmate
  · exact ⟨{0}, by simp,
      fun Y hY => absurd ⟨Y, hY⟩ hmate⟩

end Reduce65

/-! ## §6 接口组装层：A1/A2 派单结论（显式命名假设）
    ⇒ 三 receiver 推出

接口假设清单（待 A1/A2 核销，逐字对应派单）：
(1) A2 odd full singleton fold mate 形（`h23/h32`）；
(2) A2 balance（`hbal`，p=2 只 balance）；
(3) A1 even 同一 `D_H` + selected cover 两色同 marks
    （`hA1even`）；(4) A1 odd exact profile 同一 `D_H`
    + cover（`hA1odd`）。其余真证。 -/

/-- **selected cover 铺砌判据**：`φ` selected tuple
投影、`D` selected 位为零（`φ (x+d) = φ x`）、`φ`
在 `X` 单射（SELF-cover 字面后果）、基数乘积 = 群阶
⇒ 铺砌（64A1 差集分离真消费）。 -/
theorem tilesWith_of_selectedCover65 {G α : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X D : Finset G} (φ : G → α)
    (hcard : X.card * D.card = Fintype.card G)
    (hinj : Set.InjOn φ (↑X : Set G))
    (hfree : ∀ x ∈ X, ∀ d ∈ D, φ (x + d) = φ x) :
    TilesWith X ↑D := by
  refine SquareBatch64A1.tilesWith_of_diffSep64 hcard ?_
  intro x hx x' hx' d hd d' hd' h
  have hφ : φ x = φ x' := by
    rw [← hfree x hx d hd, ← hfree x' hx' d' hd', h]
  have hxx : x = x' := hinj hx hx' hφ
  exact ⟨hxx, add_left_cancel (hxx ▸ h)⟩

example : TilesWith ({0, 1, 2} : Finset (ZMod 6))
    ↑({0, 3} : Finset (ZMod 6)) :=
  tilesWith_of_selectedCover65 (fun x : ZMod 6 => x.val % 3)
    (by decide) (by decide) (by decide)

/-- **A2 fold 接口 ⇒ `FKMSOdd23`**（§4 化简 +
64B1/63B1 真消费；接口条件形，不标无条件）。 -/
theorem fkmsOdd23_of_A2
    (h23 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red 2 3 p), S.Nonempty →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        (∃ Y : Finset (Red 2 3 p), IsSpectralPair S Y) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          A₀.Nonempty ∧
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
            ∀ j : ZMod p,
              SquareBatch4D.IsSpectralPair₂₂ A₀
                (sliceH Y j))
    (h32 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red 3 2 p), S.Nonempty →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        (∃ Y : Finset (Red 3 2 p), IsSpectralPair S Y) →
        ∃ A₀ : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)),
          A₀.Nonempty ∧
          ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
            ∀ j : ZMod p,
              SquareBatch4D.IsSpectralPair₂₂ A₀
                (sliceH Y j)) :
    SquareBatch52A.FKMSOdd23 :=
  fkmsOdd23_of_fold (foldInput_of_mate65 h23)
    (foldInput_of_mate65 h32)

/-- mate 时 `|A₀| ∈ {3,6}` + smallpack 双岸铺砌。 -/
theorem odd23_A0_card_and_tiles65 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S Y : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (hcard : S.card = 3 * p ∨ S.card = 6 * p)
    (hs : IsSpectralPair S Y)
    (hA2 : (∃ Y' : Finset (Red 2 3 p),
        IsSpectralPair S Y') →
      ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        A₀.Nonempty ∧
        ∀ Y' : Finset (Red 2 3 p), IsSpectralPair S Y' →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀
              (sliceH Y' j)) :
    (∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      A₀.Nonempty ∧ (A₀.card = 3 ∨ A₀.card = 6)) ∧
      TilesG S ∧ TilesG Y := by
  obtain ⟨A₀, hA₀, hspec⟩ := hA2 ⟨Y, hs⟩
  exact ⟨⟨A₀, hA₀, fold_A0_card hs hcard (hspec Y hs)⟩,
    tilesG_of_mate (by norm_num) (by norm_num) hp
      (by norm_num) hp2 hp3 hS hs⟩

section Assemble65

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **A2 balance 后果**：两片等基数 + 总 `2qr` ⇒
每片 `qr`（真证）。 -/
theorem slice_card_eq_of_balance65
    {Y : Finset (Red q r 2)} (hcard : Y.card = 2 * q * r)
    (hbal : (sliceH Y 0).card = (sliceH Y 1).card) :
    ∀ j : ZMod 2, (sliceH Y j).card = q * r := by
  have hsum := sum_sliceH_card (a := q) (b := r) (t := 2) Y
  rw [sum_zmod_two65, hcard,
    show 2 * q * r = 2 * (q * r) by ring] at hsum
  have h0 : (sliceH Y 0).card = q * r := by omega
  intro j
  have hj : j = 0 ∨ j = 1 := by
    have h : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
    exact h j
  rcases hj with rfl | rfl
  · exact h0
  · rw [← hbal]; exact h0

/-- **weighted no-both `M=2` 有限收尾**（#49 核
`two_weighted_obstruction64` 真消费，quota `≤2`）。 -/
theorem weighted_noBoth65 {Q R : ℕ} (hq : 3 ≤ q)
    (hr : 3 ≤ r) (hQ : 0 < Q) (hR : 0 < R)
    (hco : Nat.Coprime Q R) (hqr : Nat.Coprime q R)
    (hrq : Nat.Coprime r Q)
    {A B : Fin q → Fin r → ℕ} {a b : ℕ}
    {k0 : Fin r} {l0 : Fin q}
    (hA0 : ∀ l, A l k0 = 0) (hB0 : ∀ k, B l0 k = 0)
    (ha : a ≤ 2) (hb : b ≤ 2)
    (hAtot : total64 A = a * R) (hBtot : total64 B = b * Q)
    (hmass : total64 (combine64 Q R A B) = 2 * (Q * R)) :
    ¬ Additive64 (combine64 Q R A B) :=
  two_weighted_obstruction64 hq hr hQ hR hco hqr hrq
    hA0 hB0 (by omega) (by omega) hAtot hBtot hmass

/-- **pure unmarked pooled 不可能**：`q ∤ 2 * r^k`
（`q r` 不同奇素数，真证）。 -/
theorem not_dvd_two_mul_pow65 {q r k : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hr : r.Prime) (hqr : q ≠ r) :
    ¬ q ∣ 2 * r ^ k := by
  intro h
  rcases hq.dvd_mul.mp h with h2 | hrk
  · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq
      Nat.prime_two).mp h2)
  · rcases k with _ | k
    · simp at hrk
      exact hq.ne_one hrk
    · have hqr' : q ∣ r := hq.dvd_of_dvd_pow hrk
      exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr')

/-- **even 组装**：A2 balance + A1 同一 `D_H`/cover
两色同 marks ⇒ `BinaryEvenInput64`（不推 full）。 -/
theorem binaryEvenInput64_of_A1A2
    (hbal : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        (sliceH Y 0).card = (sliceH Y 1).card)
    (hA1 : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ (D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
        (φ : ZMod (q ^ 2) × ZMod (r ^ 2) →
          ZMod (q ^ 2) × ZMod (r ^ 2)),
        D.card = q * r ∧
        (∀ x : ZMod (q ^ 2) × ZMod (r ^ 2), ∀ d ∈ D,
          φ (x + d) = φ x) ∧
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          ∀ j : ZMod 2,
            Set.InjOn φ (↑(sliceH Y j) :
              Set (ZMod (q ^ 2) × ZMod (r ^ 2)))) :
    BinaryEvenInput64 q r := by
  intro S hS hcard
  obtain ⟨D, φ, hDcard, hfree, hinj⟩ := hA1 S hS hcard
  refine ⟨↑D, fun Y hY j => ?_⟩
  have hYcard : Y.card = 2 * q * r := by
    rw [← hY.card_eq]; exact hcard
  have hslicecard := slice_card_eq_of_balance65 hYcard
    (hbal S hS hcard Y hY) j
  have hprod : (sliceH Y j).card * D.card =
      Fintype.card (ZMod (q ^ 2) × ZMod (r ^ 2)) := by
    rw [hslicecard, hDcard, Fintype.card_prod, ZMod.card,
      ZMod.card]
    ring
  exact tilesWith_of_selectedCover65 φ hprod (hinj Y hY j)
    (fun x _ d hd => hfree x d hd)

/-- **同向 profile mismatch**（#50 rook 核真消费）。 -/
theorem profile_rook_mismatch65 (hq : 3 ≤ q) (hr : 3 ≤ r)
    (c : Fin q → Fin r → Fin 2) :
    ¬ ∀ b, RookClique64
      (colorClass64 (fun _ _ => true) c b) :=
  full_grid_rook_impossible64 hq hr c

/-- **反向 orientation 算术核**：迫 `q ∣ r` 与不同
素数矛盾（moments 本体待 A1）。 -/
theorem not_dvd_of_distinct_primes65 {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    ¬ q ∣ r := by
  intro h
  exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)

/-- **odd 组装**：A1 exact profile + §2 单射真证
⇒ `BinaryOddInput64`。 -/
theorem binaryOddInput64_of_A1 (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hA1 : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ (D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
        (φ : ZMod (q ^ 2) × ZMod (r ^ 2) →
          ZMod (q ^ 2) × ZMod (r ^ 2)),
        D.card = q * r ∧
        (∀ x : ZMod (q ^ 2) × ZMod (r ^ 2), ∀ d ∈ D,
          φ (x + d) = φ x) ∧
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          Set.InjOn φ (↑(projH Y) :
            Set (ZMod (q ^ 2) × ZMod (r ^ 2)))) :
    BinaryOddInput64 q r := by
  apply binaryOddInput_of_tiles65 hq hr hq2 hr2
  intro S hS hcard
  obtain ⟨D, φ, hDcard, hfree, hinj⟩ := hA1 S hS hcard
  refine ⟨↑D, fun Y hY => ?_⟩
  have hprojcard : (projH Y).card = q * r :=
    (binary_odd_injOn65 hq hr hq2 hr2 hY hcard).2.2.1
  have hprod : (projH Y).card * D.card =
      Fintype.card (ZMod (q ^ 2) × ZMod (r ^ 2)) := by
    rw [hprojcard, hDcard, Fintype.card_prod, ZMod.card,
      ZMod.card]
    ring
  exact tilesWith_of_selectedCover65 φ hprod (hinj Y hY)
    (fun x _ d hd => hfree x d hd)

/-- **binary 组装**：接口 (2)(3)(4) ⇒ 任意非空 `S`
共补集（63A2 经 64B1 真消费）。 -/
theorem exists_common_binary65 (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r) {S : Finset (Red q r 2)} (hS : S.Nonempty)
    (hbal : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        (sliceH Y 0).card = (sliceH Y 1).card)
    (hA1even : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ (D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
        (φ : ZMod (q ^ 2) × ZMod (r ^ 2) →
          ZMod (q ^ 2) × ZMod (r ^ 2)),
        D.card = q * r ∧
        (∀ x : ZMod (q ^ 2) × ZMod (r ^ 2), ∀ d ∈ D,
          φ (x + d) = φ x) ∧
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          ∀ j : ZMod 2,
            Set.InjOn φ (↑(sliceH Y j) :
              Set (ZMod (q ^ 2) × ZMod (r ^ 2))))
    (hA1odd : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ (D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
        (φ : ZMod (q ^ 2) × ZMod (r ^ 2) →
          ZMod (q ^ 2) × ZMod (r ^ 2)),
        D.card = q * r ∧
        (∀ x : ZMod (q ^ 2) × ZMod (r ^ 2), ∀ d ∈ D,
          φ (x + d) = φ x) ∧
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          Set.InjOn φ (↑(projH Y) :
            Set (ZMod (q ^ 2) × ZMod (r ^ 2)))) :
    ∃ C : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith Y C :=
  exists_common_binaryClose_of_inputs hq hr hq2 hr2 hqr hS
    (binaryOddInput64_of_A1 hq hr hq2 hr2 hA1odd)
    (binaryEvenInput64_of_A1A2 hbal hA1even)

end Assemble65

example : ¬ (3 : ℕ) ∣ 2 * 5 ^ 4 :=
  not_dvd_two_mul_pow65 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

example (c : Fin 3 → Fin 5 → Fin 2) :
    ¬ ∀ b, RookClique64
      (colorClass64 (fun _ _ => true) c b) :=
  profile_rook_mismatch65 (by norm_num) (by norm_num) c

#check @tilesWith_of_selectedCover65
#check @fkmsOdd23_of_A2
#check @odd23_A0_card_and_tiles65
#check @slice_card_eq_of_balance65
#check @weighted_noBoth65
#check @not_dvd_two_mul_pow65
#check @binaryEvenInput64_of_A1A2
#check @profile_rook_mismatch65
#check @not_dvd_of_distinct_primes65
#check @binaryOddInput64_of_A1
#check @exists_common_binary65
#print axioms tilesWith_of_selectedCover65
#print axioms fkmsOdd23_of_A2
#print axioms odd23_A0_card_and_tiles65
#print axioms slice_card_eq_of_balance65
#print axioms weighted_noBoth65
#print axioms not_dvd_two_mul_pow65
#print axioms binaryEvenInput64_of_A1A2
#print axioms binaryOddInput64_of_A1
#print axioms exists_common_binary65


/-! ## §5 真调用例与验收登记

真证（无条件）：§1 切片 Gram 分解；§2 binary 同 tag
weighted 正交、异 tag Gram 相等、odd `qr` 两岸投影
单射 + 投影像基数、weighted Gram 展开；§3 odd
singleton 同 tag 和零、纯 `p` 矩；§4 三 receiver
化简（odd 单射半边消去）。

精确残余（exact failed implication，未证）：
(1) Fold：有 mate 时 `A₀` 存在且每片 `sliceH Y j`
为 `A₀` 谱——需 65A2 singleton full fold（cross H
spectra）+ 65A1 CM 切片同 marks；本文件只供切片
Gram/moment 层与 64B1 的 `D×{0}` 回提。
(2) BinaryEven：同一 `D_H` 铺砌两片——需 A2 balance
（`|Y₀|=|Y₁|=qr`）+ A1 weighted no-both（`M=2`，
有限核 64B1 #49 已备）+ reflected cover ⇒ `D_H`；
本文件供 weighted 正交实际来源。
(3) BinaryOdd：`D_H` 铺砌投影像——需 A1 profile
相等（rook #50 + opposite orientation pure moments，
64B1 已备有限核）；单射半边已消去。
65A1/A2 文件撰写时未推送，接口以已推送为准登记如上，
不假设其签名。 -/

example {S Y : Finset (Red 3 5 2)} (hs : IsSpectralPair S Y)
    (hcard : S.card = 15) :
    Set.InjOn (fun y : Red 3 5 2 => (y.1, y.2.1))
        (↑Y : Set (Red 3 5 2)) ∧
      (projH Y).card = 15 := by
  have h := binary_odd_injOn65 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hcard
  exact ⟨h.1, h.2.2.1⟩

example (h23 : FoldInput64 2 3) (h32 : FoldInput64 3 2) :
    SquareBatch52A.FKMSOdd23 :=
  fkmsOdd23_of_fold h23 h32

#check @Hgram
#check @slice_gram_decomp
#check @binary_same_tag65
#check @binary_cross_tag65
#check @injOn_proj_of_odd65
#check @binary_odd_injOn65
#check @weighted_gram_eq65
#check @fold_same_tag65
#check @fold_pure_moment65
#check @slice_card_const_of_vertical65
#check @binaryOddInput_of_tiles65
#check @binaryEvenInput_of_mate65
#check @foldInput_of_mate65
#print axioms slice_gram_decomp
#print axioms binary_same_tag65
#print axioms binary_cross_tag65
#print axioms injOn_proj_of_odd65
#print axioms binary_odd_injOn65
#print axioms weighted_gram_eq65
#print axioms fold_pure_moment65
#print axioms slice_card_const_of_vertical65
#print axioms binaryOddInput_of_tiles65
#print axioms foldInput_of_mate65

end PaqBRC.SquareBatch65B1
