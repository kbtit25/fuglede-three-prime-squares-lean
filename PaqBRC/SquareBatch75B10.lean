module

public import PaqBRC.SquareBatch75B4

@[expose] public section

/-!
# 三平方 batch75 线 B10：note-220 §2 comparer 谱导出本体

75B4 残余登记的共同卡点：§2 product 图的谱导出——
`Y_Q/Y_P`、`Y_Q/Y_R` 臂比较点相对 `q²/p²`、`q²/r²`
分离 + 缺失顶层 annihilation 的 comparer 矩形系数
识别（63B3/64C1 接收器已备，66C1 登记同一卡点）。

本文件从 actual 谱对数据真证该导出（单射层形：
每 `lowQ` 切片 `b` 有顶层 `j₀` 使 `tableW X b j₀ =`
立方基数，即切片内 `topQ ≡ j₀`，其余顶层缺失）：

1. **comparer 矩形**（`comparer_rectangle_armQP`）：
   `yP` 在 p 臂（低位 `(t,0,0)`，`t ≠ 0`）、`yQ` 在
   q 臂（低位 `(0,s,0)`，`s ≠ 0`）⇒ 相对 `p²/q²`
   分离（`gram_filter_lowP/lowQ`）隔离列 `(a,b)`，
   相位分解后按 `topQ` 分组得
   `∑_j (ζ_q^{q-s})^j M_j = 0`，`M_j` 为列内
   `topQ = j` 点的矩形矩；缺失顶层 `M_j = 0`
   （`j ≠ j₀`）+ 63B3 annihilation ⇒ `M_{j₀} = 0`，
   即矩形 `∑_{c<r} (ζ_r^w)^c ∑_{x∈cube a b c}
   (ζ_p^t)^{topP x} = 0`，`w` 为两臂点 `topR` 差代表。
2. **横向分离**（`cube_topP_moment_const_of_comparer`）：
   `topR yP ≠ topR yQ` ⇒ 相对素数 `r` 分离
   （`coeff_eq_of_prime_sum`，64C1 graph 接收器同形
   输入）⇒ 立方 `topP` 相位和与 `c` 无关。
3. **product 图集层**（`topP_image_indep_lowR_of_comparer`）：
   `t = 1` 时相位和恒定 + 立方等基数 ⇒ `topP` 计数
   向量与 `c` 无关（系数分离）⇒ `(cube X a b c).image
   topP` 与 `c` 无关——220 §2「`topP` 图只依赖
   `lowP`」的集层形（配对层见文末残余）。
4. **镜像**（`comparer_rectangle_armQR` 等）：交换
   p/r 两轴搬运，`Y_Q/Y_R` 比较 ⇒ 矩形
   `∑_{a<p} (ζ_p^u)^a ∑_{x∈cube a b c} (ζ_r^{t'})^{topR x}
   = 0`，`topP` 横向不同 ⇒ `topR` 像与 `a` 无关。

未闭合（文末精确登记）：横向顶位不同的比较点对
存在性（或无比较支质量计数）、立方内配对/bundle
对齐、中间 `k` 支排除与 Y 侧 shear——
`GridTiles220InjectiveSmallCore11` 本体未闭合，
不加假设、不打包 supply。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75B10

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. digit 小引理 -/

/-- 差的低位：减数低位为零时差低位 = 被减数低位。 -/
theorem sub_val_mod_of_low_zero {ℓ : ℕ} [NeZero ℓ]
    {u v : ZMod (ℓ ^ 2)} (hu : u.val % ℓ = 0) {t : ℕ}
    (hv : v.val % ℓ = t) (ht : t < ℓ) :
    (v - u).val % ℓ = t := by
  have hadd := ZMod.val_add (v - u) u
  rw [sub_add_cancel] at hadd
  have hmod : ((v - u).val + u.val) % ℓ = t := by
    have h1 : v.val % ℓ = ((v - u).val + u.val) % ℓ := by
      rw [hadd, Nat.mod_mod_of_dvd _
        (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0))]
    rw [hv] at h1
    exact h1.symm
  rw [Nat.add_mod, hu, add_zero, Nat.mod_mod] at hmod
  exact hmod

/-- 切片顶层恒定：`tableW X b j₀ a c =` 立方基数 ⇒
立方内每点 `topQ = j₀`（单射层 `hinj` 的点形）。 -/
theorem topQ_eq_of_tableW {X : Finset (Sq p q r)}
    {b j₀ a c : ℕ}
    (hW : SquareBatch5C.tableW X b j₀ a c =
      (cube X a b c).card)
    {x : Sq p q r} (hx : x ∈ cube X a b c) :
    topQ x = j₀ := by
  classical
  have hcard : ((cube X a b c).filter
      fun x => topQ x = j₀).card = (cube X a b c).card := by
    have h := hW
    unfold SquareBatch5C.tableW at h
    exact_mod_cast h
  have heq : (cube X a b c).filter (fun x => topQ x = j₀) =
      cube X a b c :=
    eq_of_subset_of_card_le (filter_subset _ _)
      (le_of_eq hcard.symm)
  have hx' : x ∈ (cube X a b c).filter
      (fun x => topQ x = j₀) := by
    rw [heq]; exact hx
  exact (mem_filter.mp hx').2

/-! ## 1. comparer 矩形：`Y_Q/Y_P` 相对 `q²/p²` 分离
+ 缺失顶层 annihilation -/

/-- **comparer 相位分解**：`yP` 低位 `(t,0,0)`、`yQ`
低位 `(0,s,0)`（`0 < s < q`，`t < p`），`x` 在列
`lowP = a, lowQ = b` 上时 Gram 项 =
列常数 × `(ζ_q^{q-s})^{topQ x} (ζ_r^w)^{lowR x}
(ζ_p^t)^{topP x}`，`w = topR yP + r - topR yQ`。
p/q 两轴满阶差给出 `topP/topQ` 相位，r 轴低位同
中心只剩 `lowR` 相位（220 §2 相对分离的相位形）。 -/
theorem gram_term_armQP {yP yQ x : Sq p q r} {t s a b : ℕ}
    (ht : t < p) (hs0 : 0 < s) (hsq : s < q)
    (hP : lowP yP = t) (hPQ : lowQ yP = 0)
    (hPR : lowR yP = 0)
    (hQP : lowP yQ = 0) (hQ : lowQ yQ = s)
    (hQR : lowR yQ = 0)
    (hxP : lowP x = a) (hxQ : lowQ x = b) :
    star (productChar x yQ) * productChar x yP =
      (ZMod.stdAddChar ((yP.1 - yQ.1) *
          ((a : ℕ) : ZMod (p ^ 2))) *
        ZMod.stdAddChar ((yP.2.1 - yQ.2.1) *
          ((b : ℕ) : ZMod (q ^ 2)))) *
      ((ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ topQ x *
        ((ZMod.stdAddChar (1 : ZMod r) ^
            (topR yP + r - topR yQ)) ^ lowR x *
          (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x)) := by
  have hcoordP : star (ZMod.stdAddChar (x.1 * yQ.1)) *
        ZMod.stdAddChar (x.1 * yP.1) =
      ZMod.stdAddChar ((yP.1 - yQ.1) *
          ((a : ℕ) : ZMod (p ^ 2))) *
        (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x := by
    rw [star_stdAddChar_mul,
      show x.1 * yP.1 - x.1 * yQ.1 = (yP.1 - yQ.1) * x.1 by
        ring,
      stdAddChar_mul_cube (yP.1 - yQ.1) x.1 hxP,
      sub_val_mod_of_low_zero hQP hP ht]
    rfl
  have hcoordQ : star (ZMod.stdAddChar (x.2.1 * yQ.2.1)) *
        ZMod.stdAddChar (x.2.1 * yP.2.1) =
      ZMod.stdAddChar ((yP.2.1 - yQ.2.1) *
          ((b : ℕ) : ZMod (q ^ 2))) *
        (ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ topQ x := by
    have hQ' : yQ.2.1.val % q = s := hQ
    rw [star_stdAddChar_mul,
      show x.2.1 * yP.2.1 - x.2.1 * yQ.2.1 =
        (yP.2.1 - yQ.2.1) * x.2.1 by ring,
      stdAddChar_mul_cube (yP.2.1 - yQ.2.1) x.2.1 hxQ,
      SquareBatch5C.sub_val_mod_eq yQ.2.1 yP.2.1 hPQ
        (by rw [hQ']; exact hs0) (by rw [hQ']; exact hsq),
      hQ']
    rfl
  have hcoordR : star (ZMod.stdAddChar (x.2.2 * yQ.2.2)) *
        ZMod.stdAddChar (x.2.2 * yP.2.2) =
      (ZMod.stdAddChar (1 : ZMod r) ^
          (topR yP + r - topR yQ)) ^ lowR x := by
    rw [star_stdAddChar_mul,
      show x.2.2 * yP.2.2 - x.2.2 * yQ.2.2 =
        (yP.2.2 - yQ.2.2) * x.2.2 by ring,
      SquareBatch5C.sub_eq_cast_mul (NeZero.pos r)
        yQ.2.2 yP.2.2 hQR hPR,
      stdAddChar_top_mul, ← pow_mul]
    rfl
  have hgen : ∀ A B C D E F : ℂ,
      star (A * B * C) * (D * E * F) =
        (star A * D) * (star B * E) * (star C * F) := by
    intro A B C D E F
    simp only [star_mul]
    ring
  unfold productChar
  rw [hgen, hcoordP, hcoordQ, hcoordR]
  ring

/-- **comparer 矩形真实导出**（220 §2 本体）：
actual 谱对、单射层切片（`lowQ = b` 切片顶层恒
`j₀`，其余顶层缺失）下，p 臂点 `yP`（低位
`(t,0,0)`，`t ≠ 0`）与 q 臂点 `yQ`（低位
`(0,s,0)`，`s ≠ 0`）的比较给出矩形
`∑_{c<r} (ζ_r^w)^c ∑_{x∈cube a b c} (ζ_p^t)^{topP x}
= 0`，`w = topR yP + r - topR yQ`。
路线：相对 `p²/q²` 分离隔离列 `(a,b)` → 相位分解
→ 按 `topQ` 分组 `∑_j (ζ_q^{q-s})^j M_j = 0` →
缺失顶层 `M_j = 0`（`j ≠ j₀`）→ 63B3
annihilation 接收器 ⇒ `M_{j₀} = 0` = 矩形。 -/
theorem comparer_rectangle_armQP
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {yP yQ : Sq p q r} (hyP : yP ∈ Y) (hyQ : yQ ∈ Y)
    {t s : ℕ} (ht0 : t ≠ 0) (ht : t < p)
    (hs0 : s ≠ 0) (hsq : s < q)
    (hP : lowP yP = t) (hPQ : lowQ yP = 0)
    (hPR : lowR yP = 0)
    (hQP : lowP yQ = 0) (hQ : lowQ yQ = s)
    (hQR : lowR yQ = 0)
    {a b : ℕ} (ha : a < p) (hb : b < q)
    (hinj : ∃ j₀ < q, ∀ a' < p, ∀ c < r,
      SquareBatch5C.tableW X b j₀ a' c =
        (cube X a' b c).card) :
    ∑ c ∈ range r,
      (ZMod.stdAddChar (1 : ZMod r) ^
          (topR yP + r - topR yQ)) ^ c *
        ∑ x ∈ cube X a b c,
          (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x = 0 := by
  classical
  obtain ⟨j₀, hj₀, hj₀W⟩ := hinj
  set S := (X.filter fun x => lowQ x = b).filter
    fun x => lowP x = a with hSdef
  set w := topR yP + r - topR yQ with hwdef
  have hyne : yQ ≠ yP := by
    intro h
    apply ht0
    rw [← hP, ← h, hQP]
  have hgram : Selector.gram productChar S yQ yP = 0 :=
    gram_filter_lowP hp hq hr hpq hpr
      (gram_filter_lowQ hp hq hr hpq hqr
        (hs.orthogonal yQ hyQ yP hyP hyne)
        (by rw [hQ, hPQ]; exact hs0) hb)
      (by rw [hQP, hP]; exact Ne.symm ht0) ha
  -- 列内每点 topQ = j₀（缺失顶层）
  have htopQ : ∀ x ∈ S, topQ x = j₀ := by
    intro x hx
    rw [hSdef] at hx
    simp only [mem_filter] at hx
    obtain ⟨⟨hxX, hxQ⟩, hxP⟩ := hx
    exact topQ_eq_of_tableW
      (hj₀W a ha (lowR x) (lowR_lt hr.pos x))
      (mem_filter.mpr ⟨hxX, hxP, hxQ, rfl⟩)
  -- 相位分解求和，消去列常数
  have hsum : ∑ x ∈ S,
      (ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ topQ x *
        ((ZMod.stdAddChar (1 : ZMod r) ^ w) ^ lowR x *
          (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x) = 0 := by
    have hC : (ZMod.stdAddChar ((yP.1 - yQ.1) *
          ((a : ℕ) : ZMod (p ^ 2))) *
        ZMod.stdAddChar ((yP.2.1 - yQ.2.1) *
          ((b : ℕ) : ZMod (q ^ 2)))) ≠ 0 :=
      mul_ne_zero (stdAddChar_ne_zero _) (stdAddChar_ne_zero _)
    have h := hgram
    unfold Selector.gram at h
    rw [sum_congr rfl (g := fun x =>
      (ZMod.stdAddChar ((yP.1 - yQ.1) *
            ((a : ℕ) : ZMod (p ^ 2))) *
          ZMod.stdAddChar ((yP.2.1 - yQ.2.1) *
            ((b : ℕ) : ZMod (q ^ 2)))) *
        ((ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ topQ x *
          ((ZMod.stdAddChar (1 : ZMod r) ^ w) ^ lowR x *
            (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x)))
      (fun x hx => by
        rw [hSdef] at hx
        simp only [mem_filter] at hx
        obtain ⟨⟨-, hxQ⟩, hxP⟩ := hx
        exact gram_term_armQP ht (Nat.pos_of_ne_zero hs0) hsq
          hP hPQ hPR hQP hQ hQR hxP hxQ),
      ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left hC
  -- 按 topQ 分组：annihilation 接收器输入形
  set M : ℕ → ℂ := fun j =>
    ∑ x ∈ S.filter (fun x => topQ x = j),
      (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ lowR x *
        (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x with hMdef
  have hgroup : ∑ j ∈ range q,
      (ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ j * M j = 0 := by
    rw [← hsum, ← sum_fiberwise_of_maps_to (g := topQ)
      (t := range q)
      (fun x _ => mem_range.mpr (topQ_lt hq.pos x))]
    apply sum_congr rfl
    intro j _
    rw [hMdef]
    simp only []
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  haveI : NeZero (p * r) :=
    ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne r)⟩
  have hMmem : ∀ j < q, M j ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (p * r))} : Set ℂ) := by
    intro j _
    rw [hMdef]
    simp only []
    apply sum_mem
    intro x _
    rw [← pow_mul, ← pow_mul]
    exact mul_mem
      (zeta_pow_mem_adjoin (dvd_mul_left r p) _)
      (zeta_pow_mem_adjoin (dvd_mul_right p r) _)
  have hMmiss : ∀ j : ℕ, j ≠ j₀ → M j = 0 := by
    intro j hj
    rw [hMdef]
    simp only []
    apply sum_eq_zero
    intro x hx
    obtain ⟨hxS, hxj⟩ := mem_filter.mp hx
    exact absurd (htopQ x hxS) (by rw [hxj]; exact hj)
  -- 缺失顶层 j₁ ≠ j₀ 存在（q ≥ 2），annihilation
  obtain ⟨j₁, hj₁, hj₁ne⟩ : ∃ j₁ < q, j₁ ≠ j₀ := by
    by_cases h0 : j₀ = 0
    · exact ⟨1, by have := hq.two_le; omega,
        by rw [h0]; norm_num⟩
    · exact ⟨0, hq.pos, Ne.symm h0⟩
  have hMj₀ : M j₀ = 0 :=
    SquareBatch63B3.eq_zero_of_prime_moment_eq_zero_of_missing
      (q := q) (H := p * r) hq
      (Nat.Coprime.mul_right
        ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
        ((Nat.coprime_primes hq hr).mpr hqr))
      hMmem
      (by
        intro hdvd
        have hlt : q - s < q := by omega
        have hpos : 0 < q - s := by omega
        exact absurd (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
          (by omega))
      hgroup hj₁ (hMmiss j₁ hj₁ne) j₀ hj₀
  -- M j₀ 即矩形：filter 恒等 + 按 lowR 分组
  rw [← hMj₀, hMdef]
  simp only []
  have hfilterS : S.filter (fun x => topQ x = j₀) = S :=
    filter_true_of_mem (fun x hx => htopQ x hx)
  rw [hfilterS, ← sum_fiberwise_of_maps_to (g := lowR)
    (t := range r)
    (fun x _ => mem_range.mpr (lowR_lt hr.pos x))]
  apply sum_congr rfl
  intro c _
  have hcube : S.filter (fun x => lowR x = c) = cube X a b c := by
    ext x
    simp only [hSdef, cube, mem_filter]
    tauto
  rw [hcube, Finset.mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2.2.2]

/-! ## 2. 横向分离：立方 `topP` 相位和与 `lowR` 无关 -/

/-- **comparer 横向分离**（220 §2「相对素数分离使
相位相等」）：矩形 + `topR yP ≠ topR yQ`（横向顶位
不同，`w` 不被 `r` 整除）⇒ 相对 `r` 系数分离
（64C1 graph 接收器同形输入：矩形系数在
`ℚ(ζ_p)` 中）⇒ 立方 `topP` 相位和
`∑_{x∈cube a b c} (ζ_p^t)^{topP x}` 与 `c` 无关。 -/
theorem cube_topP_moment_const_of_comparer
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {yP yQ : Sq p q r} (hyP : yP ∈ Y) (hyQ : yQ ∈ Y)
    {t s : ℕ} (ht0 : t ≠ 0) (ht : t < p)
    (hs0 : s ≠ 0) (hsq : s < q)
    (hP : lowP yP = t) (hPQ : lowQ yP = 0)
    (hPR : lowR yP = 0)
    (hQP : lowP yQ = 0) (hQ : lowQ yQ = s)
    (hQR : lowR yQ = 0)
    (htopR : topR yP ≠ topR yQ)
    {a b : ℕ} (ha : a < p) (hb : b < q)
    (hinj : ∃ j₀ < q, ∀ a' < p, ∀ c < r,
      SquareBatch5C.tableW X b j₀ a' c =
        (cube X a' b c).card)
    {c c' : ℕ} (hc : c < r) (hc' : c' < r) :
    (∑ x ∈ cube X a b c,
        (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x) =
      ∑ x ∈ cube X a b c',
        (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x := by
  classical
  have hrect := comparer_rectangle_armQP hp hq hr hpq hpr hqr
    hs hyP hyQ ht0 ht hs0 hsq hP hPQ hPR hQP hQ hQR ha hb hinj
  exact coeff_eq_of_prime_sum hr
    ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
    (fun c => ∑ x ∈ cube X a b c,
      (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x)
    (fun c _ => sum_mem fun x _ => by
      rw [← pow_mul]
      exact zeta_pow_mem_adjoin dvd_rfl _)
    (topR yP + r - topR yQ)
    (SquareBatch5C.not_dvd_top_diff (topR_lt hr.pos yQ)
      (topR_lt hr.pos yP) (Ne.symm htopR))
    hrect hc hc'

/-! ## 3. product 图集层：`topP` 像与 `lowR` 无关 -/

/-- **product 图集层导出**（220 §2 `g_z(e)` 只依赖
`e` 的集层形）：`t = 1` 的 comparer 横向分离给出
`∑_{x∈cube a b c} ζ_p^{topP x}` 与 `c` 无关；立方
等基数 `k` 下系数分离（差计数全等 + 总和零 ⇒ 差
计数全零）⇒ `topP` 计数向量、从而像集
`(cube X a b c).image topP` 与 `c` 无关，只依赖
`(a, b)`。立方内 `topP`–`topR` 配对是否随 `c`
变不在此结论内（文末残余）。 -/
theorem topP_image_indep_lowR_of_comparer
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {yP yQ : Sq p q r} (hyP : yP ∈ Y) (hyQ : yQ ∈ Y)
    {s : ℕ} (hs0 : s ≠ 0) (hsq : s < q)
    (hP : lowP yP = 1) (hPQ : lowQ yP = 0)
    (hPR : lowR yP = 0)
    (hQP : lowP yQ = 0) (hQ : lowQ yQ = s)
    (hQR : lowR yQ = 0)
    (htopR : topR yP ≠ topR yQ)
    {a b k : ℕ} (ha : a < p) (hb : b < q)
    (hinj : ∃ j₀ < q, ∀ a' < p, ∀ c < r,
      SquareBatch5C.tableW X b j₀ a' c =
        (cube X a' b c).card)
    (hgrid : ∀ c < r, (cube X a b c).card = k)
    {c c' : ℕ} (hc : c < r) (hc' : c' < r) :
    (cube X a b c).image topP =
      (cube X a b c').image topP := by
  classical
  have hconst := cube_topP_moment_const_of_comparer
    hp hq hr hpq hpr hqr hs hyP hyQ (t := 1) one_ne_zero
    hp.one_lt hs0 hsq hP hPQ hPR hQP hQ hQR htopR ha hb
    hinj hc hc'
  -- 相位和按 topP 值分组 = 计数加权和
  have hmoment : ∀ S : Finset (Sq p q r),
      (∑ x ∈ S, (ZMod.stdAddChar (1 : ZMod p) ^ 1) ^ topP x) =
        ∑ α ∈ range p, (ZMod.stdAddChar (1 : ZMod p)) ^ α *
          ((S.filter fun x => topP x = α).card : ℂ) := by
    intro S
    rw [← sum_fiberwise_of_maps_to (g := topP) (t := range p)
      (fun x _ => mem_range.mpr (topP_lt hp.pos x))]
    apply sum_congr rfl
    intro α _
    rw [sum_congr rfl (g := fun _ =>
      (ZMod.stdAddChar (1 : ZMod p)) ^ α)
      (fun x hx => by rw [pow_one, (mem_filter.mp hx).2]),
      sum_const, nsmul_eq_mul, mul_comm]
  rw [hmoment, hmoment] at hconst
  -- 差计数 D：∑ ζ_p^α D α = 0 ⇒ D 全等 ⇒ D 全零
  set D : ℕ → ℂ := fun α =>
    ((cube X a b c).filter (fun x => topP x = α)).card -
      ((cube X a b c').filter (fun x => topP x = α)).card
    with hDdef
  have hDsum : ∑ α ∈ range p,
      (ZMod.stdAddChar (1 : ZMod p) ^ 1) ^ α * D α = 0 := by
    rw [← sub_eq_zero] at hconst
    rw [← hconst, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro α _
    rw [hDdef]
    simp only []
    rw [pow_one]
    ring
  have hDeq : ∀ α < p, D α = D 0 := fun α hα =>
    coeff_eq_of_prime_sum hp (Nat.coprime_one_right p) D
      (fun α _ => sub_mem (natCast_mem_adjoin _)
        (natCast_mem_adjoin _))
      1 (by
        intro hdvd
        have := Nat.le_of_dvd one_pos hdvd
        have := hp.two_le
        omega)
      hDsum hα hp.pos
  have hsumD : ∑ α ∈ range p, D α = 0 := by
    have hcard : ∀ S : Finset (Sq p q r),
        ∑ α ∈ range p,
          ((S.filter fun x => topP x = α).card : ℂ) =
            S.card := by
      intro S
      rw [← Nat.cast_sum]
      congr 1
      exact (card_eq_sum_card_fiberwise
        (fun x _ => mem_range.mpr (topP_lt hp.pos x))).symm
    rw [hDdef]
    simp only []
    rw [Finset.sum_sub_distrib, hcard, hcard, hgrid c hc,
      hgrid c' hc', sub_self]
  have hD0 : D 0 = 0 := by
    have h : (p : ℂ) * D 0 = 0 := by
      rw [← hsumD, Finset.sum_congr rfl
        (g := fun _ => D 0)
        (fun α hα => hDeq α (mem_range.mp hα)),
        sum_const, card_range, nsmul_eq_mul]
    exact (mul_eq_zero.mp h).resolve_left
      (by exact_mod_cast hp.pos.ne')
  have hcount : ∀ α < p,
      ((cube X a b c).filter (fun x => topP x = α)).card =
        ((cube X a b c').filter (fun x => topP x = α)).card := by
    intro α hα
    have h : D α = 0 := by rw [hDeq α hα, hD0]
    rw [hDdef] at h
    simp only [] at h
    have h' : (((cube X a b c).filter
          (fun x => topP x = α)).card : ℂ) =
        ((cube X a b c').filter (fun x => topP x = α)).card :=
      sub_eq_zero.mp h
    exact_mod_cast h'
  ext α
  by_cases hα : α < p
  · constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      have hpos : 0 < ((cube X a b c').filter
          (fun y => topP y = topP x)).card := by
        rw [← hcount (topP x) (topP_lt hp.pos x)]
        exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
      obtain ⟨x', hx'⟩ := card_pos.mp hpos
      exact mem_image.mpr
        ⟨x', (mem_filter.mp hx').1, (mem_filter.mp hx').2⟩
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      have hpos : 0 < ((cube X a b c).filter
          (fun y => topP y = topP x)).card := by
        rw [hcount (topP x) (topP_lt hp.pos x)]
        exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
      obtain ⟨x', hx'⟩ := card_pos.mp hpos
      exact mem_image.mpr
        ⟨x', (mem_filter.mp hx').1, (mem_filter.mp hx').2⟩
  · constructor <;> intro h <;>
      obtain ⟨x, -, rfl⟩ := mem_image.mp h <;>
      exact absurd (topP_lt hp.pos x) hα

/-! ## 4. 镜像：`Y_Q/Y_R` comparer（p/r 轴交换搬运） -/

/-- 交换 p/r 两轴（q 轴不动，annihilation 轴保持）。 -/
def swap13 (x : Sq p q r) : Sq r q p := (x.2.2, x.2.1, x.1)

theorem lowP_swap13 (x : Sq p q r) :
    lowP (swap13 x) = lowR x := rfl

theorem lowQ_swap13 (x : Sq p q r) :
    lowQ (swap13 x) = lowQ x := rfl

theorem lowR_swap13 (x : Sq p q r) :
    lowR (swap13 x) = lowP x := rfl

theorem topP_swap13 (x : Sq p q r) :
    topP (swap13 x) = topR x := rfl

theorem topQ_swap13 (x : Sq p q r) :
    topQ (swap13 x) = topQ x := rfl

theorem topR_swap13 (x : Sq p q r) :
    topR (swap13 x) = topP x := rfl

theorem swap13_injective :
    Function.Injective (swap13 (p := p) (q := q) (r := r)) := by
  intro x y h
  simp only [swap13, Prod.mk.injEq] at h
  exact Prod.ext h.2.2 (Prod.ext h.2.1 h.1)

theorem productChar_swap13 (x y : Sq p q r) :
    productChar (swap13 x) (swap13 y) = productChar x y := by
  simp only [swap13, productChar]
  ring

theorem spectralPair_swap13 {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) :
    IsSpectralPair (X.image swap13) (Y.image swap13) :=
  hs.image _ _ swap13_injective.injOn swap13_injective.injOn
    fun x _ y _ => productChar_swap13 x y

theorem cube_swap13 (X : Finset (Sq p q r)) (a b c : ℕ) :
    cube (X.image swap13) c b a =
      (cube X a b c).image swap13 := by
  ext y
  constructor
  · intro hy
    simp only [cube, mem_filter, mem_image] at hy
    obtain ⟨⟨x, hxX, rfl⟩, h1, h2, h3⟩ := hy
    exact mem_image.mpr ⟨x, mem_filter.mpr
      ⟨hxX, by rw [← lowR_swap13]; exact h3,
        by rw [← lowQ_swap13]; exact h2,
        by rw [← lowP_swap13]; exact h1⟩, rfl⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    simp only [cube, mem_filter] at hx ⊢
    exact ⟨mem_image.mpr ⟨x, hx.1, rfl⟩,
      by rw [lowP_swap13]; exact hx.2.2.2,
      by rw [lowQ_swap13]; exact hx.2.2.1,
      by rw [lowR_swap13]; exact hx.2.1⟩

theorem tableW_swap13 (X : Finset (Sq p q r)) (b j a c : ℕ) :
    SquareBatch5C.tableW (X.image swap13) b j c a =
      SquareBatch5C.tableW X b j a c := by
  unfold SquareBatch5C.tableW
  rw [cube_swap13, Finset.filter_image]
  have hfilter : (cube X a b c).filter
        (fun x => topQ (swap13 x) = j) =
      (cube X a b c).filter (fun x => topQ x = j) :=
    filter_congr (fun x _ => by rw [topQ_swap13])
  rw [hfilter, card_image_of_injOn swap13_injective.injOn]

/-- 单射层切片假设的 swap13 搬运形。 -/
theorem hinj_swap13 {X : Finset (Sq p q r)} {b : ℕ}
    (hinj : ∃ j₀ < q, ∀ a' < p, ∀ c < r,
      SquareBatch5C.tableW X b j₀ a' c =
        (cube X a' b c).card) :
    ∃ j₀ < q, ∀ a' < r, ∀ c < p,
      SquareBatch5C.tableW (X.image swap13) b j₀ a' c =
        (cube (X.image swap13) a' b c).card := by
  obtain ⟨j₀, hj₀, hj₀W⟩ := hinj
  refine ⟨j₀, hj₀, fun a' ha' c hc => ?_⟩
  rw [tableW_swap13, cube_swap13,
    card_image_of_injOn swap13_injective.injOn]
  exact hj₀W c hc a' ha'

theorem sum_cube_swap13 (X : Finset (Sq p q r)) (a b c : ℕ)
    (f : ℕ → ℂ) :
    (∑ x' ∈ cube (X.image swap13) c b a, f (topP x')) =
      ∑ x ∈ cube X a b c, f (topR x) := by
  rw [cube_swap13, sum_image
    (fun x _ y _ h => swap13_injective h)]
  exact sum_congr rfl fun x _ => by rw [topP_swap13]

theorem image_topP_cube_swap13 (X : Finset (Sq p q r))
    (a b c : ℕ) :
    (cube (X.image swap13) c b a).image topP =
      (cube X a b c).image topR := by
  rw [cube_swap13]
  ext α
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨x, hx, topP_swap13 x⟩
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨swap13 x,
      mem_image.mpr ⟨x, hx, rfl⟩, topP_swap13 x⟩

/-- **镜像 comparer 矩形**（220 §2 `Y_Q/Y_R` 臂比较）：
r 臂点 `yR`（低位 `(0,0,t')`，`t' ≠ 0`）与 q 臂点
`yQ` 比较 ⇒ 矩形 `∑_{a<p} (ζ_p^u)^a
∑_{x∈cube a b c} (ζ_r^{t'})^{topR x} = 0`，
`u = topP yR + p - topP yQ`。经 swap13 搬运
`comparer_rectangle_armQP`（相对 `q²/r²` 分离 +
同一缺失顶层 annihilation）。 -/
theorem comparer_rectangle_armQR
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {yR yQ : Sq p q r} (hyR : yR ∈ Y) (hyQ : yQ ∈ Y)
    {t' s : ℕ} (ht0 : t' ≠ 0) (ht : t' < r)
    (hs0 : s ≠ 0) (hsq : s < q)
    (hRP : lowP yR = 0) (hRQ : lowQ yR = 0)
    (hR : lowR yR = t')
    (hQP : lowP yQ = 0) (hQ : lowQ yQ = s)
    (hQR : lowR yQ = 0)
    {b c : ℕ} (hb : b < q) (hc : c < r)
    (hinj : ∃ j₀ < q, ∀ a' < p, ∀ c' < r,
      SquareBatch5C.tableW X b j₀ a' c' =
        (cube X a' b c').card) :
    ∑ a ∈ range p,
      (ZMod.stdAddChar (1 : ZMod p) ^
          (topP yR + p - topP yQ)) ^ a *
        ∑ x ∈ cube X a b c,
          (ZMod.stdAddChar (1 : ZMod r) ^ t') ^ topR x = 0 := by
  have h := comparer_rectangle_armQP (p := r) (q := q)
    (r := p) hr hq hp (Ne.symm hqr) (Ne.symm hpr)
    (Ne.symm hpq) (spectralPair_swap13 hs)
    (mem_image.mpr ⟨yR, hyR, rfl⟩)
    (mem_image.mpr ⟨yQ, hyQ, rfl⟩)
    ht0 ht hs0 hsq
    (by rw [lowP_swap13]; exact hR)
    (by rw [lowQ_swap13]; exact hRQ)
    (by rw [lowR_swap13]; exact hRP)
    (by rw [lowP_swap13]; exact hQR)
    (by rw [lowQ_swap13]; exact hQ)
    (by rw [lowR_swap13]; exact hQP)
    hc hb (hinj_swap13 hinj)
  rw [← h]
  apply sum_congr rfl
  intro a _
  rw [topR_swap13, topR_swap13,
    sum_cube_swap13 X a b c
      (fun α => (ZMod.stdAddChar (1 : ZMod r) ^ t') ^ α)]

/-- **镜像横向分离**：`topP yR ≠ topP yQ` ⇒ 立方
`topR` 相位和与 `a` 无关。 -/
theorem cube_topR_moment_const_of_comparer
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {yR yQ : Sq p q r} (hyR : yR ∈ Y) (hyQ : yQ ∈ Y)
    {t' s : ℕ} (ht0 : t' ≠ 0) (ht : t' < r)
    (hs0 : s ≠ 0) (hsq : s < q)
    (hRP : lowP yR = 0) (hRQ : lowQ yR = 0)
    (hR : lowR yR = t')
    (hQP : lowP yQ = 0) (hQ : lowQ yQ = s)
    (hQR : lowR yQ = 0)
    (htopP : topP yR ≠ topP yQ)
    {b c : ℕ} (hb : b < q) (hc : c < r)
    (hinj : ∃ j₀ < q, ∀ a' < p, ∀ c' < r,
      SquareBatch5C.tableW X b j₀ a' c' =
        (cube X a' b c').card)
    {a a' : ℕ} (ha : a < p) (ha' : a' < p) :
    (∑ x ∈ cube X a b c,
        (ZMod.stdAddChar (1 : ZMod r) ^ t') ^ topR x) =
      ∑ x ∈ cube X a' b c,
        (ZMod.stdAddChar (1 : ZMod r) ^ t') ^ topR x := by
  have h := cube_topP_moment_const_of_comparer (p := r)
    (q := q) (r := p) hr hq hp (Ne.symm hqr) (Ne.symm hpr)
    (Ne.symm hpq) (spectralPair_swap13 hs)
    (mem_image.mpr ⟨yR, hyR, rfl⟩)
    (mem_image.mpr ⟨yQ, hyQ, rfl⟩)
    ht0 ht hs0 hsq
    (by rw [lowP_swap13]; exact hR)
    (by rw [lowQ_swap13]; exact hRQ)
    (by rw [lowR_swap13]; exact hRP)
    (by rw [lowP_swap13]; exact hQR)
    (by rw [lowQ_swap13]; exact hQ)
    (by rw [lowR_swap13]; exact hQP)
    (by rw [topR_swap13, topR_swap13]; exact htopP)
    hc hb (hinj_swap13 hinj) ha ha'
  rwa [sum_cube_swap13 X a b c
      (fun α => (ZMod.stdAddChar (1 : ZMod r) ^ t') ^ α),
    sum_cube_swap13 X a' b c
      (fun α => (ZMod.stdAddChar (1 : ZMod r) ^ t') ^ α)] at h

/-- **镜像 product 图集层**：`t' = 1` comparer +
`topP` 横向不同 + 立方等基数 ⇒ `(cube X a b c).image
topR` 与 `a` 无关，只依赖 `(b, c)`（220 §2
`topR` 图只依赖 `lowR` 的集层形）。 -/
theorem topR_image_indep_lowP_of_comparer
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {yR yQ : Sq p q r} (hyR : yR ∈ Y) (hyQ : yQ ∈ Y)
    {s : ℕ} (hs0 : s ≠ 0) (hsq : s < q)
    (hRP : lowP yR = 0) (hRQ : lowQ yR = 0)
    (hR : lowR yR = 1)
    (hQP : lowP yQ = 0) (hQ : lowQ yQ = s)
    (hQR : lowR yQ = 0)
    (htopP : topP yR ≠ topP yQ)
    {b c k : ℕ} (hb : b < q) (hc : c < r)
    (hinj : ∃ j₀ < q, ∀ a' < p, ∀ c' < r,
      SquareBatch5C.tableW X b j₀ a' c' =
        (cube X a' b c').card)
    (hgrid : ∀ a < p, (cube X a b c).card = k)
    {a a' : ℕ} (ha : a < p) (ha' : a' < p) :
    (cube X a b c).image topR =
      (cube X a' b c).image topR := by
  have h := topP_image_indep_lowR_of_comparer (p := r)
    (q := q) (r := p) hr hq hp (Ne.symm hqr) (Ne.symm hpr)
    (Ne.symm hpq) (spectralPair_swap13 hs)
    (mem_image.mpr ⟨yR, hyR, rfl⟩)
    (mem_image.mpr ⟨yQ, hyQ, rfl⟩)
    hs0 hsq
    (by rw [lowP_swap13]; exact hR)
    (by rw [lowQ_swap13]; exact hRQ)
    (by rw [lowR_swap13]; exact hRP)
    (by rw [lowP_swap13]; exact hQR)
    (by rw [lowQ_swap13]; exact hQ)
    (by rw [lowR_swap13]; exact hQP)
    (by rw [topR_swap13, topR_swap13]; exact htopP)
    hc hb (hinj_swap13 hinj)
    (fun a'' ha'' => by
      rw [cube_swap13,
        card_image_of_injOn swap13_injective.injOn]
      exact hgrid a'' ha'')
    ha ha'
  rwa [image_topP_cube_swap13, image_topP_cube_swap13] at h

/-! ## 5. 核心形组装与比较点二分 -/

/-- **product 图集层组装（原核心假设形）**：
`GridTiles220InjectiveSmallCore11` 的网格/单射层
假设（每立方 `k` 点、每 `lowQ` 切片顶层恒定）+
一对横向顶位不同的 actual 比较点（p 臂 `lowP = 1`
点与 q 臂点 `topR` 不同；r 臂 `lowR = 1` 点与
q 臂点 `topP` 不同）⇒ `topP` 像只依赖 `(a,b)`、
`topR` 像只依赖 `(b,c)`。比较点对存在性是文末
残余的第一卡点。 -/
theorem product_image_indep_of_comparers
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {yP yR yQ yQ' : Sq p q r}
    (hyP : yP ∈ Y) (hyR : yR ∈ Y) (hyQ : yQ ∈ Y)
    (hyQ' : yQ' ∈ Y)
    {s s' : ℕ} (hs0 : s ≠ 0) (hsq : s < q)
    (hs0' : s' ≠ 0) (hsq' : s' < q)
    (hP : lowP yP = 1) (hPQ : lowQ yP = 0)
    (hPR : lowR yP = 0)
    (hQP : lowP yQ = 0) (hQ : lowQ yQ = s)
    (hQR : lowR yQ = 0)
    (htopR : topR yP ≠ topR yQ)
    (hRP : lowP yR = 0) (hRQ : lowQ yR = 0)
    (hR : lowR yR = 1)
    (hQP' : lowP yQ' = 0) (hQ' : lowQ yQ' = s')
    (hQR' : lowR yQ' = 0)
    (htopP : topP yR ≠ topP yQ')
    {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r,
      (cube X a b c).card = k)
    (hinj : ∀ b < q, ∃ j₀ < q, ∀ a' < p, ∀ c < r,
      SquareBatch5C.tableW X b j₀ a' c =
        (cube X a' b c).card) :
    (∀ a < p, ∀ b < q, ∀ c < r, ∀ c' < r,
      (cube X a b c).image topP =
        (cube X a b c').image topP) ∧
    (∀ b < q, ∀ c < r, ∀ a < p, ∀ a' < p,
      (cube X a b c).image topR =
        (cube X a' b c).image topR) :=
  ⟨fun a ha b hb c hc c' hc' =>
    topP_image_indep_lowR_of_comparer hp hq hr hpq hpr hqr
      hs hyP hyQ hs0 hsq hP hPQ hPR hQP hQ hQR htopR ha hb
      (hinj b hb) (fun c'' hc'' => hgrid a ha b hb c'' hc'')
      hc hc',
   fun b hb c hc a ha a' ha' =>
    topR_image_indep_lowP_of_comparer hp hq hr hpq hpr hqr
      hs hyR hyQ' hs0' hsq' hRP hRQ hR hQP' hQ' hQR' htopP
      hb hc (hinj b hb)
      (fun a'' ha'' => hgrid a'' ha'' b hb c hc) ha ha'⟩

/-- **比较点二分（p 侧）**：`FullLowStar` 下或存在
横向 `topR` 不同的 p 臂（`lowP = 1`）/q 臂比较点对
（喂 §3/§5 组装），或两臂全部此类点的 `topR` 同为
一常值 `ρ`（220 §3 无比较支的精确形，质量计数
排除未做，见文末残余）。 -/
theorem exists_comparer_or_topR_const
    (hp : p.Prime) (hq : q.Prime)
    {Y : Finset (Sq p q r)} (hY : FullLowStar Y) :
    (∃ yP ∈ Y, ∃ yQ ∈ Y,
      lowP yP = 1 ∧ lowQ yP = 0 ∧ lowR yP = 0 ∧
      lowP yQ = 0 ∧ lowQ yQ ≠ 0 ∧ lowQ yQ < q ∧
      lowR yQ = 0 ∧ topR yP ≠ topR yQ) ∨
    (∃ ρ : ℕ,
      (∀ yP ∈ Y, lowP yP = 1 → lowQ yP = 0 →
        lowR yP = 0 → topR yP = ρ) ∧
      (∀ yQ ∈ Y, lowP yQ = 0 → lowQ yQ ≠ 0 →
        lowR yQ = 0 → topR yQ = ρ)) := by
  classical
  by_cases h : ∃ yP ∈ Y, ∃ yQ ∈ Y,
      lowP yP = 1 ∧ lowQ yP = 0 ∧ lowR yP = 0 ∧
      lowP yQ = 0 ∧ lowQ yQ ≠ 0 ∧ lowQ yQ < q ∧
      lowR yQ = 0 ∧ topR yP ≠ topR yQ
  · exact Or.inl h
  · right
    obtain ⟨yP₀, hyP₀, h1, h2, h3⟩ :=
      hY.2.1 1 hp.one_lt one_ne_zero
    obtain ⟨yQ₀, hyQ₀, h4, h5, h6⟩ :=
      hY.2.2.1 1 hq.one_lt one_ne_zero
    have hpair : ∀ yP ∈ Y, lowP yP = 1 → lowQ yP = 0 →
        lowR yP = 0 → ∀ yQ ∈ Y, lowP yQ = 0 →
        lowQ yQ ≠ 0 → lowR yQ = 0 → topR yP = topR yQ := by
      intro yP hyP a1 a2 a3 yQ hyQ a4 a5 a6
      by_contra hne
      exact h ⟨yP, hyP, yQ, hyQ, a1, a2, a3, a4, a5,
        lowQ_lt hq.pos yQ, a6, hne⟩
    refine ⟨topR yP₀, fun yP hyP a1 a2 a3 => ?_,
      fun yQ hyQ a4 a5 a6 => ?_⟩
    · rw [hpair yP hyP a1 a2 a3 yQ₀ hyQ₀ h4
        (by rw [h5]; exact one_ne_zero) h6,
        ← hpair yP₀ hyP₀ h1 h2 h3 yQ₀ hyQ₀ h4
          (by rw [h5]; exact one_ne_zero) h6]
    · rw [← hpair yP₀ hyP₀ h1 h2 h3 yQ hyQ a4 a5 a6]

/-- **比较点二分（r 侧）**：或存在横向 `topP` 不同的
r 臂（`lowR = 1`）/q 臂比较点对，或两臂全部此类点
的 `topP` 同为一常值。 -/
theorem exists_comparer_or_topP_const
    (hq : q.Prime) (hr : r.Prime)
    {Y : Finset (Sq p q r)} (hY : FullLowStar Y) :
    (∃ yR ∈ Y, ∃ yQ ∈ Y,
      lowP yR = 0 ∧ lowQ yR = 0 ∧ lowR yR = 1 ∧
      lowP yQ = 0 ∧ lowQ yQ ≠ 0 ∧ lowQ yQ < q ∧
      lowR yQ = 0 ∧ topP yR ≠ topP yQ) ∨
    (∃ ρ : ℕ,
      (∀ yR ∈ Y, lowP yR = 0 → lowQ yR = 0 →
        lowR yR = 1 → topP yR = ρ) ∧
      (∀ yQ ∈ Y, lowP yQ = 0 → lowQ yQ ≠ 0 →
        lowR yQ = 0 → topP yQ = ρ)) := by
  classical
  by_cases h : ∃ yR ∈ Y, ∃ yQ ∈ Y,
      lowP yR = 0 ∧ lowQ yR = 0 ∧ lowR yR = 1 ∧
      lowP yQ = 0 ∧ lowQ yQ ≠ 0 ∧ lowQ yQ < q ∧
      lowR yQ = 0 ∧ topP yR ≠ topP yQ
  · exact Or.inl h
  · right
    obtain ⟨yR₀, hyR₀, h1, h2, h3⟩ :=
      hY.2.2.2 1 hr.one_lt one_ne_zero
    obtain ⟨yQ₀, hyQ₀, h4, h5, h6⟩ :=
      hY.2.2.1 1 hq.one_lt one_ne_zero
    have hpair : ∀ yR ∈ Y, lowP yR = 0 → lowQ yR = 0 →
        lowR yR = 1 → ∀ yQ ∈ Y, lowP yQ = 0 →
        lowQ yQ ≠ 0 → lowR yQ = 0 → topP yR = topP yQ := by
      intro yR hyR a1 a2 a3 yQ hyQ a4 a5 a6
      by_contra hne
      exact h ⟨yR, hyR, yQ, hyQ, a1, a2, a3, a4, a5,
        lowQ_lt hq.pos yQ, a6, hne⟩
    refine ⟨topP yR₀, fun yR hyR a1 a2 a3 => ?_,
      fun yQ hyQ a4 a5 a6 => ?_⟩
    · rw [hpair yR hyR a1 a2 a3 yQ₀ hyQ₀ h4
        (by rw [h5]; exact one_ne_zero) h6,
        ← hpair yR₀ hyR₀ h1 h2 h3 yQ₀ hyQ₀ h4
          (by rw [h5]; exact one_ne_zero) h6]
    · rw [← hpair yR₀ hyR₀ h1 h2 h3 yQ hyQ a4 a5 a6]

/-! ## 6. 回归例（真调用，`(2,3,5)`） -/

/-- 回归例：comparer 矩形在 `(2,3,5)` 真调用。 -/
theorem example75b10_rectangle_235
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    {yP yQ : Sq 2 3 5} (hyP : yP ∈ Y) (hyQ : yQ ∈ Y)
    (hP : lowP yP = 1) (hPQ : lowQ yP = 0)
    (hPR : lowR yP = 0)
    (hQP : lowP yQ = 0) (hQ : lowQ yQ = 1)
    (hQR : lowR yQ = 0)
    (hinj : ∃ j₀ < 3, ∀ a' < 2, ∀ c < 5,
      SquareBatch5C.tableW X 0 j₀ a' c =
        (cube X a' 0 c).card) :
    ∑ c ∈ range 5,
      (ZMod.stdAddChar (1 : ZMod 5) ^
          (topR yP + 5 - topR yQ)) ^ c *
        ∑ x ∈ cube X 0 0 c,
          (ZMod.stdAddChar (1 : ZMod 2) ^ 1) ^ topP x = 0 :=
  comparer_rectangle_armQP (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hyP hyQ one_ne_zero (by norm_num) one_ne_zero
    (by norm_num) hP hPQ hPR hQP hQ hQR (by norm_num)
    (by norm_num) hinj

/-- 回归例：镜像矩形在 `(2,3,5)` 真调用。 -/
theorem example75b10_rectangle_mirror_235
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    {yR yQ : Sq 2 3 5} (hyR : yR ∈ Y) (hyQ : yQ ∈ Y)
    (hRP : lowP yR = 0) (hRQ : lowQ yR = 0)
    (hR : lowR yR = 1)
    (hQP : lowP yQ = 0) (hQ : lowQ yQ = 1)
    (hQR : lowR yQ = 0)
    (hinj : ∃ j₀ < 3, ∀ a' < 2, ∀ c' < 5,
      SquareBatch5C.tableW X 0 j₀ a' c' =
        (cube X a' 0 c').card) :
    ∑ a ∈ range 2,
      (ZMod.stdAddChar (1 : ZMod 2) ^
          (topP yR + 2 - topP yQ)) ^ a *
        ∑ x ∈ cube X a 0 0,
          (ZMod.stdAddChar (1 : ZMod 5) ^ 1) ^ topR x = 0 :=
  comparer_rectangle_armQR (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hyR hyQ one_ne_zero (by norm_num) one_ne_zero
    (by norm_num) hRP hRQ hR hQP hQ hQR (by norm_num)
    (by norm_num) hinj

/-- 回归例：product 图集层组装在 `(2,3,5)`、每立方
`k` 点真调用（比较点对显式假设保留）。 -/
theorem example75b10_product_image_235
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    {yP yR yQ yQ' : Sq 2 3 5}
    (hyP : yP ∈ Y) (hyR : yR ∈ Y) (hyQ : yQ ∈ Y)
    (hyQ' : yQ' ∈ Y)
    (hP : lowP yP = 1) (hPQ : lowQ yP = 0)
    (hPR : lowR yP = 0)
    (hQP : lowP yQ = 0) (hQ : lowQ yQ = 1)
    (hQR : lowR yQ = 0) (htopR : topR yP ≠ topR yQ)
    (hRP : lowP yR = 0) (hRQ : lowQ yR = 0)
    (hR : lowR yR = 1)
    (hQP' : lowP yQ' = 0) (hQ' : lowQ yQ' = 1)
    (hQR' : lowR yQ' = 0) (htopP : topP yR ≠ topP yQ')
    {k : ℕ}
    (hgrid : ∀ a < 2, ∀ b < 3, ∀ c < 5,
      (cube X a b c).card = k)
    (hinj : ∀ b < 3, ∃ j₀ < 3, ∀ a' < 2, ∀ c < 5,
      SquareBatch5C.tableW X b j₀ a' c =
        (cube X a' b c).card) :
    (∀ a < 2, ∀ b < 3, ∀ c < 5, ∀ c' < 5,
      (cube X a b c).image topP =
        (cube X a b c').image topP) ∧
    (∀ b < 3, ∀ c < 5, ∀ a < 2, ∀ a' < 2,
      (cube X a b c).image topR =
        (cube X a' b c).image topR) :=
  product_image_indep_of_comparers (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hyP hyR hyQ hyQ'
    one_ne_zero (by norm_num) one_ne_zero (by norm_num)
    hP hPQ hPR hQP hQ hQR htopR hRP hRQ hR hQP' hQ' hQR'
    htopP hgrid hinj

/-! ## 残余登记（精确，不冒充闭合）

已闭合（无条件，从 actual 谱对 + 单射层切片形）：
comparer 矩形系数识别本体——`Y_Q/Y_P` 与
`Y_Q/Y_R` 两臂比较的相对 `q²/p²`、`q²/r²` 分离
（列隔离）+ 缺失顶层 annihilation（63B3 接收器
真消费）⇒ 矩形；横向顶位不同 ⇒ 相对素数分离
（64C1 graph 接收器同形输入）⇒ 立方相位和恒定；
`t = 1` ⇒ `topP`/`topR` 像集分别只依赖
`(lowP, lowQ)`/`(lowQ, lowR)`（product 图集层）。

未闭合，逐卡点：
1. **横向比较点对存在性**：§5 组装吃一对
   `topR` 不同的 p 臂/q 臂点与一对 `topP` 不同的
   r 臂/q 臂点。二分已证：或存在，或两臂全部
   此类点横向顶位同为常值 `ρ`。常值支的排除
   （220 §3 无比较支：palette 不交 + 质量预算
   `N < 2pqr` 与 `k > 1` 矛盾；64C1
   `mass_le_of_disjoint_palettes`/
   `mass_budget_absurd` 接收器已备）未形式化——
   缺 palette 不交的谱导出（纯满比较 ⇒ `q²∣N`
   与单射层基数相容性）与臂基数计数。
2. **配对/bundle 对齐**：像集层只给 `topP` 集
   `A_{a,b}`、`topR` 集 `B_{b,c}`；立方内
   `topP`–`topR` 配对（matching）是否随 `c`/`a`
   变、跨 `b` 的 bundle 对齐（220 §3 上层表全同，
   63B3 `matching_tables_eq_of_additive_diff`
   接收器已备）未导出——缺 `Y_P/Y_R` 比较的
   mixed moment 恒等（异 `topQ` 时）谱导出。
3. **中间 k 支与 Y 侧**：`2 ≤ k < min p r` 排除
   （bundle 对齐 + 短正根和）与 `TilesG Y`
   （shear 补集逐案 Fourier 避零）未做；
   `GridTiles220InjectiveSmallCore11` 本体
   **未闭合**，其余四核心未触碰。原签名未改，
   无新定义冒充（`swap13` 为轴置换搬运工具）、
   无新 supply Prop、无 sorry/新公理。
-/

#check @SquareBatch63B3.eq_zero_of_prime_moment_eq_zero_of_missing
#check @SquareBatch64C1.graph_const_of_comparer_phase
#check @comparer_rectangle_armQP
#check @comparer_rectangle_armQR
#check @cube_topP_moment_const_of_comparer
#check @cube_topR_moment_const_of_comparer
#check @topP_image_indep_lowR_of_comparer
#check @topR_image_indep_lowP_of_comparer
#check @product_image_indep_of_comparers
#check @exists_comparer_or_topR_const
#check @exists_comparer_or_topP_const
#print axioms comparer_rectangle_armQP
#print axioms comparer_rectangle_armQR
#print axioms cube_topP_moment_const_of_comparer
#print axioms cube_topR_moment_const_of_comparer
#print axioms topP_image_indep_lowR_of_comparer
#print axioms topR_image_indep_lowP_of_comparer
#print axioms product_image_indep_of_comparers
#print axioms exists_comparer_or_topR_const
#print axioms exists_comparer_or_topP_const
#print axioms example75b10_rectangle_235
#print axioms example75b10_rectangle_mirror_235
#print axioms example75b10_product_image_235

end PaqBRC.SquareBatch75B10
