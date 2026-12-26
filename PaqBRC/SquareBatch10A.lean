module

public import PaqBRC.SquareBatch9A

@[expose] public section

/-!
# 三平方支线第十批 A 路：215/216 bothFull 四核攻坚

纸稿：`note-215.md` §5 dependency-removal 后半、§5 后半
rank-one 全局化、§6 周期出口；`note-216.md` §2 scope check、
§3 二元小包。分支图第九批剩余四核：
`WrongUnaryOrdinary215`、`GraphAtlasHard215`、
`AtlasCrossPeriodHard215`、`SwitchPeriodFalse216`。
门槛线不动；只新建本文件。

## 本批结果

1. **错误一元 bin 普通化真证**（215 dependency-removal 后半
   第一步）：分数分解 `w = unitInd + F j`（resp. `+ G t`）
   + bin 质量 `q`（resp. `r`）+ 硬序 `q < r`（resp. `r < q`）
   经算术 `pq = pU + rk`（`U` 单位数、`k = p∑F ∈ ℕ`）
   迫使 `U = q`、`F ≡ 0`：每 bin 权重普通（`w = unitInd`）、
   恰 `q` 个单位。鸽巢再给同 `B` 顶、异 `C` 低位单位对
   （镜像同 `C` 顶、异 `B` 低位）。于是
   `WrongUnaryOrdinary215` 缩到 `WrongUnaryLambda215`
   （剩余：合并 `λ` 顶位均匀 + 单位合成排除）。
2. **图片十字支撑 + 错误片普通化输入真证**：
   `¬CrossAnchor` + 单位图 ⇒ 图片支撑落在锚十字内；
   错误一元片在硬序带普通 bin、软序 cap 不可能；
   unitless 片 bin 质量公式。`GraphAtlasHard215` 缩到
   `GraphAtlasRankOne215`（剩余 rank-one 全局化 +
   `A` 顶全覆盖本体）。
3. **周期片图册等价真证**：`PeriodQ X` 下
   `AtlasSliceX X u ⟺` 每行 `(i, δ)` 非空且 `lowQ` 恒定
   （存在性由周期轨道、唯一性由无纯 `C` 顶）；
   镜像 `PeriodR`。对岸单位图鸽巢给一侧低位质量均匀
   （硬序侧）。`AtlasCrossPeriodHard215` 缩到
   `AtlasCrossPeriodRow215`（剩余行恒定/`A` 顶覆盖）。
4. **开关权重显式公式 + `d` 分案真证**：开关 bin
   `foldWeight` 恰为 `|U|/p`/`|Uᶜ|/p` 两值分布，
   bin 矩非零；`d = 2` 时 `Y` cap 饱和。
   `SwitchPeriodFalse216` 缩到 `SwitchPeriodSmall216`
   （剩余二元 active 折叠 + §3 小包本体）。

含 2 真调用例（含 2）。
-/

namespace PaqBRC.SquareBatch10A

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch3A PaqBRC.SquareBatch4B PaqBRC.SquareBatch5A
  PaqBRC.SquareBatch6A PaqBRC.SquareBatch7A PaqBRC.SquareBatch8A
  PaqBRC.SquareBatch9A

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 普通化算术 + bin 普通化 -/

/-- **普通化算术**：`p·m = p·U + n·k`，`n` 素数、`n ∤ p`、
`m < n` ⇒ `U = m ∧ k = 0`。 -/
theorem eq_of_mul_eq_add_mul {p n m U k : ℕ} (hn : n.Prime)
    (hpn : ¬ n ∣ p) (hmn : m < n)
    (h : p * m = p * U + n * k) : U = m ∧ k = 0 := by
  have hp0 : 0 < p := by
    by_contra hc
    push Not at hc
    interval_cases p
    simp at hpn
  have hUle : U ≤ m := by
    by_contra hc
    push Not at hc
    have : p * m < p * U := by exact Nat.mul_lt_mul_of_pos_left hc hp0
    omega
  have hdvd : n ∣ p * (m - U) := by
    refine ⟨k, ?_⟩
    rw [Nat.mul_sub]
    omega
  have hdvd' : n ∣ m - U :=
    (hn.dvd_mul.mp hdvd).resolve_left hpn
  have hdiff : m - U = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
  have hU : U = m := by omega
  refine ⟨hU, ?_⟩
  subst hU
  have hnk : n * k = 0 := by omega
  exact (Nat.mul_eq_zero.mp hnk).resolve_left hn.ne_zero

/-- **bin 普通化（P/R 线并，215 dependency-removal）**：
bin 质量恰 `q`、硬序 `q < r`、`p ≠ r` ⇒ bin 内权重普通
（`w = unitInd`）且单位指示和恰 `q`。 -/
theorem ordinary_binPR (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (hlt : q < r)
    {S : Finset (Sq p q r)} {s b c : ℕ}
    (hs : s < p) (hb : b < q) (hc : c < r)
    (hLU : LineUnionPR (cube S s b c))
    (hmass : ∑ j ∈ range q, ∑ t ∈ range r,
      foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = q) :
    (∀ j < q, ∀ t < r,
      foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
      unitInd S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2)))) ∧
    ∑ j ∈ range q, ∑ t ∈ range r,
      unitInd S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = q := by
  classical
  obtain ⟨F, hF⟩ := exists_fracPR hp.pos hq.pos hr.pos hs hb hc hLU
  have hFnonneg : ∀ j < q, 0 ≤ F j := by
    intro j hj
    have h := hF j hj 0 hr.pos
    rcases unitInd_eq_zero_or_one S s _ with h0 | h1
    · rw [h0, zero_add] at h
      rw [← h]
      exact foldWeight_nonneg _ _ _
    · have hw := foldWeight_eq_one_of_unitInd_eq_one h1
      rw [h1, hw] at h
      linarith
  -- k_j := p * F j ∈ ℕ
  have hk : ∀ j < q, ∃ kj : ℕ, (kj : ℚ) = p * F j := by
    intro j hj
    have h := hF j hj 0 hr.pos
    refine ⟨foldCount S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * 0 : ℕ) : ZMod (r ^ 2))) -
      (if unitInd S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * 0 : ℕ) : ZMod (r ^ 2))) = 1 then p else 0), ?_⟩
    rcases unitInd_eq_zero_or_one S s _ with h0 | h1
    · rw [if_neg (by rw [h0]; norm_num), Nat.sub_zero]
      have hw : foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * 0 : ℕ) : ZMod (r ^ 2))) = F j := by
        rw [h, h0, zero_add]
      unfold foldWeight at hw
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp at hw
      linarith
    · rw [if_pos h1]
      have hw := foldWeight_eq_one_of_unitInd_eq_one h1
      have hcount : foldCount S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * 0 : ℕ) : ZMod (r ^ 2))) = p := by
        unfold foldWeight at hw
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        field_simp at hw
        exact_mod_cast hw
      rw [hcount, Nat.sub_self]
      simp only [Nat.cast_zero]
      rw [h1, hw] at h
      have hF0 : F j = 0 := by linarith
      rw [hF0, mul_zero]
  choose! k hk using hk
  -- U := 单位数
  set U : ℕ := ((range q ×ˢ range r).filter (fun jt =>
    foldWeight S s (((b + q * jt.1 : ℕ) : ZMod (q ^ 2)),
      ((c + r * jt.2 : ℕ) : ZMod (r ^ 2))) = 1)).card with hUdef
  have hUsum : (U : ℚ) = ∑ j ∈ range q, ∑ t ∈ range r,
      unitInd S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
    rw [hUdef, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro t _
    unfold unitInd
    split_ifs <;> simp
  have hsplit : (q : ℚ) = U + r * ∑ j ∈ range q, F j := by
    rw [← hmass, hUsum]
    have hterm : ∀ j ∈ range q, ∀ t ∈ range r,
        foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) =
          unitInd S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) + F j :=
      fun j hj t ht => hF j (mem_range.mp hj) t (mem_range.mp ht)
    rw [sum_congr rfl (fun j hj => sum_congr rfl (hterm j hj))]
    simp only [Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
  -- 乘 p 化为自然数方程
  have hnat : p * q = p * U + r * ∑ j ∈ range q, k j := by
    have h1 : (p : ℚ) * q = p * U + r * ∑ j ∈ range q, k j := by
      have h2 : ∑ j ∈ range q, (k j : ℚ) =
          p * ∑ j ∈ range q, F j := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro j hj
        exact hk j (mem_range.mp hj)
      push_cast
      rw [hsplit]
      push_cast
      linear_combination -(r : ℚ) * h2
    exact_mod_cast h1
  obtain ⟨hUq, hk0⟩ := eq_of_mul_eq_add_mul hr
    (fun hdvd => hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp
      hdvd).symm) hlt hnat
  have hF0 : ∀ j < q, F j = 0 := by
    have hsumk : ∑ j ∈ range q, k j = 0 := hk0
    intro j hj
    have hkj : k j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Nat.zero_le _)).mp hsumk j (mem_range.mpr hj)
    have := hk j hj
    rw [hkj] at this
    simp only [Nat.cast_zero] at this
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact (mul_eq_zero.mp this.symm).resolve_left hp0
  constructor
  · intro j hj t ht
    rw [hF j hj t ht, hF0 j hj, add_zero]
  · rw [← hUsum, hUq]

/-- **bin 普通化（P/Q 线并，镜像）**：bin 质量恰 `r`、
硬序 `r < q`、`p ≠ q` ⇒ 权重普通且单位和恰 `r`。 -/
theorem ordinary_binPQ (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hlt : r < q)
    {S : Finset (Sq p q r)} {u b c : ℕ}
    (hu : u < p) (hb : b < q) (hc : c < r)
    (hLU : LineUnionPQ (cube S u b c))
    (hmass : ∑ j ∈ range q, ∑ t ∈ range r,
      foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = r) :
    (∀ j < q, ∀ t < r,
      foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
      unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2)))) ∧
    ∑ j ∈ range q, ∑ t ∈ range r,
      unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = r := by
  classical
  obtain ⟨G, hG⟩ := exists_fracPQ hp.pos hq.pos hr.pos hu hb hc hLU
  have hk : ∀ t < r, ∃ kt : ℕ, (kt : ℚ) = p * G t := by
    intro t ht
    have h := hG 0 hq.pos t ht
    refine ⟨foldCount S u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) -
      (if unitInd S u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1 then p else 0), ?_⟩
    rcases unitInd_eq_zero_or_one S u _ with h0 | h1
    · rw [if_neg (by rw [h0]; norm_num), Nat.sub_zero]
      have hw : foldWeight S u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) = G t := by
        rw [h, h0, zero_add]
      unfold foldWeight at hw
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp at hw
      linarith
    · rw [if_pos h1]
      have hw := foldWeight_eq_one_of_unitInd_eq_one h1
      have hcount : foldCount S u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) = p := by
        unfold foldWeight at hw
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        field_simp at hw
        exact_mod_cast hw
      rw [hcount, Nat.sub_self]
      simp only [Nat.cast_zero]
      rw [h1, hw] at h
      have hG0 : G t = 0 := by linarith
      rw [hG0, mul_zero]
  choose! k hk using hk
  set U : ℕ := ((range q ×ˢ range r).filter (fun jt =>
    foldWeight S u (((b + q * jt.1 : ℕ) : ZMod (q ^ 2)),
      ((c + r * jt.2 : ℕ) : ZMod (r ^ 2))) = 1)).card with hUdef
  have hUsum : (U : ℚ) = ∑ j ∈ range q, ∑ t ∈ range r,
      unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
    rw [hUdef, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro t _
    unfold unitInd
    split_ifs <;> simp
  have hsplit : (r : ℚ) = U + q * ∑ t ∈ range r, G t := by
    rw [← hmass, hUsum]
    have hterm : ∀ j ∈ range q, ∀ t ∈ range r,
        foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) =
          unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) + G t :=
      fun j hj t ht => hG j (mem_range.mp hj) t (mem_range.mp ht)
    rw [sum_congr rfl (fun j hj => sum_congr rfl (hterm j hj))]
    rw [Finset.sum_comm (s := range q) (t := range r)
      (f := fun j t => unitInd S u
        (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) + G t)]
    simp only [Finset.sum_add_distrib]
    have hcomm : (∑ t ∈ range r, ∑ j ∈ range q,
        unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2)))) =
        ∑ j ∈ range q, ∑ t ∈ range r,
          unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) :=
      Finset.sum_comm
    rw [hcomm]
    congr 1
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
  have hnat : p * r = p * U + q * ∑ t ∈ range r, k t := by
    have h1 : (p : ℚ) * r = p * U + q * ∑ t ∈ range r, k t := by
      have h2 : ∑ t ∈ range r, (k t : ℚ) =
          p * ∑ t ∈ range r, G t := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro t ht
        exact hk t (mem_range.mp ht)
      push_cast
      rw [hsplit]
      push_cast
      linear_combination -(q : ℚ) * h2
    exact_mod_cast h1
  obtain ⟨hUr, hk0⟩ := eq_of_mul_eq_add_mul hq
    (fun hdvd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      hdvd).symm) hlt hnat
  have hG0 : ∀ t < r, G t = 0 := by
    intro t ht
    have hkt : k t = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Nat.zero_le _)).mp hk0 t (mem_range.mpr ht)
    have := hk t ht
    rw [hkt] at this
    simp only [Nat.cast_zero] at this
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact (mul_eq_zero.mp this.symm).resolve_left hp0
  constructor
  · intro j hj t ht
    rw [hG j hj t ht, hG0 t ht, add_zero]
  · rw [← hUsum, hUr]

/-! ## 1. 215 错误一元：普通 bin + 鸽巢单位对 + 缩减 -/

/-- **错误一元 `Y` 片普通 bin**（`q < r`）：均匀质量
`massLowR = q` + `B` 低一元 ⇒ 每 `C` 低位 bin 普通、
恰 `q` 单位。 -/
theorem wrongY_ordinary_bins (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (hlt : q < r)
    {Y : Finset (Sq p q r)}
    (hLUy : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c))
    {s b₀ : ℕ} (hs : s < p) (hb₀ : b₀ < q)
    (hunary : SliceLowQUnary Y s b₀)
    (hmass : ∀ c < r, massLowR Y s c = q) :
    ∀ c < r,
      (∀ j < q, ∀ t < r,
        foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2)))) ∧
      ∑ j ∈ range q, ∑ t ∈ range r,
        unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) = q := by
  intro c hc
  apply ordinary_binPR hp hq hr hpr hlt hs hb₀ hc
    (hLUy s hs b₀ hb₀ c hc)
  have hbin : massLowR Y s c =
      ∑ j ∈ range q, ∑ t ∈ range r,
        foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
    unfold massLowR
    exact Finset.sum_eq_single b₀
      (fun b hb hbne => by
        rw [mem_range] at hb
        apply sum_eq_zero
        intro j hj
        rw [mem_range] at hj
        apply sum_eq_zero
        intro t _
        exact foldWeight_eq_zero_of_lowQ_ne hunary hb hj hbne _)
      (fun hcon => absurd (mem_range.mpr hb₀) hcon)
  rw [← hbin, hmass c hc]

/-- **错误一元 `X` 片普通 bin**（`r < q`，镜像）。 -/
theorem wrongX_ordinary_bins (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hlt : r < q)
    {X : Finset (Sq p q r)}
    (hLUx : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c))
    {u c₀ : ℕ} (hu : u < p) (hc₀ : c₀ < r)
    (hunary : SliceLowRUnary X u c₀)
    (hmass : ∀ b < q, massLowQ X u b = r) :
    ∀ b < q,
      (∀ j < q, ∀ t < r,
        foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2)))) ∧
      ∑ j ∈ range q, ∑ t ∈ range r,
        unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = r := by
  intro b hb
  apply ordinary_binPQ hp hq hr hpq hlt hu hb hc₀
    (hLUx u hu b hb c₀ hc₀)
  have hbin : massLowQ X u b =
      ∑ j ∈ range q, ∑ t ∈ range r,
        foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) := by
    unfold massLowQ
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    exact Finset.sum_eq_single c₀
      (fun c hc hcne => by
        rw [mem_range] at hc
        apply sum_eq_zero
        intro t ht
        rw [mem_range] at ht
        exact foldWeight_eq_zero_of_lowR_ne hunary hc ht hcne _)
      (fun hcon => absurd (mem_range.mpr hc₀) hcon)
  rw [← hbin, hmass b hb]

/-- 单位指示和为正 ⇒ 存在单位地址。 -/
theorem exists_unitInd_eq_one_of_sum_pos {S : Finset (Sq p q r)}
    {u b c : ℕ} {m : ℕ} (hm : 0 < m)
    (hsum : ∑ j ∈ range q, ∑ t ∈ range r,
      unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = m) :
    ∃ j < q, ∃ t < r,
      unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  by_contra hcon
  push Not at hcon
  have hzero : ∑ j ∈ range q, ∑ t ∈ range r,
      unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    apply sum_eq_zero
    intro t ht
    rw [mem_range] at ht
    rcases unitInd_eq_zero_or_one S u _ with h0 | h1
    · exact h0
    · exact absurd h1 (hcon j hj t ht)
  rw [hzero] at hsum
  exact absurd hsum.symm (by exact_mod_cast hm.ne')

/-- **鸽巢单位对（`Y` 侧）**：普通 bin 每 `C` 低位有单位，
`r > q` ⇒ 两单位同 `B` 顶、异 `C` 低位、同 `B` 低位。 -/
theorem exists_unit_pairY (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (hlt : q < r)
    {Y : Finset (Sq p q r)}
    (hLUy : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c))
    {s b₀ : ℕ} (hs : s < p) (hb₀ : b₀ < q)
    (hunary : SliceLowQUnary Y s b₀)
    (hmass : ∀ c < r, massLowR Y s c = q) :
    ∃ y ∈ Y, ∃ y' ∈ Y, lowP y = s ∧ lowP y' = s ∧
      (∀ i < p, shiftTopP y i ∈ Y) ∧
      (∀ i < p, shiftTopP y' i ∈ Y) ∧
      lowQ y = lowQ y' ∧ topQ y = topQ y' ∧ lowR y ≠ lowR y' := by
  classical
  have hbins := wrongY_ordinary_bins hp hq hr hpr hlt hLUy hs hb₀
    hunary hmass
  have hex : ∀ c, ∃ j t, c < r → j < q ∧ t < r ∧
      unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
    intro c
    by_cases hc : c < r
    · obtain ⟨j, hj, t, ht, hunit⟩ :=
        exists_unitInd_eq_one_of_sum_pos hq.pos (hbins c hc).2
      exact ⟨j, t, fun _ => ⟨hj, ht, hunit⟩⟩
    · exact ⟨0, 0, fun h => absurd h hc⟩
  choose! jOf tOf hOf using hex
  obtain ⟨c, hc, c', hc', hcc', hjj⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range r) (t := range q) (f := jOf)
      (by rw [card_range, card_range]; exact hlt)
      (fun c hc => mem_range.mpr (hOf c (mem_range.mp hc)).1)
  rw [mem_range] at hc hc'
  obtain ⟨hj, ht, hunit⟩ := hOf c hc
  obtain ⟨hj', ht', hunit'⟩ := hOf c' hc'
  obtain ⟨y, hy, hylow, hyaddr, hyline⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos
      (foldWeight_eq_one_of_unitInd_eq_one hunit)
  obtain ⟨y', hy', hy'low, hy'addr, hy'line⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos
      (foldWeight_eq_one_of_unitInd_eq_one hunit')
  have hlowQ : ∀ z : Sq p q r, ∀ j < q, ∀ cc < r, ∀ t < r,
      z.2 = (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((cc + r * t : ℕ) : ZMod (r ^ 2))) →
      lowQ z = b₀ ∧ topQ z = j ∧ lowR z = cc := by
    intro z j hj cc hcc t ht hz
    have hβ : z.2.1 = ((b₀ + q * j : ℕ) : ZMod (q ^ 2)) :=
      congrArg Prod.fst hz
    have hγ : z.2.2 = ((cc + r * t : ℕ) : ZMod (r ^ 2)) :=
      congrArg Prod.snd hz
    refine ⟨?_, ?_, ?_⟩
    · show z.2.1.val % q = b₀
      rw [hβ, val_mkCoord hb₀ hj, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hb₀]
    · show z.2.1.val / q = j
      rw [hβ, val_mkCoord hb₀ hj, Nat.add_mul_div_left _ _ hq.pos,
        Nat.div_eq_of_lt hb₀, zero_add]
    · show z.2.2.val % r = cc
      rw [hγ, val_mkCoord hcc ht, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hcc]
  obtain ⟨hyQ, hyTopQ, hyR⟩ := hlowQ y _ hj c hc _ ht hyaddr
  obtain ⟨hy'Q, hy'TopQ, hy'R⟩ := hlowQ y' _ hj' c' hc' _ ht' hy'addr
  exact ⟨y, hy, y', hy', hylow, hy'low, hyline, hy'line,
    by rw [hyQ, hy'Q], by rw [hyTopQ, hy'TopQ, hjj],
    by rw [hyR, hy'R]; exact hcc'⟩

/-- **鸽巢单位对（`X` 侧，镜像）**：两单位同 `C` 顶、
异 `B` 低位、同 `C` 低位。 -/
theorem exists_unit_pairX (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hlt : r < q)
    {X : Finset (Sq p q r)}
    (hLUx : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c))
    {u c₀ : ℕ} (hu : u < p) (hc₀ : c₀ < r)
    (hunary : SliceLowRUnary X u c₀)
    (hmass : ∀ b < q, massLowQ X u b = r) :
    ∃ x ∈ X, ∃ x' ∈ X, lowP x = u ∧ lowP x' = u ∧
      (∀ i < p, shiftTopP x i ∈ X) ∧
      (∀ i < p, shiftTopP x' i ∈ X) ∧
      lowR x = lowR x' ∧ topR x = topR x' ∧ lowQ x ≠ lowQ x' := by
  classical
  have hbins := wrongX_ordinary_bins hp hq hr hpq hlt hLUx hu hc₀
    hunary hmass
  have hex : ∀ b, ∃ j t, b < q → j < q ∧ t < r ∧
      unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
    intro b
    by_cases hb : b < q
    · obtain ⟨j, hj, t, ht, hunit⟩ :=
        exists_unitInd_eq_one_of_sum_pos hr.pos (hbins b hb).2
      exact ⟨j, t, fun _ => ⟨hj, ht, hunit⟩⟩
    · exact ⟨0, 0, fun h => absurd h hb⟩
  choose! jOf tOf hOf using hex
  obtain ⟨b, hb, b', hb', hbb', htt⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range q) (t := range r) (f := tOf)
      (by rw [card_range, card_range]; exact hlt)
      (fun b hb => mem_range.mpr (hOf b (mem_range.mp hb)).2.1)
  rw [mem_range] at hb hb'
  obtain ⟨hj, ht, hunit⟩ := hOf b hb
  obtain ⟨hj', ht', hunit'⟩ := hOf b' hb'
  obtain ⟨x, hx, hxlow, hxaddr, hxline⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos
      (foldWeight_eq_one_of_unitInd_eq_one hunit)
  obtain ⟨x', hx', hx'low, hx'addr, hx'line⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos
      (foldWeight_eq_one_of_unitInd_eq_one hunit')
  have hdigits : ∀ z : Sq p q r, ∀ bb < q, ∀ j < q, ∀ t < r,
      z.2 = (((bb + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) →
      lowQ z = bb ∧ lowR z = c₀ ∧ topR z = t := by
    intro z bb hbb j hj t ht hz
    have hβ : z.2.1 = ((bb + q * j : ℕ) : ZMod (q ^ 2)) :=
      congrArg Prod.fst hz
    have hγ : z.2.2 = ((c₀ + r * t : ℕ) : ZMod (r ^ 2)) :=
      congrArg Prod.snd hz
    refine ⟨?_, ?_, ?_⟩
    · show z.2.1.val % q = bb
      rw [hβ, val_mkCoord hbb hj, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hbb]
    · show z.2.2.val % r = c₀
      rw [hγ, val_mkCoord hc₀ ht, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hc₀]
    · show z.2.2.val / r = t
      rw [hγ, val_mkCoord hc₀ ht, Nat.add_mul_div_left _ _ hr.pos,
        Nat.div_eq_of_lt hc₀, zero_add]
  obtain ⟨hxQ, hxR, hxTopR⟩ := hdigits x b hb _ hj _ ht hxaddr
  obtain ⟨hx'Q, hx'R, hx'TopR⟩ := hdigits x' b' hb' _ hj' _ ht' hx'addr
  exact ⟨x, hx, x', hx', hxlow, hx'low, hxline, hx'line,
    by rw [hxR, hx'R], by rw [hxTopR, hx'TopR, htt],
    by rw [hxQ, hx'Q]; exact hbb'⟩

/-- **最小卡点（215 dependency-removal 尾段，未证）**：
与 `WrongUnaryOrdinary215` 同上下文，错误一元片额外带
普通 bin（本批已真证为输入）与鸽巢单位对（本批已真证
为输入）⇒ 该片无单位。剩余纸稿步：合并 `λ`（忘 `B` 顶
别名）顶位均匀 + 单位合成排除（`Bk/A` 不能合成 `1`）。 -/
def WrongUnaryLambda215 : Prop :=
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
      (q < r → ∀ s < p, ∀ b₀ < q, SliceLowQUnary Y s b₀ →
        (∀ c < r, massLowR Y s c = q) →
        (∀ c < r,
          (∀ j < q, ∀ t < r,
            foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) =
            unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2)))) ∧
          ∑ j ∈ range q, ∑ t ∈ range r,
            unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) = q) →
        (∃ y ∈ Y, ∃ y' ∈ Y, lowP y = s ∧ lowP y' = s ∧
          (∀ i < p, shiftTopP y i ∈ Y) ∧
          (∀ i < p, shiftTopP y' i ∈ Y) ∧
          lowQ y = lowQ y' ∧ topQ y = topQ y' ∧
          lowR y ≠ lowR y') →
        ∀ y ∈ Y, lowP y = s → ¬ ∀ i < p, shiftTopP y i ∈ Y) ∧
      (r < q → ∀ u < p, ∀ c₀ < r, SliceLowRUnary X u c₀ →
        (∀ b < q, massLowQ X u b = r) →
        (∀ b < q,
          (∀ j < q, ∀ t < r,
            foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) =
            unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c₀ + r * t : ℕ) : ZMod (r ^ 2)))) ∧
          ∑ j ∈ range q, ∑ t ∈ range r,
            unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = r) →
        (∃ x ∈ X, ∃ x' ∈ X, lowP x = u ∧ lowP x' = u ∧
          (∀ i < p, shiftTopP x i ∈ X) ∧
          (∀ i < p, shiftTopP x' i ∈ X) ∧
          lowR x = lowR x' ∧ topR x = topR x' ∧
          lowQ x ≠ lowQ x') →
        ∀ x ∈ X, lowP x = u → ¬ ∀ i < p, shiftTopP x i ∈ X)

/-- **缩减蕴含（215 错误一元）**：
`WrongUnaryLambda215 ⇒ WrongUnaryOrdinary215`，
普通 bin 与鸽巢对由本批本体真证供给。 -/
theorem wrongUnaryOrdinary215_of_lambda
    (hcore : WrongUnaryLambda215) : WrongUnaryOrdinary215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
  obtain ⟨h1, h2⟩ := hcore hp hq hr hpq hpr hqr hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
  constructor
  · intro hlt s hslt b₀ hunary hmass y hy hylow hline
    have hb₀ : b₀ = lowQ y := (hunary y hy hylow).symm
    subst hb₀
    exact h1 hlt s hslt _ (lowQ_lt hq.pos y) hunary hmass
      (wrongY_ordinary_bins hp hq hr hpr hlt hLUy hslt
        (lowQ_lt hq.pos y) hunary hmass)
      (exists_unit_pairY hp hq hr hpr hlt hLUy hslt
        (lowQ_lt hq.pos y) hunary hmass) y hy hylow hline
  · intro hlt u hu c₀ hunary hmass x hx hxlow hline
    have hc₀ : c₀ = lowR x := (hunary x hx hxlow).symm
    subst hc₀
    exact h2 hlt u hu _ (lowR_lt hr.pos x) hunary hmass
      (wrongX_ordinary_bins hp hq hr hpq hlt hLUx hu
        (lowR_lt hr.pos x) hunary hmass)
      (exists_unit_pairX hp hq hr hpq hlt hLUx hu
        (lowR_lt hr.pos x) hunary hmass) x hx hxlow hline


/-! ## 2. 215 图册：图片十字支撑 + 错误片普通化 + 缩减 -/

/-- **图片十字支撑（`X` 侧）**：`¬CrossAnchor X` + 单位图
⇒ 图片支撑落在锚十字 `lowQ = b₀ ∨ lowR = c₀` 内。 -/
theorem graph_slice_crossX (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)}
    (hncross : ¬ CrossAnchor X)
    {u b₀ c₀ : ℕ} (hb₀ : b₀ < q) (hc₀ : c₀ < r)
    (hgraph : ∀ j < q, ∃ t < r,
      foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) :
    ∀ x ∈ X, lowP x = u → lowQ x = b₀ ∨ lowR x = c₀ := by
  classical
  obtain ⟨t₀, ht₀, hw₀⟩ := hgraph 0 hq.pos
  obtain ⟨x₀, hx₀, hx₀low, hx₀addr, hx₀line⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos hw₀
  have hx₀Q : lowQ x₀ = b₀ := by
    show x₀.2.1.val % q = b₀
    rw [congrArg Prod.fst hx₀addr, val_mkCoord hb₀ hq.pos,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb₀]
  have hx₀R : lowR x₀ = c₀ := by
    show x₀.2.2.val % r = c₀
    rw [congrArg Prod.snd hx₀addr, val_mkCoord hc₀ ht₀,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc₀]
  intro x hx hxlow
  by_contra hcon
  push Not at hcon
  exact hncross ⟨x₀, hx₀, x, hx, hx₀line,
    by rw [hxlow, hx₀low],
    by rw [hx₀Q]; exact hcon.1,
    by rw [hx₀R]; exact hcon.2⟩

/-- **图片十字支撑（`Y` 侧，镜像）**。 -/
theorem graph_slice_crossY (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {Y : Finset (Sq p q r)}
    (hncross : ¬ CrossAnchor Y)
    {s b₀ c₀ : ℕ} (hb₀ : b₀ < q) (hc₀ : c₀ < r)
    (hgraph : ∀ t < r, ∃ j < q,
      foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) :
    ∀ y ∈ Y, lowP y = s → lowQ y = b₀ ∨ lowR y = c₀ := by
  classical
  obtain ⟨j₀, hj₀, hw₀⟩ := hgraph 0 hr.pos
  obtain ⟨y₀, hy₀, hy₀low, hy₀addr, hy₀line⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos hw₀
  have hy₀Q : lowQ y₀ = b₀ := by
    show y₀.2.1.val % q = b₀
    rw [congrArg Prod.fst hy₀addr, val_mkCoord hb₀ hj₀,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb₀]
  have hy₀R : lowR y₀ = c₀ := by
    show y₀.2.2.val % r = c₀
    rw [congrArg Prod.snd hy₀addr, val_mkCoord hc₀ hr.pos,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc₀]
  intro y hy hylow
  by_contra hcon
  push Not at hcon
  exact hncross ⟨y₀, hy₀, y, hy, hy₀line,
    by rw [hylow, hy₀low],
    by rw [hy₀Q]; exact hcon.1,
    by rw [hy₀R]; exact hcon.2⟩

/-- **错误一元 `X` 片必普通**：硬序普通 bin + 鸽巢对，
软序 cap 不可能（质量 `qr`）。 -/
theorem wrongX_slice_ordinary (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUx : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c))
    (hPY : PureTopP Y) (hnRX : ¬ PureTopR X)
    (hcard : X.card = p ^ 2 * q * r)
    {u c₀ : ℕ} (hu : u < p) (hc₀ : c₀ < r)
    (hunary : SliceLowRUnary X u c₀)
    (hmass : r < q → ∀ b < q, massLowQ X u b = r) :
    (∀ b < q,
      (∀ j < q, ∀ t < r,
        foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2)))) ∧
      ∑ j ∈ range q, ∑ t ∈ range r,
        unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = r) ∧
    (∃ x ∈ X, ∃ x' ∈ X, lowP x = u ∧ lowP x' = u ∧
      (∀ i < p, shiftTopP x i ∈ X) ∧
      (∀ i < p, shiftTopP x' i ∈ X) ∧
      lowR x = lowR x' ∧ topR x = topR x' ∧ lowQ x ≠ lowQ x') := by
  rcases lt_trichotomy r q with hlt | heq | hgt
  · exact ⟨wrongX_ordinary_bins hp hq hr hpq hlt hLUx hu hc₀
      hunary (hmass hlt),
      exists_unit_pairX hp hq hr hpq hlt hLUx hu hc₀ hunary
        (hmass hlt)⟩
  · exact absurd heq.symm hqr
  · exact absurd hunary
      (not_lowR_unary_of_mass hp.pos hq.pos hr.pos hnRX hc₀
        (slice_mass_eq_of_card hp hs hPY hcard hu) hgt)

/-- **错误一元 `Y` 片必普通**（镜像）。 -/
theorem wrongY_slice_ordinary (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUy : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c))
    (hPX : PureTopP X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    {s b₀ : ℕ} (hslt : s < p) (hb₀ : b₀ < q)
    (hunary : SliceLowQUnary Y s b₀)
    (hmass : q < r → ∀ c < r, massLowR Y s c = q) :
    (∀ c < r,
      (∀ j < q, ∀ t < r,
        foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2)))) ∧
      ∑ j ∈ range q, ∑ t ∈ range r,
        unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) = q) ∧
    (∃ y ∈ Y, ∃ y' ∈ Y, lowP y = s ∧ lowP y' = s ∧
      (∀ i < p, shiftTopP y i ∈ Y) ∧
      (∀ i < p, shiftTopP y' i ∈ Y) ∧
      lowQ y = lowQ y' ∧ topQ y = topQ y' ∧ lowR y ≠ lowR y') := by
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  rcases lt_trichotomy q r with hlt | heq | hgt
  · exact ⟨wrongY_ordinary_bins hp hq hr hpr hlt hLUy hslt hb₀
      hunary (hmass hlt),
      exists_unit_pairY hp hq hr hpr hlt hLUy hslt hb₀ hunary
        (hmass hlt)⟩
  · exact absurd heq hqr
  · exact absurd hunary
      (not_lowQ_unary_of_mass hp.pos hq.pos hr.pos hnQY hb₀
        (slice_mass_eq_of_card hp hs.symm hPX hcardY hslt) hgt)

/-- **unitless `X` 片 bin 质量公式**：权重与 `B` 顶无关
⇒ bin 质量 `= q · ∑_t w(b,0,c,t)`。 -/
theorem unitlessX_bin_mass {X : Finset (Sq p q r)} {u : ℕ}
    (hinv : ∀ b < q, ∀ c < r, ∀ j < q, ∀ j' < q, ∀ t < r,
      foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
      foldWeight X u (((b + q * j' : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))))
    {b c : ℕ} (hb : b < q) (hc : c < r) :
    ∑ j ∈ range q, ∑ t ∈ range r,
      foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
    q * ∑ t ∈ range r,
      foldWeight X u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
  rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := range q) (t := range r)
    (f := fun j t => foldWeight X u
      (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))))]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [sum_congr rfl (fun j hj =>
    hinv b hb c hc j (mem_range.mp hj) 0 (NeZero.pos q) t ht),
    Finset.sum_const, card_range, nsmul_eq_mul]

/-- **unitless `Y` 片 bin 质量公式**（镜像）。 -/
theorem unitlessY_bin_mass {Y : Finset (Sq p q r)} {s : ℕ}
    (hinv : ∀ b < q, ∀ c < r, ∀ j < q, ∀ t < r, ∀ t' < r,
      foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
      foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t' : ℕ) : ZMod (r ^ 2))))
    {b c : ℕ} (hb : b < q) (hc : c < r) :
    ∑ j ∈ range q, ∑ t ∈ range r,
      foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
    r * ∑ j ∈ range q,
      foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * 0 : ℕ) : ZMod (r ^ 2))) := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [sum_congr rfl (fun t ht =>
    hinv b hb c hc j hj t (mem_range.mp ht) 0 (NeZero.pos r)),
    Finset.sum_const, card_range, nsmul_eq_mul]

/-- **最小卡点（215 §5 后半 rank-one 全局化，未证）**：
与 `GraphAtlasHard215` 同上下文，每片三型额外带本批已证
输入——错误片普通 bin + 鸽巢对、图片十字支撑、unitless
bin 质量公式——结论图册形。剩余纸稿步：两岸单位图
rank-one 配对迫使图片正确一元、unitless 片 `A` 顶标签
全覆盖（§6）。 -/
def GraphAtlasRankOne215 : Prop :=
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
      (∀ u < p,
        ((∃ c₀ < r, SliceLowRUnary X u c₀ ∧
            (∀ b < q,
              (∀ j < q, ∀ t < r,
                foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
                  ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) =
                unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
                  ((c₀ + r * t : ℕ) : ZMod (r ^ 2)))) ∧
              ∑ j ∈ range q, ∑ t ∈ range r,
                unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
                  ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = r) ∧
            (∃ x ∈ X, ∃ x' ∈ X, lowP x = u ∧ lowP x' = u ∧
              (∀ i < p, shiftTopP x i ∈ X) ∧
              (∀ i < p, shiftTopP x' i ∈ X) ∧
              lowR x = lowR x' ∧ topR x = topR x' ∧
              lowQ x ≠ lowQ x')) ∨
          (∃ b₀ < q, ∃ c₀ < r,
            (∀ j < q, ∃ t < r,
              foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) ∧
            ∀ x ∈ X, lowP x = u → lowQ x = b₀ ∨ lowR x = c₀) ∨
          ((∀ h : Haddr q r, foldWeight X u h ≠ 1) ∧
            (∀ b < q, ∀ c < r, ∀ j < q, ∀ j' < q, ∀ t < r,
              foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) =
              foldWeight X u (((b + q * j' : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2)))) ∧
            ∀ b < q, ∀ c < r,
              ∑ j ∈ range q, ∑ t ∈ range r,
                foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
                  ((c + r * t : ℕ) : ZMod (r ^ 2))) =
              q * ∑ t ∈ range r,
                foldWeight X u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
                  ((c + r * t : ℕ) : ZMod (r ^ 2))))) →
        AtlasSliceX X u) ∧
      (∀ s < p,
        ((∃ b₀ < q, SliceLowQUnary Y s b₀ ∧
            (∀ c < r,
              (∀ j < q, ∀ t < r,
                foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                  ((c + r * t : ℕ) : ZMod (r ^ 2))) =
                unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                  ((c + r * t : ℕ) : ZMod (r ^ 2)))) ∧
              ∑ j ∈ range q, ∑ t ∈ range r,
                unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                  ((c + r * t : ℕ) : ZMod (r ^ 2))) = q) ∧
            (∃ y ∈ Y, ∃ y' ∈ Y, lowP y = s ∧ lowP y' = s ∧
              (∀ i < p, shiftTopP y i ∈ Y) ∧
              (∀ i < p, shiftTopP y' i ∈ Y) ∧
              lowQ y = lowQ y' ∧ topQ y = topQ y' ∧
              lowR y ≠ lowR y')) ∨
          (∃ b₀ < q, ∃ c₀ < r,
            (∀ t < r, ∃ j < q,
              foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) ∧
            ∀ y ∈ Y, lowP y = s → lowQ y = b₀ ∨ lowR y = c₀) ∨
          ((∀ h : Haddr q r, foldWeight Y s h ≠ 1) ∧
            (∀ b < q, ∀ c < r, ∀ j < q, ∀ t < r, ∀ t' < r,
              foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) =
              foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t' : ℕ) : ZMod (r ^ 2)))) ∧
            ∀ b < q, ∀ c < r,
              ∑ j ∈ range q, ∑ t ∈ range r,
                foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
                  ((c + r * t : ℕ) : ZMod (r ^ 2))) =
              r * ∑ j ∈ range q,
                foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
                  ((c + r * 0 : ℕ) : ZMod (r ^ 2))))) →
        AtlasSliceY Y s)

/-- **缩减蕴含（215 图册全局化）**：
`GraphAtlasRankOne215 ⇒ GraphAtlasHard215`，
十字支撑/普通 bin/bin 质量由本批本体真证供给。 -/
theorem graphAtlasHard215_of_rankOne
    (hcore : GraphAtlasRankOne215) : GraphAtlasHard215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
    hgraphX hgraphY
  obtain ⟨hGX, hGY⟩ := hcore hp hq hr hpq hpr hqr hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
    hgraphX hgraphY
  constructor
  · intro u hu hcase
    apply hGX u hu
    rcases hcase with ⟨c₀, hc₀, hunary, hmass⟩ |
      ⟨b₀, hb₀, c₀, hc₀, hgraph⟩ | ⟨hunitless, hinv⟩
    · obtain ⟨hord, hpair⟩ := wrongX_slice_ordinary hp hq hr hpq
        hqr hs hLUx hPY hnRX hcard hu hc₀ hunary hmass
      exact Or.inl ⟨c₀, hc₀, hunary, hord, hpair⟩
    · exact Or.inr (Or.inl ⟨b₀, hb₀, c₀, hc₀, hgraph,
        graph_slice_crossX hp hq hr hncrossX hb₀ hc₀ hgraph⟩)
    · exact Or.inr (Or.inr ⟨hunitless, hinv,
        fun b hb c hc => unitlessX_bin_mass hinv hb hc⟩)
  · intro s hslt hcase
    apply hGY s hslt
    rcases hcase with ⟨b₀, hb₀, hunary, hmass⟩ |
      ⟨b₀, hb₀, c₀, hc₀, hgraph⟩ | ⟨hunitless, hinv⟩
    · obtain ⟨hord, hpair⟩ := wrongY_slice_ordinary hp hq hr hpr
        hqr hs hLUy hPX hnQY hcard hslt hb₀ hunary hmass
      exact Or.inl ⟨b₀, hb₀, hunary, hord, hpair⟩
    · exact Or.inr (Or.inl ⟨b₀, hb₀, c₀, hc₀, hgraph,
        graph_slice_crossY hp hq hr hncrossY hb₀ hc₀ hgraph⟩)
    · exact Or.inr (Or.inr ⟨hunitless, hinv,
        fun b hb c hc => unitlessY_bin_mass hinv hb hc⟩)


/-! ## 3. 215 §6 交叉周期：行恒定等价 + 质量均匀 + 缩减 -/


/-- 行恒定（`X` 侧）：每行 `(i, δ)` 非空且 `lowQ` 恒定。 -/
def RowConstX215 (X : Finset (Sq p q r)) (u : ℕ) : Prop :=
  ∀ i < p, ∀ δ < r, ∃ b₀ < q,
    (∃ x ∈ X, lowP x = u ∧ topP x = i ∧ lowR x = δ ∧
      lowQ x = b₀) ∧
    ∀ x ∈ X, lowP x = u → topP x = i → lowR x = δ →
      lowQ x = b₀

/-- 行恒定（`Y` 侧，镜像）。 -/
def RowConstY215 (Y : Finset (Sq p q r)) (s : ℕ) : Prop :=
  ∀ i < p, ∀ b < q, ∃ c₀ < r,
    (∃ y ∈ Y, lowP y = s ∧ topP y = i ∧ lowQ y = b ∧
      lowR y = c₀) ∧
    ∀ y ∈ Y, lowP y = s → topP y = i → lowQ y = b →
      lowR y = c₀

/-- **周期片图册（`X` 侧）**：`PeriodQ X` + 无纯 `C` 顶 +
每行 `(i, δ)` 非空且 `lowQ` 恒定 ⇒ `AtlasSliceX`。
存在性由周期轨道，唯一性由无纯 `C` 顶。 -/
theorem atlasSliceX_of_periodQ_rowConst (hq : q.Prime)
    {X : Finset (Sq p q r)} (hper : PeriodQ X)
    (hnot : ¬ PureTopR X) {u : ℕ}
    (hrow : RowConstX215 X u) :
    AtlasSliceX X u := by
  intro i hi δ hδ
  obtain ⟨b₀, hb₀, ⟨x₀, hx₀, hx₀u, hx₀i, hx₀δ, hx₀b⟩, hsupp⟩ :=
    hrow i hi δ hδ
  refine ⟨b₀, hb₀, hsupp, fun j hj => ?_⟩
  refine ⟨shiftTopQ x₀ j, ⟨hper x₀ hx₀ j hj, hx₀u, hx₀i, hx₀δ,
    topQ_shiftTopQ hq.pos x₀ hj,
    by rw [lowQ_shiftTopQ hq.pos x₀ hj, hx₀b]⟩, ?_⟩
  intro x' hx'
  obtain ⟨hx'X, hx'u, hx'i, hx'δ, hx'j, hx'b⟩ := hx'
  have hshiftP : lowP (shiftTopQ x₀ j) = lowP x₀ := rfl
  have hshiftTopP : topP (shiftTopQ x₀ j) = topP x₀ := rfl
  have hshiftR : lowR (shiftTopQ x₀ j) = lowR x₀ := rfl
  by_contra hne
  apply hnot
  refine ⟨x', hx'X, shiftTopQ x₀ j, hper x₀ hx₀ j hj, ?_, ?_,
    by rw [hx'δ, hshiftR, hx₀δ], ?_⟩
  · rw [coordP_eq_cast x', coordP_eq_cast (shiftTopQ x₀ j),
      hx'u, hshiftP, hx₀u, hx'i, hshiftTopP, hx₀i]
  · rw [coordQ_eq_cast x', coordQ_eq_cast (shiftTopQ x₀ j),
      hx'b, hx'j, lowQ_shiftTopQ hq.pos x₀ hj, hx₀b,
      topQ_shiftTopQ hq.pos x₀ hj]
  · intro htopR
    exact hne (eq_of_low_top (by rw [hx'u, hshiftP, hx₀u])
      (by rw [hx'i, hshiftTopP, hx₀i]) (by rw [hx'b, lowQ_shiftTopQ hq.pos x₀ hj,
        hx₀b]) (by rw [hx'j, topQ_shiftTopQ hq.pos x₀ hj])
      (by rw [hx'δ, hshiftR, hx₀δ]) htopR)

/-- **图册 ⇒ 行恒定（`X` 侧）**：`AtlasSliceX` 的支撑部分
即行 `lowQ` 恒定，`j = 0` 点给非空。 -/
theorem rowConst_of_atlasSliceX (hq : q.Prime)
    {X : Finset (Sq p q r)} {u : ℕ}
    (hatlas : AtlasSliceX X u) : RowConstX215 X u := by
  intro i hi δ hδ
  obtain ⟨b₀, hb₀, hsupp, hex⟩ := hatlas i hi δ hδ
  obtain ⟨x, hx, -⟩ := hex 0 hq.pos
  exact ⟨b₀, hb₀, ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
    hx.2.2.2.2.2⟩, hsupp⟩

/-- **周期片图册（`Y` 侧，镜像）**。 -/
theorem atlasSliceY_of_periodR_rowConst (hr : r.Prime)
    {Y : Finset (Sq p q r)} (hper : PeriodR Y)
    (hnot : ¬ PureTopQ Y) {s : ℕ}
    (hrow : RowConstY215 Y s) :
    AtlasSliceY Y s := by
  intro i hi b hb
  obtain ⟨c₀, hc₀, ⟨y₀, hy₀, hy₀s, hy₀i, hy₀b, hy₀c⟩, hsupp⟩ :=
    hrow i hi b hb
  refine ⟨c₀, hc₀, hsupp, fun t ht => ?_⟩
  refine ⟨shiftTopR y₀ t, ⟨hper y₀ hy₀ t ht, hy₀s, hy₀i, hy₀b,
    topR_shiftTopR hr.pos y₀ ht,
    by rw [lowR_shiftTopR hr.pos y₀ ht, hy₀c]⟩, ?_⟩
  intro y' hy'
  obtain ⟨hy'Y, hy's, hy'i, hy'b, hy't, hy'c⟩ := hy'
  have hshiftP : lowP (shiftTopR y₀ t) = lowP y₀ := rfl
  have hshiftTopP : topP (shiftTopR y₀ t) = topP y₀ := rfl
  have hshiftQ : lowQ (shiftTopR y₀ t) = lowQ y₀ := rfl
  have hshiftTopQ : topQ (shiftTopR y₀ t) = topQ y₀ := rfl
  by_contra hne
  apply hnot
  refine ⟨y', hy'Y, shiftTopR y₀ t, hper y₀ hy₀ t ht, ?_, ?_,
    by rw [hy'b, hshiftQ, hy₀b], ?_⟩
  · rw [coordP_eq_cast y', coordP_eq_cast (shiftTopR y₀ t),
      hy's, hshiftP, hy₀s, hy'i, hshiftTopP, hy₀i]
  · rw [coordR_eq_cast y', coordR_eq_cast (shiftTopR y₀ t),
      hy'c, hy't, lowR_shiftTopR hr.pos y₀ ht, hy₀c,
      topR_shiftTopR hr.pos y₀ ht]
  · intro htopQ
    exact hne (eq_of_low_top (by rw [hy's, hshiftP, hy₀s])
      (by rw [hy'i, hshiftTopP, hy₀i])
      (by rw [hy'b, hshiftQ, hy₀b])
      htopQ
      (by rw [hy'c, lowR_shiftTopR hr.pos y₀ ht, hy₀c])
      (by rw [hy't, topR_shiftTopR hr.pos y₀ ht]))

/-- **图册 ⇒ 行恒定（`Y` 侧，镜像）**。 -/
theorem rowConst_of_atlasSliceY (hr : r.Prime)
    {Y : Finset (Sq p q r)} {s : ℕ}
    (hatlas : AtlasSliceY Y s) : RowConstY215 Y s := by
  intro i hi b hb
  obtain ⟨c₀, hc₀, hsupp, hex⟩ := hatlas i hi b hb
  obtain ⟨y, hy, -⟩ := hex 0 hr.pos
  exact ⟨c₀, hc₀, ⟨y, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1,
    hy.2.2.2.2.2⟩, hsupp⟩

/-- 顶位频率矩按 `C` 低位分组：`= ∑_c massLowR · ζ_r^{tt·c}`。 -/
theorem foldMoment_topR_freq_eq_sum_massLowR
    (S : Finset (Sq p q r)) (u tt : ℕ) :
    foldMoment S u (((q * 0 : ℕ) : ZMod (q ^ 2)),
      ((r * tt : ℕ) : ZMod (r ^ 2))) =
      ∑ c ∈ range r, (massLowR S u c : ℂ) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c) := by
  classical
  have hterm : ∀ b < q, ∀ j < q, ∀ c < r, ∀ t < r,
      (foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod q)) ^
            (0 * ((((b + q * j : ℕ) : ZMod (q ^ 2))).val % q)) *
          (ZMod.stdAddChar (1 : ZMod r)) ^
            (tt * ((((c + r * t : ℕ) : ZMod (r ^ 2))).val % r))) =
        (foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c) := by
    intro b hb j hj c hc t ht
    rw [val_mkCoord hc ht, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hc]
    simp
  calc foldMoment S u (((q * 0 : ℕ) : ZMod (q ^ 2)),
        ((r * tt : ℕ) : ZMod (r ^ 2)))
      = ∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r,
          ∑ t ∈ range r,
          (foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c) := by
        rw [foldMoment_top_freq, sum_haddr_bins]
        apply sum_congr rfl
        intro b hb
        apply sum_congr rfl
        intro j hj
        apply sum_congr rfl
        intro c hc
        apply sum_congr rfl
        intro t ht
        exact hterm b (mem_range.mp hb) j (mem_range.mp hj)
          c (mem_range.mp hc) t (mem_range.mp ht)
    _ = ∑ b ∈ range q, ∑ c ∈ range r, ∑ j ∈ range q,
          ∑ t ∈ range r,
          (foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c) :=
        sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ c ∈ range r, ∑ b ∈ range q, ∑ j ∈ range q,
          ∑ t ∈ range r,
          (foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c) :=
        Finset.sum_comm
    _ = ∑ c ∈ range r, (massLowR S u c : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c) := by
        apply sum_congr rfl
        intro c _
        unfold massLowR
        rw [Rat.cast_sum, Finset.sum_mul]
        apply sum_congr rfl
        intro b _
        rw [Rat.cast_sum, Finset.sum_mul]
        apply sum_congr rfl
        intro j _
        rw [Rat.cast_sum, Finset.sum_mul]

/-- 顶位频率矩按 `B` 低位分组（镜像）。 -/
theorem foldMoment_topQ_freq_eq_sum_massLowQ
    (S : Finset (Sq p q r)) (u jj : ℕ) :
    foldMoment S u (((q * jj : ℕ) : ZMod (q ^ 2)),
      ((r * 0 : ℕ) : ZMod (r ^ 2))) =
      ∑ b ∈ range q, (massLowQ S u b : ℂ) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b) := by
  classical
  have hterm : ∀ b < q, ∀ j < q, ∀ c < r, ∀ t < r,
      (foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod q)) ^
            (jj * ((((b + q * j : ℕ) : ZMod (q ^ 2))).val % q)) *
          (ZMod.stdAddChar (1 : ZMod r)) ^
            (0 * ((((c + r * t : ℕ) : ZMod (r ^ 2))).val % r))) =
        (foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b) := by
    intro b hb j hj c hc t ht
    rw [val_mkCoord hb hj, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hb]
    simp
  calc foldMoment S u (((q * jj : ℕ) : ZMod (q ^ 2)),
        ((r * 0 : ℕ) : ZMod (r ^ 2)))
      = ∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r,
          ∑ t ∈ range r,
          (foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b) := by
        rw [foldMoment_top_freq, sum_haddr_bins]
        apply sum_congr rfl
        intro b hb
        apply sum_congr rfl
        intro j hj
        apply sum_congr rfl
        intro c hc
        apply sum_congr rfl
        intro t ht
        exact hterm b (mem_range.mp hb) j (mem_range.mp hj)
          c (mem_range.mp hc) t (mem_range.mp ht)
    _ = ∑ b ∈ range q, (massLowQ S u b : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b) := by
        apply sum_congr rfl
        intro b _
        unfold massLowQ
        rw [Rat.cast_sum, Finset.sum_mul]
        apply sum_congr rfl
        intro j _
        rw [Rat.cast_sum, Finset.sum_mul]
        apply sum_congr rfl
        intro c _
        rw [Rat.cast_sum, Finset.sum_mul]

/-- **对岸单位图鸽巢 ⇒ `C` 低位质量均匀**（`q < r`）：
图两单位同 `B` 顶比较给顶位频率矩零，素数根均匀性
定值 `q`。 -/
theorem massLowR_uniform_of_graphY (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hlt : q < r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hmassX : ∀ u < p, ∑ h : Haddr q r, foldWeight X u h =
      (q : ℚ) * r)
    {s b₀ c₀ : ℕ} (hb₀ : b₀ < q) (hc₀ : c₀ < r)
    (hgraph : ∀ t < r, ∃ j < q,
      foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) :
    ∀ u < p, ∀ c < r, massLowR X u c = q := by
  classical
  have hex : ∀ t, ∃ j, t < r → j < q ∧
      foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
    intro t
    by_cases ht : t < r
    · obtain ⟨j, hj, hw⟩ := hgraph t ht
      exact ⟨j, fun _ => ⟨hj, hw⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose! jOf hOf using hex
  obtain ⟨t, ht, t', ht', htt', hjj⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range r) (t := range q) (f := jOf)
      (by rw [card_range, card_range]; exact hlt)
      (fun t ht => mem_range.mpr (hOf t (mem_range.mp ht)).1)
  rw [mem_range] at ht ht'
  obtain ⟨hj, hw⟩ := hOf t ht
  obtain ⟨hj', hw'⟩ := hOf t' ht'
  obtain ⟨y, hy, hylow, hyaddr, hyline⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos hw
  obtain ⟨y', hy', hy'low, hy'addr, -⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos hw'
  have hne2 : y'.2 ≠ y.2 := by
    intro h
    have hval := congrArg (fun h : Haddr q r => h.2.val) h
    rw [hy'addr, hyaddr] at hval
    rw [val_mkCoord hc₀ ht', val_mkCoord hc₀ ht] at hval
    have hmul : r * t' = r * t := by omega
    exact htt' (Nat.mul_left_cancel hr.pos hmul).symm
  set tt : ℕ := t' + r - t with httdef
  have hdiff : y'.2 - y.2 =
      (((q * 0 : ℕ) : ZMod (q ^ 2)), ((r * tt : ℕ) : ZMod (r ^ 2))) := by
    rw [hy'addr, hyaddr, hjj]
    apply Prod.ext
    · simp
    · show ((c₀ + r * t' : ℕ) : ZMod (r ^ 2)) -
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2)) =
          ((r * tt : ℕ) : ZMod (r ^ 2))
      have h1 : tt + t = t' + r := by omega
      have hcast : ((r * tt : ℕ) : ZMod (r ^ 2)) =
          ((r * t' : ℕ) : ZMod (r ^ 2)) -
            ((r * t : ℕ) : ZMod (r ^ 2)) := by
        have h2 : r * tt + r * t = r * t' + r * r := by
          calc r * tt + r * t = r * (tt + t) := by ring
            _ = r * (t' + r) := by rw [h1]
            _ = r * t' + r * r := by ring
        have h3 : ((r * tt + r * t : ℕ) : ZMod (r ^ 2)) =
            ((r * t' + r * r : ℕ) : ZMod (r ^ 2)) := by rw [h2]
        push_cast at h3
        have hrr : (r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) = 0 := by
          rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
        push_cast
        linear_combination h3 + hrr
      push_cast
      push_cast at hcast
      linear_combination -hcast
  have hndvd : ¬ r ∣ tt := by
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have h1 : 1 ≤ tt := by omega
    have h2 : tt < 2 * r := by omega
    have hk0 : 0 < k := by
      by_contra hk0
      push Not at hk0
      interval_cases k
      simp at hk
      omega
    have hk2 : k < 2 := by
      have h : r * k < r * 2 := by rw [← hk]; omega
      exact (Nat.mul_lt_mul_left hr.pos).mp h
    interval_cases k
    omega
  intro u hu c hc
  have hfold : foldMoment X u (y'.2 - y.2) = 0 :=
    foldMoment_eq_zero_of_unit_anchor hp hq hr hpq hpr hs.symm hy'
      (hy'low.trans hylow.symm) hyline hne2 hu
  rw [hdiff, foldMoment_topR_freq_eq_sum_massLowR] at hfold
  have hconst : ∀ c' < r, massLowR X u c' = massLowR X u 0 :=
    fun c' hc' => eq_const_of_sum_zeta_eq_zero hr hndvd hfold hc'
  have hsumQ : ∑ c' ∈ range r, massLowR X u c' = (q : ℚ) * r := by
    rw [sum_massLowR, hmassX u hu]
  have hval0 : massLowR X u 0 = q := by
    have hsum' : ∑ c' ∈ range r, massLowR X u c' =
        r * massLowR X u 0 := by
      rw [Finset.sum_congr rfl (fun c' hc' =>
        hconst c' (mem_range.mp hc')), Finset.sum_const, card_range,
        nsmul_eq_mul]
    rw [hsum'] at hsumQ
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
    field_simp at hsumQ
    linarith
  rw [hconst c hc, hval0]

/-- **对岸单位图鸽巢 ⇒ `B` 低位质量均匀**（`r < q`，镜像）。 -/
theorem massLowQ_uniform_of_graphX (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hlt : r < q)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hmassY : ∀ s < p, ∑ h : Haddr q r, foldWeight Y s h =
      (q : ℚ) * r)
    {u b₀ c₀ : ℕ} (hb₀ : b₀ < q) (hc₀ : c₀ < r)
    (hgraph : ∀ j < q, ∃ t < r,
      foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) :
    ∀ s < p, ∀ b < q, massLowQ Y s b = r := by
  classical
  have hex : ∀ j, ∃ t, j < q → t < r ∧
      foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
    intro j
    by_cases hj : j < q
    · obtain ⟨t, ht, hw⟩ := hgraph j hj
      exact ⟨t, fun _ => ⟨ht, hw⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose! tOf hOf using hex
  obtain ⟨j, hj, j', hj', hjj', htt⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range q) (t := range r) (f := tOf)
      (by rw [card_range, card_range]; exact hlt)
      (fun j hj => mem_range.mpr (hOf j (mem_range.mp hj)).1)
  rw [mem_range] at hj hj'
  obtain ⟨ht, hw⟩ := hOf j hj
  obtain ⟨ht', hw'⟩ := hOf j' hj'
  obtain ⟨x, hx, hxlow, hxaddr, hxline⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos hw
  obtain ⟨x', hx', hx'low, hx'addr, -⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos hw'
  have hne2 : x'.2 ≠ x.2 := by
    intro h
    have hval := congrArg (fun h : Haddr q r => h.1.val) h
    rw [hx'addr, hxaddr] at hval
    rw [val_mkCoord hb₀ hj', val_mkCoord hb₀ hj] at hval
    have hmul : q * j' = q * j := by omega
    exact hjj' (Nat.mul_left_cancel hq.pos hmul).symm
  set jj : ℕ := j' + q - j with hjjdef
  have hdiff : x'.2 - x.2 =
      (((q * jj : ℕ) : ZMod (q ^ 2)), ((r * 0 : ℕ) : ZMod (r ^ 2))) := by
    rw [hx'addr, hxaddr, htt]
    apply Prod.ext
    · show ((b₀ + q * j' : ℕ) : ZMod (q ^ 2)) -
          ((b₀ + q * j : ℕ) : ZMod (q ^ 2)) =
          ((q * jj : ℕ) : ZMod (q ^ 2))
      have h1 : jj + j = j' + q := by omega
      have hcast : ((q * jj : ℕ) : ZMod (q ^ 2)) =
          ((q * j' : ℕ) : ZMod (q ^ 2)) -
            ((q * j : ℕ) : ZMod (q ^ 2)) := by
        have h2 : q * jj + q * j = q * j' + q * q := by
          calc q * jj + q * j = q * (jj + j) := by ring
            _ = q * (j' + q) := by rw [h1]
            _ = q * j' + q * q := by ring
        have h3 : ((q * jj + q * j : ℕ) : ZMod (q ^ 2)) =
            ((q * j' + q * q : ℕ) : ZMod (q ^ 2)) := by rw [h2]
        push_cast at h3
        have hqq : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 := by
          rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
        push_cast
        linear_combination h3 + hqq
      push_cast
      push_cast at hcast
      linear_combination -hcast
    · simp
  have hndvd : ¬ q ∣ jj := by
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have h1 : 1 ≤ jj := by omega
    have h2 : jj < 2 * q := by omega
    have hk0 : 0 < k := by
      by_contra hk0
      push Not at hk0
      interval_cases k
      simp at hk
      omega
    have hk2 : k < 2 := by
      have h : q * k < q * 2 := by rw [← hk]; omega
      exact (Nat.mul_lt_mul_left hq.pos).mp h
    interval_cases k
    omega
  intro s hslt b hb
  have hfold : foldMoment Y s (x'.2 - x.2) = 0 :=
    foldMoment_eq_zero_of_unit_anchor hp hq hr hpq hpr hs hx'
      (hx'low.trans hxlow.symm) hxline hne2 hslt
  rw [hdiff, foldMoment_topQ_freq_eq_sum_massLowQ] at hfold
  have hconst : ∀ b' < q, massLowQ Y s b' = massLowQ Y s 0 :=
    fun b' hb' => eq_const_of_sum_zeta_eq_zero hq hndvd hfold hb'
  have hsumQ : ∑ b' ∈ range q, massLowQ Y s b' = (q : ℚ) * r := by
    rw [sum_massLowQ, hmassY s hslt]
  have hval0 : massLowQ Y s 0 = r := by
    have hsum' : ∑ b' ∈ range q, massLowQ Y s b' =
        q * massLowQ Y s 0 := by
      rw [Finset.sum_congr rfl (fun b' hb' =>
        hconst b' (mem_range.mp hb')), Finset.sum_const, card_range,
        nsmul_eq_mul]
    rw [hsum'] at hsumQ
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    field_simp at hsumQ
    linarith
  rw [hconst b hb, hval0]

/-- **最小卡点（215 §6 周期出口行恒定，未证）**：
与 `AtlasCrossPeriodHard215` 同上下文，额外带本批已证
质量均匀输入（对岸单位图存在 + 硬序时），结论拆为
周期侧行恒定（经本批等价给图册）与交叉侧图册。
剩余纸稿步：§6 `A` 顶标签全覆盖迫使行恒定、
交叉锚侧图册形导出。 -/
def AtlasCrossPeriodRow215 : Prop :=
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
      ((PeriodQ X ∧ PeriodR Y) ∨ (PeriodQ X ∧ CrossAnchor Y) ∨
        (PeriodR Y ∧ CrossAnchor X)) →
      ((∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q, ∃ t < r,
          foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) ∨
        CrossAnchor X) →
      ((∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r, ∃ j < q,
          foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) ∨
        CrossAnchor Y) →
      ((∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r, ∃ j < q,
          foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) →
        q < r → ∀ u < p, ∀ c < r, massLowR X u c = q) →
      ((∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q, ∃ t < r,
          foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) →
        r < q → ∀ s < p, ∀ b < q, massLowQ Y s b = r) →
      (PeriodQ X → ∀ u < p, RowConstX215 X u) ∧
      (PeriodR Y → ∀ s < p, RowConstY215 Y s) ∧
      (CrossAnchor Y → ∀ s < p, AtlasSliceY Y s) ∧
      (CrossAnchor X → ∀ u < p, AtlasSliceX X u)

/-- **缩减蕴含（215 交叉周期）**：
`AtlasCrossPeriodRow215 ⇒ AtlasCrossPeriodHard215`。
质量均匀由本批鸽巢本体供给；周期侧图册经行恒定等价，
交叉侧图册由核心结论。 -/
theorem atlasCrossPeriodHard215_of_row
    (hcore : AtlasCrossPeriodRow215) :
    AtlasCrossPeriodHard215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hnormal
    hgraphX hgraphY
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  have hmassX : ∀ u < p, ∑ h : Haddr q r, foldWeight X u h =
      (q : ℚ) * r :=
    fun u hu => slice_mass_eq_of_card hp hs hPY hcard hu
  have hmassY : ∀ s < p, ∑ h : Haddr q r, foldWeight Y s h =
      (q : ℚ) * r :=
    fun s hslt => slice_mass_eq_of_card hp hs.symm hPX hcardY hslt
  obtain ⟨hrowX, hrowY, hatlasY, hatlasX⟩ :=
    hcore hp hq hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY
      hnRX hnQY hcard hncX hncY hnormal hgraphX hgraphY
      (fun ⟨s, _, b₀, hb₀, c₀, hc₀, hgraph⟩ hlt =>
        massLowR_uniform_of_graphY hp hq hr hpq hpr hlt hs hmassX
          hb₀ hc₀ hgraph)
      (fun ⟨u, _, b₀, hb₀, c₀, hc₀, hgraph⟩ hlt =>
        massLowQ_uniform_of_graphX hp hq hr hpq hpr hlt hs hmassY
          hb₀ hc₀ hgraph)
  rcases hnormal with ⟨hperQ, hperR⟩ | ⟨hperQ, hcrossY⟩ |
    ⟨hperR, hcrossX⟩
  · exact ⟨fun u hu => atlasSliceX_of_periodQ_rowConst hq hperQ
        hnRX (hrowX hperQ u hu),
      fun s hslt => atlasSliceY_of_periodR_rowConst hr hperR
        hnQY (hrowY hperR s hslt)⟩
  · exact ⟨fun u hu => atlasSliceX_of_periodQ_rowConst hq hperQ
        hnRX (hrowX hperQ u hu),
      hatlasY hcrossY⟩
  · exact ⟨hatlasX hcrossX,
      fun s hslt => atlasSliceY_of_periodR_rowConst hr hperR
        hnQY (hrowY hperR s hslt)⟩


/-! ## 4. 216 开关周期支：cap 饱和 + `d` 分案 + 缩减 -/

/-- **cap 饱和**：无纯 `C` 顶、片质量恰 `q²r` ⇒ 每
`(β, c)` cap 和恰 `1`（`q²r` 个 cap 各 `≤ 1`、总和饱和）。 -/
theorem capR_eq_one_of_mass_eq (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} (hnot : ¬ PureTopR S)
    {u : ℕ}
    (hmass : ∑ h : Haddr q r, foldWeight S u h = (q : ℚ) ^ 2 * r)
    {b j c : ℕ} (hb : b < q) (hj : j < q) (hc : c < r) :
    ∑ t ∈ range r, foldWeight S u
      (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  have hsumcaps : ∑ b' ∈ range q, ∑ j' ∈ range q, ∑ c' ∈ range r,
      ∑ t ∈ range r, foldWeight S u
        (((b' + q * j' : ℕ) : ZMod (q ^ 2)),
          ((c' + r * t : ℕ) : ZMod (r ^ 2))) = (q : ℚ) ^ 2 * r := by
    rw [← hmass, sum_haddr_bins]
  have hle : ∀ b' ∈ range q, ∀ j' ∈ range q, ∀ c' ∈ range r,
      ∑ t ∈ range r, foldWeight S u
        (((b' + q * j' : ℕ) : ZMod (q ^ 2)),
          ((c' + r * t : ℕ) : ZMod (r ^ 2))) ≤ 1 :=
    fun b' _ j' _ c' hc' => foldWeight_capR hp hr hnot u _
      (mem_range.mp hc')
  by_contra hcon
  have hlt : ∑ t ∈ range r, foldWeight S u
      (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) < 1 :=
    lt_of_le_of_ne (hle b (mem_range.mpr hb) j (mem_range.mpr hj)
      c (mem_range.mpr hc)) hcon
  have hsumlt : ∑ b' ∈ range q, ∑ j' ∈ range q, ∑ c' ∈ range r,
      ∑ t ∈ range r, foldWeight S u
        (((b' + q * j' : ℕ) : ZMod (q ^ 2)),
          ((c' + r * t : ℕ) : ZMod (r ^ 2))) <
      ∑ _b' ∈ range q, ∑ _j' ∈ range q, ∑ _c' ∈ range r, (1 : ℚ) := by
    apply Finset.sum_lt_sum
    · intro b' hb'
      apply Finset.sum_le_sum
      intro j' hj'
      apply Finset.sum_le_sum
      intro c' hc'
      exact hle b' hb' j' hj' c' hc'
    · refine ⟨b, mem_range.mpr hb, ?_⟩
      apply Finset.sum_lt_sum
      · intro j' hj'
        apply Finset.sum_le_sum
        intro c' hc'
        exact hle b (mem_range.mpr hb) j' hj' c' hc'
      · refine ⟨j, mem_range.mpr hj, ?_⟩
        apply Finset.sum_lt_sum
        · intro c' hc'
          exact hle b (mem_range.mpr hb) j (mem_range.mpr hj) c' hc'
        · exact ⟨c, mem_range.mpr hc, hlt⟩
  rw [hsumcaps] at hsumlt
  have hcount : (∑ _b' ∈ range q, ∑ _j' ∈ range q,
      ∑ _c' ∈ range r, (1 : ℚ)) = (q : ℚ) ^ 2 * r := by
    simp [Finset.sum_const, card_range, nsmul_eq_mul]
    ring
  rw [hcount] at hsumlt
  exact lt_irrefl _ hsumlt

/-- **最小卡点（216 §3 二元小包，未证）**：与
`SwitchPeriodFalse216` 同上下文，额外带本批已证输入——
`d ∈ {1, 2}` 分案、开关 bin 矩非零、`d = 2` 时 `Y` cap
饱和——⇒ 矛盾。剩余纸稿步：二元 active 折叠 +
§3 小包（`d = 1` 奇尺寸 / `d = 2` 共指标）。 -/
def SwitchPeriodSmall216 : Prop :=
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
        (∃ d : ℕ, X.card = p ^ 2 * q * r * d ∧ (d = 1 ∨ d = 2) ∧
          (∀ u < p, ∑ h : Haddr q r, foldWeight X u h =
            q * r * d) ∧
          (∀ s < p, ∑ h : Haddr q r, foldWeight Y s h =
            q * r * d)) →
        binMoment X a b c 1 1 ≠ 0 →
        (∀ s < p, ∀ b' < q, ∀ j' < q, ∀ c' < r,
          (∑ h : Haddr q r, foldWeight Y s h = (q : ℚ) ^ 2 * r) →
          ∑ t ∈ range r, foldWeight Y s
            (((b' + q * j' : ℕ) : ZMod (q ^ 2)),
              ((c' + r * t : ℕ) : ZMod (r ^ 2))) = 1) →
        (∀ s < p, ∀ b' < q, ∀ c' < r, ∀ j < q, ∀ j' < q,
          ∀ t < r,
          foldWeight Y s (((b' + q * j : ℕ) : ZMod (q ^ 2)),
            ((c' + r * t : ℕ) : ZMod (r ^ 2))) =
          foldWeight Y s (((b' + q * j' : ℕ) : ZMod (q ^ 2)),
            ((c' + r * t : ℕ) : ZMod (r ^ 2)))) →
        (∀ s : ℕ, ∀ h : Haddr q r, foldWeight Y s h ≠ 1) →
        False

/-- **缩减蕴含（216 开关周期支）**：
`SwitchPeriodSmall216 ⇒ SwitchPeriodFalse216`，
`d` 分案/bin 矩非零/cap 饱和由本批本体真证供给。 -/
theorem switchPeriodFalse216_of_small
    (hcore : SwitchPeriodSmall216) : SwitchPeriodFalse216 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr hq2 X Y hs hfmX hfmY
    hfpX hfpY hPX hPY hRX hnQX hQY hnRY hperY hno
    a ha b hb c hc U V hV hV' hcube hcard hinv hunitless
  obtain ⟨d, hdcard, hd1, hd2, hmassX, hmassY⟩ := hcard
  exact hcore hp hq hr hpq hpr hqr hq2 hs hfmX hfmY hfpX hfpY
    hPX hPY hRX hnQX hQY hnRY hperY hno a ha b hb c hc U V hV
    hV' hcube
    ⟨d, hdcard, by omega, hmassX, hmassY⟩
    (binMoment_switchCube_ne_zero ha hb hc hq2 hr hV hV' hcube
      hr.not_dvd_one)
    (fun s _ b' hb' j' hj' c' hc' hmass =>
      capR_eq_one_of_mass_eq hp.pos hq.pos hr.pos hnRY hmass
        hb' hj' hc')
    hinv hunitless


/-! ## 5. 真调用例（含 2）与验收 -/

/-- 例（含 `q = 2`，`Sq 3 2 5`）：全集 unitless bin 质量
公式经新入口 `unitlessX_bin_mass`。 -/
theorem example_unitless_bin_mass_univ_325 :
    ∑ j ∈ range 2, ∑ t ∈ range 5,
      foldWeight (Finset.univ : Finset (Sq 3 2 5)) 0
        (((0 + 2 * j : ℕ) : ZMod (2 ^ 2)),
          ((0 + 5 * t : ℕ) : ZMod (5 ^ 2))) =
    2 * ∑ t ∈ range 5,
      foldWeight (Finset.univ : Finset (Sq 3 2 5)) 0
        (((0 + 2 * 0 : ℕ) : ZMod (2 ^ 2)),
          ((0 + 5 * t : ℕ) : ZMod (5 ^ 2))) :=
  unitlessX_bin_mass (p := 3) (q := 2) (r := 5)
    (fun b _ c _ j _ j' _ t _ => by
      rw [foldWeight_univ (by norm_num) (by norm_num),
        foldWeight_univ (by norm_num) (by norm_num)])
    (by norm_num) (by norm_num)

/-- 例（含 `p = 2`，`Sq 2 3 5`）：全集 bin 单位指示和
为正给单位地址，经新入口
`exists_unitInd_eq_one_of_sum_pos`。 -/
theorem example_exists_unitInd_univ_235 :
    ∃ j < 3, ∃ t < 5,
      unitInd (Finset.univ : Finset (Sq 2 3 5)) 0
        (((0 + 3 * j : ℕ) : ZMod (3 ^ 2)),
          ((0 + 5 * t : ℕ) : ZMod (5 ^ 2))) = 1 := by
  apply exists_unitInd_eq_one_of_sum_pos (p := 2) (q := 3)
    (r := 5) (m := 15) (by norm_num)
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl
    (fun t _ => unitInd_eq_one_of_foldWeight_eq_one
      (foldWeight_univ (by norm_num) (by norm_num) _)))]
  norm_num

#check @eq_of_mul_eq_add_mul
#check @ordinary_binPR
#check @ordinary_binPQ
#check @wrongY_ordinary_bins
#check @wrongX_ordinary_bins
#check @exists_unit_pairY
#check @exists_unit_pairX
#check @wrongUnaryOrdinary215_of_lambda
#check @graph_slice_crossX
#check @graph_slice_crossY
#check @wrongX_slice_ordinary
#check @wrongY_slice_ordinary
#check @graphAtlasHard215_of_rankOne
#check @atlasSliceX_of_periodQ_rowConst
#check @rowConst_of_atlasSliceX
#check @atlasSliceY_of_periodR_rowConst
#check @rowConst_of_atlasSliceY
#check @massLowR_uniform_of_graphY
#check @massLowQ_uniform_of_graphX
#check @atlasCrossPeriodHard215_of_row
#check @capR_eq_one_of_mass_eq
#check @switchPeriodFalse216_of_small
#check @example_unitless_bin_mass_univ_325
#check @example_exists_unitInd_univ_235
#print axioms eq_of_mul_eq_add_mul
#print axioms ordinary_binPR
#print axioms ordinary_binPQ
#print axioms wrongY_ordinary_bins
#print axioms wrongX_ordinary_bins
#print axioms exists_unit_pairY
#print axioms exists_unit_pairX
#print axioms wrongUnaryOrdinary215_of_lambda
#print axioms graph_slice_crossX
#print axioms graph_slice_crossY
#print axioms wrongX_slice_ordinary
#print axioms wrongY_slice_ordinary
#print axioms graphAtlasHard215_of_rankOne
#print axioms atlasSliceX_of_periodQ_rowConst
#print axioms rowConst_of_atlasSliceX
#print axioms atlasSliceY_of_periodR_rowConst
#print axioms rowConst_of_atlasSliceY
#print axioms massLowR_uniform_of_graphY
#print axioms massLowQ_uniform_of_graphX
#print axioms atlasCrossPeriodHard215_of_row
#print axioms capR_eq_one_of_mass_eq
#print axioms switchPeriodFalse216_of_small
#print axioms example_unitless_bin_mass_univ_325
#print axioms example_exists_unitInd_univ_235


end PaqBRC.SquareBatch10A
