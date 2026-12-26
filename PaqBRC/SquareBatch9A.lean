module

public import PaqBRC.SquareBatch8A

@[expose] public section

/-!
# 三平方支线第九批 A 路：215/216 开关与图册核心攻坚

纸稿：`note-215.md` §5（错误一元 dependency-removal、
正确一元全局化、unitless 片图册）、§6（周期出口）、
`note-216.md` §2（开关 scope check）、§3（二元小包）。
分支图第八批节剩余四核：`SwitchPeriodNoLineCore216`、
`WrongUnaryHard215`、`GraphUnitlessAtlas215`、
`AtlasCrossPeriodCore215`。门槛线不动；只新建本文件。

## 本批结果（无损失缩减 + 真证组件）

1. **错误一元第一步真证**（215 dependency-removal 前半）：
   硬序 `q < r` 时对岸 `X` 单位图存在（锚片三分 +
   错误一元 cap 排除 + 正确一元 cap 饱和图），图上两单位
   比较经 `foldMoment_eq_zero_of_unit_anchor` 迫使错误一元
   `Y` 片的 `C` 低位质量均匀（每 `C` 低位恰 `q`），且图
   `C` 顶放置两两不同（同顶比较给常数倍总质量非零）。
   镜像 `r < q`。于是 `WrongUnaryHard215` 缩到
   `WrongUnaryOrdinary215`（剩余：bin 普通化 + 鸽巢 +
   合并 `λ` 均匀，纸稿 dependency-removal 后半）。
2. **unitless 片权重不变性真证**：unitless 片分数配对
   `μ = unitInd + G t` 且 `unitInd = 0`，故 `μ` 与 `B` 顶
   无关（镜像与 `C` 顶无关）。正确一元片已由 6A 给图册
   片，故 `GraphUnitlessAtlas215` 的结论析取可去（等价于
   纯图册结论版），且缩到 `GraphAtlasHard215`：每片只需
   处理错误一元（带均匀质量输入）/ 单位图 / unitless
   （带不变性输入）三型，正确一元支已关闭。
3. **交叉周期正规形真证**：交叉锚 ⇒ 对岸整顶周期
   （7A 加性本体 + 5A 加性⇒周期），故
   `AtlasCrossPeriodCore215` 的假设正规化为
   双周期 ∨（周期 + 对岸交叉锚）两型；周期 ⇒ 折叠权重
   顶位不变性、锚 + 周期 ⇒ 单位图，均真证。缩到
   `AtlasCrossPeriodHard215`（结论纯图册形）。
4. **开关周期支基数真证**（216 scope check）：开关上下文
   `p²qr ∣ N` 且 `Y` cap 迫使 `d ∈ {1, 2}`（`N = p²qrd`），
   `Y` 权重 `B` 顶不变、`Y` unitless。结论合并周期
   与开关矩非零矛盾（8A），故缩到
   `SwitchPeriodFalse216`（剩余：二元 active 折叠 +
   216 §3 小包 / cap `n = BC` 排除开关）。

含 2 真调用例（含 `p = 2`）：`example_massLowR_univ_235`、
`example_periodQ_univ_325`。
-/

namespace PaqBRC.SquareBatch9A

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch3A PaqBRC.SquareBatch4B PaqBRC.SquareBatch5A
  PaqBRC.SquareBatch6A PaqBRC.SquareBatch7A PaqBRC.SquareBatch8A

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 素数根有理系数均匀 + 顶位频率折叠矩 -/

/-- **素数根均匀性**：有理系数 `m c`（`c < r`，`r` 素数）
满足 `∑ m c · ζ_r^{w c} = 0`、`r ∤ w`，则所有 `m c` 相等。
经 `ζ_r^w` 的极小多项式 `Φ_r = 1 + X + ⋯ + X^{r-1}`。 -/
theorem eq_const_of_sum_zeta_eq_zero {r : ℕ} [NeZero r] (hr : r.Prime)
    {m : ℕ → ℚ} {w : ℕ} (hw : ¬ r ∣ w)
    (hz : ∑ c ∈ range r, (m c : ℂ) *
      (ZMod.stdAddChar (1 : ZMod r)) ^ (w * c) = 0)
    {c : ℕ} (hc : c < r) : m c = m 0 := by
  classical
  haveI : NeZero r := ⟨hr.ne_zero⟩
  set ζ : ℂ := (ZMod.stdAddChar (1 : ZMod r)) ^ w with hζdef
  have hζ : IsPrimitiveRoot ζ r :=
    (CoarseChar.prim r).pow_of_coprime w
      (hr.coprime_iff_not_dvd.mpr hw).symm
  -- 多项式 P = ∑ m c X^c，ζ 为根
  set P : Polynomial ℚ := ∑ c ∈ range r, Polynomial.monomial c (m c)
    with hPdef
  have hev : Polynomial.aeval ζ P = 0 := by
    rw [hPdef, map_sum]
    rw [← hz]
    apply sum_congr rfl
    intro c _
    rw [Polynomial.aeval_monomial, hζdef, ← pow_mul, mul_comm w c]
    rw [show (algebraMap ℚ ℂ) (m c) = ((m c : ℚ) : ℂ) from rfl,
      mul_comm]
  have hdvd : minpoly ℚ ζ ∣ P := minpoly.dvd ℚ ζ hev
  rw [← hζ.minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat hr.pos)] at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  have hdegP : P.natDegree < r := by
    refine lt_of_le_of_lt ?_ (Nat.sub_lt hr.pos one_pos)
    rw [hPdef]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro c hc'
    rw [mem_range] at hc'
    exact (Polynomial.natDegree_monomial_le (m c)).trans
      (Nat.le_pred_of_lt hc')
  have hdegΦ : (Polynomial.cyclotomic r ℚ).natDegree = r - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hr]
  -- Q 为常数：deg P < r，deg Φ = r-1
  have hQdeg : Q.natDegree ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hPne : P ≠ 0 := by
      intro hP0
      rw [hP0] at hQ
      simp at hQ
      rcases hQ with h | h
      · exact Polynomial.cyclotomic_ne_zero r ℚ h
      · rw [h] at hcon
        simp at hcon
    have hdeg : P.natDegree =
        (Polynomial.cyclotomic r ℚ).natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul
        (Polynomial.cyclotomic_ne_zero r ℚ)
        (fun h => by apply hPne; rw [hQ, h]; simp)]
    omega
  obtain ⟨a, ha⟩ : ∃ a, Q = Polynomial.C a :=
    ⟨Q.coeff 0, Polynomial.eq_C_of_natDegree_le_zero hQdeg⟩
  -- 系数比较：P = a • Φ_r，Φ_r 系数全 1（c < r）
  have hcoeff : ∀ c < r, P.coeff c = a := by
    intro c hc'
    haveI : Fact r.Prime := ⟨hr⟩
    rw [hQ, ha, Polynomial.coeff_mul_C,
      Polynomial.cyclotomic_prime ℚ r, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single c]
    · simp
    · intro i _ hi
      simp [Polynomial.coeff_X_pow, Ne.symm hi]
    · intro hcon
      exact absurd (mem_range.mpr hc') hcon
  have hPc : ∀ c < r, P.coeff c = m c := by
    intro c hc'
    rw [hPdef, Polynomial.finsetSum_coeff, Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'ne
      simp [Polynomial.coeff_monomial, hc'ne]
    · intro hcon
      exact absurd (mem_range.mpr hc') hcon
  rw [← hPc c hc, hcoeff c hc, ← hcoeff 0 hr.pos, hPc 0 hr.pos]

/-- `C` 低位质量：片 `s` 上 `lowR = c` 的折叠权重总和。 -/
def massLowR (S : Finset (Sq p q r)) (s c : ℕ) : ℚ :=
  ∑ b ∈ range q, ∑ j ∈ range q, ∑ t ∈ range r,
    foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2)))

/-- `B` 低位质量：片 `s` 上 `lowQ = b` 的折叠权重总和。 -/
def massLowQ (S : Finset (Sq p q r)) (s b : ℕ) : ℚ :=
  ∑ j ∈ range q, ∑ c ∈ range r, ∑ t ∈ range r,
    foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2)))

theorem sum_massLowR (S : Finset (Sq p q r)) (s : ℕ) :
    ∑ c ∈ range r, massLowR S s c =
      ∑ h : Haddr q r, foldWeight S s h := by
  calc ∑ c ∈ range r, massLowR S s c
      = ∑ c ∈ range r, ∑ b ∈ range q, ∑ j ∈ range q, ∑ t ∈ range r,
          foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) := rfl
    _ = ∑ b ∈ range q, ∑ c ∈ range r, ∑ j ∈ range q, ∑ t ∈ range r,
          foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) := Finset.sum_comm
    _ = ∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r, ∑ t ∈ range r,
          foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) :=
        sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ h : Haddr q r, foldWeight S s h :=
        (sum_haddr_bins _).symm

theorem sum_massLowQ (S : Finset (Sq p q r)) (s : ℕ) :
    ∑ b ∈ range q, massLowQ S s b =
      ∑ h : Haddr q r, foldWeight S s h := by
  unfold massLowQ
  rw [sum_haddr_bins]

/-- 顶位频率折叠矩公式：频率
`k = (↑(q·jj), ↑(r·tt))` 时相位只依赖低位。 -/
theorem foldMoment_top_freq (S : Finset (Sq p q r)) (s jj tt : ℕ) :
    foldMoment S s (((q * jj : ℕ) : ZMod (q ^ 2)),
      ((r * tt : ℕ) : ZMod (r ^ 2))) =
      ∑ h : Haddr q r, (foldWeight S s h : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod q)) ^ (jj * (h.1.val % q)) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * (h.2.val % r))) := by
  unfold foldMoment charH
  apply sum_congr rfl
  intro h _
  rw [stdAddChar_top_mul, stdAddChar_top_mul]

/-- `B` 低一元片的顶位频率矩：`= ζ_q^{jj·b₀} · ∑_c M c ζ_r^{tt·c}`，
`M c = massLowR`。 -/
theorem foldMoment_top_freq_of_lowQ_unary (hq : 0 < q)
    {S : Finset (Sq p q r)} {s b₀ : ℕ} (hb₀ : b₀ < q)
    (hunary : SliceLowQUnary S s b₀) (jj tt : ℕ) :
    foldMoment S s (((q * jj : ℕ) : ZMod (q ^ 2)),
      ((r * tt : ℕ) : ZMod (r ^ 2))) =
      (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b₀) *
        ∑ c ∈ range r, (massLowR S s c : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c) := by
  classical
  have hterm : ∀ j < q, ∀ c < r, ∀ t < r,
      (foldWeight S s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod q)) ^
            (jj * ((((b₀ + q * j : ℕ) : ZMod (q ^ 2))).val % q)) *
          (ZMod.stdAddChar (1 : ZMod r)) ^
            (tt * ((((c + r * t : ℕ) : ZMod (r ^ 2))).val % r))) =
        (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b₀) *
          ((foldWeight S s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c)) := by
    intro j hj c hc t ht
    rw [val_mkCoord hb₀ hj, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hb₀, val_mkCoord hc ht,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    ring
  have hmass : ∀ c : ℕ, (massLowR S s c : ℂ) =
      ∑ j ∈ range q, ∑ t ∈ range r,
        (foldWeight S s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) := by
    intro c
    unfold massLowR
    simp only [Rat.cast_sum]
    exact Finset.sum_eq_single b₀
      (fun b hb hbne => by
        rw [mem_range] at hb
        apply sum_eq_zero
        intro j hj
        rw [mem_range] at hj
        apply sum_eq_zero
        intro t _
        rw [foldWeight_eq_zero_of_lowQ_ne hunary hb hj hbne]
        simp)
      (fun hcon => absurd (mem_range.mpr hb₀) hcon)
  calc foldMoment S s (((q * jj : ℕ) : ZMod (q ^ 2)),
        ((r * tt : ℕ) : ZMod (r ^ 2)))
      = ∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r, ∑ t ∈ range r,
          (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            ((ZMod.stdAddChar (1 : ZMod q)) ^
                (jj * ((((b + q * j : ℕ) : ZMod (q ^ 2))).val % q)) *
              (ZMod.stdAddChar (1 : ZMod r)) ^
                (tt * ((((c + r * t : ℕ) : ZMod (r ^ 2))).val % r))) := by
        rw [foldMoment_top_freq, sum_haddr_bins]
    _ = ∑ j ∈ range q, ∑ c ∈ range r, ∑ t ∈ range r,
          (foldWeight S s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            ((ZMod.stdAddChar (1 : ZMod q)) ^
                (jj * ((((b₀ + q * j : ℕ) : ZMod (q ^ 2))).val % q)) *
              (ZMod.stdAddChar (1 : ZMod r)) ^
                (tt * ((((c + r * t : ℕ) : ZMod (r ^ 2))).val % r))) :=
        Finset.sum_eq_single b₀
          (fun b hb hbne => by
            rw [mem_range] at hb
            apply sum_eq_zero
            intro j hj
            rw [mem_range] at hj
            apply sum_eq_zero
            intro c _
            apply sum_eq_zero
            intro t _
            rw [foldWeight_eq_zero_of_lowQ_ne hunary hb hj hbne]
            simp)
          (fun hcon => absurd (mem_range.mpr hb₀) hcon)
    _ = ∑ c ∈ range r, ∑ j ∈ range q, ∑ t ∈ range r,
          (foldWeight S s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            ((ZMod.stdAddChar (1 : ZMod q)) ^
                (jj * ((((b₀ + q * j : ℕ) : ZMod (q ^ 2))).val % q)) *
              (ZMod.stdAddChar (1 : ZMod r)) ^
                (tt * ((((c + r * t : ℕ) : ZMod (r ^ 2))).val % r))) :=
        Finset.sum_comm
    _ = (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b₀) *
          ∑ c ∈ range r, (massLowR S s c : ℂ) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro c hc
        rw [mem_range] at hc
        rw [hmass c]
        have hdist : (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b₀) *
            ((∑ j ∈ range q, ∑ t ∈ range r,
              (foldWeight S s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ)) *
              (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c)) =
            ∑ j ∈ range q, ∑ t ∈ range r,
              (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b₀) *
                ((foldWeight S s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                  ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
                  (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          apply sum_congr rfl
          intro j _
          rw [Finset.sum_mul, Finset.mul_sum]
        rw [hdist]
        apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        apply sum_congr rfl
        intro t ht
        rw [mem_range] at ht
        exact hterm j hj c hc t ht

/-- `C` 低一元片的顶位频率矩（镜像）：
`= ζ_r^{tt·c₀} · ∑_b M' b ζ_q^{jj·b}`，`M' b = massLowQ`。 -/
theorem foldMoment_top_freq_of_lowR_unary (hr : 0 < r)
    {S : Finset (Sq p q r)} {s c₀ : ℕ} (hc₀ : c₀ < r)
    (hunary : SliceLowRUnary S s c₀) (jj tt : ℕ) :
    foldMoment S s (((q * jj : ℕ) : ZMod (q ^ 2)),
      ((r * tt : ℕ) : ZMod (r ^ 2))) =
      (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c₀) *
        ∑ b ∈ range q, (massLowQ S s b : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b) := by
  classical
  have hterm : ∀ b < q, ∀ j < q, ∀ t < r,
      (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod q)) ^
            (jj * ((((b + q * j : ℕ) : ZMod (q ^ 2))).val % q)) *
          (ZMod.stdAddChar (1 : ZMod r)) ^
            (tt * ((((c₀ + r * t : ℕ) : ZMod (r ^ 2))).val % r))) =
        (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c₀) *
          ((foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b)) := by
    intro b hb j hj t ht
    rw [val_mkCoord hb hj, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hb, val_mkCoord hc₀ ht,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc₀]
    ring
  have hmass : ∀ b : ℕ, (massLowQ S s b : ℂ) =
      ∑ j ∈ range q, ∑ t ∈ range r,
        (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) := by
    intro b
    unfold massLowQ
    simp only [Rat.cast_sum]
    apply sum_congr rfl
    intro j _
    exact Finset.sum_eq_single c₀
      (fun c hc hcne => by
        rw [mem_range] at hc
        apply sum_eq_zero
        intro t ht
        rw [mem_range] at ht
        rw [foldWeight_eq_zero_of_lowR_ne hunary hc ht hcne]
        simp)
      (fun hcon => absurd (mem_range.mpr hc₀) hcon)
  calc foldMoment S s (((q * jj : ℕ) : ZMod (q ^ 2)),
        ((r * tt : ℕ) : ZMod (r ^ 2)))
      = ∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r, ∑ t ∈ range r,
          (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            ((ZMod.stdAddChar (1 : ZMod q)) ^
                (jj * ((((b + q * j : ℕ) : ZMod (q ^ 2))).val % q)) *
              (ZMod.stdAddChar (1 : ZMod r)) ^
                (tt * ((((c + r * t : ℕ) : ZMod (r ^ 2))).val % r))) := by
        rw [foldMoment_top_freq, sum_haddr_bins]
    _ = ∑ b ∈ range q, ∑ j ∈ range q, ∑ t ∈ range r,
          (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            ((ZMod.stdAddChar (1 : ZMod q)) ^
                (jj * ((((b + q * j : ℕ) : ZMod (q ^ 2))).val % q)) *
              (ZMod.stdAddChar (1 : ZMod r)) ^
                (tt * ((((c₀ + r * t : ℕ) : ZMod (r ^ 2))).val % r))) := by
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        exact Finset.sum_eq_single c₀
          (fun c hc hcne => by
            rw [mem_range] at hc
            apply sum_eq_zero
            intro t ht
            rw [mem_range] at ht
            rw [foldWeight_eq_zero_of_lowR_ne hunary hc ht hcne]
            simp)
          (fun hcon => absurd (mem_range.mpr hc₀) hcon)
    _ = (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c₀) *
          ∑ b ∈ range q, (massLowQ S s b : ℂ) *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro b hb
        rw [mem_range] at hb
        rw [hmass b]
        have hdist : (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c₀) *
            ((∑ j ∈ range q, ∑ t ∈ range r,
              (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) : ℂ)) *
              (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b)) =
            ∑ j ∈ range q, ∑ t ∈ range r,
              (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c₀) *
                ((foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
                  ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
                  (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          apply sum_congr rfl
          intro j _
          rw [Finset.sum_mul, Finset.mul_sum]
        rw [hdist]
        apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        apply sum_congr rfl
        intro t ht
        rw [mem_range] at ht
        exact hterm b hb j hj t ht

/-! ## 1. 215 §5 错误一元：均匀质量真证 + 缩减 -/

/-- 硬序 `q < r` 时 `X` 单位图存在（锚片三分：正确一元
cap 饱和图 / 错误一元 cap 排除 / 单位图）。 -/
theorem exists_unitGraphX_of_lt (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUx : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c))
    (hnRX : ¬ PureTopR X) (hcard : X.card = p ^ 2 * q * r)
    (hPY : PureTopP Y) (hncrossX : ¬ CrossAnchor X)
    (hncX : NoCrossAnchor X) (hlt : q < r) :
    ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q, ∃ t < r,
      foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  obtain ⟨x₀, hx₀, hlinex₀, -⟩ := hncX
  have hmass : ∑ h : Haddr q r, foldWeight X (lowP x₀) h =
      (q : ℚ) * r :=
    slice_mass_eq_of_card hp hs hPY hcard (lowP_lt hp.pos x₀)
  rcases unitSlice_trichotomyX hp hq hr hpq hpr hs hLUx hnRX
      hcard hPY hncrossX (lowP_lt hp.pos x₀) hx₀ rfl hlinex₀ with
    hunary | hwrong | hgraph
  · refine ⟨lowP x₀, lowP_lt hp.pos x₀, lowQ x₀,
      lowQ_lt hq.pos x₀, lowR x₀, lowR_lt hr.pos x₀, ?_⟩
    have hx₀w : foldWeight X (lowP x₀)
        (((lowQ x₀ + q * topQ x₀ : ℕ) : ZMod (q ^ 2)),
          ((lowR x₀ + r * topR x₀ : ℕ) : ZMod (r ^ 2))) = 1 := by
      have h := (foldWeight_eq_one_iff_line hp.pos hx₀).mpr hlinex₀
      have haddr : x₀.2 = (((lowQ x₀ + q * topQ x₀ : ℕ) :
          ZMod (q ^ 2)),
          ((lowR x₀ + r * topR x₀ : ℕ) : ZMod (r ^ 2))) :=
        Prod.ext (coordQ_eq_cast x₀) (coordR_eq_cast x₀)
      rwa [haddr] at h
    exact unitGraph_of_lowQ_unary hp.pos hq.pos hr.pos
      (lowP_lt hp.pos x₀) (lowQ_lt hq.pos x₀)
      (lowR_lt hr.pos x₀) (topQ_lt hq.pos x₀)
      (topR_lt hr.pos x₀) hnRX hunary hmass
      (hLUx _ (lowP_lt hp.pos x₀) _ (lowQ_lt hq.pos x₀) _
        (lowR_lt hr.pos x₀)) hx₀w
  · exact absurd hwrong
      (not_lowR_unary_of_mass hp.pos hq.pos hr.pos hnRX
        (lowR_lt hr.pos x₀) hmass hlt)
  · exact ⟨lowP x₀, lowP_lt hp.pos x₀, lowQ x₀,
      lowQ_lt hq.pos x₀, lowR x₀, lowR_lt hr.pos x₀, hgraph⟩

/-- 硬序 `r < q` 时 `Y` 单位图存在（镜像）。 -/
theorem exists_unitGraphY_of_lt (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUy : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c))
    (hnQY : ¬ PureTopQ Y) (hcard : X.card = p ^ 2 * q * r)
    (hPX : PureTopP X) (hncrossY : ¬ CrossAnchor Y)
    (hncY : NoCrossAnchor Y) (hlt : r < q) :
    ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r, ∃ j < q,
      foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  obtain ⟨y₀, hy₀, hliney₀, -⟩ := hncY
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  have hmass : ∑ h : Haddr q r, foldWeight Y (lowP y₀) h =
      (q : ℚ) * r :=
    slice_mass_eq_of_card hp hs.symm hPX hcardY (lowP_lt hp.pos y₀)
  rcases unitSlice_trichotomyY hp hq hr hpq hpr hs hLUy hnQY
      hcard hPX hncrossY (lowP_lt hp.pos y₀) hy₀ rfl hliney₀ with
    hunary | hwrong | hgraph
  · refine ⟨lowP y₀, lowP_lt hp.pos y₀, lowQ y₀,
      lowQ_lt hq.pos y₀, lowR y₀, lowR_lt hr.pos y₀, ?_⟩
    have hy₀w : foldWeight Y (lowP y₀)
        (((lowQ y₀ + q * topQ y₀ : ℕ) : ZMod (q ^ 2)),
          ((lowR y₀ + r * topR y₀ : ℕ) : ZMod (r ^ 2))) = 1 := by
      have h := (foldWeight_eq_one_iff_line hp.pos hy₀).mpr hliney₀
      have haddr : y₀.2 = (((lowQ y₀ + q * topQ y₀ : ℕ) :
          ZMod (q ^ 2)),
          ((lowR y₀ + r * topR y₀ : ℕ) : ZMod (r ^ 2))) :=
        Prod.ext (coordQ_eq_cast y₀) (coordR_eq_cast y₀)
      rwa [haddr] at h
    exact unitGraph_of_lowR_unary hp.pos hq.pos hr.pos
      (lowP_lt hp.pos y₀) (lowQ_lt hq.pos y₀)
      (lowR_lt hr.pos y₀) (topQ_lt hq.pos y₀)
      (topR_lt hr.pos y₀) hnQY hunary hmass
      (hLUy _ (lowP_lt hp.pos y₀) _ (lowQ_lt hq.pos y₀) _
        (lowR_lt hr.pos y₀)) hy₀w
  · exact absurd hwrong
      (not_lowQ_unary_of_mass hp.pos hq.pos hr.pos hnQY
        (lowQ_lt hq.pos y₀) hmass hlt)
  · exact ⟨lowP y₀, lowP_lt hp.pos y₀, lowQ y₀,
      lowQ_lt hq.pos y₀, lowR y₀, lowR_lt hr.pos y₀, hgraph⟩

/-- **错误一元均匀质量（`q < r`，215 dependency-removal
前半真证）**：`Y` 片 `B` 低一元且含单位 ⇒ 每 `C` 低位
质量恰 `q`。对岸 `X` 单位图两单位比较：图 `C` 顶放置
不同（同顶给常数倍总质量），顶位频率矩零 + 素数根
均匀性给 `C` 低位质量恒定，总质量 `qr` 定值。 -/
theorem wrongUnaryY_massLowR_uniform (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUx : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c))
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hnRX : ¬ PureTopR X) (hcard : X.card = p ^ 2 * q * r)
    (hncX : NoCrossAnchor X) (hncrossX : ¬ CrossAnchor X)
    (hlt : q < r) {s : ℕ} (hslt : s < p) {b₀ : ℕ}
    (hunary : SliceLowQUnary Y s b₀)
    (hunit : ∃ y ∈ Y, lowP y = s ∧
      ∀ i < p, shiftTopP y i ∈ Y) :
    ∀ c < r, massLowR Y s c = q := by
  classical
  obtain ⟨y, hy, hylow, -⟩ := hunit
  have hb₀ : b₀ = lowQ y := (hunary y hy hylow).symm
  subst hb₀
  obtain ⟨u, hu, b₁, hb₁, c₁, hc₁, hgraph⟩ :=
    exists_unitGraphX_of_lt hp hq hr hpq hpr hs hLUx hnRX hcard
      hPY hncrossX hncX hlt
  have hq2 : 1 < q := hq.one_lt
  obtain ⟨t₀, ht₀, hw₀⟩ := hgraph 0 hq.pos
  obtain ⟨t₁, ht₁, hw₁⟩ := hgraph 1 hq2
  obtain ⟨x₀, hx₀, hx₀low, hx₀addr, hline₀⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos hw₀
  obtain ⟨x₁, hx₁, hx₁low, hx₁addr, -⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos hw₁
  have hne2 : x₁.2 ≠ x₀.2 := by
    intro h
    have hval := congrArg (fun h : Haddr q r => h.1.val) h
    rw [hx₁addr, hx₀addr] at hval
    simp only [Prod.fst] at hval
    rw [val_mkCoord hb₁ hq2, val_mkCoord hb₁ hq.pos] at hval
    omega
  have hfold : foldMoment Y s (x₁.2 - x₀.2) = 0 :=
    foldMoment_eq_zero_of_unit_anchor hp hq hr hpq hpr hs hx₁
      (hx₁low.trans hx₀low.symm) hline₀ hne2 hslt
  set tt : ℕ := t₁ + r - t₀ with httdef
  have hdiff : x₁.2 - x₀.2 =
      (((q * 1 : ℕ) : ZMod (q ^ 2)), ((r * tt : ℕ) : ZMod (r ^ 2))) := by
    rw [hx₁addr, hx₀addr]
    apply Prod.ext
    · show ((b₁ + q * 1 : ℕ) : ZMod (q ^ 2)) -
          ((b₁ + q * 0 : ℕ) : ZMod (q ^ 2)) =
          ((q * 1 : ℕ) : ZMod (q ^ 2))
      push_cast
      ring
    · show ((c₁ + r * t₁ : ℕ) : ZMod (r ^ 2)) -
          ((c₁ + r * t₀ : ℕ) : ZMod (r ^ 2)) =
          ((r * tt : ℕ) : ZMod (r ^ 2))
      have h1 : tt + t₀ = t₁ + r := by omega
      have hcast : ((r * tt : ℕ) : ZMod (r ^ 2)) =
          ((r * t₁ : ℕ) : ZMod (r ^ 2)) -
            ((r * t₀ : ℕ) : ZMod (r ^ 2)) := by
        have h2 : r * tt + r * t₀ = r * t₁ + r * r := by
          calc r * tt + r * t₀ = r * (tt + t₀) := by ring
            _ = r * (t₁ + r) := by rw [h1]
            _ = r * t₁ + r * r := by ring
        have h3 : ((r * tt + r * t₀ : ℕ) : ZMod (r ^ 2)) =
            ((r * t₁ + r * r : ℕ) : ZMod (r ^ 2)) := by rw [h2]
        push_cast at h3
        have hrr : (r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) = 0 := by
          rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
        push_cast
        linear_combination h3 + hrr
      push_cast
      push_cast at hcast
      linear_combination -hcast
  rw [hdiff, foldMoment_top_freq_of_lowQ_unary hq.pos
    (lowQ_lt hq.pos y) hunary] at hfold
  have hsum0 : ∑ c ∈ range r, (massLowR Y s c : ℂ) *
      (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c) = 0 := by
    rcases mul_eq_zero.mp hfold with h | h
    · exact absurd h (pow_ne_zero _ (stdAddChar_ne_zero _))
    · exact h
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  have hmassY : ∑ h : Haddr q r, foldWeight Y s h = (q : ℚ) * r :=
    slice_mass_eq_of_card hp hs.symm hPX hcardY hslt
  have htne : t₁ ≠ t₀ := by
    intro hteq
    have htt : tt = r := by omega
    rw [htt] at hsum0
    have hone : ∀ c : ℕ,
        (ZMod.stdAddChar (1 : ZMod r)) ^ (r * c) = 1 := by
      intro c
      rw [pow_mul]
      have hprim := CoarseChar.prim r
      rw [hprim.pow_eq_one, one_pow]
    simp only [hone, mul_one] at hsum0
    have hsumQ : ∑ c ∈ range r, massLowR Y s c = (q : ℚ) * r := by
      rw [sum_massLowR, hmassY]
    have hcast : ((∑ c ∈ range r, massLowR Y s c : ℚ) : ℂ) = 0 := by
      rw [Rat.cast_sum]
      exact hsum0
    rw [hsumQ] at hcast
    have hqr0 : (((q : ℚ) * r : ℚ) : ℂ) ≠ 0 := by
      norm_cast
      exact mul_ne_zero (by exact_mod_cast hq.ne_zero)
        (by exact_mod_cast hr.ne_zero)
    exact hqr0 hcast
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
  have hconst : ∀ c < r, massLowR Y s c = massLowR Y s 0 :=
    fun c hc => eq_const_of_sum_zeta_eq_zero hr hndvd hsum0 hc
  have hsumQ : ∑ c ∈ range r, massLowR Y s c = (q : ℚ) * r := by
    rw [sum_massLowR, hmassY]
  have hval0 : massLowR Y s 0 = q := by
    have hsum' : ∑ c ∈ range r, massLowR Y s c =
        r * massLowR Y s 0 := by
      rw [Finset.sum_congr rfl (fun c hc =>
        hconst c (mem_range.mp hc)), Finset.sum_const, card_range,
        nsmul_eq_mul]
    rw [hsum'] at hsumQ
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
    field_simp at hsumQ
    linarith
  intro c hc
  rw [hconst c hc, hval0]

/-- **错误一元均匀质量（`r < q`，镜像）**：`X` 片
`C` 低一元且含单位 ⇒ 每 `B` 低位质量恰 `r`。 -/
theorem wrongUnaryX_massLowQ_uniform (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUy : ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c))
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hnQY : ¬ PureTopQ Y) (hcard : X.card = p ^ 2 * q * r)
    (hncY : NoCrossAnchor Y) (hncrossY : ¬ CrossAnchor Y)
    (hlt : r < q) {u : ℕ} (hu : u < p) {c₀ : ℕ}
    (hunary : SliceLowRUnary X u c₀)
    (hunit : ∃ x ∈ X, lowP x = u ∧
      ∀ i < p, shiftTopP x i ∈ X) :
    ∀ b < q, massLowQ X u b = r := by
  classical
  obtain ⟨x, hx, hxlow, -⟩ := hunit
  have hc₀ : c₀ = lowR x := (hunary x hx hxlow).symm
  subst hc₀
  obtain ⟨s, hslt, b₁, hb₁, c₁, hc₁, hgraph⟩ :=
    exists_unitGraphY_of_lt hp hq hr hpq hpr hs hLUy hnQY hcard
      hPX hncrossY hncY hlt
  have hr2 : 1 < r := hr.one_lt
  obtain ⟨j₀, hj₀, hw₀⟩ := hgraph 0 hr.pos
  obtain ⟨j₁, hj₁, hw₁⟩ := hgraph 1 hr2
  obtain ⟨y₀, hy₀, hy₀low, hy₀addr, hline₀⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos hw₀
  obtain ⟨y₁, hy₁, hy₁low, hy₁addr, -⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos hw₁
  have hne2 : y₁.2 ≠ y₀.2 := by
    intro h
    have hval := congrArg (fun h : Haddr q r => h.2.val) h
    rw [hy₁addr, hy₀addr] at hval
    simp only [Prod.snd] at hval
    rw [val_mkCoord hc₁ hr2, val_mkCoord hc₁ hr.pos] at hval
    omega
  have hfold : foldMoment X u (y₁.2 - y₀.2) = 0 :=
    foldMoment_eq_zero_of_unit_anchor hp hq hr hpq hpr hs.symm hy₁
      (hy₁low.trans hy₀low.symm) hline₀ hne2 hu
  set jj : ℕ := j₁ + q - j₀ with hjjdef
  have hdiff : y₁.2 - y₀.2 =
      (((q * jj : ℕ) : ZMod (q ^ 2)), ((r * 1 : ℕ) : ZMod (r ^ 2))) := by
    rw [hy₁addr, hy₀addr]
    apply Prod.ext
    · show ((b₁ + q * j₁ : ℕ) : ZMod (q ^ 2)) -
          ((b₁ + q * j₀ : ℕ) : ZMod (q ^ 2)) =
          ((q * jj : ℕ) : ZMod (q ^ 2))
      have h1 : jj + j₀ = j₁ + q := by omega
      have hcast : ((q * jj : ℕ) : ZMod (q ^ 2)) =
          ((q * j₁ : ℕ) : ZMod (q ^ 2)) -
            ((q * j₀ : ℕ) : ZMod (q ^ 2)) := by
        have h2 : q * jj + q * j₀ = q * j₁ + q * q := by
          calc q * jj + q * j₀ = q * (jj + j₀) := by ring
            _ = q * (j₁ + q) := by rw [h1]
            _ = q * j₁ + q * q := by ring
        have h3 : ((q * jj + q * j₀ : ℕ) : ZMod (q ^ 2)) =
            ((q * j₁ + q * q : ℕ) : ZMod (q ^ 2)) := by rw [h2]
        push_cast at h3
        have hqq : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 := by
          rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
        push_cast
        linear_combination h3 + hqq
      push_cast
      push_cast at hcast
      linear_combination -hcast
    · show ((c₁ + r * 1 : ℕ) : ZMod (r ^ 2)) -
          ((c₁ + r * 0 : ℕ) : ZMod (r ^ 2)) =
          ((r * 1 : ℕ) : ZMod (r ^ 2))
      push_cast
      ring
  rw [hdiff, foldMoment_top_freq_of_lowR_unary hr.pos
    (lowR_lt hr.pos x) hunary] at hfold
  have hsum0 : ∑ b ∈ range q, (massLowQ X u b : ℂ) *
      (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b) = 0 := by
    rcases mul_eq_zero.mp hfold with h | h
    · exact absurd h (pow_ne_zero _ (stdAddChar_ne_zero _))
    · exact h
  have hmassX : ∑ h : Haddr q r, foldWeight X u h = (q : ℚ) * r :=
    slice_mass_eq_of_card hp hs hPY hcard hu
  have hjne : j₁ ≠ j₀ := by
    intro hjeq
    have hjj : jj = q := by omega
    rw [hjj] at hsum0
    have hone : ∀ b : ℕ,
        (ZMod.stdAddChar (1 : ZMod q)) ^ (q * b) = 1 := by
      intro b
      rw [pow_mul]
      have hprim := CoarseChar.prim q
      rw [hprim.pow_eq_one, one_pow]
    simp only [hone, mul_one] at hsum0
    have hsumQ : ∑ b ∈ range q, massLowQ X u b = (q : ℚ) * r := by
      rw [sum_massLowQ, hmassX]
    have hcast : ((∑ b ∈ range q, massLowQ X u b : ℚ) : ℂ) = 0 := by
      rw [Rat.cast_sum]
      exact hsum0
    rw [hsumQ] at hcast
    have hqr0 : (((q : ℚ) * r : ℚ) : ℂ) ≠ 0 := by
      norm_cast
      exact mul_ne_zero (by exact_mod_cast hq.ne_zero)
        (by exact_mod_cast hr.ne_zero)
    exact hqr0 hcast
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
  have hconst : ∀ b < q, massLowQ X u b = massLowQ X u 0 :=
    fun b hb => eq_const_of_sum_zeta_eq_zero hq hndvd hsum0 hb
  have hsumQ : ∑ b ∈ range q, massLowQ X u b = (q : ℚ) * r := by
    rw [sum_massLowQ, hmassX]
  have hval0 : massLowQ X u 0 = r := by
    have hsum' : ∑ b ∈ range q, massLowQ X u b =
        q * massLowQ X u 0 := by
      rw [Finset.sum_congr rfl (fun b hb =>
        hconst b (mem_range.mp hb)), Finset.sum_const, card_range,
        nsmul_eq_mul]
    rw [hsum'] at hsumQ
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    field_simp at hsumQ
    linarith
  intro b hb
  rw [hconst b hb, hval0]

/-- **最小卡点（215 dependency-removal 后半，未证）**：
错误一元片 + 均匀低位质量（本批已真证为输入）⇒ 该片
无单位。剩余纸稿步：每低位 bin 普通化（平面方向一致 +
分数质量 `(C/A)ℤ` 排除）、鸽巢同顶比较、合并 `λ`
顶位均匀与单位合成排除。 -/
def WrongUnaryOrdinary215 : Prop :=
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
        (∀ c < r, massLowR Y s c = q) →
        ∀ y ∈ Y, lowP y = s → ¬ ∀ i < p, shiftTopP y i ∈ Y) ∧
      (r < q → ∀ u < p, ∀ c₀ : ℕ, SliceLowRUnary X u c₀ →
        (∀ b < q, massLowQ X u b = r) →
        ∀ x ∈ X, lowP x = u → ¬ ∀ i < p, shiftTopP x i ∈ X)

/-- **缩减蕴含（215 错误一元）**：
`WrongUnaryOrdinary215 ⇒ WrongUnaryHard215`，
均匀质量输入由本批本体真证供给。 -/
theorem wrongUnaryHard215_of_ordinary
    (hcore : WrongUnaryOrdinary215) : WrongUnaryHard215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
  obtain ⟨h1, h2⟩ := hcore hp hq hr hpq hpr hqr hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
  constructor
  · intro hlt s hslt b₀ hunary y hy hylow hline
    exact h1 hlt s hslt b₀ hunary
      (wrongUnaryY_massLowR_uniform hp hq hr hpq hpr hqr hs hLUx
        hPX hPY hnRX hcard hncX hncrossX hlt hslt hunary
        ⟨y, hy, hylow, hline⟩) y hy hylow hline
  · intro hlt u hu c₀ hunary x hx hxlow hline
    exact h2 hlt u hu c₀ hunary
      (wrongUnaryX_massLowQ_uniform hp hq hr hpq hpr hqr hs hLUy
        hPX hPY hnQY hcard hncY hncrossY hlt hu hunary
        ⟨x, hx, hxlow, hline⟩) x hx hxlow hline

/-! ## 2. 215 §5–§6 图册：unitless 不变性 + 缩减 -/

/-- **unitless 片权重不变性（`X` 侧）**：分数配对
`μ = unitInd + G t` 且无单位 ⇒ `μ` 与 `B` 顶无关。 -/
theorem foldWeight_unitlessX_invariant (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} {u : ℕ} (hu : u < p)
    (hLU : ∀ b < q, ∀ c < r, LineUnionPQ (cube S u b c))
    (hunitless : ∀ h : Haddr q r, foldWeight S u h ≠ 1)
    {b c j j' t : ℕ} (hb : b < q) (hc : c < r) (hj : j < q)
    (hj' : j' < q) (ht : t < r) :
    foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) =
    foldWeight S u (((b + q * j' : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
  obtain ⟨G, hG⟩ := exists_fracPQ hp hq hr hu hb hc (hLU b hb c hc)
  have h1 : unitInd S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
    unfold unitInd
    rw [if_neg (hunitless _)]
  have h2 : unitInd S u (((b + q * j' : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
    unfold unitInd
    rw [if_neg (hunitless _)]
  rw [hG j hj t ht, hG j' hj' t ht, h1, h2]

/-- **unitless 片权重不变性（`Y` 侧，镜像）**：
`μ` 与 `C` 顶无关。 -/
theorem foldWeight_unitlessY_invariant (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} {s : ℕ} (hs : s < p)
    (hLU : ∀ b < q, ∀ c < r, LineUnionPR (cube S s b c))
    (hunitless : ∀ h : Haddr q r, foldWeight S s h ≠ 1)
    {b c j t t' : ℕ} (hb : b < q) (hc : c < r) (hj : j < q)
    (ht : t < r) (ht' : t' < r) :
    foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) =
    foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t' : ℕ) : ZMod (r ^ 2))) := by
  obtain ⟨F, hF⟩ := exists_fracPR hp hq hr hs hb hc (hLU b hb c hc)
  have h1 : unitInd S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
    unfold unitInd
    rw [if_neg (hunitless _)]
  have h2 : unitInd S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t' : ℕ) : ZMod (r ^ 2))) = 0 := by
    unfold unitInd
    rw [if_neg (hunitless _)]
  rw [hF j hj t ht, hF j hj t' ht', h1, h2]

/-- **最小卡点（215 §5 全局化 + §6 unitless 图册，
未证）**：与 `GraphUnitlessAtlas215` 同上下文，但每片
只需处理三型——错误一元（带均匀质量输入，本批已证）、
单位图、unitless（带不变性输入，本批已证）——结论
纯图册形。正确一元支已由三分 + 6A 图册本体关闭。
剩余纸稿步：rank-one 配对全局化（§5 后半）与对岸比较
迫使 `A` 顶标签全覆盖（§6）。 -/
def GraphAtlasHard215 : Prop :=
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
            (r < q → ∀ b < q, massLowQ X u b = r)) ∨
          (∃ b₀ < q, ∃ c₀ < r, ∀ j < q, ∃ t < r,
            foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
              ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) ∨
          ((∀ h : Haddr q r, foldWeight X u h ≠ 1) ∧
            ∀ b < q, ∀ c < r, ∀ j < q, ∀ j' < q, ∀ t < r,
              foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) =
              foldWeight X u (((b + q * j' : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))))) →
        AtlasSliceX X u) ∧
      (∀ s < p,
        ((∃ b₀ < q, SliceLowQUnary Y s b₀ ∧
            (q < r → ∀ c < r, massLowR Y s c = q)) ∨
          (∃ b₀ < q, ∃ c₀ < r, ∀ t < r, ∃ j < q,
            foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
              ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) ∨
          ((∀ h : Haddr q r, foldWeight Y s h ≠ 1) ∧
            ∀ b < q, ∀ c < r, ∀ j < q, ∀ t < r, ∀ t' < r,
              foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) =
              foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t' : ℕ) : ZMod (r ^ 2))))) →
        AtlasSliceY Y s)

/-- **缩减蕴含（215 图册全局化/unitless）**：
`GraphAtlasHard215 ⇒ GraphUnitlessAtlas215`。
每片三分：正确一元经 6A 图册本体，错误一元带本批
均匀质量，单位图/unitless 带本批不变性。 -/
theorem graphUnitlessAtlas215_of_hard
    (hcore : GraphAtlasHard215) : GraphUnitlessAtlas215 := by
  classical
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
    hgraphX hgraphY
  obtain ⟨hGX, hGY⟩ := hcore hp hq hr hpq hpr hqr hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
    hgraphX hgraphY
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  constructor
  · intro u hu hcase
    refine Or.inr ?_
    rcases hcase with hgraph | hunitless
    · obtain ⟨b₀, hb₀, c₀, hc₀, hgraph'⟩ := hgraph
      obtain ⟨t₀, ht₀, hw₀⟩ := hgraph' 0 hq.pos
      obtain ⟨x₀, hx₀, hx₀low, -, hline₀⟩ :=
        exists_mem_of_foldWeight_eq_one hp.pos hw₀
      rcases unitSlice_trichotomyX hp hq hr hpq hpr hs hLUx hnRX
          hcard hPY hncrossX hu hx₀ hx₀low hline₀ with
        hunary | hwrong | -
      · exact atlasSliceX_of_lowQ_unary hp.pos hq.pos hr.pos hnRX
          hu (lowQ_lt hq.pos x₀) hunary
          (slice_mass_eq_of_card hp hs hPY hcard hu)
      · refine hGX u hu (Or.inl ⟨lowR x₀, lowR_lt hr.pos x₀,
          hwrong, fun hlt => ?_⟩)
        exact wrongUnaryX_massLowQ_uniform hp hq hr hpq hpr hqr hs
          hLUy hPX hPY hnQY hcard hncY hncrossY hlt hu hwrong
          ⟨x₀, hx₀, hx₀low, hline₀⟩
      · exact hGX u hu (Or.inr (Or.inl ⟨b₀, hb₀, c₀, hc₀, hgraph'⟩))
    · refine hGX u hu (Or.inr (Or.inr ⟨hunitless, fun b hb c hc
        j hj j' hj' t ht => ?_⟩))
      exact foldWeight_unitlessX_invariant hp.pos hq.pos hr.pos hu
        (fun b hb c hc => hLUx u hu b hb c hc) hunitless hb hc hj
        hj' ht
  · intro s hslt hcase
    refine Or.inr ?_
    rcases hcase with hgraph | hunitless
    · obtain ⟨b₀, hb₀, c₀, hc₀, hgraph'⟩ := hgraph
      obtain ⟨j₀, hj₀, hw₀⟩ := hgraph' 0 hr.pos
      obtain ⟨y₀, hy₀, hy₀low, -, hline₀⟩ :=
        exists_mem_of_foldWeight_eq_one hp.pos hw₀
      rcases unitSlice_trichotomyY hp hq hr hpq hpr hs hLUy hnQY
          hcard hPX hncrossY hslt hy₀ hy₀low hline₀ with
        hunary | hwrong | -
      · exact atlasSliceY_of_lowR_unary hp.pos hq.pos hr.pos hnQY
          hslt (lowR_lt hr.pos y₀) hunary
          (slice_mass_eq_of_card hp hs.symm hPX hcardY hslt)
      · refine hGY s hslt (Or.inl ⟨lowQ y₀, lowQ_lt hq.pos y₀,
          hwrong, fun hlt => ?_⟩)
        exact wrongUnaryY_massLowR_uniform hp hq hr hpq hpr hqr hs
          hLUx hPX hPY hnRX hcard hncX hncrossX hlt hslt hwrong
          ⟨y₀, hy₀, hy₀low, hline₀⟩
      · exact hGY s hslt (Or.inr (Or.inl ⟨b₀, hb₀, c₀, hc₀, hgraph'⟩))
    · refine hGY s hslt (Or.inr (Or.inr ⟨hunitless, fun b hb c hc
        j hj t ht t' ht' => ?_⟩))
      exact foldWeight_unitlessY_invariant hp.pos hq.pos hr.pos hslt
        (fun b hb c hc => hLUy s hslt b hb c hc) hunitless hb hc hj
        ht ht'

/-! ## 3. 215 §6 交叉周期：正规形 + 周期不变性/单位图 -/

/-- **周期 ⇒ 折叠权重顶位不变性（`Q` 周期）**。 -/
theorem foldWeight_periodQ_invariant (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} (hper : PeriodQ S)
    {u b c j j' t : ℕ} (hu : u < p) (hb : b < q) (hc : c < r)
    (hj : j < q) (hj' : j' < q) (ht : t < r) :
    foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) =
    foldWeight S u (((b + q * j' : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
  classical
  unfold foldWeight
  congr 1
  rw [foldCount_eq_card_filter_mkTop hp hq hr hu hb hc hj ht,
    foldCount_eq_card_filter_mkTop hp hq hr hu hb hc hj' ht]
  apply congrArg (fun n : ℕ => (n : ℚ))
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hi, hmem⟩
    refine ⟨hi, ?_⟩
    have h := hper _ hmem j' hj'
    rwa [shiftTopQ_mkTop' hb hj hj'] at h
  · rintro ⟨hi, hmem⟩
    refine ⟨hi, ?_⟩
    have h := hper _ hmem j hj
    rwa [shiftTopQ_mkTop' hb hj' hj] at h

/-- **周期 ⇒ 折叠权重顶位不变性（`R` 周期，镜像）**。 -/
theorem foldWeight_periodR_invariant (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} (hper : PeriodR S)
    {u b c j t t' : ℕ} (hu : u < p) (hb : b < q) (hc : c < r)
    (hj : j < q) (ht : t < r) (ht' : t' < r) :
    foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) =
    foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t' : ℕ) : ZMod (r ^ 2))) := by
  classical
  unfold foldWeight
  congr 1
  rw [foldCount_eq_card_filter_mkTop hp hq hr hu hb hc hj ht,
    foldCount_eq_card_filter_mkTop hp hq hr hu hb hc hj ht']
  apply congrArg (fun n : ℕ => (n : ℚ))
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hi, hmem⟩
    refine ⟨hi, ?_⟩
    have h := hper _ hmem t' ht'
    rwa [shiftTopR_mkTop' hc ht ht'] at h
  · rintro ⟨hi, hmem⟩
    refine ⟨hi, ?_⟩
    have h := hper _ hmem t ht
    rwa [shiftTopR_mkTop' hc ht' ht] at h

/-- **锚 + `Q` 周期 ⇒ 单位图（`X` 侧）**。 -/
theorem exists_unitGraphX_of_periodQ (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} (hnc : NoCrossAnchor S)
    (hper : PeriodQ S) :
    ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q, ∃ t < r,
      foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  obtain ⟨x₀, hx₀, hline₀, -⟩ := hnc
  refine ⟨lowP x₀, lowP_lt hp x₀, lowQ x₀, lowQ_lt hq x₀,
    lowR x₀, lowR_lt hr x₀, fun j hj =>
    ⟨topR x₀, topR_lt hr x₀, ?_⟩⟩
  have hz : shiftTopQ x₀ j ∈ S := hper x₀ hx₀ j hj
  have hline : ∀ i < p, shiftTopP (shiftTopQ x₀ j) i ∈ S := by
    intro i hi
    have heq : shiftTopP (shiftTopQ x₀ j) i =
        shiftTopQ (shiftTopP x₀ i) j := rfl
    rw [heq]
    exact hper _ (hline₀ i hi) j hj
  have h := (foldWeight_eq_one_iff_line hp hz).mpr hline
  have haddr : (shiftTopQ x₀ j).2 =
      (((lowQ x₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((lowR x₀ + r * topR x₀ : ℕ) : ZMod (r ^ 2))) :=
    Prod.ext rfl (coordR_eq_cast x₀)
  rwa [haddr] at h

/-- **锚 + `R` 周期 ⇒ 单位图（`Y` 侧，镜像）**。 -/
theorem exists_unitGraphY_of_periodR (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} (hnc : NoCrossAnchor S)
    (hper : PeriodR S) :
    ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r, ∃ j < q,
      foldWeight S s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  obtain ⟨y₀, hy₀, hline₀, -⟩ := hnc
  refine ⟨lowP y₀, lowP_lt hp y₀, lowQ y₀, lowQ_lt hq y₀,
    lowR y₀, lowR_lt hr y₀, fun t ht =>
    ⟨topQ y₀, topQ_lt hq y₀, ?_⟩⟩
  have hz : shiftTopR y₀ t ∈ S := hper y₀ hy₀ t ht
  have hline : ∀ i < p, shiftTopP (shiftTopR y₀ t) i ∈ S := by
    intro i hi
    have heq : shiftTopP (shiftTopR y₀ t) i =
        shiftTopR (shiftTopP y₀ i) t := rfl
    rw [heq]
    exact hper _ (hline₀ i hi) t ht
  have h := (foldWeight_eq_one_iff_line hp hz).mpr hline
  have haddr : (shiftTopR y₀ t).2 =
      (((lowQ y₀ + q * topQ y₀ : ℕ) : ZMod (q ^ 2)),
        ((lowR y₀ + r * t : ℕ) : ZMod (r ^ 2))) :=
    Prod.ext (coordQ_eq_cast y₀) rfl
  rwa [haddr] at h

/-- **最小卡点（215 §6 交叉周期后半，未证）**：与
`AtlasCrossPeriodCore215` 同上下文，假设正规化为
双周期 ∨（`Q` 周期 + 对岸交叉锚）∨（`R` 周期 +
对岸交叉锚），且每岸或有单位图或有交叉锚（本批已证
为输入），结论纯图册形。剩余纸稿步：§6 周期出口的
图册形导出（canonical 补集 / 二元小包）。 -/
def AtlasCrossPeriodHard215 : Prop :=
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
      (∀ u < p, AtlasSliceX X u) ∧ (∀ s < p, AtlasSliceY Y s)

/-- **缩减蕴含（215 交叉周期）**：
`AtlasCrossPeriodHard215 ⇒ AtlasCrossPeriodCore215`。
交叉锚 ⇒ 对岸周期（7A 加性本体 + 5A 加性⇒周期）给
正规形；锚 + 周期给单位图输入。 -/
theorem atlasCrossPeriodCore215_of_hard
    (hcore : AtlasCrossPeriodHard215) :
    AtlasCrossPeriodCore215 := by
  classical
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hper hcross
  obtain ⟨haddY, haddX⟩ := unitAdditiveSupply215_proved hp hq hr
    hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY hnRX hnQY
  have hperQ_of_crossY : CrossAnchor Y → PeriodQ X :=
    fun h => periodQ_of_unitBinAdditive hp hq hr hLUx hnRX
      (haddX h)
  have hperR_of_crossX : CrossAnchor X → PeriodR Y :=
    fun h => periodR_of_unitBinAdditive hp hq hr hLUy hnQY
      (haddY h)
  have hnormal : (PeriodQ X ∧ PeriodR Y) ∨
      (PeriodQ X ∧ CrossAnchor Y) ∨ (PeriodR Y ∧ CrossAnchor X) := by
    rcases hper with hperQ | hperR
    · rcases hcross with hcrossX | hcrossY
      · exact Or.inl ⟨hperQ, hperR_of_crossX hcrossX⟩
      · exact Or.inr (Or.inl ⟨hperQ, hcrossY⟩)
    · rcases hcross with hcrossX | hcrossY
      · exact Or.inr (Or.inr ⟨hperR, hcrossX⟩)
      · exact Or.inl ⟨hperQ_of_crossY hcrossY, hperR⟩
  have hgraphX : (∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q, ∃ t < r,
        foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) ∨
      CrossAnchor X := by
    rcases hnormal with ⟨hperQ, -⟩ | ⟨hperQ, -⟩ | ⟨-, hcrossX⟩
    · exact Or.inl (exists_unitGraphX_of_periodQ hp.pos hq.pos
        hr.pos hncX hperQ)
    · exact Or.inl (exists_unitGraphX_of_periodQ hp.pos hq.pos
        hr.pos hncX hperQ)
    · exact Or.inr hcrossX
  have hgraphY : (∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r, ∃ j < q,
        foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) ∨
      CrossAnchor Y := by
    rcases hnormal with ⟨-, hperR⟩ | ⟨-, hcrossY⟩ | ⟨hperR, -⟩
    · exact Or.inl (exists_unitGraphY_of_periodR hp.pos hq.pos
        hr.pos hncY hperR)
    · exact Or.inr hcrossY
    · exact Or.inl (exists_unitGraphY_of_periodR hp.pos hq.pos
        hr.pos hncY hperR)
  obtain ⟨hatlasX, hatlasY⟩ := hcore hp hq hr hpq hpr hqr hs
    hLUx hLUy hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hnormal
    hgraphX hgraphY
  exact ⟨fun u hu => Or.inr (hatlasX u hu),
    fun s hslt => Or.inr (hatlasY s hslt)⟩

/-! ## 4. 216 §2 开关周期支：基数 `d ∈ {1,2}` + 缩减 -/

/-- **开关上下文基数**（216 scope check）：`N = p²qrd`、
`1 ≤ d ≤ 2`（`q = 2` 时 `Y` cap 迫使），两岸每片
质量 `qrd`。 -/
theorem switch_card_eq (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hq2 : q = 2) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hRX : PureTopR X) (hQY : PureTopQ Y)
    (hnRY : ¬ PureTopR Y) :
    ∃ d : ℕ, X.card = p ^ 2 * q * r * d ∧ 1 ≤ d ∧ d ≤ 2 ∧
      (∀ u < p, ∑ h : Haddr q r, foldWeight X u h = q * r * d) ∧
      (∀ s < p, ∑ h : Haddr q r, foldWeight Y s h = q * r * d) := by
  classical
  have hdvd : p ^ 2 * q * r ∣ X.card := by
    have h1 : p ^ 2 ∣ X.card :=
      sq_dvd_card_of_common_pureTopP hp hq hr hpq hpr hs hPX hPY
    have h2 : q ∣ X.card := by
      have h := dvd_card_of_pureTopQ hq hs.symm hQY
      rwa [← hs.card_eq] at h
    have h3 : r ∣ X.card := dvd_card_of_pureTopR hr hs hRX
    have hcop1 : Nat.Coprime (p ^ 2) q :=
      ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
    have h12 := hcop1.mul_dvd_of_dvd_of_dvd h1 h2
    have hcop2 : Nat.Coprime (p ^ 2 * q) r :=
      Nat.Coprime.mul_left
        (((Nat.coprime_primes hp hr).mpr hpr).pow_left 2)
        ((Nat.coprime_primes hq hr).mpr hqr)
    exact hcop2.mul_dvd_of_dvd_of_dvd h12 h3
  obtain ⟨d, hd⟩ := hdvd
  have hXne : X.Nonempty := by
    obtain ⟨x, hx, -⟩ := hPX
    exact ⟨x, hx⟩
  have hd1 : 1 ≤ d := by
    by_contra h
    push Not at h
    interval_cases d
    simp at hd
    rw [hd] at hXne
    exact absurd hXne (by simp)
  have hmassX : ∀ u < p,
      ∑ h : Haddr q r, foldWeight X u h = q * r * d := by
    intro u hu
    have hslice := slice_card_mul_eq hp hs hPY hu
    rw [sum_foldWeight]
    have hcount : (X.filter fun x => lowP x = u).card =
        p * (q * r * d) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [hslice, hd]
      ring
    rw [hcount]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast
    field_simp
  have hmassY : ∀ s < p,
      ∑ h : Haddr q r, foldWeight Y s h = q * r * d := by
    intro s hslt
    have hslice := slice_card_mul_eq hp hs.symm hPX hslt
    rw [sum_foldWeight]
    have hcardY : Y.card = p ^ 2 * q * r * d := by
      rw [← hs.card_eq, hd]
    have hcount : (Y.filter fun y => lowP y = s).card =
        p * (q * r * d) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [hslice, hcardY]
      ring
    rw [hcount]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast
    field_simp
  have hd2 : d ≤ 2 := by
    have hcap : ∑ h : Haddr q r, foldWeight Y 0 h ≤ q * q * r := by
      rw [sum_haddr_bins]
      calc ∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r,
            ∑ t ∈ range r,
            foldWeight Y 0 (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2)))
          ≤ ∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r,
              (1 : ℚ) := by
            apply sum_le_sum
            intro b _
            apply sum_le_sum
            intro j hj
            rw [mem_range] at hj
            apply sum_le_sum
            intro c hc
            rw [mem_range] at hc
            exact foldWeight_capR hp.pos hr.pos hnRY 0
              (((b + q * j : ℕ) : ZMod (q ^ 2))) hc
        _ = q * q * r := by
            simp [Finset.sum_const, card_range]
            ring
    rw [hmassY 0 hp.pos] at hcap
    rw [hq2] at hcap
    have hr0 : (0 : ℚ) < r := by exact_mod_cast hr.pos
    have : (d : ℚ) ≤ 2 := by
      have h := hcap
      norm_num at h
      nlinarith
    exact_mod_cast this
  exact ⟨d, hd, hd1, hd2, hmassX, hmassY⟩

/-- `Y` 无字面 `A` 线 ⇒ `Y` 每片 unitless。 -/
theorem foldWeight_ne_one_of_no_lineP (hp : 0 < p)
    {S : Finset (Sq p q r)}
    (hno : ¬ ∃ y ∈ S, ∀ i < p, shiftTopP y i ∈ S)
    (s : ℕ) (h : Haddr q r) : foldWeight S s h ≠ 1 := by
  intro hw
  obtain ⟨y, hy, -, -, hline⟩ :=
    exists_mem_of_foldWeight_eq_one hp hw
  exact hno ⟨y, hy, hline⟩

/-- **最小卡点（216 §2 scope check 后半 / §3 小包，
未证）**：开关型 + `PeriodQ Y` + `Y` 无 `A` 线 +
基数 `d ∈ {1, 2}` 与片质量（本批已证为输入）+
`Y` 权重不变性与 unitless（本批已证为输入）⇒ 矛盾。
剩余纸稿步：二元 active 折叠 + 216 §3 小包
（`d = 1` 奇尺寸小包 / `d = 2` 共指标），或 cap
`n = BC` + 对岸单位图排除开关。 -/
def SwitchPeriodFalse216 : Prop :=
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
        (∃ d : ℕ, X.card = p ^ 2 * q * r * d ∧ 1 ≤ d ∧ d ≤ 2 ∧
          (∀ u < p, ∑ h : Haddr q r, foldWeight X u h =
            q * r * d) ∧
          (∀ s < p, ∑ h : Haddr q r, foldWeight Y s h =
            q * r * d)) →
        (∀ s < p, ∀ b' < q, ∀ c' < r, ∀ j < q, ∀ j' < q,
          ∀ t < r,
          foldWeight Y s (((b' + q * j : ℕ) : ZMod (q ^ 2)),
            ((c' + r * t : ℕ) : ZMod (r ^ 2))) =
          foldWeight Y s (((b' + q * j' : ℕ) : ZMod (q ^ 2)),
            ((c' + r * t : ℕ) : ZMod (r ^ 2)))) →
        (∀ s : ℕ, ∀ h : Haddr q r, foldWeight Y s h ≠ 1) →
        False

/-- **缩减蕴含（216 开关周期支）**：
`SwitchPeriodFalse216 ⇒ SwitchPeriodNoLineCore216`，
基数/不变性/unitless 输入由本批本体真证供给。 -/
theorem switchPeriodNoLineCore216_of_false
    (hcore : SwitchPeriodFalse216) :
    SwitchPeriodNoLineCore216 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr hq2 X Y hs hfmX hfmY
    hfpX hfpY hPX hPY hRX hnQX hQY hnRY hperY hno
    a ha b hb c hc U V hV hV' hcube
  exfalso
  exact hcore hp hq hr hpq hpr hqr hq2 hs hfmX hfmY hfpX hfpY
    hPX hPY hRX hnQX hQY hnRY hperY hno a ha b hb c hc U V hV
    hV' hcube
    (switch_card_eq hp hq hr hpq hpr hqr hq2 hs hPX hPY hRX hQY
      hnRY)
    (fun s hslt b' hb' c' hc' j hj j' hj' t ht =>
      foldWeight_periodQ_invariant hp.pos hq.pos hr.pos hperY
        hslt hb' hc' hj hj' ht)
    (fun s h => foldWeight_ne_one_of_no_lineP hp.pos hno s h)

/-! ## 5. 真调用例（含 2）与验收 -/

/-- 全集折叠权重为 `1`。 -/
theorem foldWeight_univ (hp : 0 < p) {u : ℕ} (hu : u < p)
    (h : Haddr q r) :
    foldWeight (Finset.univ : Finset (Sq p q r)) u h = 1 := by
  classical
  set x₀ : Sq p q r := (((u : ℕ) : ZMod (p ^ 2)), h.1, h.2) with hx₀
  have hlow : lowP x₀ = u := by
    unfold lowP
    show (((u : ℕ) : ZMod (p ^ 2))).val % p = u
    rw [ZMod.val_natCast_of_lt (by nlinarith [hu, hp]),
      Nat.mod_eq_of_lt hu]
  have hline : ∀ i < p, shiftTopP x₀ i ∈
      (Finset.univ : Finset (Sq p q r)) :=
    fun i _ => mem_univ _
  have h1 := (foldWeight_eq_one_iff_line hp (mem_univ x₀)).mpr hline
  rwa [hlow] at h1

/-- 例（含 `p = 2`，`Sq 2 3 5`）：全集 `C` 低位质量
经新入口 `massLowR` 计算。 -/
theorem example_massLowR_univ_235 :
    massLowR (Finset.univ : Finset (Sq 2 3 5)) 0 0 = 45 := by
  unfold massLowR
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl
    (fun j _ => Finset.sum_congr rfl (fun t _ =>
      foldWeight_univ (p := 2) (q := 3) (r := 5) (by norm_num)
        (by norm_num) _)))]
  norm_num

/-- 例（含 `q = 2`，`Sq 3 2 5`）：全集 `Q` 周期权重
不变性经新入口 `foldWeight_periodQ_invariant`。 -/
theorem example_periodQ_univ_325 :
    foldWeight (Finset.univ : Finset (Sq 3 2 5)) 0
        (((0 + 2 * 0 : ℕ) : ZMod (2 ^ 2)),
          ((0 + 5 * 0 : ℕ) : ZMod (5 ^ 2))) =
      foldWeight (Finset.univ : Finset (Sq 3 2 5)) 0
        (((0 + 2 * 1 : ℕ) : ZMod (2 ^ 2)),
          ((0 + 5 * 0 : ℕ) : ZMod (5 ^ 2))) :=
  foldWeight_periodQ_invariant (p := 3) (q := 2) (r := 5)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x _ j _ => mem_univ _) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#check @eq_const_of_sum_zeta_eq_zero
#check @foldMoment_top_freq_of_lowQ_unary
#check @foldMoment_top_freq_of_lowR_unary
#check @exists_unitGraphX_of_lt
#check @exists_unitGraphY_of_lt
#check @wrongUnaryY_massLowR_uniform
#check @wrongUnaryX_massLowQ_uniform
#check @wrongUnaryHard215_of_ordinary
#check @foldWeight_unitlessX_invariant
#check @foldWeight_unitlessY_invariant
#check @graphUnitlessAtlas215_of_hard
#check @foldWeight_periodQ_invariant
#check @foldWeight_periodR_invariant
#check @exists_unitGraphX_of_periodQ
#check @exists_unitGraphY_of_periodR
#check @atlasCrossPeriodCore215_of_hard
#check @switch_card_eq
#check @switchPeriodNoLineCore216_of_false
#check @example_massLowR_univ_235
#check @example_periodQ_univ_325
#print axioms eq_const_of_sum_zeta_eq_zero
#print axioms foldMoment_top_freq_of_lowQ_unary
#print axioms foldMoment_top_freq_of_lowR_unary
#print axioms exists_unitGraphX_of_lt
#print axioms exists_unitGraphY_of_lt
#print axioms wrongUnaryY_massLowR_uniform
#print axioms wrongUnaryX_massLowQ_uniform
#print axioms wrongUnaryHard215_of_ordinary
#print axioms foldWeight_unitlessX_invariant
#print axioms foldWeight_unitlessY_invariant
#print axioms graphUnitlessAtlas215_of_hard
#print axioms foldWeight_periodQ_invariant
#print axioms foldWeight_periodR_invariant
#print axioms exists_unitGraphX_of_periodQ
#print axioms exists_unitGraphY_of_periodR
#print axioms atlasCrossPeriodCore215_of_hard
#print axioms switch_card_eq
#print axioms switchPeriodNoLineCore216_of_false
#print axioms example_massLowR_univ_235
#print axioms example_periodQ_univ_325


end PaqBRC.SquareBatch9A
