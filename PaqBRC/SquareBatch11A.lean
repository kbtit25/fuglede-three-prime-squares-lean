module

public import PaqBRC.SquareBatch10A

@[expose] public section

/-!
# 三平方支线第十一批 A 路：215/216 bothFull 四核攻坚

纸稿：`note-215.md` §5 dependency-removal 后半、§5 后半
rank-one 全局化、§6 周期出口；`note-216.md` §2 scope check、
§3 二元小包。分支图第十批剩余四核：
`WrongUnaryLambda215`、`GraphAtlasRankOne215`、
`AtlasCrossPeriodRow215`、`SwitchPeriodSmall216`。
门槛线不动；只新建本文件。

## 本批结果

1. **合并 `λ` 顶位均匀本体真证**（215 dependency-removal
   后半）：锚矩零在频率 `(q·jj, γ)`（`γ` 满阶）经相对
   分圆分离给 `binMoment · · · 0 γ.val` 与 `B` 低位无关；
   频率 `(0, γ)` 给求和为零。两者合给合并权重
   `lamX = ∑_j μ` 在 `C` 顶均匀（镜像 `lamY`）。
   错误一元单位对二分：异 `B` 顶单位对存在时 `λ` 均匀
   + cap `∑_t lamX ≤ q < r` 与对岸单位 `lamX ≥ 1` 矛盾，
   该支**无条件关闭**；只剩单 `B` 顶（镜像单 `C` 顶）
   支，缩到 `WrongUnarySingleTop215`（带已证的求和
   `λ` 均匀输入）。
2. **图册 rank-one 路由真证**：图片三分支路由（正确一元
   经 6A 图册关闭、错误一元软序 cap 排除、图非一元）、
   unitless 片行非空 ⇒ 图册（行计数 `pr` 行每行 `≥ q`
   点、总 `pqr` 饱和）、对岸单位图质量均匀输入。
   `GraphAtlasRankOne215` 缩到 `GraphAtlasRankOne11`。
3. **周期行恒定出口真证**：整顶周期 + 片质量 `qr` +
   每行非空 ⇒ 图册形（行计数饱和，轨道恰为整行），
   再经 10A 行恒定等价。`AtlasCrossPeriodRow215` 缩到
   `AtlasCrossPeriodRow11`（周期侧只剩行非空本体，
   交叉侧图册不变）。
4. **开关权重显式公式真证**：开关立方合并权重
   `lamX` 恰为 `|U|/p`、`|Uᶜ|/p` 两值（`p` 奇故不等）；
   `d = 2` 时 `Y` cap 饱和逐 bin、交叉锚 `Y` 不可能、
   `Y` 立方 `P/Q` 线并。`SwitchPeriodSmall216` 缩到
   `SwitchPeriodSmall11`（二元 active 折叠 + §3 小包）。

含 2 真调用例（含 2）。
-/

namespace PaqBRC.SquareBatch11A

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch3A PaqBRC.SquareBatch4B PaqBRC.SquareBatch5A
  PaqBRC.SquareBatch6A PaqBRC.SquareBatch7A PaqBRC.SquareBatch8A
  PaqBRC.SquareBatch9A PaqBRC.SquareBatch10A

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 合并权重 `λ` 与锚矩分离 -/

/-- 合并权重（忘 `B` 顶别名）：`lamX S u b c t =
∑_j μ_u(↑(b+qj), ↑(c+rt))`（纸稿 dependency-removal 的 `λ_u`）。 -/
def lamX (S : Finset (Sq p q r)) (u b c t : ℕ) : ℚ :=
  ∑ j ∈ range q, foldWeight S u
    (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2)))

/-- 合并权重镜像（忘 `C` 顶别名）。 -/
def lamY (S : Finset (Sq p q r)) (s b c j : ℕ) : ℚ :=
  ∑ t ∈ range r, foldWeight S s
    (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2)))

/-- `binMoment · · · 0 w` 在 `ℚ(ζ_{r²})` 中（相位只有 `ζ_r`）。 -/
theorem binMoment_zero_mem_adjoin_rsq (S : Finset (Sq p q r))
    (s b c w : ℕ) :
    binMoment S s b c 0 w ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod (r ^ 2))} : Set ℂ) := by
  apply sum_mem
  intro j _
  apply sum_mem
  intro t _
  apply mul_mem
  · apply mul_mem
    · have h := IntermediateField.algebraMap_mem
        (IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (r ^ 2))} : Set ℂ))
        (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))))
      simpa using h
    · simp
  · have heq : (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t =
        ZMod.stdAddChar (((w * t : ℕ) : ZMod r)) := by
      rw [stdAddChar_natCast_pow, pow_mul]
    rw [heq]
    exact CoarseChar.memField ⟨r, by ring⟩ _

/-- `binMoment · · · w 0` 在 `ℚ(ζ_{q²})` 中（镜像）。 -/
theorem binMoment_zero_mem_adjoin_qsq (S : Finset (Sq p q r))
    (s b c w : ℕ) :
    binMoment S s b c w 0 ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod (q ^ 2))} : Set ℂ) := by
  apply sum_mem
  intro j _
  apply sum_mem
  intro t _
  apply mul_mem
  · apply mul_mem
    · have h := IntermediateField.algebraMap_mem
        (IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (q ^ 2))} : Set ℂ))
        (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))))
      simpa using h
    · have heq : (ZMod.stdAddChar (1 : ZMod q) ^ w) ^ j =
          ZMod.stdAddChar (((w * j : ℕ) : ZMod q)) := by
        rw [stdAddChar_natCast_pow, pow_mul]
      rw [heq]
      exact CoarseChar.memField ⟨q, by ring⟩ _
  · simp

/-- `binMoment · · · 0 w` 在 `ℚ(ζ_r)` 中。 -/
theorem binMoment_zero_mem_adjoin_r (S : Finset (Sq p q r))
    (s b c w : ℕ) :
    binMoment S s b c 0 w ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ) := by
  apply sum_mem
  intro j _
  apply sum_mem
  intro t _
  apply mul_mem
  · apply mul_mem
    · have h := IntermediateField.algebraMap_mem
        (IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ))
        (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))))
      simpa using h
    · simp
  · have heq : (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t =
        ZMod.stdAddChar (((w * t : ℕ) : ZMod r)) := by
      rw [stdAddChar_natCast_pow, pow_mul]
    rw [heq]
    exact CoarseChar.memField (dvd_refl r) _

/-- `binMoment · · · w 0` 在 `ℚ(ζ_q)` 中（镜像）。 -/
theorem binMoment_zero_mem_adjoin_q (S : Finset (Sq p q r))
    (s b c w : ℕ) :
    binMoment S s b c w 0 ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ) := by
  apply sum_mem
  intro j _
  apply sum_mem
  intro t _
  apply mul_mem
  · apply mul_mem
    · have h := IntermediateField.algebraMap_mem
        (IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ))
        (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))))
      simpa using h
    · have heq : (ZMod.stdAddChar (1 : ZMod q) ^ w) ^ j =
          ZMod.stdAddChar (((w * j : ℕ) : ZMod q)) := by
        rw [stdAddChar_natCast_pow, pow_mul]
      rw [heq]
      exact CoarseChar.memField (dvd_refl q) _
  · simp

/-- **折叠矩顶位频率展开（`B` 顶频率）**：
`foldMoment S s (↑(q·jj), γ) =
∑_b ζ_q^{jj·b} ∑_c binMoment S s b c 0 γ.val · χ(γ)^c`。 -/
theorem foldMoment_topQ_expand (S : Finset (Sq p q r)) (s jj : ℕ)
    (γ : ZMod (r ^ 2)) :
    foldMoment S s (((q * jj : ℕ) : ZMod (q ^ 2)), γ) =
      ∑ b ∈ range q, (ZMod.stdAddChar (1 : ZMod q) ^ jj) ^ b *
        ∑ c ∈ range r, binMoment S s b c 0 γ.val *
          (ZMod.stdAddChar γ) ^ c := by
  classical
  have hterm : ∀ b < q, ∀ j < q, ∀ c < r, ∀ t < r,
      (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
        charH (((q * jj : ℕ) : ZMod (q ^ 2)), γ)
          (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) =
      (ZMod.stdAddChar (1 : ZMod q) ^ jj) ^ b *
        (((foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r) ^ γ.val) ^ t) *
          (ZMod.stdAddChar γ) ^ c) := by
    intro b hb j hj c hc t ht
    have e1 : ZMod.stdAddChar (((q * jj : ℕ) : ZMod (q ^ 2)) *
        ((b + q * j : ℕ) : ZMod (q ^ 2))) =
        (ZMod.stdAddChar (1 : ZMod q) ^ jj) ^ b := by
      rw [stdAddChar_top_mul, val_mkCoord hb hj,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, pow_mul]
    have e2 : ZMod.stdAddChar (γ * ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        (ZMod.stdAddChar γ) ^ c *
          (ZMod.stdAddChar (1 : ZMod r) ^ γ.val) ^ t := by
      rw [stdAddChar_mul_natCast_pow, pow_add, pow_mul,
        stdAddChar_pow_prime]
    unfold charH
    rw [e1, e2]
    ring
  have hexpand : foldMoment S s (((q * jj : ℕ) : ZMod (q ^ 2)), γ) =
      ∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r,
        ∑ t ∈ range r,
        (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          charH (((q * jj : ℕ) : ZMod (q ^ 2)), γ)
            (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
    unfold foldMoment
    rw [Fintype.sum_prod_type, sum_zmod_sq]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro j _
    exact sum_zmod_sq _
  rw [hexpand]
  apply sum_congr rfl
  intro b hb
  rw [mem_range] at hb
  rw [Finset.mul_sum, Finset.sum_comm]
  apply sum_congr rfl
  intro c hc
  rw [mem_range] at hc
  unfold binMoment
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [hterm b hb j hj c hc t ht]
  simp

/-- **折叠矩顶位频率展开（`C` 顶频率，镜像）**。 -/
theorem foldMoment_topR_expand (S : Finset (Sq p q r)) (s tt : ℕ)
    (β : ZMod (q ^ 2)) :
    foldMoment S s (β, ((r * tt : ℕ) : ZMod (r ^ 2))) =
      ∑ c ∈ range r, (ZMod.stdAddChar (1 : ZMod r) ^ tt) ^ c *
        ∑ b ∈ range q, binMoment S s b c β.val 0 *
          (ZMod.stdAddChar β) ^ b := by
  classical
  have hterm : ∀ b < q, ∀ j < q, ∀ c < r, ∀ t < r,
      (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
        charH (β, ((r * tt : ℕ) : ZMod (r ^ 2)))
          (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) =
      (ZMod.stdAddChar (1 : ZMod r) ^ tt) ^ c *
        (((foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q) ^ β.val) ^ j) *
          (ZMod.stdAddChar β) ^ b) := by
    intro b hb j hj c hc t ht
    have e1 : ZMod.stdAddChar (β * ((b + q * j : ℕ) : ZMod (q ^ 2))) =
        (ZMod.stdAddChar β) ^ b *
          (ZMod.stdAddChar (1 : ZMod q) ^ β.val) ^ j := by
      rw [stdAddChar_mul_natCast_pow, pow_add, pow_mul,
        stdAddChar_pow_prime]
    have e2 : ZMod.stdAddChar (((r * tt : ℕ) : ZMod (r ^ 2)) *
          ((c + r * t : ℕ) : ZMod (r ^ 2))) =
          (ZMod.stdAddChar (1 : ZMod r) ^ tt) ^ c := by
      rw [stdAddChar_top_mul, val_mkCoord hc ht,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, pow_mul]
    unfold charH
    rw [e1, e2]
    ring
  have hexpand : foldMoment S s (β, ((r * tt : ℕ) : ZMod (r ^ 2))) =
      ∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r,
        ∑ t ∈ range r,
        (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          charH (β, ((r * tt : ℕ) : ZMod (r ^ 2)))
            (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
    unfold foldMoment
    rw [Fintype.sum_prod_type, sum_zmod_sq]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro j _
    exact sum_zmod_sq _
  calc foldMoment S s (β, ((r * tt : ℕ) : ZMod (r ^ 2)))
      = ∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r,
          ∑ t ∈ range r,
          (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            charH (β, ((r * tt : ℕ) : ZMod (r ^ 2)))
              (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) := hexpand
    _ = ∑ b ∈ range q, ∑ c ∈ range r, ∑ j ∈ range q,
          ∑ t ∈ range r,
          (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            charH (β, ((r * tt : ℕ) : ZMod (r ^ 2)))
              (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ c ∈ range r, ∑ b ∈ range q, ∑ j ∈ range q,
          ∑ t ∈ range r,
          (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            charH (β, ((r * tt : ℕ) : ZMod (r ^ 2)))
              (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) :=
        Finset.sum_comm
    _ = ∑ c ∈ range r, (ZMod.stdAddChar (1 : ZMod r) ^ tt) ^ c *
          ∑ b ∈ range q, binMoment S s b c β.val 0 *
            (ZMod.stdAddChar β) ^ b := by
      apply sum_congr rfl
      intro c hc
      rw [mem_range] at hc
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro b hb
      rw [mem_range] at hb
      unfold binMoment
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      apply sum_congr rfl
      intro t ht
      rw [mem_range] at ht
      rw [hterm b hb j hj c hc t ht]
      simp

/-- **锚矩分离（`B` 顶频率）**：折叠矩在 `(↑(q·jj), γ)`
（`q ∤ jj`、`γ` 满阶）为零 ⇒ `binMoment · · · 0 γ.val`
与 `B` 低位无关。相对基两步分离。 -/
theorem binMoment_zero_eq_of_foldMoment_topQ (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) {S : Finset (Sq p q r)} {s jj : ℕ}
    (hjj : ¬ q ∣ jj) {γ : ZMod (r ^ 2)} (hγ : γ.val % r ≠ 0)
    (hz : foldMoment S s (((q * jj : ℕ) : ZMod (q ^ 2)), γ) = 0)
    {b b' c : ℕ} (hb : b < q) (hb' : b' < q) (hc : c < r) :
    binMoment S s b c 0 γ.val = binMoment S s b' c 0 γ.val := by
  classical
  rw [foldMoment_topQ_expand] at hz
  have hCmem : ∀ a < q,
      (∑ c' ∈ range r, binMoment S s a c' 0 γ.val *
        (ZMod.stdAddChar γ) ^ c') ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (r ^ 2))} : Set ℂ) := by
    intro a _
    apply sum_mem
    intro c' _
    apply mul_mem
    · exact binMoment_zero_mem_adjoin_rsq S s a c' γ.val
    · exact pow_mem (CoarseChar.memField (dvd_refl (r ^ 2)) γ) c'
  have hCeq := coeff_eq_of_prime_sum hq
    (((Nat.coprime_primes hq hr).mpr hqr).pow_right 2)
    (fun a => ∑ c' ∈ range r, binMoment S s a c' 0 γ.val *
      (ZMod.stdAddChar γ) ^ c') hCmem jj hjj hz hb hb'
  have hdiff : ∑ c' ∈ range r,
      (binMoment S s b c' 0 γ.val -
        binMoment S s b' c' 0 γ.val) *
        (ZMod.stdAddChar γ) ^ c' = 0 := by
    rw [Finset.sum_congr rfl (fun c' _ => sub_mul _ _ _),
      Finset.sum_sub_distrib, hCeq, sub_self]
  have htot : (Nat.lcm (r ^ 2) r).totient = r * r.totient := by
    rw [Nat.lcm_eq_left (dvd_pow_self r (by norm_num : (2 : ℕ) ≠ 0)),
      Nat.totient_prime_pow hr (by norm_num : 0 < 2),
      Nat.totient_prime hr]
    ring
  have hDmem : ∀ c' < r,
      (binMoment S s b c' 0 γ.val -
        binMoment S s b' c' 0 γ.val) ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ) := by
    intro c' _
    apply sub_mem
    · exact binMoment_zero_mem_adjoin_r S s b c' γ.val
    · exact binMoment_zero_mem_adjoin_r S s b' c' γ.val
  have hzero := coeff_eq_zero_of_prime_sq_sum hr
    (prim_stdAddChar_of_val_mod_ne hr hγ) (CoarseChar.prim r) htot
    (fun c' => binMoment S s b c' 0 γ.val -
      binMoment S s b' c' 0 γ.val) hDmem hdiff hc
  exact sub_eq_zero.mp hzero

/-- **锚矩分离（`C` 顶频率，镜像）**：`binMoment · · · β.val 0`
与 `C` 低位无关。 -/
theorem binMoment_zero_eq_of_foldMoment_topR (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) {S : Finset (Sq p q r)} {s tt : ℕ}
    (htt : ¬ r ∣ tt) {β : ZMod (q ^ 2)} (hβ : β.val % q ≠ 0)
    (hz : foldMoment S s (β, ((r * tt : ℕ) : ZMod (r ^ 2))) = 0)
    {b c c' : ℕ} (hb : b < q) (hc : c < r) (hc' : c' < r) :
    binMoment S s b c β.val 0 = binMoment S s b c' β.val 0 := by
  classical
  rw [foldMoment_topR_expand] at hz
  have hCmem : ∀ a < r,
      (∑ b' ∈ range q, binMoment S s b' a β.val 0 *
        (ZMod.stdAddChar β) ^ b') ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (q ^ 2))} : Set ℂ) := by
    intro a _
    apply sum_mem
    intro b' _
    apply mul_mem
    · exact binMoment_zero_mem_adjoin_qsq S s b' a β.val
    · exact pow_mem (CoarseChar.memField (dvd_refl (q ^ 2)) β) b'
  have hCeq := coeff_eq_of_prime_sum hr
    (((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)).pow_right 2)
    (fun a => ∑ b' ∈ range q, binMoment S s b' a β.val 0 *
      (ZMod.stdAddChar β) ^ b') hCmem tt htt hz hc hc'
  have hdiff : ∑ b' ∈ range q,
      (binMoment S s b' c β.val 0 -
        binMoment S s b' c' β.val 0) *
        (ZMod.stdAddChar β) ^ b' = 0 := by
    rw [Finset.sum_congr rfl (fun b' _ => sub_mul _ _ _),
      Finset.sum_sub_distrib, hCeq, sub_self]
  have htot : (Nat.lcm (q ^ 2) q).totient = q * q.totient := by
    rw [Nat.lcm_eq_left (dvd_pow_self q (by norm_num : (2 : ℕ) ≠ 0)),
      Nat.totient_prime_pow hq (by norm_num : 0 < 2),
      Nat.totient_prime hq]
    ring
  have hDmem : ∀ b' < q,
      (binMoment S s b' c β.val 0 -
        binMoment S s b' c' β.val 0) ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ) := by
    intro b' _
    apply sub_mem
    · exact binMoment_zero_mem_adjoin_q S s b' c β.val
    · exact binMoment_zero_mem_adjoin_q S s b' c' β.val
  have hzero := coeff_eq_zero_of_prime_sq_sum hq
    (prim_stdAddChar_of_val_mod_ne hq hβ) (CoarseChar.prim q) htot
    (fun b' => binMoment S s b' c β.val 0 -
      binMoment S s b' c' β.val 0) hDmem hdiff hb
  exact sub_eq_zero.mp hzero

/-- **锚矩求和分离（`B` 平凡频率）**：折叠矩在 `(0, γ)`
为零 ⇒ 每 `C` 低位 `∑_b binMoment S s b c 0 γ.val = 0`。 -/
theorem binMoment_zero_sum_eq_zero_of_foldMoment (hr : r.Prime)
    {S : Finset (Sq p q r)} {s : ℕ} {γ : ZMod (r ^ 2)}
    (hγ : γ.val % r ≠ 0)
    (hz : foldMoment S s (((q * 0 : ℕ) : ZMod (q ^ 2)), γ) = 0)
    {c : ℕ} (hc : c < r) :
    ∑ b ∈ range q, binMoment S s b c 0 γ.val = 0 := by
  classical
  rw [foldMoment_topQ_expand] at hz
  simp only [pow_zero, one_pow, one_mul] at hz
  have hgroup : ∑ c' ∈ range r,
      (∑ b ∈ range q, binMoment S s b c' 0 γ.val) *
        (ZMod.stdAddChar γ) ^ c' = 0 := by
    rw [← hz, Finset.sum_comm]
    apply sum_congr rfl
    intro c' _
    rw [Finset.sum_mul]
  have htot : (Nat.lcm (r ^ 2) r).totient = r * r.totient := by
    rw [Nat.lcm_eq_left (dvd_pow_self r (by norm_num : (2 : ℕ) ≠ 0)),
      Nat.totient_prime_pow hr (by norm_num : 0 < 2),
      Nat.totient_prime hr]
    ring
  have hDmem : ∀ c' < r,
      (∑ b ∈ range q, binMoment S s b c' 0 γ.val) ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ) := by
    intro c' _
    apply sum_mem
    intro b _
    exact binMoment_zero_mem_adjoin_r S s b c' γ.val
  exact coeff_eq_zero_of_prime_sq_sum hr
    (prim_stdAddChar_of_val_mod_ne hr hγ) (CoarseChar.prim r) htot
    (fun c' => ∑ b ∈ range q, binMoment S s b c' 0 γ.val)
    hDmem hgroup hc

/-- **锚矩求和分离（`C` 平凡频率，镜像）**。 -/
theorem binMoment_zero_sum_eq_zero_of_foldMoment' (hq : q.Prime)
    {S : Finset (Sq p q r)} {s : ℕ} {β : ZMod (q ^ 2)}
    (hβ : β.val % q ≠ 0)
    (hz : foldMoment S s (β, ((r * 0 : ℕ) : ZMod (r ^ 2))) = 0)
    {b : ℕ} (hb : b < q) :
    ∑ c ∈ range r, binMoment S s b c β.val 0 = 0 := by
  classical
  rw [foldMoment_topR_expand] at hz
  simp only [pow_zero, one_pow, one_mul] at hz
  have hgroup : ∑ b' ∈ range q,
      (∑ c ∈ range r, binMoment S s b' c β.val 0) *
        (ZMod.stdAddChar β) ^ b' = 0 := by
    rw [← hz, Finset.sum_comm]
    apply sum_congr rfl
    intro b' _
    rw [Finset.sum_mul]
  have htot : (Nat.lcm (q ^ 2) q).totient = q * q.totient := by
    rw [Nat.lcm_eq_left (dvd_pow_self q (by norm_num : (2 : ℕ) ≠ 0)),
      Nat.totient_prime_pow hq (by norm_num : 0 < 2),
      Nat.totient_prime hq]
    ring
  have hDmem : ∀ b' < q,
      (∑ c ∈ range r, binMoment S s b' c β.val 0) ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ) := by
    intro b' _
    apply sum_mem
    intro c _
    exact binMoment_zero_mem_adjoin_q S s b' c β.val
  exact coeff_eq_zero_of_prime_sq_sum hq
    (prim_stdAddChar_of_val_mod_ne hq hβ) (CoarseChar.prim q) htot
    (fun b' => ∑ c ∈ range r, binMoment S s b' c β.val 0)
    hDmem hgroup hb

/-- `binMoment · · · 0 w = ∑_t lamX · ζ_r^{w t}`。 -/
theorem binMoment_zero_eq_sum_lamX (S : Finset (Sq p q r))
    (u b c w : ℕ) :
    binMoment S u b c 0 w =
      ∑ t ∈ range r, (lamX S u b c t : ℂ) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (w * t) := by
  unfold binMoment lamX
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro t _
  rw [Rat.cast_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  simp [pow_mul]

/-- `binMoment · · · w 0 = ∑_j lamY · ζ_q^{w j}`（镜像）。 -/
theorem binMoment_zero_eq_sum_lamY (S : Finset (Sq p q r))
    (s b c w : ℕ) :
    binMoment S s b c w 0 =
      ∑ j ∈ range q, (lamY S s b c j : ℂ) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ (w * j) := by
  unfold binMoment lamY
  apply sum_congr rfl
  intro j _
  rw [Rat.cast_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro t _
  simp [pow_mul]

/-- **合并 `λ` 顶位均匀（`X` 侧本体）**：求和矩零
（频率 `w₀`）+ `B` 低位无关矩（频率 `w`）⇒ `lamX`
在 `C` 顶均匀。差函数恒定 + 求和均匀迫使逐 `b` 均匀。 -/
theorem lamX_uniform_of_moments (hq : q.Prime) (hr : r.Prime)
    {S : Finset (Sq p q r)} {u w w₀ : ℕ}
    (hw : ¬ r ∣ w) (hw₀ : ¬ r ∣ w₀)
    (hsum : ∀ c < r, ∑ b ∈ range q, binMoment S u b c 0 w₀ = 0)
    (heq : ∀ b < q, ∀ b' < q, ∀ c < r,
      binMoment S u b c 0 w = binMoment S u b' c 0 w) :
    ∀ b < q, ∀ c < r, ∀ t < r, ∀ t' < r,
      lamX S u b c t = lamX S u b c t' := by
  classical
  -- 差 lamX b - lamX 0 与 t 无关
  have hdiff : ∀ b < q, ∀ c < r, ∀ t < r,
      lamX S u b c t - lamX S u 0 c t =
        lamX S u b c 0 - lamX S u 0 c 0 := by
    intro b hb c hc t ht
    have hzero : ∑ t' ∈ range r,
        ((lamX S u b c t' - lamX S u 0 c t' : ℚ) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (w * t') = 0 := by
      have h1 := heq b hb 0 hq.pos c hc
      rw [binMoment_zero_eq_sum_lamX, binMoment_zero_eq_sum_lamX]
        at h1
      rw [← sub_eq_zero] at h1
      rw [← h1, ← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro t' _
      push_cast
      ring
    exact eq_const_of_sum_zeta_eq_zero hr hw hzero ht
  -- 求和 lamX 与 t 无关
  have hsumlam : ∀ c < r, ∀ t < r,
      (∑ b ∈ range q, lamX S u b c t) =
        ∑ b ∈ range q, lamX S u b c 0 := by
    intro c hc t ht
    have hzero : ∑ t' ∈ range r,
        ((∑ b ∈ range q, lamX S u b c t' : ℚ) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (w₀ * t') = 0 := by
      have h1 := hsum c hc
      rw [Finset.sum_congr rfl (fun b _ =>
        binMoment_zero_eq_sum_lamX S u b c w₀)] at h1
      rw [← h1, Finset.sum_comm]
      apply sum_congr rfl
      intro t' _
      rw [Rat.cast_sum, Finset.sum_mul]
    exact eq_const_of_sum_zeta_eq_zero hr hw₀ hzero ht
  intro b hb c hc t ht t' ht'
  have h0 : lamX S u 0 c t = lamX S u 0 c t' := by
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have key : ∀ t'' < r, (q : ℚ) * lamX S u 0 c t'' =
        (∑ b' ∈ range q, lamX S u b' c t'') -
          ∑ b' ∈ range q, (lamX S u b' c 0 - lamX S u 0 c 0) := by
      intro t'' ht''
      have h1 : (∑ b' ∈ range q, lamX S u b' c t'') =
          ∑ b' ∈ range q, (lamX S u 0 c t'' +
            (lamX S u b' c 0 - lamX S u 0 c 0)) := by
        apply sum_congr rfl
        intro b' hb'
        rw [mem_range] at hb'
        have h := hdiff b' hb' c hc t'' ht''
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, card_range,
        nsmul_eq_mul] at h1
      linarith
    have h1 := key t ht
    have h2 := key t' ht'
    rw [hsumlam c hc t ht] at h1
    rw [hsumlam c hc t' ht'] at h2
    have : (q : ℚ) * lamX S u 0 c t =
        (q : ℚ) * lamX S u 0 c t' := by linarith
    exact (mul_left_cancel₀ hq0 this)
  have h1 := hdiff b hb c hc t ht
  have h2 := hdiff b hb c hc t' ht'
  linarith

/-- **合并 `λ` 顶位均匀（`Y` 侧镜像）**。 -/
theorem lamY_uniform_of_moments (hq : q.Prime) (hr : r.Prime)
    {S : Finset (Sq p q r)} {s w w₀ : ℕ}
    (hw : ¬ q ∣ w) (hw₀ : ¬ q ∣ w₀)
    (hsum : ∀ b < q, ∑ c ∈ range r, binMoment S s b c w₀ 0 = 0)
    (heq : ∀ c < r, ∀ c' < r, ∀ b < q,
      binMoment S s b c w 0 = binMoment S s b c' w 0) :
    ∀ b < q, ∀ c < r, ∀ j < q, ∀ j' < q,
      lamY S s b c j = lamY S s b c j' := by
  classical
  have hdiff : ∀ c < r, ∀ b < q, ∀ j < q,
      lamY S s b c j - lamY S s b 0 j =
        lamY S s b c 0 - lamY S s b 0 0 := by
    intro c hc b hb j hj
    have hzero : ∑ j' ∈ range q,
        ((lamY S s b c j' - lamY S s b 0 j' : ℚ) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q)) ^ (w * j') = 0 := by
      have h1 := heq c hc 0 hr.pos b hb
      rw [binMoment_zero_eq_sum_lamY, binMoment_zero_eq_sum_lamY]
        at h1
      rw [← sub_eq_zero] at h1
      rw [← h1, ← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro j' _
      push_cast
      ring
    exact eq_const_of_sum_zeta_eq_zero hq hw hzero hj
  have hsumlam : ∀ b < q, ∀ j < q,
      (∑ c ∈ range r, lamY S s b c j) =
        ∑ c ∈ range r, lamY S s b c 0 := by
    intro b hb j hj
    have hzero : ∑ j' ∈ range q,
        ((∑ c ∈ range r, lamY S s b c j' : ℚ) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q)) ^ (w₀ * j') = 0 := by
      have h1 := hsum b hb
      rw [Finset.sum_congr rfl (fun c _ =>
        binMoment_zero_eq_sum_lamY S s b c w₀)] at h1
      rw [← h1, Finset.sum_comm]
      apply sum_congr rfl
      intro j' _
      rw [Rat.cast_sum, Finset.sum_mul]
    exact eq_const_of_sum_zeta_eq_zero hq hw₀ hzero hj
  intro b hb c hc j hj j' hj'
  have h0 : lamY S s b 0 j = lamY S s b 0 j' := by
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
    have key : ∀ j'' < q, (r : ℚ) * lamY S s b 0 j'' =
        (∑ c' ∈ range r, lamY S s b c' j'') -
          ∑ c' ∈ range r, (lamY S s b c' 0 - lamY S s b 0 0) := by
      intro j'' hj''
      have h1 : (∑ c' ∈ range r, lamY S s b c' j'') =
          ∑ c' ∈ range r, (lamY S s b 0 j'' +
            (lamY S s b c' 0 - lamY S s b 0 0)) := by
        apply sum_congr rfl
        intro c' hc'
        rw [mem_range] at hc'
        have h := hdiff c' hc' b hb j'' hj''
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, card_range,
        nsmul_eq_mul] at h1
      linarith
    have h1 := key j hj
    have h2 := key j' hj'
    rw [hsumlam b hb j hj] at h1
    rw [hsumlam b hb j' hj'] at h2
    have : (r : ℚ) * lamY S s b 0 j =
        (r : ℚ) * lamY S s b 0 j' := by linarith
    exact (mul_left_cancel₀ hr0 this)
  have h1 := hdiff c hc b hb j hj
  have h2 := hdiff c hc b hb j' hj'
  linarith

/-! ## 1. 215 错误一元：单位对二分 + 单顶位缩减 -/

/-- 求和矩零 ⇒ 求和 `lamX` 在 `C` 顶均匀。 -/
theorem lamX_sum_uniform_of_binMoment_sum (hr : r.Prime)
    {S : Finset (Sq p q r)} {u w₀ : ℕ} (hw₀ : ¬ r ∣ w₀)
    (hsum : ∀ c < r, ∑ b ∈ range q, binMoment S u b c 0 w₀ = 0) :
    ∀ c < r, ∀ t < r, ∀ t' < r,
      (∑ b ∈ range q, lamX S u b c t) =
        ∑ b ∈ range q, lamX S u b c t' := by
  intro c hc t ht t' ht'
  have hzero : ∑ t'' ∈ range r,
      ((∑ b ∈ range q, lamX S u b c t'' : ℚ) : ℂ) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (w₀ * t'') = 0 := by
    have h1 := hsum c hc
    rw [Finset.sum_congr rfl (fun b _ =>
      binMoment_zero_eq_sum_lamX S u b c w₀)] at h1
    rw [← h1, Finset.sum_comm]
    apply sum_congr rfl
    intro t'' _
    rw [Rat.cast_sum, Finset.sum_mul]
  rw [eq_const_of_sum_zeta_eq_zero hr hw₀ hzero ht,
    eq_const_of_sum_zeta_eq_zero hr hw₀ hzero ht']

/-- 求和矩零 ⇒ 求和 `lamY` 在 `B` 顶均匀（镜像）。 -/
theorem lamY_sum_uniform_of_binMoment_sum (hq : q.Prime)
    {S : Finset (Sq p q r)} {s w₀ : ℕ} (hw₀ : ¬ q ∣ w₀)
    (hsum : ∀ b < q, ∑ c ∈ range r, binMoment S s b c w₀ 0 = 0) :
    ∀ b < q, ∀ j < q, ∀ j' < q,
      (∑ c ∈ range r, lamY S s b c j) =
        ∑ c ∈ range r, lamY S s b c j' := by
  intro b hb j hj j' hj'
  have hzero : ∑ j'' ∈ range q,
      ((∑ c ∈ range r, lamY S s b c j'' : ℚ) : ℂ) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ (w₀ * j'') = 0 := by
    have h1 := hsum b hb
    rw [Finset.sum_congr rfl (fun c _ =>
      binMoment_zero_eq_sum_lamY S s b c w₀)] at h1
    rw [← h1, Finset.sum_comm]
    apply sum_congr rfl
    intro j'' _
    rw [Rat.cast_sum, Finset.sum_mul]
  rw [eq_const_of_sum_zeta_eq_zero hq hw₀ hzero hj,
    eq_const_of_sum_zeta_eq_zero hq hw₀ hzero hj']

/-- **`λ` 均匀 + cap 矛盾（`X` 侧）**：`q < r`、`lamX`
在 `C` 顶均匀、片中有单位 ⇒ 矛盾（`∑_t lamX ≥ r` 但
cap 逐 `B` 顶给 `≤ q`）。 -/
theorem false_of_lamX_uniform_unit (hp : 0 < p) (hr : 0 < r)
    (hlt : q < r) {X : Finset (Sq p q r)} (hnRX : ¬ PureTopR X)
    {u : ℕ}
    (hlam : ∀ b < q, ∀ c < r, ∀ t < r, ∀ t' < r,
      lamX X u b c t = lamX X u b c t')
    {b j c t : ℕ} (hb : b < q) (hj : j < q) (hc : c < r)
    (ht : t < r)
    (hunit : foldWeight X u
      (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1) : False := by
  classical
  have hge : ∀ t' < r, (1 : ℚ) ≤ lamX X u b c t' := by
    intro t' ht'
    rw [hlam b hb c hc t' ht' t ht]
    unfold lamX
    calc (1 : ℚ) = foldWeight X u
          (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) := hunit.symm
      _ ≤ ∑ j' ∈ range q, foldWeight X u
          (((b + q * j' : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) :=
        Finset.single_le_sum
          (fun j' _ => foldWeight_nonneg X u _) (mem_range.mpr hj)
  have hsumge : (r : ℚ) ≤ ∑ t' ∈ range r, lamX X u b c t' := by
    calc (r : ℚ) = ∑ _t' ∈ range r, (1 : ℚ) := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
      _ ≤ ∑ t' ∈ range r, lamX X u b c t' :=
          Finset.sum_le_sum fun t' ht' =>
            hge t' (mem_range.mp ht')
  have hsumle : ∑ t' ∈ range r, lamX X u b c t' ≤ q := by
    unfold lamX
    rw [Finset.sum_comm]
    calc ∑ j' ∈ range q, ∑ t' ∈ range r, foldWeight X u
          (((b + q * j' : ℕ) : ZMod (q ^ 2)),
            ((c + r * t' : ℕ) : ZMod (r ^ 2)))
        ≤ ∑ _j' ∈ range q, (1 : ℚ) :=
          Finset.sum_le_sum fun j' _ =>
            foldWeight_capR hp hr hnRX u _ hc
      _ = q := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
  have hqr : (q : ℚ) < r := by exact_mod_cast hlt
  linarith

/-- **`λ` 均匀 + cap 矛盾（`Y` 侧镜像）**。 -/
theorem false_of_lamY_uniform_unit (hp : 0 < p) (hq : 0 < q)
    (hlt : r < q) {Y : Finset (Sq p q r)} (hnQY : ¬ PureTopQ Y)
    {s : ℕ}
    (hlam : ∀ b < q, ∀ c < r, ∀ j < q, ∀ j' < q,
      lamY Y s b c j = lamY Y s b c j')
    {b j c t : ℕ} (hb : b < q) (hj : j < q) (hc : c < r)
    (ht : t < r)
    (hunit : foldWeight Y s
      (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1) : False := by
  classical
  have hge : ∀ j' < q, (1 : ℚ) ≤ lamY Y s b c j' := by
    intro j' hj'
    rw [hlam b hb c hc j' hj' j hj]
    unfold lamY
    calc (1 : ℚ) = foldWeight Y s
          (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) := hunit.symm
      _ ≤ ∑ t' ∈ range r, foldWeight Y s
          (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t' : ℕ) : ZMod (r ^ 2))) :=
        Finset.single_le_sum
          (fun t' _ => foldWeight_nonneg Y s _) (mem_range.mpr ht)
  have hsumge : (q : ℚ) ≤ ∑ j' ∈ range q, lamY Y s b c j' := by
    calc (q : ℚ) = ∑ _j' ∈ range q, (1 : ℚ) := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
      _ ≤ ∑ j' ∈ range q, lamY Y s b c j' :=
          Finset.sum_le_sum fun j' hj' =>
            hge j' (mem_range.mp hj')
  have hsumle : ∑ j' ∈ range q, lamY Y s b c j' ≤ r := by
    unfold lamY
    rw [Finset.sum_comm]
    calc ∑ t' ∈ range r, ∑ j' ∈ range q, foldWeight Y s
          (((b + q * j' : ℕ) : ZMod (q ^ 2)),
            ((c + r * t' : ℕ) : ZMod (r ^ 2)))
        ≤ ∑ _t' ∈ range r, (1 : ℚ) :=
          Finset.sum_le_sum fun t' _ =>
            foldWeight_capQ hp hq hnQY s _ hb
      _ = r := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
  have hrq : (r : ℚ) < q := by exact_mod_cast hlt
  linarith

/-- **错误一元单位顶位二分（`Y` 侧）**：普通 bin 单位
或全同 `B` 顶，或有异 `C` 低位、异 `B` 顶单位对。 -/
theorem unit_topQ_dichotomyY (hq : q.Prime) (hr : r.Prime)
    (hlt : q < r) {Y : Finset (Sq p q r)} {s b₀ : ℕ}
    (hord : ∀ c < r,
      (∀ j < q, ∀ t < r,
        foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2)))) ∧
      ∑ j ∈ range q, ∑ t ∈ range r,
        unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) = q) :
    (∃ j₀ < q, ∀ c < r, ∀ j < q, ∀ t < r,
      unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1 → j = j₀) ∨
    (∃ c < r, ∃ j < q, ∃ t < r, ∃ c' < r, ∃ j' < q, ∃ t' < r,
      unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1 ∧
      unitInd Y s (((b₀ + q * j' : ℕ) : ZMod (q ^ 2)),
        ((c' + r * t' : ℕ) : ZMod (r ^ 2))) = 1 ∧
      c ≠ c' ∧ j ≠ j') := by
  classical
  obtain ⟨j₁, hj₁, t₁, ht₁, hunit₁⟩ :=
    exists_unitInd_eq_one_of_sum_pos hq.pos (hord 0 hr.pos).2
  by_cases hall : ∀ c < r, ∀ j < q, ∀ t < r,
      unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1 → j = j₁
  · exact Or.inl ⟨j₁, hj₁, hall⟩
  · push Not at hall
    obtain ⟨c, hc, j, hj, t, ht, hunit, hjne⟩ := hall
    by_cases hc0 : c = 0
    · subst hc0
      have hr1 : 1 < r := lt_of_lt_of_le hq.one_lt (le_of_lt hlt)
      obtain ⟨j₂, hj₂, t₂, ht₂, hunit₂⟩ :=
        exists_unitInd_eq_one_of_sum_pos hq.pos (hord 1 hr1).2
      by_cases hj2 : j₂ = j₁
      · exact Or.inr ⟨0, hr.pos, j, hj, t, ht, 1, hr1, j₂, hj₂,
          t₂, ht₂, hunit, hunit₂, by norm_num,
          fun h => hjne (by rw [h, hj2])⟩
      · exact Or.inr ⟨0, hr.pos, j₁, hj₁, t₁, ht₁, 1, hr1, j₂,
          hj₂, t₂, ht₂, hunit₁, hunit₂, by norm_num,
          fun h => hj2 h.symm⟩
    · exact Or.inr ⟨0, hr.pos, j₁, hj₁, t₁, ht₁, c, hc, j, hj,
        t, ht, hunit₁, hunit, fun h => hc0 h.symm,
        fun h => hjne h.symm⟩

/-- **错误一元单位顶位二分（`X` 侧镜像）**。 -/
theorem unit_topR_dichotomyX (hq : q.Prime) (hr : r.Prime)
    (hlt : r < q) {X : Finset (Sq p q r)} {u c₀ : ℕ}
    (hord : ∀ b < q,
      (∀ j < q, ∀ t < r,
        foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2)))) ∧
      ∑ j ∈ range q, ∑ t ∈ range r,
        unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = r) :
    (∃ t₀ < r, ∀ b < q, ∀ j < q, ∀ t < r,
      unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 → t = t₀) ∨
    (∃ b < q, ∃ j < q, ∃ t < r, ∃ b' < q, ∃ j' < q, ∃ t' < r,
      unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 ∧
      unitInd X u (((b' + q * j' : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t' : ℕ) : ZMod (r ^ 2))) = 1 ∧
      b ≠ b' ∧ t ≠ t') := by
  classical
  obtain ⟨j₁, hj₁, t₁, ht₁, hunit₁⟩ :=
    exists_unitInd_eq_one_of_sum_pos hr.pos (hord 0 hq.pos).2
  by_cases hall : ∀ b < q, ∀ j < q, ∀ t < r,
      unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 → t = t₁
  · exact Or.inl ⟨t₁, ht₁, hall⟩
  · push Not at hall
    obtain ⟨b, hb, j, hj, t, ht, hunit, htne⟩ := hall
    by_cases hb0 : b = 0
    · subst hb0
      have hq1 : 1 < q := lt_of_lt_of_le hr.one_lt (le_of_lt hlt)
      obtain ⟨j₂, hj₂, t₂, ht₂, hunit₂⟩ :=
        exists_unitInd_eq_one_of_sum_pos hr.pos (hord 1 hq1).2
      by_cases ht2 : t₂ = t₁
      · exact Or.inr ⟨0, hq.pos, j, hj, t, ht, 1, hq1, j₂, hj₂,
          t₂, ht₂, hunit, hunit₂, by norm_num,
          fun h => htne (by rw [h, ht2])⟩
      · exact Or.inr ⟨0, hq.pos, j₁, hj₁, t₁, ht₁, 1, hq1, j₂,
          hj₂, t₂, ht₂, hunit₁, hunit₂, by norm_num,
          fun h => ht2 h.symm⟩
    · exact Or.inr ⟨0, hq.pos, j₁, hj₁, t₁, ht₁, b, hb, j, hj,
        t, ht, hunit₁, hunit, fun h => hb0 h.symm,
        fun h => htne h.symm⟩

/-- no-cross 锚给出 bin 形单位地址。 -/
theorem exists_unit_bin_of_noCrossAnchor (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) {S : Finset (Sq p q r)}
    (hnc : NoCrossAnchor S) :
    ∃ u < p, ∃ b < q, ∃ j < q, ∃ c < r, ∃ t < r,
      foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  obtain ⟨x₀, hx₀, hline, -⟩ := hnc
  refine ⟨lowP x₀, lowP_lt hp.pos x₀, lowQ x₀, lowQ_lt hq.pos x₀,
    topQ x₀, topQ_lt hq.pos x₀, lowR x₀, lowR_lt hr.pos x₀,
    topR x₀, topR_lt hr.pos x₀, ?_⟩
  have h := (foldWeight_eq_one_iff_line hp.pos hx₀).mpr hline
  have haddr : x₀.2 = (((lowQ x₀ + q * topQ x₀ : ℕ) : ZMod (q ^ 2)),
      ((lowR x₀ + r * topR x₀ : ℕ) : ZMod (r ^ 2))) :=
    Prod.ext (coordQ_eq_cast x₀) (coordR_eq_cast x₀)
  rwa [haddr] at h

/-- 顶位差的 cast 形（`Q` 轴）。 -/
theorem cast_sub_topQ {b₀ j j' : ℕ} (hj : j < q) (hj' : j' < q) :
    ((b₀ + q * j' : ℕ) : ZMod (q ^ 2)) -
        ((b₀ + q * j : ℕ) : ZMod (q ^ 2)) =
      ((q * (j' + q - j) : ℕ) : ZMod (q ^ 2)) := by
  apply sub_eq_iff_eq_add.mpr
  have hnat : b₀ + q * j' + q * q = q * (j' + q - j) + (b₀ + q * j) := by
    rw [Nat.mul_sub, Nat.mul_add]
    have hle : q * j ≤ q * q := Nat.mul_le_mul_left q hj.le
    omega
  have hcast := congrArg (fun n : ℕ => ((n : ℕ) : ZMod (q ^ 2))) hnat
  push_cast at hcast
  have hqq : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  push_cast
  linear_combination hcast - hqq

/-- 顶位差的 cast 形（`R` 轴镜像）。 -/
theorem cast_sub_topR {c₀ t t' : ℕ} (ht : t < r) (ht' : t' < r) :
    ((c₀ + r * t' : ℕ) : ZMod (r ^ 2)) -
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2)) =
      ((r * (t' + r - t) : ℕ) : ZMod (r ^ 2)) := by
  apply sub_eq_iff_eq_add.mpr
  have hnat : c₀ + r * t' + r * r = r * (t' + r - t) + (c₀ + r * t) := by
    rw [Nat.mul_sub, Nat.mul_add]
    have hle : r * t ≤ r * r := Nat.mul_le_mul_left r ht.le
    omega
  have hcast := congrArg (fun n : ℕ => ((n : ℕ) : ZMod (r ^ 2))) hnat
  push_cast at hcast
  have hrr : (r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  push_cast
  linear_combination hcast - hrr

/-- **异顶位单位对矩分离（`Y` 侧）**：异 `C` 低位、异
`B` 顶单位对 ⇒ 对岸 `binMoment · · · 0 w` 与 `B` 低位无关。 -/
theorem binMoment_eq_of_unit_pairY (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {s b₀ c j t c' j' t' : ℕ} (hslt : s < p) (hb₀ : b₀ < q)
    (hc : c < r) (hj : j < q) (ht : t < r)
    (hc' : c' < r) (hj' : j' < q) (ht' : t' < r)
    (hcc' : c ≠ c') (hjj' : j ≠ j')
    (hunit : unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hunit' : unitInd Y s (((b₀ + q * j' : ℕ) : ZMod (q ^ 2)),
      ((c' + r * t' : ℕ) : ZMod (r ^ 2))) = 1) :
    ∃ w : ℕ, ¬ r ∣ w ∧ ∀ u < p, ∀ b < q, ∀ b' < q, ∀ cc < r,
      binMoment X u b cc 0 w = binMoment X u b' cc 0 w := by
  classical
  obtain ⟨y, hy, hylow, hyaddr, hyline⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos
      (foldWeight_eq_one_of_unitInd_eq_one hunit)
  obtain ⟨y', hy', hy'low, hy'addr, -⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos
      (foldWeight_eq_one_of_unitInd_eq_one hunit')
  set γ : ZMod (r ^ 2) := ((c' + r * t' : ℕ) : ZMod (r ^ 2)) -
    ((c + r * t : ℕ) : ZMod (r ^ 2)) with hγdef
  have hγ : γ.val % r ≠ 0 := by
    apply sub_val_mod_ne_zero
    rw [val_mkCoord hc ht, val_mkCoord hc' ht',
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc']
    exact hcc'
  have hjj : ¬ q ∣ j' + q - j := by
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have h1 : 1 ≤ j' + q - j := by omega
    have h2 : j' + q - j < 2 * q := by omega
    have hkpos : 0 < k := by
      by_contra h0
      push Not at h0
      interval_cases k
      simp at hk
      omega
    have hklt : k < 2 := by
      by_contra h0
      push Not at h0
      have hle : q * 2 ≤ q * k := Nat.mul_le_mul_left q h0
      omega
    interval_cases k
    omega
  refine ⟨γ.val, fun hdvd => hγ (Nat.mod_eq_zero_of_dvd hdvd),
    fun u hu b hb b' hb' cc hcc => ?_⟩
  have hne2 : y'.2 ≠ y.2 := by
    intro h
    have hval := congrArg (fun h : Haddr q r => h.2.val % r) h
    rw [hy'addr, hyaddr] at hval
    simp only [Prod.snd] at hval
    rw [val_mkCoord hc' ht', val_mkCoord hc ht,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt hc] at hval
    exact hcc' hval.symm
  have hz : foldMoment X u (y'.2 - y.2) = 0 :=
    foldMoment_eq_zero_of_unit_anchor hp hq hr hpq hpr hs.symm hy'
      (hy'low.trans hylow.symm) hyline hne2 hu
  rw [hy'addr, hyaddr] at hz
  have hz' : foldMoment X u
      (((q * (j' + q - j) : ℕ) : ZMod (q ^ 2)), γ) = 0 := by
    convert hz using 2
    rw [Prod.mk_sub_mk, cast_sub_topQ hj hj', ← hγdef]
  exact binMoment_zero_eq_of_foldMoment_topQ hq hr hqr hjj hγ hz'
    hb hb' hcc

/-- **异顶位单位对矩分离（`X` 侧镜像）**。 -/
theorem binMoment_eq_of_unit_pairX (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {u c₀ b j t b' j' t' : ℕ} (hu : u < p) (hc₀ : c₀ < r)
    (hb : b < q) (hj : j < q) (ht : t < r)
    (hb' : b' < q) (hj' : j' < q) (ht' : t' < r)
    (hbb' : b ≠ b') (htt' : t ≠ t')
    (hunit : unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hunit' : unitInd X u (((b' + q * j' : ℕ) : ZMod (q ^ 2)),
      ((c₀ + r * t' : ℕ) : ZMod (r ^ 2))) = 1) :
    ∃ w : ℕ, ¬ q ∣ w ∧ ∀ s < p, ∀ c < r, ∀ c' < r, ∀ bb < q,
      binMoment Y s bb c w 0 = binMoment Y s bb c' w 0 := by
  classical
  obtain ⟨x, hx, hxlow, hxaddr, hxline⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos
      (foldWeight_eq_one_of_unitInd_eq_one hunit)
  obtain ⟨x', hx', hx'low, hx'addr, -⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos
      (foldWeight_eq_one_of_unitInd_eq_one hunit')
  set β : ZMod (q ^ 2) := ((b' + q * j' : ℕ) : ZMod (q ^ 2)) -
    ((b + q * j : ℕ) : ZMod (q ^ 2)) with hβdef
  have hβ : β.val % q ≠ 0 := by
    apply sub_val_mod_ne_zero
    rw [val_mkCoord hb hj, val_mkCoord hb' hj',
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb']
    exact hbb'
  have htt : ¬ r ∣ t' + r - t := by
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have h1 : 1 ≤ t' + r - t := by omega
    have h2 : t' + r - t < 2 * r := by omega
    have hkpos : 0 < k := by
      by_contra h0
      push Not at h0
      interval_cases k
      simp at hk
      omega
    have hklt : k < 2 := by
      by_contra h0
      push Not at h0
      have hle : r * 2 ≤ r * k := Nat.mul_le_mul_left r h0
      omega
    interval_cases k
    omega
  refine ⟨β.val, fun hdvd => hβ (Nat.mod_eq_zero_of_dvd hdvd),
    fun s hslt c hc c' hc' bb hbb => ?_⟩
  have hne2 : x'.2 ≠ x.2 := by
    intro h
    have hval := congrArg (fun h : Haddr q r => h.1.val % q) h
    rw [hx'addr, hxaddr] at hval
    simp only [Prod.fst] at hval
    rw [val_mkCoord hb' hj', val_mkCoord hb hj,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hb] at hval
    exact hbb' hval.symm
  have hz : foldMoment Y s (x'.2 - x.2) = 0 :=
    foldMoment_eq_zero_of_unit_anchor hp hq hr hpq hpr hs hx'
      (hx'low.trans hxlow.symm) hxline hne2 hslt
  rw [hx'addr, hxaddr] at hz
  have hz' : foldMoment Y s
      (β, ((r * (t' + r - t) : ℕ) : ZMod (r ^ 2))) = 0 := by
    convert hz using 2
    rw [Prod.mk_sub_mk, cast_sub_topR ht ht', ← hβdef]
  exact binMoment_zero_eq_of_foldMoment_topR hq hr hqr htt hβ hz'
    hbb hc hc'

/-- **同顶位鸽巢对求和矩零（`Y` 侧）**。 -/
theorem binMoment_sum_zero_of_pairY (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {s : ℕ}
    (hpair : ∃ y ∈ Y, ∃ y' ∈ Y, lowP y = s ∧ lowP y' = s ∧
      (∀ i < p, shiftTopP y i ∈ Y) ∧
      (∀ i < p, shiftTopP y' i ∈ Y) ∧
      lowQ y = lowQ y' ∧ topQ y = topQ y' ∧ lowR y ≠ lowR y') :
    ∃ w : ℕ, ¬ r ∣ w ∧ ∀ u < p, ∀ c < r,
      ∑ b ∈ range q, binMoment X u b c 0 w = 0 := by
  classical
  obtain ⟨y, hy, y', hy', hylow, hy'low, hyline, -, hlowQ, htopQ,
    hlowR⟩ := hpair
  set γ : ZMod (r ^ 2) := y'.2.2 - y.2.2 with hγdef
  have hγ : γ.val % r ≠ 0 :=
    sub_val_mod_ne_zero (u := y.2.2) (v := y'.2.2) hlowR
  refine ⟨γ.val, fun hdvd => hγ (Nat.mod_eq_zero_of_dvd hdvd),
    fun u hu c hc => ?_⟩
  have hne2 : y'.2 ≠ y.2 := by
    intro h
    apply hlowR
    show y.2.2.val % r = y'.2.2.val % r
    rw [congrArg Prod.snd h]
  have hz : foldMoment X u (y'.2 - y.2) = 0 :=
    foldMoment_eq_zero_of_unit_anchor hp hq hr hpq hpr hs.symm hy'
      (hy'low.trans hylow.symm) hyline hne2 hu
  have hdiff : y'.2 - y.2 =
      (((q * 0 : ℕ) : ZMod (q ^ 2)), γ) := by
    apply Prod.ext
    · show y'.2.1 - y.2.1 = ((q * 0 : ℕ) : ZMod (q ^ 2))
      have hcoord : y'.2.1 = y.2.1 := by
        rw [coordQ_eq_cast y', coordQ_eq_cast y, ← hlowQ, ← htopQ]
      rw [hcoord, sub_self]
      simp
    · rfl
  rw [hdiff] at hz
  exact binMoment_zero_sum_eq_zero_of_foldMoment hr hγ hz hc

/-- **同顶位鸽巢对求和矩零（`X` 侧镜像）**。 -/
theorem binMoment_sum_zero_of_pairX (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {u : ℕ}
    (hpair : ∃ x ∈ X, ∃ x' ∈ X, lowP x = u ∧ lowP x' = u ∧
      (∀ i < p, shiftTopP x i ∈ X) ∧
      (∀ i < p, shiftTopP x' i ∈ X) ∧
      lowR x = lowR x' ∧ topR x = topR x' ∧ lowQ x ≠ lowQ x') :
    ∃ w : ℕ, ¬ q ∣ w ∧ ∀ s < p, ∀ b < q,
      ∑ c ∈ range r, binMoment Y s b c w 0 = 0 := by
  classical
  obtain ⟨x, hx, x', hx', hxlow, hx'low, hxline, -, hlowR, htopR,
    hlowQ⟩ := hpair
  set β : ZMod (q ^ 2) := x'.2.1 - x.2.1 with hβdef
  have hβ : β.val % q ≠ 0 :=
    sub_val_mod_ne_zero (u := x.2.1) (v := x'.2.1) hlowQ
  refine ⟨β.val, fun hdvd => hβ (Nat.mod_eq_zero_of_dvd hdvd),
    fun s hslt b hb => ?_⟩
  have hne2 : x'.2 ≠ x.2 := by
    intro h
    apply hlowQ
    show x.2.1.val % q = x'.2.1.val % q
    rw [congrArg Prod.fst h]
  have hz : foldMoment Y s (x'.2 - x.2) = 0 :=
    foldMoment_eq_zero_of_unit_anchor hp hq hr hpq hpr hs hx'
      (hx'low.trans hxlow.symm) hxline hne2 hslt
  have hdiff : x'.2 - x.2 =
      (β, ((r * 0 : ℕ) : ZMod (r ^ 2))) := by
    apply Prod.ext
    · rfl
    · show x'.2.2 - x.2.2 = ((r * 0 : ℕ) : ZMod (r ^ 2))
      have hcoord : x'.2.2 = x.2.2 := by
        rw [coordR_eq_cast x', coordR_eq_cast x, ← hlowR, ← htopR]
      rw [hcoord, sub_self]
      simp
  rw [hdiff] at hz
  exact binMoment_zero_sum_eq_zero_of_foldMoment' hq hβ hz hb

/-- **最小卡点（215 dependency-removal 单顶位支，未证）**：
与 `WrongUnaryLambda215` 同上下文，错误一元片额外带
单顶位（`Y` 全单位同 `B` 顶 / `X` 全单位同 `C` 顶，
本批二分已证为输入）与求和 `λ` 均匀（本批已证为输入）
⇒ 该片无单位。异顶位支已由本批 `λ` 均匀 + cap 关闭。
剩余纸稿步：单顶位合并 `λ'` 范数 `≤ 1` + 单位合成排除
（`Bk/A` 不能合成 `1`）+ 鸽巢同顶。 -/
def WrongUnarySingleTop215 : Prop :=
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
        (∃ j₀ < q, ∀ c < r, ∀ j < q, ∀ t < r,
          unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1 → j = j₀) →
        (∀ u < p, ∀ c < r, ∀ t < r, ∀ t' < r,
          (∑ b ∈ range q, lamX X u b c t) =
            ∑ b ∈ range q, lamX X u b c t') →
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
        (∃ t₀ < r, ∀ b < q, ∀ j < q, ∀ t < r,
          unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 → t = t₀) →
        (∀ s < p, ∀ b < q, ∀ j < q, ∀ j' < q,
          (∑ c ∈ range r, lamY Y s b c j) =
            ∑ c ∈ range r, lamY Y s b c j') →
        ∀ x ∈ X, lowP x = u → ¬ ∀ i < p, shiftTopP x i ∈ X)

/-- **缩减蕴含（215 错误一元单顶位）**：
`WrongUnarySingleTop215 ⇒ WrongUnaryLambda215`，
异顶位支由本批 `λ` 均匀 + cap 本体关闭，单顶位支
带求和 `λ` 均匀输入交核心。 -/
theorem wrongUnaryLambda215_of_singleTop
    (hcore : WrongUnarySingleTop215) : WrongUnaryLambda215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
  obtain ⟨h1, h2⟩ := hcore hp hq hr hpq hpr hqr hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
  constructor
  · intro hlt s hslt b₀ hb₀ hunary hmass hord hpair y hy hylow
      hline
    obtain ⟨w₀, hw₀, hsum⟩ :=
      binMoment_sum_zero_of_pairY hp hq hr hpq hpr hs hpair
    rcases unit_topQ_dichotomyY hq hr hlt hord with hsingle |
      ⟨c, hc, j, hj, t, ht, c', hc', j', hj', t', ht', hunit,
        hunit', hcc', hjj'⟩
    · exact h1 hlt s hslt b₀ hb₀ hunary hmass hord hpair hsingle
        (fun u hu => lamX_sum_uniform_of_binMoment_sum hr hw₀
          (hsum u hu)) y hy hylow hline
    · exfalso
      obtain ⟨w, hw, heq⟩ := binMoment_eq_of_unit_pairY hp hq hr
        hpq hpr hqr hs hslt hb₀ hc hj ht hc' hj' ht' hcc' hjj'
        hunit hunit'
      obtain ⟨u₀, hu₀, b, hb, jj, hjj, cc, hcc, tt, htt,
        hunitX⟩ := exists_unit_bin_of_noCrossAnchor hp hq hr hncX
      exact false_of_lamX_uniform_unit hp.pos hr.pos hlt hnRX
        (lamX_uniform_of_moments hq hr hw hw₀ (hsum u₀ hu₀)
          (heq u₀ hu₀)) hb hjj hcc htt hunitX
  · intro hlt u hu c₀ hc₀ hunary hmass hord hpair x hx hxlow
      hline
    obtain ⟨w₀, hw₀, hsum⟩ :=
      binMoment_sum_zero_of_pairX hp hq hr hpq hpr hs hpair
    rcases unit_topR_dichotomyX hq hr hlt hord with hsingle |
      ⟨b, hb, j, hj, t, ht, b', hb', j', hj', t', ht', hunit,
        hunit', hbb', htt'⟩
    · exact h2 hlt u hu c₀ hc₀ hunary hmass hord hpair hsingle
        (fun s hslt => lamY_sum_uniform_of_binMoment_sum hq hw₀
          (hsum s hslt)) x hx hxlow hline
    · exfalso
      obtain ⟨w, hw, heq⟩ := binMoment_eq_of_unit_pairX hp hq hr
        hpq hpr hqr hs hu hc₀ hb hj ht hb' hj' ht' hbb' htt'
        hunit hunit'
      obtain ⟨s₀, hs₀, bb, hbb, jj, hjj, cc, hcc, tt, htt,
        hunitY⟩ := exists_unit_bin_of_noCrossAnchor hp hq hr hncY
      exact false_of_lamY_uniform_unit hp.pos hq.pos hlt hnQY
        (lamY_uniform_of_moments hq hr hw hw₀ (hsum s₀ hs₀)
          (heq s₀ hs₀)) hbb hjj hcc htt hunitY

/-! ## 2. 215 图册：行计数饱和 + rank-one 路由缩减 -/

/-- 片质量 `qr` ⇒ 片基数 `pqr`。 -/
theorem slice_card_eq_of_mass (hp : 0 < p)
    {S : Finset (Sq p q r)} {u : ℕ}
    (hmass : ∑ h : Haddr q r, foldWeight S u h = (q : ℚ) * r) :
    (S.filter fun x => lowP x = u).card = p * q * r := by
  rw [sum_foldWeight] at hmass
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have h : ((S.filter fun x => lowP x = u).card : ℚ) =
      p * q * r := by
    field_simp at hmass
    linarith [hmass]
  exact_mod_cast h

theorem shiftTopQ_shiftTopQ (hq : 0 < q) (x : Sq p q r)
    {j j' : ℕ} (hj : j < q) (hj' : j' < q) :
    shiftTopQ (shiftTopQ x j) j' = shiftTopQ x j' := by
  refine eq_of_low_top rfl rfl ?_ ?_ rfl rfl
  · rw [lowQ_shiftTopQ hq _ hj', lowQ_shiftTopQ hq x hj,
      lowQ_shiftTopQ hq x hj']
  · rw [topQ_shiftTopQ hq _ hj', topQ_shiftTopQ hq x hj']

theorem shiftTopR_shiftTopR (hr : 0 < r) (x : Sq p q r)
    {t t' : ℕ} (ht : t < r) (ht' : t' < r) :
    shiftTopR (shiftTopR x t) t' = shiftTopR x t' := by
  refine eq_of_low_top rfl rfl rfl rfl ?_ ?_
  · rw [lowR_shiftTopR hr _ ht', lowR_shiftTopR hr x ht,
      lowR_shiftTopR hr x ht']
  · rw [topR_shiftTopR hr _ ht', topR_shiftTopR hr x ht']

/-- **行计数饱和 ⇒ 图册（`X` 侧）**：片在 `B` 顶平移下
封闭、片质量 `qr`、每行 `(i, δ)` 非空 ⇒ `AtlasSliceX`。
`pr` 行每行轨道 `≥ q` 点、总 `pqr`，故每行恰为轨道。 -/
theorem atlasSliceX_of_shiftQ_row (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)} {u : ℕ} (hu : u < p)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q, shiftTopQ x j ∈ X)
    (hmass : ∑ h : Haddr q r, foldWeight X u h = (q : ℚ) * r)
    (hrow : ∀ i < p, ∀ δ < r, ∃ x ∈ X, lowP x = u ∧
      topP x = i ∧ lowR x = δ) :
    AtlasSliceX X u := by
  classical
  set F := X.filter fun x => lowP x = u with hFdef
  set row : ℕ → ℕ → Finset (Sq p q r) := fun i δ =>
    F.filter fun x => topP x = i ∧ lowR x = δ with hrowdef
  have hcardF : F.card = p * q * r :=
    slice_card_eq_of_mass hp.pos hmass
  have hsumrow : ∑ i ∈ range p, ∑ δ ∈ range r, (row i δ).card =
      p * q * r := by
    rw [← hcardF, card_eq_sum_card_fiberwise
      (s := F) (t := range p ×ˢ range r)
      (f := fun x => (topP x, lowR x))
      (fun x _ => mem_product.mpr
        ⟨mem_range.mpr (topP_lt hp.pos x),
          mem_range.mpr (lowR_lt hr.pos x)⟩), Finset.sum_product]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro δ _
    congr 1
  have horbit : ∀ i < p, ∀ δ < r, ∃ x ∈ X, lowP x = u ∧
      topP x = i ∧ lowR x = δ ∧
      (range q).image (shiftTopQ x) ⊆ row i δ ∧
      ((range q).image (shiftTopQ x)).card = q := by
    intro i hi δ hδ
    obtain ⟨x, hx, hxu, hxi, hxδ⟩ := hrow i hi δ hδ
    refine ⟨x, hx, hxu, hxi, hxδ, ?_, ?_⟩
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
      rw [mem_range] at hj
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨hshift x hx hxu j hj, hxu⟩, hxi, hxδ⟩
    · rw [card_image_of_injOn, card_range]
      intro j hj j' hj' hEq
      simp only [mem_coe, mem_range] at hj hj'
      have h := congrArg topQ hEq
      rwa [topQ_shiftTopQ hq.pos x hj,
        topQ_shiftTopQ hq.pos x hj'] at h
  have hrowge : ∀ i < p, ∀ δ < r, q ≤ (row i δ).card := by
    intro i hi δ hδ
    obtain ⟨x, -, -, -, -, hsub, hcard⟩ := horbit i hi δ hδ
    have hle := card_le_card hsub
    omega
  have hroweq : ∀ i < p, ∀ δ < r, (row i δ).card = q := by
    intro i hi δ hδ
    by_contra hne
    have hgt : q < (row i δ).card :=
      lt_of_le_of_ne (hrowge i hi δ hδ) (Ne.symm hne)
    have hsumlt : ∑ i' ∈ range p, ∑ δ' ∈ range r, q <
        ∑ i' ∈ range p, ∑ δ' ∈ range r, (row i' δ').card := by
      apply Finset.sum_lt_sum
      · intro i' hi'
        rw [mem_range] at hi'
        apply Finset.sum_le_sum
        intro δ' hδ'
        exact hrowge i' hi' δ' (mem_range.mp hδ')
      · refine ⟨i, mem_range.mpr hi, ?_⟩
        apply Finset.sum_lt_sum
        · intro δ' hδ'
          exact hrowge i hi δ' (mem_range.mp hδ')
        · exact ⟨δ, mem_range.mpr hδ, hgt⟩
    rw [hsumrow] at hsumlt
    have hcount : ∑ i' ∈ range p, ∑ δ' ∈ range r, q =
        p * q * r := by
      rw [Finset.sum_congr rfl (fun i' _ => by
        rw [Finset.sum_const, card_range, smul_eq_mul]),
        Finset.sum_const, card_range, smul_eq_mul]
      ring
    omega
  intro i hi δ hδ
  obtain ⟨x, hx, hxu, hxi, hxδ, hsub, hcard⟩ := horbit i hi δ hδ
  have hrow_eq : (range q).image (shiftTopQ x) = row i δ :=
    eq_of_subset_of_card_le hsub (by rw [hroweq i hi δ hδ, hcard])
  have hmem_row : ∀ z ∈ X, lowP z = u → topP z = i →
      lowR z = δ → z ∈ (range q).image (shiftTopQ x) := by
    intro z hz hzu hzi hzδ
    rw [hrow_eq]
    exact mem_filter.mpr
      ⟨mem_filter.mpr ⟨hz, hzu⟩, hzi, hzδ⟩
  refine ⟨lowQ x, lowQ_lt hq.pos x, ?_, ?_⟩
  · intro z hz hzu hzi hzδ
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (hmem_row z hz hzu hzi hzδ)
    rw [mem_range] at hj
    exact lowQ_shiftTopQ hq.pos x hj
  · intro j hj
    refine ⟨shiftTopQ x j, ⟨hshift x hx hxu j hj, hxu, hxi, hxδ,
      topQ_shiftTopQ hq.pos x hj, lowQ_shiftTopQ hq.pos x hj⟩, ?_⟩
    intro z hz
    obtain ⟨hzX, hzu, hzi, hzδ, hzj, -⟩ := hz
    obtain ⟨j', hj', rfl⟩ := mem_image.mp (hmem_row z hzX hzu hzi hzδ)
    rw [mem_range] at hj'
    rw [topQ_shiftTopQ hq.pos x hj'] at hzj
    rw [hzj]

/-- **行计数饱和 ⇒ 图册（`Y` 侧镜像）**。 -/
theorem atlasSliceY_of_shiftR_row (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {Y : Finset (Sq p q r)} {s : ℕ} (hs : s < p)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r, shiftTopR y t ∈ Y)
    (hmass : ∑ h : Haddr q r, foldWeight Y s h = (q : ℚ) * r)
    (hrow : ∀ i < p, ∀ b < q, ∃ y ∈ Y, lowP y = s ∧
      topP y = i ∧ lowQ y = b) :
    AtlasSliceY Y s := by
  classical
  set F := Y.filter fun y => lowP y = s with hFdef
  set row : ℕ → ℕ → Finset (Sq p q r) := fun i b =>
    F.filter fun y => topP y = i ∧ lowQ y = b with hrowdef
  have hcardF : F.card = p * q * r :=
    slice_card_eq_of_mass hp.pos hmass
  have hsumrow : ∑ i ∈ range p, ∑ b ∈ range q, (row i b).card =
      p * q * r := by
    rw [← hcardF, card_eq_sum_card_fiberwise
      (s := F) (t := range p ×ˢ range q)
      (f := fun y => (topP y, lowQ y))
      (fun y _ => mem_product.mpr
        ⟨mem_range.mpr (topP_lt hp.pos y),
          mem_range.mpr (lowQ_lt hq.pos y)⟩), Finset.sum_product]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro b _
    congr 1
  have horbit : ∀ i < p, ∀ b < q, ∃ y ∈ Y, lowP y = s ∧
      topP y = i ∧ lowQ y = b ∧
      (range r).image (shiftTopR y) ⊆ row i b ∧
      ((range r).image (shiftTopR y)).card = r := by
    intro i hi b hb
    obtain ⟨y, hy, hys, hyi, hyb⟩ := hrow i hi b hb
    refine ⟨y, hy, hys, hyi, hyb, ?_, ?_⟩
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      rw [mem_range] at ht
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨hshift y hy hys t ht, hys⟩, hyi, hyb⟩
    · rw [card_image_of_injOn, card_range]
      intro t ht t' ht' hEq
      simp only [mem_coe, mem_range] at ht ht'
      have h := congrArg topR hEq
      rwa [topR_shiftTopR hr.pos y ht,
        topR_shiftTopR hr.pos y ht'] at h
  have hrowge : ∀ i < p, ∀ b < q, r ≤ (row i b).card := by
    intro i hi b hb
    obtain ⟨y, -, -, -, -, hsub, hcard⟩ := horbit i hi b hb
    have hle := card_le_card hsub
    omega
  have hroweq : ∀ i < p, ∀ b < q, (row i b).card = r := by
    intro i hi b hb
    by_contra hne
    have hgt : r < (row i b).card :=
      lt_of_le_of_ne (hrowge i hi b hb) (Ne.symm hne)
    have hsumlt : ∑ i' ∈ range p, ∑ b' ∈ range q, r <
        ∑ i' ∈ range p, ∑ b' ∈ range q, (row i' b').card := by
      apply Finset.sum_lt_sum
      · intro i' hi'
        rw [mem_range] at hi'
        apply Finset.sum_le_sum
        intro b' hb'
        exact hrowge i' hi' b' (mem_range.mp hb')
      · refine ⟨i, mem_range.mpr hi, ?_⟩
        apply Finset.sum_lt_sum
        · intro b' hb'
          exact hrowge i hi b' (mem_range.mp hb')
        · exact ⟨b, mem_range.mpr hb, hgt⟩
    rw [hsumrow] at hsumlt
    have hcount : ∑ i' ∈ range p, ∑ b' ∈ range q, r =
        p * q * r := by
      rw [Finset.sum_congr rfl (fun i' _ => by
        rw [Finset.sum_const, card_range, smul_eq_mul]),
        Finset.sum_const, card_range, smul_eq_mul]
      ring
    omega
  intro i hi b hb
  obtain ⟨y, hy, hys, hyi, hyb, hsub, hcard⟩ := horbit i hi b hb
  have hrow_eq : (range r).image (shiftTopR y) = row i b :=
    eq_of_subset_of_card_le hsub (by rw [hroweq i hi b hb, hcard])
  have hmem_row : ∀ z ∈ Y, lowP z = s → topP z = i →
      lowQ z = b → z ∈ (range r).image (shiftTopR y) := by
    intro z hz hzs hzi hzb
    rw [hrow_eq]
    exact mem_filter.mpr
      ⟨mem_filter.mpr ⟨hz, hzs⟩, hzi, hzb⟩
  refine ⟨lowR y, lowR_lt hr.pos y, ?_, ?_⟩
  · intro z hz hzs hzi hzb
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (hmem_row z hz hzs hzi hzb)
    rw [mem_range] at ht
    exact lowR_shiftTopR hr.pos y ht
  · intro t ht
    refine ⟨shiftTopR y t, ⟨hshift y hy hys t ht, hys, hyi, hyb,
      topR_shiftTopR hr.pos y ht, lowR_shiftTopR hr.pos y ht⟩, ?_⟩
    intro z hz
    obtain ⟨hzY, hzs, hzi, hzb, hzt, -⟩ := hz
    obtain ⟨t', ht', rfl⟩ := mem_image.mp (hmem_row z hzY hzs hzi hzb)
    rw [mem_range] at ht'
    rw [topR_shiftTopR hr.pos y ht'] at hzt
    rw [hzt]

/-- **unitless 片 `B` 顶平移封闭（`X` 侧）**：立方
`P/Q` 线并 + 片无单位 ⇒ 片点在 `Q` 线上。 -/
theorem slice_shiftTopQ_of_unitless (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)} {u : ℕ}
    (hLU : ∀ b < q, ∀ c < r, LineUnionPQ (cube X u b c))
    (hunitless : ∀ h : Haddr q r, foldWeight X u h ≠ 1)
    {x : Sq p q r} (hx : x ∈ X) (hxu : lowP x = u)
    {j : ℕ} (hj : j < q) : shiftTopQ x j ∈ X := by
  classical
  obtain ⟨lines, hline, -, hSeq⟩ :=
    hLU (lowQ x) (lowQ_lt hq.pos x) (lowR x) (lowR_lt hr.pos x)
  have hxcube : x ∈ cube X u (lowQ x) (lowR x) :=
    mem_filter.mpr ⟨hx, hxu, rfl, rfl⟩
  rw [hSeq] at hxcube
  obtain ⟨ℓ, hℓ, hxℓ⟩ := mem_biUnion.mp hxcube
  have hℓsub : ℓ ⊆ X := by
    intro z hz
    have : z ∈ cube X u (lowQ x) (lowR x) := by
      rw [hSeq]
      exact mem_biUnion.mpr ⟨ℓ, hℓ, hz⟩
    exact (mem_filter.mp this).1
  rcases hline ℓ hℓ with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exfalso
    apply hunitless (shiftTopP z 0).2
    have hz' : shiftTopP z 0 ∈ X :=
      hℓsub (mem_image.mpr ⟨0, mem_range.mpr hp.pos, rfl⟩)
    have hz'cube : shiftTopP z 0 ∈ cube X u (lowQ x) (lowR x) := by
      rw [hSeq]
      exact mem_biUnion.mpr ⟨lineP z, hℓ,
        mem_image.mpr ⟨0, mem_range.mpr hp.pos, rfl⟩⟩
    have hz'low : lowP (shiftTopP z 0) = u :=
      (mem_filter.mp hz'cube).2.1
    have hline' : ∀ i < p, shiftTopP (shiftTopP z 0) i ∈ X := by
      intro i hi
      rw [shiftTopP_shiftTopP hp.pos z hi hp.pos]
      exact hℓsub (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)
    have h := (foldWeight_eq_one_iff_line hp.pos hz').mpr hline'
    rwa [hz'low] at h
  · obtain ⟨j₀, hj₀, hjx⟩ := mem_image.mp hxℓ
    rw [mem_range] at hj₀
    apply hℓsub
    refine mem_image.mpr ⟨j, mem_range.mpr hj, ?_⟩
    rw [← hjx, shiftTopQ_shiftTopQ hq.pos z hj₀ hj]

/-- **unitless 片 `C` 顶平移封闭（`Y` 侧镜像）**。 -/
theorem slice_shiftTopR_of_unitless (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {Y : Finset (Sq p q r)} {s : ℕ}
    (hLU : ∀ b < q, ∀ c < r, LineUnionPR (cube Y s b c))
    (hunitless : ∀ h : Haddr q r, foldWeight Y s h ≠ 1)
    {y : Sq p q r} (hy : y ∈ Y) (hys : lowP y = s)
    {t : ℕ} (ht : t < r) : shiftTopR y t ∈ Y := by
  classical
  obtain ⟨lines, hline, -, hSeq⟩ :=
    hLU (lowQ y) (lowQ_lt hq.pos y) (lowR y) (lowR_lt hr.pos y)
  have hycube : y ∈ cube Y s (lowQ y) (lowR y) :=
    mem_filter.mpr ⟨hy, hys, rfl, rfl⟩
  rw [hSeq] at hycube
  obtain ⟨ℓ, hℓ, hyℓ⟩ := mem_biUnion.mp hycube
  have hℓsub : ℓ ⊆ Y := by
    intro z hz
    have : z ∈ cube Y s (lowQ y) (lowR y) := by
      rw [hSeq]
      exact mem_biUnion.mpr ⟨ℓ, hℓ, hz⟩
    exact (mem_filter.mp this).1
  rcases hline ℓ hℓ with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exfalso
    apply hunitless (shiftTopP z 0).2
    have hz' : shiftTopP z 0 ∈ Y :=
      hℓsub (mem_image.mpr ⟨0, mem_range.mpr hp.pos, rfl⟩)
    have hz'cube : shiftTopP z 0 ∈ cube Y s (lowQ y) (lowR y) := by
      rw [hSeq]
      exact mem_biUnion.mpr ⟨lineP z, hℓ,
        mem_image.mpr ⟨0, mem_range.mpr hp.pos, rfl⟩⟩
    have hz'low : lowP (shiftTopP z 0) = s :=
      (mem_filter.mp hz'cube).2.1
    have hline' : ∀ i < p, shiftTopP (shiftTopP z 0) i ∈ Y := by
      intro i hi
      rw [shiftTopP_shiftTopP hp.pos z hi hp.pos]
      exact hℓsub (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)
    have h := (foldWeight_eq_one_iff_line hp.pos hz').mpr hline'
    rwa [hz'low] at h
  · obtain ⟨t₀, ht₀, hty⟩ := mem_image.mp hyℓ
    rw [mem_range] at ht₀
    apply hℓsub
    refine mem_image.mpr ⟨t, mem_range.mpr ht, ?_⟩
    rw [← hty, shiftTopR_shiftTopR hr.pos z ht₀ ht]

/-- **最小卡点（215 §5 后半 rank-one 全局化，未证）**：
与 `GraphAtlasRankOne215` 同上下文，额外带本批已证输入——
对岸单位图质量均匀、错误一元硬序、图片非正确/错误一元
（正确一元经 6A 图册关闭）、unitless 片顶平移封闭
（行非空 ⇒ 图册已证）⇒ 图册形。剩余纸稿步：两岸单位图
rank-one 配对迫使图片正确一元、unitless 片 `A` 顶行非空。 -/
def GraphAtlasRankOne11 : Prop :=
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
      (q < r → ∀ u < p, ∀ c < r, massLowR X u c = q) →
      (r < q → ∀ s < p, ∀ b < q, massLowQ Y s b = r) →
      (∀ u < p,
        ((∃ c₀ < r, SliceLowRUnary X u c₀ ∧ r < q ∧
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
            (∀ x ∈ X, lowP x = u → lowQ x = b₀ ∨ lowR x = c₀) ∧
            ¬ SliceLowQUnary X u b₀ ∧
            ¬ SliceLowRUnary X u c₀) ∨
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
                  ((c + r * t : ℕ) : ZMod (r ^ 2)))) ∧
            ∀ x ∈ X, lowP x = u → ∀ j < q, shiftTopQ x j ∈ X) →
        AtlasSliceX X u) ∧
      (∀ s < p,
        ((∃ b₀ < q, SliceLowQUnary Y s b₀ ∧ q < r ∧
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
            (∀ y ∈ Y, lowP y = s → lowQ y = b₀ ∨ lowR y = c₀) ∧
            ¬ SliceLowRUnary Y s c₀ ∧
            ¬ SliceLowQUnary Y s b₀) ∨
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
                  ((c + r * 0 : ℕ) : ZMod (r ^ 2)))) ∧
            ∀ y ∈ Y, lowP y = s → ∀ t < r, shiftTopR y t ∈ Y) →
        AtlasSliceY Y s)

/-- **最小卡点（215 §6 周期出口行非空，未证）**：
与 `AtlasCrossPeriodRow215` 同上下文，周期侧结论只剩行非空
（行恒定经本批行计数饱和图册 + 10A 行恒定等价导出），
交叉侧图册不变。剩余纸稿步：§6 `A` 顶标签全覆盖
迫使每行非空、交叉锚侧图册形导出。 -/
def AtlasCrossPeriodRow11 : Prop :=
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
      (PeriodQ X → ∀ u < p, ∀ i < p, ∀ δ < r,
        ∃ x ∈ X, lowP x = u ∧ topP x = i ∧ lowR x = δ) ∧
      (PeriodR Y → ∀ s < p, ∀ i < p, ∀ b < q,
        ∃ y ∈ Y, lowP y = s ∧ topP y = i ∧ lowQ y = b) ∧
      (CrossAnchor Y → ∀ s < p, AtlasSliceY Y s) ∧
      (CrossAnchor X → ∀ u < p, AtlasSliceX X u)


/-! ## 4. 216 开关：合并权重两值公式 + 缩减 -/

/-- `range p` 中顶标签落入 `U` 的个数 `= U.card`。 -/
theorem card_filter_range_mem_fin {U : Finset (Fin p)} :
    ((range p).filter fun i => ∃ hi : i < p,
      (⟨i, hi⟩ : Fin p) ∈ U).card = U.card := by
  classical
  apply Finset.card_bij
    (fun i hi => (⟨i, mem_range.mp (mem_filter.mp hi).1⟩ : Fin p))
  · intro i hi
    obtain ⟨hi2, hU⟩ := (mem_filter.mp hi).2
    exact hU
  · intro i _ i' _ hEq
    exact congrArg Fin.val hEq
  · intro i hiU
    exact ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt,
      ⟨i.isLt, by simpa using hiU⟩⟩, Fin.eta i _⟩

/-- **开关折叠权重逐 `j` 公式**：开关立方（朝向 `U, V`）
在 `(j, t)` 的折叠权重。 -/
theorem foldWeight_switchCube (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hq2 : q = 2)
    {X : Finset (Sq p q r)} {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r)
    {U : Finset (Fin p)} {V : Finset (Fin r)}
    (hcube : cube X a b c = switchSetQ a b c U V)
    {j t : ℕ} (hj : j < q) (ht : t < r) :
    foldWeight X a (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
      if j = 0 then
        (if (⟨t, ht⟩ : Fin r) ∈ V then (U.card : ℚ) / p else 0)
      else if (⟨t, ht⟩ : Fin r) ∈ V then 0
      else ((p - U.card : ℕ) : ℚ) / p := by
  classical
  have hmem : ∀ i : ℕ, ∀ hi : i < p,
      (mkTop (p := p) (q := q) (r := r) a b c i j t ∈ X ↔
        (j = 0 ∧ (⟨i, hi⟩ : Fin p) ∈ U ∧
          (⟨t, ht⟩ : Fin r) ∈ V) ∨
        (j = 1 ∧ (⟨i, hi⟩ : Fin p) ∈ Uᶜ ∧
          (⟨t, ht⟩ : Fin r) ∈ Vᶜ)) := by
    intro i hi
    have h1 : mkTop (p := p) (q := q) (r := r) a b c i j t ∈ X ↔
        mkTop (p := p) (q := q) (r := r) a b c i j t ∈
          cube X a b c := by
      constructor
      · intro h
        exact mem_filter.mpr ⟨h, lowP_mkTop ha hi b c j t,
          lowQ_mkTop hb hj a c i t, lowR_mkTop hc ht a b i j⟩
      · intro h
        exact (mem_filter.mp h).1
    rw [h1, hcube]
    exact mem_switchSetQ_mkTop_iff (U := U) (V := V)
      (i := ⟨i, hi⟩) (t := ⟨t, ht⟩) ha hb hc (by omega) hj
  have hcount : foldCount X a (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
      ((range p).filter fun i =>
        mkTop (p := p) (q := q) (r := r) a b c i j t ∈ X).card :=
    foldCount_eq_card_filter_mkTop hp.pos hq.pos hr.pos
      ha hb hc hj ht
  unfold foldWeight
  rw [hcount]
  by_cases hj0 : j = 0
  · subst hj0
    by_cases htV : (⟨t, ht⟩ : Fin r) ∈ V
    · rw [if_pos rfl, if_pos htV]
      have hfilter : (range p).filter (fun i =>
            mkTop (p := p) (q := q) (r := r) a b c i 0 t ∈ X) =
          (range p).filter (fun i => ∃ hi : i < p,
            (⟨i, hi⟩ : Fin p) ∈ U) := by
        apply Finset.filter_congr
        intro i hi
        rw [mem_range] at hi
        rw [hmem i hi]
        constructor
        · rintro (⟨-, hU1, -⟩ | ⟨h, -, -⟩)
          · exact ⟨hi, hU1⟩
          · omega
        · intro hUex
          obtain ⟨hi2, hU2⟩ := hUex
          exact Or.inl ⟨rfl, hU2, htV⟩
      rw [hfilter, card_filter_range_mem_fin]
    · rw [if_pos rfl, if_neg htV]
      have hfilter : (range p).filter (fun i =>
            mkTop (p := p) (q := q) (r := r) a b c i 0 t ∈ X) =
          ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hi2, hmemX⟩ := mem_filter.mp hi
        rw [mem_range] at hi2
        rcases (hmem i hi2).mp hmemX with ⟨-, -, hV⟩ | ⟨h, -, -⟩
        · exact htV hV
        · omega
      rw [hfilter]
      simp
  · have hj1 : j = 1 := by omega
    subst hj1
    by_cases htV : (⟨t, ht⟩ : Fin r) ∈ V
    · rw [if_neg (by norm_num), if_pos htV]
      have hfilter : (range p).filter (fun i =>
            mkTop (p := p) (q := q) (r := r) a b c i 1 t ∈ X) =
          ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hi2, hmemX⟩ := mem_filter.mp hi
        rw [mem_range] at hi2
        rcases (hmem i hi2).mp hmemX with ⟨h, -, -⟩ | ⟨-, -, hV⟩
        · omega
        · exact (mem_compl.mp hV) htV
      rw [hfilter]
      simp
    · rw [if_neg (by norm_num), if_neg htV]
      have hfilter : (range p).filter (fun i =>
            mkTop (p := p) (q := q) (r := r) a b c i 1 t ∈ X) =
          (range p).filter (fun i => ∃ hi : i < p,
            (⟨i, hi⟩ : Fin p) ∈ Uᶜ) := by
        apply Finset.filter_congr
        intro i hi
        rw [mem_range] at hi
        rw [hmem i hi]
        constructor
        · rintro (⟨h, -, -⟩ | ⟨-, hU1, -⟩)
          · omega
          · exact ⟨hi, hU1⟩
        · intro hUex
          obtain ⟨hi2, hU2⟩ := hUex
          exact Or.inr ⟨rfl, hU2, mem_compl.mpr htV⟩
      rw [hfilter, card_filter_range_mem_fin, card_compl,
        Fintype.card_fin]

/-- **开关合并权重两值公式**：两种朝向同式——
`λ(t) = |U|/p`（`t ∈ V`）或 `(p - |U|)/p`（`t ∉ V`）。 -/
theorem lamX_switchCube (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hq2 : q = 2)
    {X : Finset (Sq p q r)} {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r)
    {U : Finset (Fin p)} {V : Finset (Fin r)}
    (hcube : cube X a b c = switchSetQ a b c U V ∨
      cube X a b c = switchSetQ a b c Uᶜ Vᶜ)
    {t : ℕ} (ht : t < r) :
    lamX X a b c t =
      if (⟨t, ht⟩ : Fin r) ∈ V then (U.card : ℚ) / p
      else ((p - U.card : ℕ) : ℚ) / p := by
  classical
  subst hq2
  have hsum : lamX X a b c t =
      foldWeight X a (((b + 2 * 0 : ℕ) : ZMod (2 ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) +
      foldWeight X a (((b + 2 * 1 : ℕ) : ZMod (2 ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
    unfold lamX
    norm_num [Finset.sum_range_succ]
  rcases hcube with hcube | hcube
  · rw [hsum,
      foldWeight_switchCube hp hq hr rfl ha hb hc hcube
        (by norm_num) ht,
      foldWeight_switchCube hp hq hr rfl ha hb hc hcube
        (by norm_num) ht]
    by_cases htV : (⟨t, ht⟩ : Fin r) ∈ V <;>
      simp [htV]
  · rw [hsum,
      foldWeight_switchCube hp hq hr rfl ha hb hc hcube
        (by norm_num) ht,
      foldWeight_switchCube hp hq hr rfl ha hb hc hcube
        (by norm_num) ht]
    by_cases htV : (⟨t, ht⟩ : Fin r) ∈ V
    · have hV : (⟨t, ht⟩ : Fin r) ∉ Vᶜ :=
        fun h => (mem_compl.mp h) htV
      have hcard : p - Uᶜ.card = U.card := by
        rw [card_compl, Fintype.card_fin]
        have := card_le_univ U
        rw [Fintype.card_fin] at this
        omega
      simp [htV, hV, hcard]
    · have hV : (⟨t, ht⟩ : Fin r) ∈ Vᶜ := mem_compl.mpr htV
      have hcard : (Uᶜ.card : ℚ) = ((p - U.card : ℕ) : ℚ) := by
        have hcc : Uᶜ.card = p - U.card := by
          rw [card_compl, Fintype.card_fin]
        rw [hcc]
      simp [htV, hV, hcard]

/-- **开关两值不等**：`p` 奇素数 ⇒
`|U|/p ≠ (p - |U|)/p`。 -/
theorem switch_two_values_ne (hp : p.Prime) (hp2 : p ≠ 2)
    (U : Finset (Fin p)) :
    (U.card : ℚ) / p ≠ ((p - U.card : ℕ) : ℚ) / p := by
  intro hEq
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hle : U.card ≤ p := by
    have := card_le_univ U
    rwa [Fintype.card_fin] at this
  have h : (U.card : ℚ) = p - U.card := by
    have h2 : ((p - U.card : ℕ) : ℚ) = p - U.card := by
      rw [Nat.cast_sub hle]
    rw [h2] at hEq
    exact mul_right_cancel₀ hp0 ((div_eq_div_iff hp0 hp0).mp hEq)
  have hnat : p = 2 * U.card := by
    have h3 : (p : ℚ) = 2 * U.card := by linarith [h]
    exact_mod_cast h3
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  omega

/-- **最小卡点（216 §3 二元小包，未证）**：与
`SwitchPeriodSmall216` 同上下文，额外带本批已证输入——
开关合并权重两值公式且两值不等、`Y` 立方 `P/Q` 线并、
`Y` 无交叉锚、cap 饱和逐 bin——⇒ 矛盾。剩余纸稿步：
二元 active 折叠 + §3 小包（`d = 1` 奇尺寸 /
`d = 2` 共指标）。 -/
def SwitchPeriodSmall11 : Prop :=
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
        (∀ t : ℕ, ∀ ht : t < r, lamX X a b c t =
          if (⟨t, ht⟩ : Fin r) ∈ V then (U.card : ℚ) / p
          else ((p - U.card : ℕ) : ℚ) / p) →
        ((U.card : ℚ) / p ≠ ((p - U.card : ℕ) : ℚ) / p) →
        (∀ a' < p, ∀ b' < q, ∀ c' < r,
          LineUnionPQ (cube Y a' b' c')) →
        (¬ CrossAnchor Y) →
        ((∀ s < p, ∑ h : Haddr q r, foldWeight Y s h =
            (q : ℚ) ^ 2 * r) →
          ∀ s < p, ∀ b' < q, ∀ c' < r,
            ∑ t ∈ range r, foldWeight Y s
              (((b' + q * 0 : ℕ) : ZMod (q ^ 2)),
                ((c' + r * t : ℕ) : ZMod (r ^ 2))) = 1) →
        False


/-- **缩减蕴含（215 图册）**：`GraphAtlasRankOne11 ⇒
GraphAtlasRankOne215`。正确一元图片经 6A 图册关闭、
错误一元硬序、unitless 平移封闭、质量均匀全真证供给。 -/
theorem graphAtlasRankOne215_of_11
    (hcore : GraphAtlasRankOne11) : GraphAtlasRankOne215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
    hgraphX hgraphY
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  have hmassX : ∀ u < p, ∑ h : Haddr q r, foldWeight X u h =
      (q : ℚ) * r := fun u hu =>
    slice_mass_eq_of_card hp hs hPY hcard hu
  have hmassY : ∀ s < p, ∑ h : Haddr q r, foldWeight Y s h =
      (q : ℚ) * r := fun s hslt =>
    slice_mass_eq_of_card hp hs.symm hPX hcardY hslt
  obtain ⟨hGX, hGY⟩ := hcore hp hq hr hpq hpr hqr hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX hncrossY
    hgraphX hgraphY
    (fun hlt => by
      obtain ⟨s, hslt, b₀, hb₀, c₀, hc₀, hgraph⟩ := hgraphY
      exact massLowR_uniform_of_graphY hp hq hr hpq hpr hlt hs
        hmassX hb₀ hc₀ hgraph)
    (fun hlt => by
      obtain ⟨u, hu, b₀, hb₀, c₀, hc₀, hgraph⟩ := hgraphX
      exact massLowQ_uniform_of_graphX hp hq hr hpq hpr hlt hs
        hmassY hb₀ hc₀ hgraph)
  constructor
  · intro u hu hcase
    rcases hcase with ⟨c₀, hc₀, hunary, hord, hpair⟩ |
      ⟨b₀, hb₀, c₀, hc₀, hgraph, hcross⟩ |
      ⟨hunitless, hinv, hbin⟩
    · apply hGX u hu
      refine Or.inl ⟨c₀, hc₀, hunary, ?_, hord, hpair⟩
      rcases lt_trichotomy r q with h | h | h
      · exact h
      · exact absurd h.symm hqr
      · exact absurd hunary (not_lowR_unary_of_mass hp.pos
          hq.pos hr.pos hnRX hc₀ (hmassX u hu) h)
    · by_cases hcorr : SliceLowQUnary X u b₀
      · exact atlasSliceX_of_lowQ_unary hp.pos hq.pos hr.pos
          hnRX hu hb₀ hcorr (hmassX u hu)
      · by_cases hwrong : SliceLowRUnary X u c₀
        · obtain ⟨t₀, ht₀, hw₀⟩ := hgraph 0 hq.pos
          obtain ⟨x₀, hx₀, hx₀low, hx₀addr, hx₀line⟩ :=
            exists_mem_of_foldWeight_eq_one hp.pos hw₀
          have hmass_in : r < q → ∀ b < q, massLowQ X u b = r :=
            fun hlt => wrongUnaryX_massLowQ_uniform hp hq hr hpq
              hpr hqr hs hLUy hPX hPY hnQY hcard hncY hncrossY
              hlt hu hwrong ⟨x₀, hx₀, hx₀low, hx₀line⟩
          obtain ⟨hord, hpair⟩ := wrongX_slice_ordinary hp hq hr
            hpq hqr hs hLUx hPY hnRX hcard hu hc₀ hwrong hmass_in
          apply hGX u hu
          refine Or.inl ⟨c₀, hc₀, hwrong, ?_, hord, hpair⟩
          rcases lt_trichotomy r q with h | h | h
          · exact h
          · exact absurd h.symm hqr
          · exact absurd hwrong (not_lowR_unary_of_mass hp.pos
              hq.pos hr.pos hnRX hc₀ (hmassX u hu) h)
        · exact hGX u hu (Or.inr (Or.inl
            ⟨b₀, hb₀, c₀, hc₀, hgraph, hcross, hcorr, hwrong⟩))
    · exact hGX u hu (Or.inr (Or.inr ⟨⟨hunitless, hinv, hbin⟩,
        fun x hx hxu j hj => slice_shiftTopQ_of_unitless hp hq
          hr (fun b hb c hc => hLUx u hu b hb c hc) hunitless
          hx hxu hj⟩))
  · intro s hslt hcase
    rcases hcase with ⟨b₀, hb₀, hunary, hord, hpair⟩ |
      ⟨b₀, hb₀, c₀, hc₀, hgraph, hcross⟩ |
      ⟨hunitless, hinv, hbin⟩
    · apply hGY s hslt
      refine Or.inl ⟨b₀, hb₀, hunary, ?_, hord, hpair⟩
      rcases lt_trichotomy q r with h | h | h
      · exact h
      · exact absurd h hqr
      · exact absurd hunary (not_lowQ_unary_of_mass hp.pos
          hq.pos hr.pos hnQY hb₀ (hmassY s hslt) h)
    · by_cases hcorr : SliceLowRUnary Y s c₀
      · exact atlasSliceY_of_lowR_unary hp.pos hq.pos hr.pos
          hnQY hslt hc₀ hcorr (hmassY s hslt)
      · by_cases hwrong : SliceLowQUnary Y s b₀
        · obtain ⟨j₀, hj₀, hw₀⟩ := hgraph 0 hr.pos
          obtain ⟨y₀, hy₀, hy₀low, hy₀addr, hy₀line⟩ :=
            exists_mem_of_foldWeight_eq_one hp.pos hw₀
          have hmass_in : q < r → ∀ c < r, massLowR Y s c = q :=
            fun hlt => wrongUnaryY_massLowR_uniform hp hq hr hpq
              hpr hqr hs hLUx hPX hPY hnRX hcard hncX hncrossX
              hlt hslt hwrong ⟨y₀, hy₀, hy₀low, hy₀line⟩
          obtain ⟨hord, hpair⟩ := wrongY_slice_ordinary hp hq hr
            hpr hqr hs hLUy hPX hnQY hcard hslt hb₀ hwrong
            hmass_in
          apply hGY s hslt
          refine Or.inl ⟨b₀, hb₀, hwrong, ?_, hord, hpair⟩
          rcases lt_trichotomy q r with h | h | h
          · exact h
          · exact absurd h hqr
          · exact absurd hwrong (not_lowQ_unary_of_mass hp.pos
              hq.pos hr.pos hnQY hb₀ (hmassY s hslt) h)
        · exact hGY s hslt (Or.inr (Or.inl
            ⟨b₀, hb₀, c₀, hc₀, hgraph, hcross, hcorr, hwrong⟩))
    · exact hGY s hslt (Or.inr (Or.inr ⟨⟨hunitless, hinv, hbin⟩,
        fun y hy hys t ht => slice_shiftTopR_of_unitless hp hq
          hr (fun b hb c hc => hLUy s hslt b hb c hc) hunitless
          hy hys ht⟩))

/-- **缩减蕴含（215 交叉周期）**：`AtlasCrossPeriodRow11 ⇒
AtlasCrossPeriodRow215`。周期侧行恒定经行计数饱和图册
+ 10A 等价导出；交叉侧图册不变。 -/
theorem atlasCrossPeriodRow215_of_11
    (hcore : AtlasCrossPeriodRow11) :
    AtlasCrossPeriodRow215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hnormal
    hgraphX hgraphY hmassRX hmassQY
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  have hmassX : ∀ u < p, ∑ h : Haddr q r, foldWeight X u h =
      (q : ℚ) * r := fun u hu =>
    slice_mass_eq_of_card hp hs hPY hcard hu
  have hmassY : ∀ s < p, ∑ h : Haddr q r, foldWeight Y s h =
      (q : ℚ) * r := fun s hslt =>
    slice_mass_eq_of_card hp hs.symm hPX hcardY hslt
  obtain ⟨hrowX, hrowY, hcrossY, hcrossX⟩ :=
    hcore hp hq hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY
      hnRX hnQY hcard hncX hncY hnormal hgraphX hgraphY
      hmassRX hmassQY
  refine ⟨?_, ?_, hcrossY, hcrossX⟩
  · intro hper u hu
    exact rowConst_of_atlasSliceX hq
      (atlasSliceX_of_shiftQ_row hp hq hr hu
        (fun x hx _ j hj => hper x hx j hj) (hmassX u hu)
        (fun i hi δ hδ => hrowX hper u hu i hi δ hδ))
  · intro hper s hslt
    exact rowConst_of_atlasSliceY hr
      (atlasSliceY_of_shiftR_row hp hq hr hslt
        (fun y hy _ t ht => hper y hy t ht) (hmassY s hslt)
        (fun i hi b hb => hrowY hper s hslt i hi b hb))

/-- **缩减蕴含（216 开关）**：`SwitchPeriodSmall11 ⇒
SwitchPeriodSmall216`。合并权重公式、两值不等、`Y` 线并、
无交叉锚、cap 饱和全真证供给。 -/
theorem switchPeriodSmall216_of_11
    (hcore : SwitchPeriodSmall11) : SwitchPeriodSmall216 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr hq2 X Y hs hfmX hfmY
    hfpX hfpY hPX hPY hRX hnQX hQY hnRY hperY hnoA
    a ha b hb c hc U V hV hV' hcube hd hbin hcap hinv hunitless
  apply hcore hp hq hr hpq hpr hqr hq2 hs hfmX hfmY hfpX hfpY
    hPX hPY hRX hnQX hQY hnRY hperY hnoA a ha b hb c hc U V
    hV hV' hcube hd hbin hcap hinv hunitless
  · intro t ht
    exact lamX_switchCube hp hq hr hq2 ha hb hc hcube ht
  · exact switch_two_values_ne hp (by
      intro h
      exact hpq (by rw [h, hq2])) U
  · exact lineUnionPQ_cube_Y_of_switch_context hp hq hr hpq
      hpr hqr hq2 hs hfpX hnRY
  · rintro ⟨y, hy, -, -, hyline, -⟩
    exact hnoA ⟨y, hy, hyline⟩
  · intro hmass s hslt b' hb' c' hc'
    exact hcap s hslt b' hb' 0 (by omega) c' hc' (hmass s hslt)


/-! ## 5. 真调用例（含 2）与验收 -/

/-- 例（含 `p = 2`，`Sq 2 3 5`）：全集合并权重
`lamX = 3`，经 `lamX` 定义 + `foldWeight_univ`。 -/
theorem example_lamX_univ_235 :
    lamX (Finset.univ : Finset (Sq 2 3 5)) 0 0 0 0 = 3 := by
  unfold lamX
  rw [Finset.sum_congr rfl (fun j _ =>
    foldWeight_univ (by norm_num) (by norm_num) _)]
  norm_num

/-- 例（含 `q = 2`，`Sq 3 2 5`）：开关立方合并权重两值
公式真调用 `lamX_switchCube` + `cube_switchSetQ_self`。 -/
theorem example_lamX_switch_325 :
    lamX (switchSetQ (p := 3) (q := 2) (r := 5) 0 0 0
        {0} {0, 1}) 0 0 0 0 = 1 / 3 ∧
      lamX (switchSetQ (p := 3) (q := 2) (r := 5) 0 0 0
        {0} {0, 1}) 0 0 0 2 = 2 / 3 := by
  have hcube : cube (switchSetQ (p := 3) (q := 2) (r := 5)
        0 0 0 {0} {0, 1}) 0 0 0 =
      switchSetQ (p := 3) (q := 2) (r := 5) 0 0 0 {0} {0, 1} :=
    cube_switchSetQ_self (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) {0} {0, 1}
  constructor
  · rw [lamX_switchCube (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num)
      (by norm_num) (Or.inl hcube) (by norm_num : (0:ℕ) < 5)]
    norm_num
  · rw [lamX_switchCube (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num)
      (by norm_num) (Or.inl hcube) (by norm_num : (2:ℕ) < 5)]
    norm_num

#check @lamX
#check @lamY
#check @lamX_uniform_of_moments
#check @lamY_uniform_of_moments
#check @false_of_lamX_uniform_unit
#check @false_of_lamY_uniform_unit
#check @WrongUnarySingleTop215
#check @wrongUnaryLambda215_of_singleTop
#check @atlasSliceX_of_shiftQ_row
#check @atlasSliceY_of_shiftR_row
#check @slice_shiftTopQ_of_unitless
#check @slice_shiftTopR_of_unitless
#check @GraphAtlasRankOne11
#check @graphAtlasRankOne215_of_11
#check @AtlasCrossPeriodRow11
#check @atlasCrossPeriodRow215_of_11
#check @lamX_switchCube
#check @switch_two_values_ne
#check @SwitchPeriodSmall11
#check @switchPeriodSmall216_of_11
#check @example_lamX_univ_235
#check @example_lamX_switch_325

#print axioms lamX_uniform_of_moments
#print axioms lamY_uniform_of_moments
#print axioms wrongUnaryLambda215_of_singleTop
#print axioms atlasSliceX_of_shiftQ_row
#print axioms atlasSliceY_of_shiftR_row
#print axioms slice_shiftTopQ_of_unitless
#print axioms slice_shiftTopR_of_unitless
#print axioms graphAtlasRankOne215_of_11
#print axioms atlasCrossPeriodRow215_of_11
#print axioms lamX_switchCube
#print axioms switch_two_values_ne
#print axioms switchPeriodSmall216_of_11
#print axioms example_lamX_univ_235
#print axioms example_lamX_switch_325
