module

public import PaqBRC.SquareBatch77A2

@[expose] public section

/-!
# 三平方 batch78 线 A2：note-220 §4 all-active（+ §3 triple 镜像）

归一化坐标沿 77A2：`(p,q,r) = (F,D,E)`，`r < p < q`，
见证切片 `b`（`lowQ = b`）profile active（每 `topQ` 层
`tableW ≤ 1`、层和 `k`、表在 `(lowP,lowR)` 恒定）。
77A2 已证 product 图（used 层 `topP` 只依赖 `lowP`、
`topR` 只依赖 `lowR`）与 bundle pair 取向（两 used 层
或 `topP` 逐点全异、或 `topR` 逐点全异）。

本文件（边写边编、Modal）：
1. 切片内无 triple 对 ⇒ exact pair 取向（恰一横向坐标
   图全同、另一逐点全异）⇒ whole-bundle 取向统一
   （全 bundle 共 `topP` 图且 `topR` 两两逐点异，或
   共 `topR` 图且 `topP` 两两逐点异）。pairwise
   graph-coordinate intersection 的实际形。
2. cross-slice mixed-label 比较：`Y_P/Y_R` 比较点
   `topQ` 异 ⇒ 相对系数定位（`lowP/lowR` 全阶过滤 +
   `q` 系数分离）⇒ 每 `(a,c)` 立方 mixed moment
   跨切片 `b` 全等。
3. moment 全等（一切非零频率）⇒ upper table 差
   additive；等总量 0/1 表差 additive 的排除
   （matching 形消费 4C；行/列支撑形 `k < r` 与
   `k = r` full/proper）。
残余在文末精确登记，不冒充 all-active 全闭。
无新 supply Prop、无 sorry/新公理、不改原签名。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch78A2

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. exact pair 取向与 whole-bundle 统一 -/

/-- 切片 `b` 内无 triple 对的实际形：同立方两点
`topQ` 异 ⇒ `topP` 同或 `topR` 同。 -/
abbrev NoTripleSlice (X : Finset (Sq p q r)) (b : ℕ) : Prop :=
  ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
    topQ x ≠ topQ x' → topP x = topP x' ∨ topR x = topR x'

/-- **exact pair 取向**（220 §4 pair-only 支）：active
切片 product 图 + 切片内无 triple 对 ⇒ 两 used 层
恰一横向图全同、另一逐点全异。77A2
`active_pair_orientation` 给一坐标逐点全异；
另一坐标若某立方异则该立方 triple，矛盾。 -/
theorem exact_pair_orientation_of_no_triple
    {X : Finset (Sq p q r)} {b : ℕ}
    (hnoQ : ¬ PureTopQ X)
    (hgraphP : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ a < p, ∀ c < r, ∀ c' < r,
        ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c', topQ x' = j → topP x = topP x')
    (hgraphR : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ c < r, ∀ a < p, ∀ a' < p,
        ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a' b c, topQ x' = j → topR x = topR x')
    (hlayer : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ a < p, ∀ c < r, ∃ x ∈ cube X a b c, topQ x = j)
    (hnotriple : NoTripleSlice X b)
    {j j' : ℕ} (hj : j < q) (hj' : j' < q)
    (hjW : SquareBatch5C.tableW X b j 0 0 = 1)
    (hj'W : SquareBatch5C.tableW X b j' 0 0 = 1)
    (hjj' : j ≠ j') :
    ((∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topP x = topP x') ∧
      (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topR x ≠ topR x')) ∨
    ((∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topR x = topR x') ∧
      (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topP x ≠ topP x')) := by
  rcases SquareBatch77A2.active_pair_orientation hnoQ hgraphP
      hgraphR hlayer hj hj' hjW hj'W hjj' with hPdiff | hRdiff
  · -- topP 逐点全异 ⇒ topR 全同（否则 triple）
    right
    refine ⟨fun a ha c hc x hx hxQ x' hx' hx'Q => ?_, hPdiff⟩
    rcases hnotriple a ha c hc x hx x' hx'
        (by rw [hxQ, hx'Q]; exact hjj') with h | h
    · exact absurd h (hPdiff a ha c hc x hx hxQ x' hx' hx'Q)
    · exact h
  · left
    refine ⟨fun a ha c hc x hx hxQ x' hx' hx'Q => ?_, hRdiff⟩
    rcases hnotriple a ha c hc x hx x' hx'
        (by rw [hxQ, hx'Q]; exact hjj') with h | h
    · exact h
    · exact absurd h (hRdiff a ha c hc x hx hxQ x' hx' hx'Q)

/-- **whole-bundle 取向统一**（220 §4）：active 切片
无 triple 对、至少两 used 层 ⇒ 或全 bundle 共
`topP` 图（任意两 used 层 `topP` 全同、`topR`
逐点全异），或共 `topR` 图（镜像）。pairwise
graph-coordinate intersection：`(0,0)` 立方坐标值
两两恰一坐标同 ⇒ 全同 `topP` 或全同 `topR`
（否则异 `topP` 者与异 `topR` 者两坐标皆异）；
product 图把 `(0,0)` 的同/异传到一切 `(a,c)`。 -/
theorem whole_bundle_orientation_of_no_triple
    {X : Finset (Sq p q r)} {b : ℕ}
    (hnoQ : ¬ PureTopQ X)
    (hgraphP : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ a < p, ∀ c < r, ∀ c' < r,
        ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c', topQ x' = j → topP x = topP x')
    (hgraphR : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ c < r, ∀ a < p, ∀ a' < p,
        ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a' b c, topQ x' = j → topR x = topR x')
    (hlayer : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ a < p, ∀ c < r, ∃ x ∈ cube X a b c, topQ x = j)
    (hnotriple : NoTripleSlice X b)
    {j₀ j₁ : ℕ} (hj₀ : j₀ < q) (hj₁ : j₁ < q)
    (hj₀W : SquareBatch5C.tableW X b j₀ 0 0 = 1)
    (hj₁W : SquareBatch5C.tableW X b j₁ 0 0 = 1)
    (hj₀₁ : j₀ ≠ j₁) :
    (∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ j' < q, SquareBatch5C.tableW X b j' 0 0 = 1 → j ≠ j' →
      (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topP x = topP x') ∧
      (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topR x ≠ topR x')) ∨
    (∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ j' < q, SquareBatch5C.tableW X b j' 0 0 = 1 → j ≠ j' →
      (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topR x = topR x') ∧
      (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topP x ≠ topP x')) := by
  classical
  have hexact : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ j' < q, SquareBatch5C.tableW X b j' 0 0 = 1 → j ≠ j' →
      ((∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
          ∀ x' ∈ cube X a b c, topQ x' = j' → topP x = topP x') ∧
        (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
          ∀ x' ∈ cube X a b c, topQ x' = j' → topR x ≠ topR x')) ∨
      ((∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
          ∀ x' ∈ cube X a b c, topQ x' = j' → topR x = topR x') ∧
        (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
          ∀ x' ∈ cube X a b c, topQ x' = j' → topP x ≠ topP x')) :=
    fun j hj hjW j' hj' hj'W hjj' =>
      exact_pair_orientation_of_no_triple hnoQ hgraphP hgraphR
        hlayer hnotriple hj hj' hjW hj'W hjj'
  -- 基对型决定全型：若某对异型，与基对成员比较得矛盾。
  -- 用 (0,0) 点坐标值表述：Pval/Rval。
  obtain ⟨x₀, hx₀, hx₀Q⟩ := hlayer j₀ hj₀ hj₀W 0 (NeZero.pos p)
    0 (NeZero.pos r)
  -- 对 used j，(0,0) 点的 topP/topR 与基点比较
  have hcmp : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      j ≠ j₀ →
      ∀ x ∈ cube X 0 b 0, topQ x = j →
      (topP x = topP x₀ ∧ topR x ≠ topR x₀) ∨
      (topR x = topR x₀ ∧ topP x ≠ topP x₀) := by
    intro j hj hjW hjj₀ x hx hxQ
    rcases hexact j hj hjW j₀ hj₀ hj₀W hjj₀ with h | h
    · exact Or.inl ⟨h.1 0 (NeZero.pos p) 0 (NeZero.pos r) x hx
        hxQ x₀ hx₀ hx₀Q, h.2 0 (NeZero.pos p) 0 (NeZero.pos r) x
        hx hxQ x₀ hx₀ hx₀Q⟩
    · exact Or.inr ⟨h.1 0 (NeZero.pos p) 0 (NeZero.pos r) x hx
        hxQ x₀ hx₀ hx₀Q, h.2 0 (NeZero.pos p) 0 (NeZero.pos r) x
        hx hxQ x₀ hx₀ hx₀Q⟩
  by_cases hPall : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ x ∈ cube X 0 b 0, topQ x = j → topP x = topP x₀
  · left
    intro j hj hjW j' hj' hj'W hjj'
    rcases hexact j hj hjW j' hj' hj'W hjj' with h | h
    · exact h
    · exfalso
      obtain ⟨x, hx, hxQ⟩ := hlayer j hj hjW 0 (NeZero.pos p) 0
        (NeZero.pos r)
      obtain ⟨x', hx', hx'Q⟩ := hlayer j' hj' hj'W 0
        (NeZero.pos p) 0 (NeZero.pos r)
      exact h.2 0 (NeZero.pos p) 0 (NeZero.pos r) x hx hxQ x' hx'
        hx'Q ((hPall j hj hjW x hx hxQ).trans
          (hPall j' hj' hj'W x' hx' hx'Q).symm)
  · -- 某 used 层 topP 异于基 ⇒ 其 topR 同基；
    -- 其余 used 层若 topR 异于基则 topP 同基，
    -- 与该层两坐标皆异矛盾 ⇒ 全 topR 同基
    push Not at hPall
    obtain ⟨j₂, hj₂, hj₂W, x₂, hx₂, hx₂Q, hP₂⟩ := hPall
    have hj₂₀ : j₂ ≠ j₀ := fun he => hP₂
      (hgraphP j₀ hj₀ hj₀W 0 (NeZero.pos p) 0 (NeZero.pos r)
        0 (NeZero.pos r) x₂ hx₂ (he ▸ hx₂Q) x₀ hx₀ hx₀Q)
    have hR₂ : topR x₂ = topR x₀ := by
      rcases hcmp j₂ hj₂ hj₂W hj₂₀ x₂ hx₂ hx₂Q with h | h
      · exact absurd h.1 hP₂
      · exact h.1
    have hRall : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
        ∀ x ∈ cube X 0 b 0, topQ x = j → topR x = topR x₀ := by
      intro j hj hjW x hx hxQ
      by_cases hjj₀ : j = j₀
      · exact hgraphR j₀ hj₀ hj₀W 0 (NeZero.pos r) 0 (NeZero.pos p)
          0 (NeZero.pos p) x hx (hjj₀ ▸ hxQ) x₀ hx₀ hx₀Q
      · rcases hcmp j hj hjW hjj₀ x hx hxQ with h | h
        · -- topP 同基、topR 异基：与 j₂ 比较两坐标皆异
          exfalso
          by_cases hjj₂ : j = j₂
          · exact hP₂ ((hgraphP j₂ hj₂ hj₂W 0
              (NeZero.pos p) 0 (NeZero.pos r) 0 (NeZero.pos r) x₂
              hx₂ hx₂Q x hx (hjj₂ ▸ hxQ)).trans h.1)
          · rcases hexact j hj hjW j₂ hj₂ hj₂W hjj₂ with h' | h'
            · exact hP₂ ((h'.1 0 (NeZero.pos p) 0 (NeZero.pos r)
                  x hx hxQ x₂ hx₂ hx₂Q).symm.trans h.1)
            · exact h.2 ((h'.1 0 (NeZero.pos p) 0 (NeZero.pos r)
                x hx hxQ x₂ hx₂ hx₂Q).trans hR₂)
        · exact h.1
    right
    intro j hj hjW j' hj' hj'W hjj'
    rcases hexact j hj hjW j' hj' hj'W hjj' with h | h
    · exfalso
      obtain ⟨x, hx, hxQ⟩ := hlayer j hj hjW 0 (NeZero.pos p) 0
        (NeZero.pos r)
      obtain ⟨x', hx', hx'Q⟩ := hlayer j' hj' hj'W 0
        (NeZero.pos p) 0 (NeZero.pos r)
      exact h.2 0 (NeZero.pos p) 0 (NeZero.pos r) x hx hxQ x' hx'
        hx'Q ((hRall j hj hjW x hx hxQ).trans
          (hRall j' hj' hj'W x' hx' hx'Q).symm)
    · exact h


/-! ## 2. cross-slice mixed-label 比较（相对系数定位） -/

/-- **comparer 相位分解（P 臂 vs R 臂）**：`yP` 低位
`(t,0,0)`、`yR` 低位 `(0,0,t')`，`x` 在列
`lowP = a, lowR = c` 上时 Gram 项 = 列常数 ×
`(ζ_q^w)^{lowQ x} (ζ_p^t)^{topP x}
(ζ_r^{r-t'})^{topR x}`，`w = topQ yP + q - topQ yR`。
P/R 两轴满阶差过滤后只剩 `lowQ` 的 q 阶相位——
cross-slice 系数分离的实际入口（220 §4 mixed
moment 跨切片全等）。 -/
theorem gram_term_armPR {yP yR x : Sq p q r} {t t' a c : ℕ}
    (ht : t < p) (ht'0 : 0 < t') (ht' : t' < r)
    (hP : lowP yP = t) (hPQ : lowQ yP = 0)
    (hPR : lowR yP = 0)
    (hRP : lowP yR = 0) (hRQ : lowQ yR = 0)
    (hR : lowR yR = t')
    (hxP : lowP x = a) (hxR : lowR x = c) :
    star (productChar x yR) * productChar x yP =
      (ZMod.stdAddChar ((yP.1 - yR.1) *
          ((a : ℕ) : ZMod (p ^ 2))) *
        ZMod.stdAddChar ((yP.2.2 - yR.2.2) *
          ((c : ℕ) : ZMod (r ^ 2)))) *
      ((ZMod.stdAddChar (1 : ZMod q) ^
          (topQ yP + q - topQ yR)) ^ lowQ x *
        ((ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^
            topR x)) := by
  have hcoordP : star (ZMod.stdAddChar (x.1 * yR.1)) *
        ZMod.stdAddChar (x.1 * yP.1) =
      ZMod.stdAddChar ((yP.1 - yR.1) *
          ((a : ℕ) : ZMod (p ^ 2))) *
        (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x := by
    rw [star_stdAddChar_mul,
      show x.1 * yP.1 - x.1 * yR.1 = (yP.1 - yR.1) * x.1 by
        ring,
      stdAddChar_mul_cube (yP.1 - yR.1) x.1 hxP,
      SquareBatch75B10.sub_val_mod_of_low_zero hRP hP ht]
    rfl
  have hcoordQ : star (ZMod.stdAddChar (x.2.1 * yR.2.1)) *
        ZMod.stdAddChar (x.2.1 * yP.2.1) =
      (ZMod.stdAddChar (1 : ZMod q) ^
          (topQ yP + q - topQ yR)) ^ lowQ x := by
    rw [star_stdAddChar_mul,
      show x.2.1 * yP.2.1 - x.2.1 * yR.2.1 =
        (yP.2.1 - yR.2.1) * x.2.1 by ring,
      SquareBatch5C.sub_eq_cast_mul (NeZero.pos q)
        yR.2.1 yP.2.1 hRQ hPQ,
      stdAddChar_top_mul]
    simp only [lowQ, topQ, ← pow_mul, mul_comm]
  have hcoordR : star (ZMod.stdAddChar (x.2.2 * yR.2.2)) *
        ZMod.stdAddChar (x.2.2 * yP.2.2) =
      ZMod.stdAddChar ((yP.2.2 - yR.2.2) *
          ((c : ℕ) : ZMod (r ^ 2))) *
        (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^ topR x := by
    rw [star_stdAddChar_mul,
      show x.2.2 * yP.2.2 - x.2.2 * yR.2.2 =
        (yP.2.2 - yR.2.2) * x.2.2 by ring,
      stdAddChar_mul_cube (yP.2.2 - yR.2.2) x.2.2 hxR,
      SquareBatch5C.sub_val_mod_eq yR.2.2 yP.2.2 hPR
        (by show 0 < lowR yR; rw [hR]; exact ht'0)
        (by show lowR yR < r; rw [hR]; exact ht'),
      show yR.2.2.val % r = t' from hR]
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

/-- **cross-slice mixed moment 全等**（220 §4）：
actual 谱对中 P 臂点 `yP`（低位 `(t,0,0)`，`t≠0`）
与 R 臂点 `yR`（低位 `(0,0,t')`，`t'≠0`）若
`topQ` 异，则每 `(a,c)` 立方 mixed moment
`∑_{x∈cube a b c} (ζ_p^t)^{topP x}
(ζ_r^{r-t'})^{topR x}` 与切片 `b` 无关。
相对定位：`lowR/lowP` 全阶 Gram 过滤定列，
`q` 系数分离（`w = topQ yP+q-topQ yR` 不被 `q`
整除）分切片。 -/
theorem cross_slice_moment_eq_of_comparer
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {yP yR : Sq p q r} (hyP : yP ∈ Y) (hyR : yR ∈ Y)
    {t t' : ℕ} (ht0 : t ≠ 0) (ht : t < p)
    (ht'0 : t' ≠ 0) (ht' : t' < r)
    (hP : lowP yP = t) (hPQ : lowQ yP = 0)
    (hPR : lowR yP = 0)
    (hRP : lowP yR = 0) (hRQ : lowQ yR = 0)
    (hR : lowR yR = t')
    (htopQ : topQ yP ≠ topQ yR)
    {a c : ℕ} (ha : a < p) (hc : c < r)
    {b b' : ℕ} (hb : b < q) (hb' : b' < q) :
    (∑ x ∈ cube X a b c,
        (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^
            topR x) =
    ∑ x ∈ cube X a b' c,
        (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^
            topR x := by
  classical
  set S := (X.filter fun x => lowR x = c).filter
    fun x => lowP x = a with hSdef
  set w := topQ yP + q - topQ yR with hwdef
  have hyne : yR ≠ yP := by
    intro h
    apply ht0
    rw [← hP, ← h, hRP]
  have hgram : Selector.gram productChar S yR yP = 0 :=
    gram_filter_lowP hp hq hr hpq hpr
      (gram_filter_lowR hp hq hr hpr hqr
        (hs.orthogonal yR hyR yP hyP hyne)
        (by rw [hR, hPR]; exact ht'0) hc)
      (by rw [hRP, hP]; exact Ne.symm ht0) ha
  set C : ℂ := ZMod.stdAddChar ((yP.1 - yR.1) *
        ((a : ℕ) : ZMod (p ^ 2))) *
      ZMod.stdAddChar ((yP.2.2 - yR.2.2) *
        ((c : ℕ) : ZMod (r ^ 2))) with hCdef
  have hCne : C ≠ 0 :=
    mul_ne_zero (stdAddChar_ne_zero _) (stdAddChar_ne_zero _)
  set M : ℕ → ℂ := fun b =>
    ∑ x ∈ cube X a b c,
      (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x *
        (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^ topR x
    with hMdef
  have hsum : ∑ b ∈ range q,
      (ZMod.stdAddChar (1 : ZMod q) ^ w) ^ b * M b = 0 := by
    have hterm : ∀ x ∈ S,
        star (productChar x yR) * productChar x yP =
          C * ((ZMod.stdAddChar (1 : ZMod q) ^ w) ^ lowQ x *
            ((ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x *
              (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^
                topR x)) := by
      intro x hx
      rw [hSdef] at hx
      simp only [mem_filter] at hx
      exact gram_term_armPR ht (Nat.pos_of_ne_zero ht'0) ht'
        hP hPQ hPR hRP hRQ hR hx.2 hx.1.2
    have h0 : C * (∑ b ∈ range q,
        (ZMod.stdAddChar (1 : ZMod q) ^ w) ^ b * M b) = 0 := by
      have hgroup : (∑ x ∈ S,
          (ZMod.stdAddChar (1 : ZMod q) ^ w) ^ lowQ x *
            ((ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x *
              (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^
                topR x)) =
          ∑ b ∈ range q,
            (ZMod.stdAddChar (1 : ZMod q) ^ w) ^ b * M b := by
        rw [← sum_fiberwise_of_maps_to (g := lowQ) (t := range q)
          (fun x _ => mem_range.mpr (lowQ_lt hq.pos x))]
        apply sum_congr rfl
        intro b _
        have hfilter : S.filter (fun x => lowQ x = b) =
            cube X a b c := by
          ext x
          simp only [hSdef, cube, mem_filter]
          tauto
        rw [hfilter, hMdef]
        simp only []
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro x hx
        have hxQ : lowQ x = b := (mem_filter.mp hx).2.2.1
        rw [hxQ]
      have hgram' := hgram
      unfold Selector.gram at hgram'
      rw [sum_congr rfl hterm, ← Finset.mul_sum, hgroup]
        at hgram'
      exact hgram'
    exact (mul_eq_zero.mp h0).resolve_left hCne
  haveI : NeZero (p * r) :=
    ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne r)⟩
  have hMmem : ∀ b < q, M b ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (p * r))} : Set ℂ) := by
    intro b _
    rw [hMdef]
    simp only []
    apply sum_mem
    intro x _
    rw [← pow_mul, ← pow_mul]
    exact mul_mem
      (zeta_pow_mem_adjoin (dvd_mul_right p r) _)
      (zeta_pow_mem_adjoin (dvd_mul_left r p) _)
  exact coeff_eq_of_prime_sum hq
    (Nat.Coprime.mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
      ((Nat.coprime_primes hq hr).mpr hqr))
    M hMmem w
    (by
      intro hdvd
      have hlt : w < 2 * q := by
        have h1 := topQ_lt hq.pos yP
        have h2 := topQ_lt hq.pos yR
        omega
      have hpos : 0 < w := by
        have h2 := topQ_lt hq.pos yR
        omega
      obtain ⟨m, hm⟩ := hdvd
      have hm2 : m < 2 := by
        by_contra hcon
        push Not at hcon
        have : q * 2 ≤ q * m := Nat.mul_le_mul_left q hcon
        omega
      interval_cases m
      · omega
      · simp at hm
        omega)
    hsum hb hb'


/-! ## 3. upper table 与 additive 差 -/

/-- 立方 upper table（Nat 索引）：`(topP, topR)` 计数。 -/
def upperTableNat (X : Finset (Sq p q r)) (a b c u v : ℕ) :
    ℤ :=
  ((cube X a b c).filter
    fun x => topP x = u ∧ topR x = v).card

/-- 立方 upper table（Fin 索引）。 -/
def upperTable (X : Finset (Sq p q r)) (a b c : ℕ) :
    Fin p → Fin r → ℤ :=
  fun u v => upperTableNat X a b c u.val v.val

/-- upper table 0/1（纯顶 Q-free：同 `topP/topR`
两点或同点或纯顶 Q）。 -/
theorem upperTableNat_zero_or_one {X : Finset (Sq p q r)}
    (hnoQ : ¬ PureTopQ X) (a b c u v : ℕ) :
    upperTableNat X a b c u v = 0 ∨
      upperTableNat X a b c u v = 1 := by
  classical
  unfold upperTableNat
  by_cases hcard : ((cube X a b c).filter
      fun x => topP x = u ∧ topR x = v).card ≤ 1
  · interval_cases h : ((cube X a b c).filter
        fun x => topP x = u ∧ topR x = v).card
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])
  · exfalso
    push Not at hcard
    obtain ⟨x, hx, x', hx', hxx'⟩ := one_lt_card.mp hcard
    obtain ⟨hxC, hxP, hxR⟩ := mem_filter.mp hx
    obtain ⟨hx'C, hx'P, hx'R⟩ := mem_filter.mp hx'
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hxC
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'C
    by_cases hQ : topQ x = topQ x'
    · apply hxx'
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [coordP_eq_cast, coordP_eq_cast, hx1, hx'1, hxP,
          hx'P]
      · rw [coordQ_eq_cast, coordQ_eq_cast, hx2, hx'2, hQ]
      · rw [coordR_eq_cast, coordR_eq_cast, hx3, hx'3, hxR,
          hx'R]
    · exact hnoQ ⟨x, hxX, x', hx'X,
        by rw [coordP_eq_cast, coordP_eq_cast, hx1, hx'1, hxP,
          hx'P],
        by rw [coordR_eq_cast, coordR_eq_cast, hx3, hx'3, hxR,
          hx'R],
        by rw [hx2, hx'2], hQ⟩

/-- upper table 总量 = 立方基数。 -/
theorem upperTable_sum (hp : 0 < p) (hr : 0 < r)
    (X : Finset (Sq p q r)) (a b c : ℕ) :
    (∑ u, ∑ v, upperTable X a b c u v) =
      (cube X a b c).card := by
  classical
  have hcard : (cube X a b c).card =
      ∑ u ∈ range p, ∑ v ∈ range r,
        ((cube X a b c).filter
          fun x => topP x = u ∧ topR x = v).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := topP) (t := range p)
      (fun x _ => mem_range.mpr (topP_lt hp x))]
    apply sum_congr rfl
    intro u _
    rw [Finset.card_eq_sum_card_fiberwise
      (f := topR) (t := range r)
      (s := (cube X a b c).filter fun x => topP x = u)
      (fun x _ => mem_range.mpr (topR_lt hr x))]
    apply sum_congr rfl
    intro v _
    congr 1
    ext x
    simp only [mem_filter]
    tauto
  unfold upperTable upperTableNat
  rw [Fin.sum_univ_eq_sum_range
    (fun u => ∑ v : Fin r, (((cube X a b c).filter
      fun x => topP x = u ∧ topR x = v.val).card : ℤ)) p,
    hcard, Nat.cast_sum]
  apply sum_congr rfl
  intro u _
  rw [Fin.sum_univ_eq_sum_range
    (fun v => (((cube X a b c).filter
      fun x => topP x = u ∧ topR x = v).card : ℤ)) r,
    Nat.cast_sum]

/-- 立方 moment 分组为 upper table Fourier 和。 -/
theorem cube_moment_eq_table_fourier
    (hp : p.Prime) (hr : r.Prime)
    (X : Finset (Sq p q r)) (a b c t w : ℕ) :
    (∑ x ∈ cube X a b c,
        (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ topR x) =
    ∑ u ∈ range p, ∑ v ∈ range r,
      (upperTableNat X a b c u v : ℂ) *
        (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ u *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ v := by
  classical
  rw [← sum_fiberwise_of_maps_to
    (g := fun x => (topP x, topR x))
    (t := range p ×ˢ range r) (s := cube X a b c)
    (fun x _ => mem_product.mpr
      ⟨mem_range.mpr (topP_lt hp.pos x),
        mem_range.mpr (topR_lt hr.pos x)⟩),
    sum_product]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have hfilter : (cube X a b c).filter
        (fun x => (topP x, topR x) = (u, v)) =
      (cube X a b c).filter
        (fun x => topP x = u ∧ topR x = v) := by
    ext x
    simp only [mem_filter, Prod.mk.injEq, and_assoc]
  rw [hfilter]
  rw [sum_congr rfl (g := fun _ =>
      (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ u *
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ v)
    (fun x hx => by
      obtain ⟨-, hxP, hxR⟩ := mem_filter.mp hx
      rw [hxP, hxR]),
    sum_const, nsmul_eq_mul]
  unfold upperTableNat
  push_cast
  ring

/-- **moment 全等 ⇒ upper table 差 additive**
（220 §3/§4）：一切非零频率 `(t,t')` 立方 mixed
moment 跨切片全等（cross-slice 比较器逐频率供给；
某频率无 `topQ` 异比较器即 same-topQ 支，见残余
登记）⇒ 两 upper table 差 additive。5C mixed
contrast 分离真消费。 -/
theorem additive_diff_of_moment_eq
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    {X : Finset (Sq p q r)} {a c b b' : ℕ}
    (hmoment : ∀ t : ℕ, t ≠ 0 → t < p → ∀ t' : ℕ,
      t' ≠ 0 → t' < r →
      (∑ x ∈ cube X a b c,
          (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x *
            (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^
              topR x) =
      ∑ x ∈ cube X a b' c,
          (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x *
            (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^
              topR x) :
    ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ, ∀ u v,
      upperTable X a b' c u v - upperTable X a b c u v =
        α u + β v := by
  classical
  set Δ : ℕ → ℕ → ℤ := fun u v =>
    upperTableNat X a b' c u v - upperTableNat X a b c u v
    with hΔdef
  have hcontrast : ∀ u < p, ∀ u' < p, ∀ v < r, ∀ v' < r,
      Δ u v - Δ u' v - Δ u v' + Δ u' v' = 0 := by
    intro u hu u' hu' v hv v' hv'
    -- 取频率 t=1, t'=1（p,r ≥ 2；p=2 时 t=1 仍非零）
    have h1p : (1 : ℕ) ≠ 0 := one_ne_zero
    have h1plt : 1 < p := hp.one_lt
    have h1rlt : 1 < r := hr.one_lt
    have hmoment' := hmoment 1 h1p h1plt 1 h1p h1rlt
    rw [cube_moment_eq_table_fourier hp hr X a b c 1 (r - 1),
      cube_moment_eq_table_fourier hp hr X a b' c 1 (r - 1)]
      at hmoment'
    have hz : ∑ u ∈ range p, ∑ v ∈ range r,
        (Δ u v : ℂ) *
          (ZMod.stdAddChar (1 : ZMod p) ^ 1) ^ u *
            (ZMod.stdAddChar (1 : ZMod r) ^ (r - 1)) ^ v
        = 0 := by
      have heq : (∑ u ∈ range p, ∑ v ∈ range r,
            (Δ u v : ℂ) *
              (ZMod.stdAddChar (1 : ZMod p) ^ 1) ^ u *
                (ZMod.stdAddChar (1 : ZMod r) ^ (r - 1)) ^ v) =
          (∑ u ∈ range p, ∑ v ∈ range r,
            (upperTableNat X a b' c u v : ℂ) *
              (ZMod.stdAddChar (1 : ZMod p) ^ 1) ^ u *
                (ZMod.stdAddChar (1 : ZMod r) ^ (r - 1)) ^ v) -
          ∑ u ∈ range p, ∑ v ∈ range r,
            (upperTableNat X a b c u v : ℂ) *
              (ZMod.stdAddChar (1 : ZMod p) ^ 1) ^ u *
                (ZMod.stdAddChar (1 : ZMod r) ^ (r - 1)) ^ v := by
        rw [← Finset.sum_sub_distrib]
        apply sum_congr rfl
        intro u _
        rw [← Finset.sum_sub_distrib]
        apply sum_congr rfl
        intro v _
        show ((upperTableNat X a b' c u v -
            upperTableNat X a b c u v : ℤ) : ℂ) * _ * _ = _
        push_cast
        ring
      rw [heq, ← hmoment', sub_self]
    exact SquareBatch5C.mixed_contrast_eq_zero hp hr hpr
      (U := 1) (W := r - 1)
      (by
        intro hdvd
        have := Nat.le_of_dvd one_pos hdvd
        omega)
      (by
        intro hdvd
        have hlt : r - 1 < r := by omega
        have hpos : 0 < r - 1 := by omega
        exact absurd (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
          (by omega))
      hz hu hu' hv hv'
  refine ⟨fun u => Δ u.val 0,
    fun v => Δ 0 v.val - Δ 0 0, fun u v => ?_⟩
  have h := hcontrast u.val u.isLt 0 hp.pos v.val v.isLt 0
    hr.pos
  show Δ u.val v.val = Δ u.val 0 + (Δ 0 v.val - Δ 0 0)
  omega

/-- **等总量 additive 差排除**（220 §4 `k < E` 形）：
两 0/1 表每行每列有零、总量相等、差 additive
⇒ 两表相等。开关形（3A）+ 总量方程
`r|U| + p|V| = pr` 模 `p` 矛盾。 -/
theorem eq_of_additive_diff_of_row_col_zero
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    {A B : Fin p → Fin r → ℤ}
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    (hB : ∀ u v, B u v = 0 ∨ B u v = 1)
    (hArow : ∀ u, ∃ v, A u v = 0)
    (hAcol : ∀ v, ∃ u, A u v = 0)
    (hBrow : ∀ u, ∃ v, B u v = 0)
    (hBcol : ∀ v, ∃ u, B u v = 0)
    (htotal : (∑ u, ∑ v, B u v) = ∑ u, ∑ v, A u v)
    (hadd : ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ,
      ∀ u v, B u v - A u v = α u + β v) :
    A = B := by
  classical
  by_contra hne
  obtain ⟨U, V, hUne, hUne', hVne, hVne', hdiff⟩ :=
    SquareBatch3A.exists_switch_form_of_additive hA hB
      hArow hAcol hBrow hBcol hadd (fun he => hne he.symm)
  have hsum : (∑ u, ∑ v, (B u v - A u v)) = 0 := by
    rw [Finset.sum_congr rfl (fun u _ =>
      Finset.sum_sub_distrib (fun v => B u v) (fun v => A u v)),
      Finset.sum_sub_distrib, htotal, sub_self]
  rw [Finset.sum_congr rfl (fun u _ =>
    Finset.sum_congr rfl (fun v _ => hdiff u v))] at hsum
  have hUcard : 0 < U.card ∧ U.card < p := by
    constructor
    · exact Finset.card_pos.mpr hUne
    · have hlt : U.card < (univ : Finset (Fin p)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ U, hUne'⟩)
      simpa using hlt
  have hVcard : 0 < V.card ∧ V.card < r := by
    constructor
    · exact Finset.card_pos.mpr hVne
    · have hlt : V.card < (univ : Finset (Fin r)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ V, hVne'⟩)
      simpa using hlt
  have hcount : (r : ℤ) * U.card + p * V.card = p * r := by
    have h1 : ∀ u : Fin p, (∑ v : Fin r,
        ((if u ∈ U then (1 : ℤ) else 0) +
          (if v ∈ V then (1 : ℤ) else 0) - 1)) =
        r * (if u ∈ U then (1 : ℤ) else 0) + V.card - r := by
      intro u
      rw [Finset.sum_congr rfl (g := fun v =>
          (if u ∈ U then (1 : ℤ) else 0) +
            ((if v ∈ V then (1 : ℤ) else 0) - 1))
        (fun v _ => by ring),
        Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hVsum : (∑ v : Fin r,
          ((if v ∈ V then (1 : ℤ) else 0) - 1)) =
          V.card - r := by
        rw [Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.sum_boole]
        simp
      rw [hVsum]
      ring
    rw [Finset.sum_congr rfl (fun u _ => h1 u)] at hsum
    rw [Finset.sum_congr rfl (g := fun u =>
        r * (if u ∈ U then (1 : ℤ) else 0) +
          ((V.card : ℤ) - r)) (fun u _ => by ring),
      Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
    linarith
  have hdvd : (p : ℤ) ∣ r * U.card := by
    use r - V.card
    linarith
  have hdvdN : p ∣ r * U.card := by exact_mod_cast hdvd
  rcases (Nat.Prime.dvd_mul hp).mp hdvdN with h | h
  · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
  · have hle := Nat.le_of_dvd hUcard.1 h
    omega

/-- **`k = r` full 行 vs proper 列 additive 排除**
（220 §4 `k=E` full/proper）：`A` 满行（某行全 1、
余行全 0）、`B` 列支撑且总量 `r`、`r < p` ⇒
差不 additive。additive 迫 `B` 列元全等，总量
`0` 或 `p`，与 `0 < r < p` 矛盾。 -/
theorem not_additive_diff_full_row_col_support
    {m n : ℕ} (hmn : n < m) (hn : 2 ≤ n)
    {A B : Fin m → Fin n → ℤ}
    (hB : ∀ u v, B u v = 0 ∨ B u v = 1)
    {u₀ : Fin m} {v₁ : Fin n}
    (hArow : ∀ v, A u₀ v = 1)
    (hAother : ∀ u, u ≠ u₀ → ∀ v, A u v = 0)
    (hBcol : ∀ u, ∀ v, v ≠ v₁ → B u v = 0)
    (hBtotal : (∑ u, ∑ v, B u v) = n) :
    ¬ ∃ α : Fin m → ℤ, ∃ β : Fin n → ℤ,
      ∀ u v, B u v - A u v = α u + β v := by
  classical
  rintro ⟨α, β, hαβ⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v : Fin n, v ≠ v₁ := by
    by_contra hcon
    push Not at hcon
    have hcard : Fintype.card (Fin n) ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      rw [hcon a, hcon b]
    simp at hcard
    omega
  -- B 列元全等
  have hBeq : ∀ u, B u v₁ = B u₀ v₁ := by
    intro u
    by_cases hu : u = u₀
    · rw [hu]
    · have h1 := hαβ u v₀
      rw [hBcol u v₀ hv₀, hAother u hu v₀] at h1
      have h2 := hαβ u₀ v₀
      rw [hBcol u₀ v₀ hv₀, hArow v₀] at h2
      have h3 := hαβ u v₁
      rw [hAother u hu v₁] at h3
      have h4 := hαβ u₀ v₁
      rw [hArow v₁] at h4
      omega
  have hBsum : (∑ u, ∑ v, B u v) = m * B u₀ v₁ := by
    rw [Finset.sum_congr rfl (g := fun u => B u v₁)
      (fun u _ => by
        rw [Finset.sum_eq_single v₁
          (fun v _ hv => hBcol u v hv)
          (fun h => absurd (Finset.mem_univ v₁) h)]),
      Finset.sum_congr rfl (g := fun _ => B u₀ v₁)
      (fun u _ => hBeq u),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hBsum] at hBtotal
  rcases hB u₀ v₁ with h | h <;> rw [h] at hBtotal <;>
    simp at hBtotal <;> omega


/-! ## 4. 取向 ⇒ 表支撑；`k < r` / `k = r` 跨切片排除 -/

/-- **行支撑 vs 列支撑 additive 排除**（220 §4
`k < E`）：0/1 表 `A` 行支撑、`B` 列支撑、总量
同为 `k`、`2 ≤ k < p, k < r` ⇒ 差不 additive
（additive ⇒ 两表相等（§3），但支撑交至多一格、
总量 `≥ 2` 矛盾）。 -/
theorem not_additive_diff_row_col_support_of_lt
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    {A B : Fin p → Fin r → ℤ} {k : ℕ}
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    (hB : ∀ u v, B u v = 0 ∨ B u v = 1)
    {u₀ : Fin p} {v₁ : Fin r}
    (hArow : ∀ u, u ≠ u₀ → ∀ v, A u v = 0)
    (hBcol : ∀ u, ∀ v, v ≠ v₁ → B u v = 0)
    (hAtotal : (∑ u, ∑ v, A u v) = k)
    (hBtotal : (∑ u, ∑ v, B u v) = k)
    (hk2 : 2 ≤ k) (hkp : k < p) (hkr : k < r) :
    ¬ ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ,
      ∀ u v, B u v - A u v = α u + β v := by
  classical
  intro hadd
  have hp2 : 2 ≤ p := hp.two_le
  have hr2 : 2 ≤ r := hr.two_le
  have hArow0 : ∀ u, ∃ v, A u v = 0 := by
    intro u
    by_cases hu : u = u₀
    · rw [hu]
      by_contra hcon
      push Not at hcon
      have h1 : ∀ v, A u₀ v = 1 :=
        fun v => (hA u₀ v).resolve_left (hcon v)
      have htotal : (∑ u, ∑ v, A u v) = r := by
        rw [Finset.sum_eq_single u₀
          (fun u _ hu => Finset.sum_eq_zero
            (fun v _ => hArow u hu v))
          (fun h => absurd (Finset.mem_univ u₀) h),
          Finset.sum_congr rfl (fun v _ => h1 v)]
        simp
      rw [hAtotal] at htotal
      omega
    · exact ⟨⟨0, by omega⟩, hArow u hu _⟩
  have hAcol0 : ∀ v, ∃ u, A u v = 0 := by
    intro v
    obtain ⟨u, hu⟩ : ∃ u : Fin p, u ≠ u₀ := by
      by_contra hcon
      push Not at hcon
      have : Fintype.card (Fin p) ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        rw [hcon a, hcon b]
      simp at this
      omega
    exact ⟨u, hArow u hu v⟩
  have hBrow0 : ∀ u, ∃ v, B u v = 0 := by
    intro u
    obtain ⟨v, hv⟩ : ∃ v : Fin r, v ≠ v₁ := by
      by_contra hcon
      push Not at hcon
      have : Fintype.card (Fin r) ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        rw [hcon a, hcon b]
      simp at this
      omega
    exact ⟨v, hBcol u v hv⟩
  have hBcol0 : ∀ v, ∃ u, B u v = 0 := by
    intro v
    by_cases hv : v = v₁
    · rw [hv]
      by_contra hcon
      push Not at hcon
      have h1 : ∀ u, B u v₁ = 1 :=
        fun u => (hB u v₁).resolve_left (hcon u)
      have htotal : (∑ u, ∑ v, B u v) = p := by
        rw [Finset.sum_congr rfl (g := fun u => B u v₁)
          (fun u _ => Finset.sum_eq_single v₁
            (fun v _ hv => hBcol u v hv)
            (fun h => absurd (Finset.mem_univ v₁) h)),
          Finset.sum_congr rfl (fun u _ => h1 u)]
        simp
      rw [hBtotal] at htotal
      omega
    · exact ⟨⟨0, by omega⟩, hBcol _ v hv⟩
  have heq : A = B :=
    eq_of_additive_diff_of_row_col_zero hp hr hpr hA hB
      hArow0 hAcol0 hBrow0 hBcol0
      (by rw [hBtotal, hAtotal]) hadd
  have htotal1 : (∑ u, ∑ v, A u v) = A u₀ v₁ := by
    rw [Finset.sum_eq_single u₀
      (fun u _ hu => Finset.sum_eq_zero
        (fun v _ => hArow u hu v))
      (fun h => absurd (Finset.mem_univ u₀) h),
      Finset.sum_eq_single v₁
        (fun v _ hv => by
          have h := congrFun (congrFun heq u₀) v
          rw [hBcol u₀ v hv] at h
          exact h)
        (fun h => absurd (Finset.mem_univ v₁) h)]
  rw [hAtotal] at htotal1
  rcases hA u₀ v₁ with h | h <;> omega

/-- **`k = r` full 行 vs proper 列**（220 §4）：
`A` 行支撑总量 `r` ⇒ 满行；`B` 列支撑总量 `r`、
`r < p` ⇒ 差不 additive（§3 full/proper）。 -/
theorem not_additive_diff_row_col_support_of_eq
    (hrp : r < p) (hr2 : 2 ≤ r)
    {A B : Fin p → Fin r → ℤ}
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    (hB : ∀ u v, B u v = 0 ∨ B u v = 1)
    {u₀ : Fin p} {v₁ : Fin r}
    (hArow : ∀ u, u ≠ u₀ → ∀ v, A u v = 0)
    (hBcol : ∀ u, ∀ v, v ≠ v₁ → B u v = 0)
    (hAtotal : (∑ u, ∑ v, A u v) = r)
    (hBtotal : (∑ u, ∑ v, B u v) = r) :
    ¬ ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ,
      ∀ u v, B u v - A u v = α u + β v := by
  classical
  have hAfull : ∀ v, A u₀ v = 1 := by
    intro v
    by_contra hcon
    have hv0 : A u₀ v = 0 := (hA u₀ v).resolve_right hcon
    have hrow : (∑ v, A u₀ v) ≤ r - 1 := by
      have hsplit : (∑ v', A u₀ v') =
          ∑ v' ∈ Finset.univ.erase v, A u₀ v' := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
          hv0, add_zero]
      rw [hsplit]
      calc (∑ v' ∈ Finset.univ.erase v, A u₀ v')
          ≤ ∑ _v' ∈ Finset.univ.erase v, (1 : ℤ) :=
            Finset.sum_le_sum (fun v' _ => by
              rcases hA u₀ v' with h | h <;> omega)
        _ = r - 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem
              (Finset.mem_univ v), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
            rw [Nat.cast_sub (by omega : 1 ≤ r)]
            simp
    have htotal : (∑ u, ∑ v, A u v) = ∑ v, A u₀ v := by
      rw [Finset.sum_eq_single u₀
        (fun u _ hu => Finset.sum_eq_zero
          (fun v _ => hArow u hu v))
        (fun h => absurd (Finset.mem_univ u₀) h)]
    omega
  exact not_additive_diff_full_row_col_support hrp hr2 hB
    hAfull hArow hBcol hBtotal

/-! ## 5. triple-only intermediate 镜像（matching 表） -/

/-- triple 立方（`topP/topR` 皆单射）upper table
行和 `≤ 1`。 -/
theorem upperTable_rowsum_le_one_of_injP
    (hr : 0 < r) {X : Finset (Sq p q r)} {a b c : ℕ}
    (hinj : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      x ≠ x' → topP x ≠ topP x')
    (u : Fin p) :
    (∑ v, upperTable X a b c u v) ≤ 1 := by
  classical
  have hsum : (∑ v, upperTable X a b c u v) =
      ((cube X a b c).filter fun x => topP x = u.val).card := by
    unfold upperTable upperTableNat
    rw [Fin.sum_univ_eq_sum_range
      (fun v => (((cube X a b c).filter
        fun x => topP x = u.val ∧ topR x = v).card : ℤ)) r,
      ← Nat.cast_sum]
    congr 1
    rw [Finset.card_eq_sum_card_fiberwise
      (f := topR) (t := range r)
      (s := (cube X a b c).filter fun x => topP x = u.val)
      (fun x _ => mem_range.mpr (topR_lt hr x))]
    apply sum_congr rfl
    intro v _
    congr 1
    ext x
    simp only [mem_filter]
    tauto
  rw [hsum]
  by_contra hgt
  push Not at hgt
  have hcard : 2 ≤ ((cube X a b c).filter
      fun x => topP x = u.val).card := by exact_mod_cast hgt
  obtain ⟨x, hx, x', hx', hxx'⟩ := one_lt_card.mp hcard
  obtain ⟨hxC, hxP⟩ := mem_filter.mp hx
  obtain ⟨hx'C, hx'P⟩ := mem_filter.mp hx'
  exact hinj x hxC x' hx'C hxx' (by rw [hxP, hx'P])

/-- triple 立方 upper table 列和 `≤ 1`（镜像）。 -/
theorem upperTable_colsum_le_one_of_injR
    (hp : 0 < p) {X : Finset (Sq p q r)} {a b c : ℕ}
    (hinj : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      x ≠ x' → topR x ≠ topR x')
    (v : Fin r) :
    (∑ u, upperTable X a b c u v) ≤ 1 := by
  classical
  have hsum : (∑ u, upperTable X a b c u v) =
      ((cube X a b c).filter fun x => topR x = v.val).card := by
    unfold upperTable upperTableNat
    rw [Fin.sum_univ_eq_sum_range
      (fun u => (((cube X a b c).filter
        fun x => topP x = u ∧ topR x = v.val).card : ℤ)) p,
      ← Nat.cast_sum]
    congr 1
    rw [Finset.card_eq_sum_card_fiberwise
      (f := topP) (t := range p)
      (s := (cube X a b c).filter fun x => topR x = v.val)
      (fun x _ => mem_range.mpr (topP_lt hp x))]
    apply sum_congr rfl
    intro u _
    congr 1
    ext x
    simp only [mem_filter]
    tauto
  rw [hsum]
  by_contra hgt
  push Not at hgt
  have hcard : 2 ≤ ((cube X a b c).filter
      fun x => topR x = v.val).card := by exact_mod_cast hgt
  obtain ⟨x, hx, x', hx', hxx'⟩ := one_lt_card.mp hcard
  obtain ⟨hxC, hxR⟩ := mem_filter.mp hx
  obtain ⟨hx'C, hx'R⟩ := mem_filter.mp hx'
  exact hinj x hxC x' hx'C hxx' (by rw [hxR, hx'R])

/-- **triple-only intermediate 镜像**（220 §3）：
两 triple 立方（横向顶皆单射）upper table 差
additive ⇒ 两表相等。4C matching 表相等真消费；
`1 < k < r` 时跨切片对齐由此（bundle 由
`(topP,topR)` 值唯一识别）。 -/
theorem eq_upperTable_of_triple_additive
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    {X : Finset (Sq p q r)} (hnoQ : ¬ PureTopQ X)
    {a c b b' : ℕ}
    (hinjP : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      x ≠ x' → topP x ≠ topP x')
    (hinjR : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      x ≠ x' → topR x ≠ topR x')
    (hinjP' : ∀ x ∈ cube X a b' c, ∀ x' ∈ cube X a b' c,
      x ≠ x' → topP x ≠ topP x')
    (hinjR' : ∀ x ∈ cube X a b' c, ∀ x' ∈ cube X a b' c,
      x ≠ x' → topR x ≠ topR x')
    (hadd : ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ, ∀ u v,
      upperTable X a b' c u v - upperTable X a b c u v =
        α u + β v) :
    upperTable X a b c = upperTable X a b' c :=
  SquareBatch4C.eq_of_matching_additive_diff hp hr hpr
    (fun u v => upperTableNat_zero_or_one hnoQ a b c u.val v.val)
    (fun u v => upperTableNat_zero_or_one hnoQ a b' c u.val v.val)
    (fun u => upperTable_rowsum_le_one_of_injP hr.pos hinjP u)
    (fun v => upperTable_colsum_le_one_of_injR hp.pos hinjR v)
    (fun u => upperTable_rowsum_le_one_of_injP hr.pos hinjP' u)
    (fun v => upperTable_colsum_le_one_of_injR hp.pos hinjR' v)
    hadd


/-! ## 6. active 切片组装（77A2 product 图真消费） -/

/-- **active 切片取向二分**（220 §4 all-active 入口）：
归一化 active 见证切片（profile `≤ 1`、层和 `k`、
`2 ≤ k < q`、表恒定）⇒ 或切片内有 triple 对
（§3 triple 支），或 whole-bundle 取向统一
（共 `topP` 图 / 共 `topR` 图）。77A2
`active_product_graph` + 本文件 whole-bundle
真消费；used 层两枚由 profile 计数供给。 -/
theorem active_slice_triple_or_orientation
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hnoQ : ¬ PureTopQ X)
    {k b : ℕ} (hk2 : 2 ≤ k) (hkq : k < q) (hb : b < q)
    (hconst : ∀ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c =
        SquareBatch5C.tableW X b j 0 0)
    (hactive : ∀ j < q, SquareBatch5C.tableW X b j 0 0 ≤ 1)
    (hsum : (∑ j ∈ range q, SquareBatch5C.tableW X b j 0 0)
      = k)
    (hused : ((range q).filter
      fun j => SquareBatch5C.tableW X b j 0 0 = 1).card = k) :
    (∃ a < p, ∃ c < r, ∃ x ∈ cube X a b c,
      ∃ x' ∈ cube X a b c, topQ x ≠ topQ x' ∧
        topP x ≠ topP x' ∧ topR x ≠ topR x') ∨
    ((∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ j' < q, SquareBatch5C.tableW X b j' 0 0 = 1 → j ≠ j' →
      (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topP x = topP x') ∧
      (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topR x ≠ topR x')) ∨
    (∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ j' < q, SquareBatch5C.tableW X b j' 0 0 = 1 → j ≠ j' →
      (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topR x = topR x') ∧
      (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topP x ≠ topP x'))) := by
  classical
  obtain ⟨-, -, hgraphP, hgraphR⟩ :=
    SquareBatch77A2.active_product_graph hp hq hr hpq hpr hqr
      hs hY (by omega) hkq hb hconst hactive hsum
  have hlayer : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ a < p, ∀ c < r, ∃ x ∈ cube X a b c, topQ x = j := by
    intro j hj hjW a ha c hc
    have hcard : ((cube X a b c).filter
        fun x => topQ x = j).card = 1 := by
      have h := hconst j hj a ha c hc
      rw [hjW] at h
      unfold SquareBatch5C.tableW at h
      exact_mod_cast h
    obtain ⟨x, hx⟩ := card_eq_one.mp hcard
    have hxmem : x ∈ (cube X a b c).filter
        (fun x => topQ x = j) := by
      rw [hx]; exact mem_singleton_self x
    exact ⟨x, (mem_filter.mp hxmem).1, (mem_filter.mp hxmem).2⟩
  by_cases htriple : NoTripleSlice X b
  · right
    obtain ⟨j₀, hj₀mem, j₁, hj₁mem, hj₀₁⟩ :
        ∃ j₀ ∈ (range q).filter
            (fun j => SquareBatch5C.tableW X b j 0 0 = 1),
          ∃ j₁ ∈ (range q).filter
            (fun j => SquareBatch5C.tableW X b j 0 0 = 1),
            j₀ ≠ j₁ := by
      have hcard : 1 < ((range q).filter
          fun j => SquareBatch5C.tableW X b j 0 0 = 1).card := by
        rw [hused]; omega
      obtain ⟨j₀, hj₀, j₁, hj₁, hne⟩ := one_lt_card.mp hcard
      exact ⟨j₀, hj₀, j₁, hj₁, hne⟩
    obtain ⟨hj₀q, hj₀W⟩ := mem_filter.mp hj₀mem
    obtain ⟨hj₁q, hj₁W⟩ := mem_filter.mp hj₁mem
    exact whole_bundle_orientation_of_no_triple hnoQ hgraphP
      hgraphR hlayer htriple (mem_range.mp hj₀q)
      (mem_range.mp hj₁q) hj₀W hj₁W hj₀₁
  · left
    unfold NoTripleSlice at htriple
    push Not at htriple
    obtain ⟨a, ha, c, hc, x, hx, x', hx', hQ, hP, hR⟩ :=
      htriple
    exact ⟨a, ha, c, hc, x, hx, x', hx', hQ, hP, hR⟩

/-- **共 `topP` 取向 ⇒ upper table 行支撑**：
active 切片 whole-bundle 共 `topP` 图 ⇒ 每立方
upper table 支撑于单行 `u₀ = topP`（基点值）。
同层点由 profile `≤ 1` 唯一，异层由取向同值。 -/
theorem upperTable_row_support_of_orientationP
    {X : Finset (Sq p q r)} {b : ℕ}
    (hconst : ∀ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c =
        SquareBatch5C.tableW X b j 0 0)
    (hactive : ∀ j < q, SquareBatch5C.tableW X b j 0 0 ≤ 1)
    (horient : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ j' < q, SquareBatch5C.tableW X b j' 0 0 = 1 → j ≠ j' →
      ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topP x = topP x')
    {a c : ℕ} (ha : a < p) (hc : c < r)
    (hne : (cube X a b c).Nonempty) :
    ∃ u₀ : Fin p, ∀ u, u ≠ u₀ → ∀ v,
      upperTable X a b c u v = 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have htopP : ∀ x ∈ cube X a b c, topP x = topP x₀ := by
    intro x hx
    by_cases hQ : topQ x = topQ x₀
    · -- 同层唯一
      have hj : topQ x < q := topQ_lt (NeZero.pos q) x
      have hcard : ((cube X a b c).filter
          fun y => topQ y = topQ x).card ≤ 1 := by
        have h := hconst (topQ x) hj a ha c hc
        have hle := hactive (topQ x) hj
        unfold SquareBatch5C.tableW at h
        have hcard' : (((cube X a b c).filter
            fun y => topQ y = topQ x).card : ℤ) ≤ 1 := by
          rw [h]; exact hle
        exact_mod_cast hcard'
      have hxx₀ : x = x₀ := by
        by_contra hne'
        have h2 : 2 ≤ ((cube X a b c).filter
            fun y => topQ y = topQ x).card :=
          Finset.one_lt_card.mpr
            ⟨x, mem_filter.mpr ⟨hx, rfl⟩, x₀,
              mem_filter.mpr ⟨hx₀, hQ.symm⟩, hne'⟩
        omega
      rw [hxx₀]
    · have hj : topQ x < q := topQ_lt (NeZero.pos q) x
      have hj₀ : topQ x₀ < q := topQ_lt (NeZero.pos q) x₀
      have hused : ∀ y ∈ cube X a b c,
          SquareBatch5C.tableW X b (topQ y) 0 0 = 1 := by
        intro y hy
        have hjy : topQ y < q := topQ_lt (NeZero.pos q) y
        have h := hconst (topQ y) hjy a ha c hc
        have hle := hactive (topQ y) hjy
        have hpos : 0 < SquareBatch5C.tableW X b (topQ y) a c := by
          unfold SquareBatch5C.tableW
          have hmem : y ∈ (cube X a b c).filter
              (fun z => topQ z = topQ y) :=
            mem_filter.mpr ⟨hy, rfl⟩
          have : 0 < ((cube X a b c).filter
              fun z => topQ z = topQ y).card :=
            Finset.card_pos.mpr ⟨y, hmem⟩
          exact_mod_cast this
        omega
      exact horient (topQ x) hj (hused x hx) (topQ x₀) hj₀
        (hused x₀ hx₀) hQ a ha c hc x hx rfl x₀ hx₀ rfl
  refine ⟨⟨topP x₀, topP_lt (NeZero.pos p) x₀⟩, fun u hu v => ?_⟩
  unfold upperTable upperTableNat
  rw [Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_false_of_mem]
  intro x hx hxP
  apply hu
  apply Fin.ext
  show u.val = topP x₀
  rw [← hxP.1]
  exact htopP x hx

/-- **共 `topR` 取向 ⇒ upper table 列支撑**（镜像）。 -/
theorem upperTable_col_support_of_orientationR
    {X : Finset (Sq p q r)} {b : ℕ}
    (hconst : ∀ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c =
        SquareBatch5C.tableW X b j 0 0)
    (hactive : ∀ j < q, SquareBatch5C.tableW X b j 0 0 ≤ 1)
    (horient : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ j' < q, SquareBatch5C.tableW X b j' 0 0 = 1 → j ≠ j' →
      ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topR x = topR x')
    {a c : ℕ} (ha : a < p) (hc : c < r)
    (hne : (cube X a b c).Nonempty) :
    ∃ v₁ : Fin r, ∀ u, ∀ v, v ≠ v₁ →
      upperTable X a b c u v = 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have htopR : ∀ x ∈ cube X a b c, topR x = topR x₀ := by
    intro x hx
    by_cases hQ : topQ x = topQ x₀
    · have hj : topQ x < q := topQ_lt (NeZero.pos q) x
      have hcard : ((cube X a b c).filter
          fun y => topQ y = topQ x).card ≤ 1 := by
        have h := hconst (topQ x) hj a ha c hc
        have hle := hactive (topQ x) hj
        unfold SquareBatch5C.tableW at h
        have hcard' : (((cube X a b c).filter
            fun y => topQ y = topQ x).card : ℤ) ≤ 1 := by
          rw [h]; exact hle
        exact_mod_cast hcard'
      have hxx₀ : x = x₀ := by
        by_contra hne'
        have h2 : 2 ≤ ((cube X a b c).filter
            fun y => topQ y = topQ x).card :=
          Finset.one_lt_card.mpr
            ⟨x, mem_filter.mpr ⟨hx, rfl⟩, x₀,
              mem_filter.mpr ⟨hx₀, hQ.symm⟩, hne'⟩
        omega
      rw [hxx₀]
    · have hj : topQ x < q := topQ_lt (NeZero.pos q) x
      have hj₀ : topQ x₀ < q := topQ_lt (NeZero.pos q) x₀
      have hused : ∀ y ∈ cube X a b c,
          SquareBatch5C.tableW X b (topQ y) 0 0 = 1 := by
        intro y hy
        have hjy : topQ y < q := topQ_lt (NeZero.pos q) y
        have h := hconst (topQ y) hjy a ha c hc
        have hle := hactive (topQ y) hjy
        have hpos : 0 < SquareBatch5C.tableW X b (topQ y) a c := by
          unfold SquareBatch5C.tableW
          have hmem : y ∈ (cube X a b c).filter
              (fun z => topQ z = topQ y) :=
            mem_filter.mpr ⟨hy, rfl⟩
          have : 0 < ((cube X a b c).filter
              fun z => topQ z = topQ y).card :=
            Finset.card_pos.mpr ⟨y, hmem⟩
          exact_mod_cast this
        omega
      exact horient (topQ x) hj (hused x hx) (topQ x₀) hj₀
        (hused x₀ hx₀) hQ a ha c hc x hx rfl x₀ hx₀ rfl
  refine ⟨⟨topR x₀, topR_lt (NeZero.pos r) x₀⟩, fun u v hv => ?_⟩
  unfold upperTable upperTableNat
  rw [Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_false_of_mem]
  intro x hx hxR
  apply hv
  apply Fin.ext
  show v.val = topR x₀
  rw [← hxR.2]
  exact htopR x hx

/-! ## 7. 回归例（真调用） -/

/-- 回归例：active 取向二分在 `(p,q,r) = (3,5,2)`
（`r < p < q` 归一化形）真调用。 -/
theorem example78a2_orientation_352
    {X Y : Finset (Sq 3 5 2)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hnoQ : ¬ PureTopQ X)
    {k b : ℕ} (hk2 : 2 ≤ k) (hkq : k < 5) (hb : b < 5)
    (hconst : ∀ j < 5, ∀ a < 3, ∀ c < 2,
      SquareBatch5C.tableW X b j a c =
        SquareBatch5C.tableW X b j 0 0)
    (hactive : ∀ j < 5, SquareBatch5C.tableW X b j 0 0 ≤ 1)
    (hsum : (∑ j ∈ range 5, SquareBatch5C.tableW X b j 0 0)
      = k)
    (hused : ((range 5).filter
      fun j => SquareBatch5C.tableW X b j 0 0 = 1).card = k) :
    (∃ a < 3, ∃ c < 2, ∃ x ∈ cube X a b c,
      ∃ x' ∈ cube X a b c, topQ x ≠ topQ x' ∧
        topP x ≠ topP x' ∧ topR x ≠ topR x') ∨
    ((∀ j < 5, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ j' < 5, SquareBatch5C.tableW X b j' 0 0 = 1 → j ≠ j' →
      (∀ a < 3, ∀ c < 2, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topP x = topP x') ∧
      (∀ a < 3, ∀ c < 2, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topR x ≠ topR x')) ∨
    (∀ j < 5, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ j' < 5, SquareBatch5C.tableW X b j' 0 0 = 1 → j ≠ j' →
      (∀ a < 3, ∀ c < 2, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topR x = topR x') ∧
      (∀ a < 3, ∀ c < 2, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topP x ≠ topP x'))) :=
  active_slice_triple_or_orientation (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hY hnoQ hk2 hkq hb hconst hactive hsum hused

/-- 回归例：`k < r` 行/列支撑 additive 排除在
`(p,r) = (5,3)`、`k = 2` 真调用。 -/
theorem example78a2_row_col_53
    {A B : Fin 5 → Fin 3 → ℤ}
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    (hB : ∀ u v, B u v = 0 ∨ B u v = 1)
    {u₀ : Fin 5} {v₁ : Fin 3}
    (hArow : ∀ u, u ≠ u₀ → ∀ v, A u v = 0)
    (hBcol : ∀ u, ∀ v, v ≠ v₁ → B u v = 0)
    (hAtotal : (∑ u, ∑ v, A u v) = 2)
    (hBtotal : (∑ u, ∑ v, B u v) = 2) :
    ¬ ∃ α : Fin 5 → ℤ, ∃ β : Fin 3 → ℤ,
      ∀ u v, B u v - A u v = α u + β v :=
  not_additive_diff_row_col_support_of_lt (by norm_num)
    (by norm_num) (by norm_num) hA hB hArow hBcol
    hAtotal hBtotal (by norm_num) (by norm_num) (by norm_num)


/-! ## 8. 跨切片取向统一（comparer 支） -/

/-- **跨切片 mixed 取向排除**（220 §4 all-active
comparer 支核心）：切片 `b` 共 `topP` 取向（行支撑）、
切片 `b'` 共 `topR` 取向（列支撑），两切片皆 active
profile、网格 `k`（`2 ≤ k ≤ r < p`），且每非零频率
`(t,t')` 有 `topQ` 异的 `Y_P/Y_R` 比较器对
⇒ 矛盾。链：comparer ⇒ cross-slice moment 全等
⇒ upper table 差 additive ⇒ 行/列支撑排除
（`k < r` §4、`k = r` full/proper §4）。
无比较器频率即 same-topQ 支（残余登记）。 -/
theorem not_mixed_orientation_of_comparers
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrp : r < p)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hnoQ : ¬ PureTopQ X)
    {k b b' : ℕ} (hk2 : 2 ≤ k) (hkr : k ≤ r)
    (hgrid : ∀ a < p, ∀ b'' < q, ∀ c < r,
      (cube X a b'' c).card = k)
    (hb : b < q) (hb' : b' < q)
    (hconst : ∀ b'' < q, ∀ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b'' j a c =
        SquareBatch5C.tableW X b'' j 0 0)
    (hactive : ∀ b'' < q, ∀ j < q,
      SquareBatch5C.tableW X b'' j 0 0 ≤ 1)
    (horientP : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ j' < q, SquareBatch5C.tableW X b j' 0 0 = 1 → j ≠ j' →
      ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c, topQ x' = j' → topP x = topP x')
    (horientR : ∀ j < q, SquareBatch5C.tableW X b' j 0 0 = 1 →
      ∀ j' < q, SquareBatch5C.tableW X b' j' 0 0 = 1 → j ≠ j' →
      ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b' c, topQ x = j →
        ∀ x' ∈ cube X a b' c, topQ x' = j' → topR x = topR x')
    (hcomparer : ∀ t : ℕ, t ≠ 0 → t < p → ∀ t' : ℕ,
      t' ≠ 0 → t' < r → ∃ yP ∈ Y, ∃ yR ∈ Y,
        lowP yP = t ∧ lowQ yP = 0 ∧ lowR yP = 0 ∧
        lowP yR = 0 ∧ lowQ yR = 0 ∧ lowR yR = t' ∧
        topQ yP ≠ topQ yR) :
    False := by
  classical
  -- moment 全等（a = c = 0 立方）
  have hmoment : ∀ t : ℕ, t ≠ 0 → t < p → ∀ t' : ℕ,
      t' ≠ 0 → t' < r →
      (∑ x ∈ cube X 0 b 0,
          (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x *
            (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^
              topR x) =
      ∑ x ∈ cube X 0 b' 0,
          (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x *
            (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^
              topR x := by
    intro t ht0 ht t' ht'0 ht'
    obtain ⟨yP, hyP, yR, hyR, hP, hPQ, hPR, hRP, hRQ, hR,
      htopQ⟩ := hcomparer t ht0 ht t' ht'0 ht'
    exact cross_slice_moment_eq_of_comparer hp hq hr hpq hpr
      hqr hs hyP hyR ht0 ht ht'0 ht' hP hPQ hPR hRP hRQ hR
      htopQ hp.pos hr.pos hb hb'
  have hadd := additive_diff_of_moment_eq hp hr hpr hmoment
  have hne : (cube X 0 b 0).Nonempty := by
    rw [← Finset.card_pos, hgrid 0 hp.pos b hb 0 hr.pos]
    omega
  have hne' : (cube X 0 b' 0).Nonempty := by
    rw [← Finset.card_pos, hgrid 0 hp.pos b' hb' 0 hr.pos]
    omega
  obtain ⟨u₀, hu₀⟩ := upperTable_row_support_of_orientationP
    (hconst b hb) (hactive b hb) horientP hp.pos hr.pos hne
  obtain ⟨v₁, hv₁⟩ := upperTable_col_support_of_orientationR
    (hconst b' hb') (hactive b' hb') horientR hp.pos hr.pos
    hne'
  have hAtotal : (∑ u, ∑ v, upperTable X 0 b 0 u v) = k := by
    rw [upperTable_sum hp.pos hr.pos, hgrid 0 hp.pos b hb 0
      hr.pos]
  have hBtotal : (∑ u, ∑ v, upperTable X 0 b' 0 u v) = k := by
    rw [upperTable_sum hp.pos hr.pos, hgrid 0 hp.pos b' hb' 0
      hr.pos]
  have hA01 : ∀ u v, upperTable X 0 b 0 u v = 0 ∨
      upperTable X 0 b 0 u v = 1 :=
    fun u v => upperTableNat_zero_or_one hnoQ 0 b 0 u.val v.val
  have hB01 : ∀ u v, upperTable X 0 b' 0 u v = 0 ∨
      upperTable X 0 b' 0 u v = 1 :=
    fun u v => upperTableNat_zero_or_one hnoQ 0 b' 0 u.val v.val
  rcases lt_or_eq_of_le hkr with hklt | hkeq
  · exact not_additive_diff_row_col_support_of_lt hp hr hpr
      hA01 hB01 hu₀ hv₁ hAtotal hBtotal hk2
      (by omega) hklt hadd
  · exact not_additive_diff_row_col_support_of_eq hrp hr.two_le
      hA01 hB01 hu₀ hv₁
      (by rw [hAtotal, hkeq]) (by rw [hBtotal, hkeq]) hadd

/-! ## 残余登记（精确，不冒充 all-active 全闭）

本文件无条件真证（77A2 归一化残余的 active 支）：
1. 切片内无 triple 对 ⇒ exact pair 取向 +
   whole-bundle 取向统一（共 `topP` 图或共 `topR`
   图）；active 见证切片二分：triple 对存在，或
   whole-bundle 取向（`active_slice_triple_or_orientation`，
   77A2 product 图真消费）。
2. cross-slice mixed-label 比较：`topQ` 异的
   `Y_P/Y_R` 比较器 ⇒ 每 `(a,c)` 立方 mixed moment
   跨切片全等（相对系数定位：`lowP/lowR` 全阶过滤
   + `q` 系数分离，actual Gram 相位分解）。
3. moment 全等 ⇒ upper table 差 additive；等总量
   0/1 表 additive 差排除（行/列零 + 开关形总量方程）；
   行支撑 vs 列支撑 `k < r` 排除、`k = r` full 行
   vs proper 列排除；取向 ⇒ upper table 行/列支撑。
   合成：comparer 支下 mixed 取向（一切片行、另
   一切片列，`2 ≤ k ≤ r < p`）不可能
   （`not_mixed_orientation_of_comparers`）。
4. triple-only intermediate 镜像：triple 立方
   upper table matching（行/列和 `≤ 1`），additive
   差 ⇒ 表相等（4C 真消费）。

最小卡点（exact real equation / 缺的命题）：
1. **same-topQ 支**：某非零频率 `(t,t')` 一切
   `Y_P(t)/Y_R(t')` 比较器对 `topQ` 全同。此时
   cross-slice moment 方程退化：`w = topQ yP+q-topQ yR
   = q`，`q` 系数分离失效，Gram 只给
   `∑_{b<q} M_b = 0` 型单一方程（`M_b` 为 §2 立方
   moment），不给逐切片全等。纸稿此支走 mask 计数
   `N = D·a_D + L·a_L` + palette 不交质量界
   （note220 §4 末段）；形式化缺：arm 计数恒定
   `a_P/a_R/a_Q` 与 palette 不交界在归一化 active
   形下的实际导出（76A2 `mask_counts_intermediate`
   是 inactive 形镜像，active 形未做）。
2. **common alignment / inactive reduction**：
   comparer 支已排除 mixed 取向，但全切片同取向后
   的 bundle 对齐（行取向时 `topR` 图跨切片同一
   bundle 识别 ⇒ union of transversal products ⇒
   `k = 1` 矛盾或 `k = r` 显式补集铺砌）未形式化；
   缺：同取向两切片 upper table 相等（additive +
   同支撑 ⇒ 相等需行内 matching 界）⇒ 图函数跨
   切片恒定 ⇒ free 低位打包 / 补集显式构造。
3. **triple 支本体**：triple 对存在时全立方 triple
   matching（star mask 迫使）+ `k = r` 补集 /
   `1 < k < r` 对齐矛盾（§3）未形式化；本文件只给
   matching 表相等镜像（第 4 项）。
4. 非见证切片 profile 形（active/inactive/repeated
   逐切片分类）与 inactive 切片混排（note220 §4
   at-least-one-inactive 支）不在本线：本文件
   `not_mixed_orientation_of_comparers` 假设两切片
   皆 active profile + 取向，A3 组装时须先供给
   逐切片分类或把结论限制在 active 切片对。

无新 supply Prop（`NoTripleSlice` 为 abbrev 形
实际命题，非打包假设）、无 sorry/新公理；
原核心签名未改，根 `PaqBRC.lean` 未改。
-/

#check @exact_pair_orientation_of_no_triple
#check @whole_bundle_orientation_of_no_triple
#print axioms exact_pair_orientation_of_no_triple
#print axioms whole_bundle_orientation_of_no_triple
#check @gram_term_armPR
#check @cross_slice_moment_eq_of_comparer
#print axioms gram_term_armPR
#print axioms cross_slice_moment_eq_of_comparer
#check @upperTableNat_zero_or_one
#check @upperTable_sum
#check @cube_moment_eq_table_fourier
#check @additive_diff_of_moment_eq
#check @eq_of_additive_diff_of_row_col_zero
#check @not_additive_diff_full_row_col_support
#print axioms upperTableNat_zero_or_one
#print axioms upperTable_sum
#print axioms cube_moment_eq_table_fourier
#print axioms additive_diff_of_moment_eq
#print axioms eq_of_additive_diff_of_row_col_zero
#print axioms not_additive_diff_full_row_col_support
#check @not_additive_diff_row_col_support_of_lt
#check @not_additive_diff_row_col_support_of_eq
#check @upperTable_rowsum_le_one_of_injP
#check @upperTable_colsum_le_one_of_injR
#check @eq_upperTable_of_triple_additive
#print axioms not_additive_diff_row_col_support_of_lt
#print axioms not_additive_diff_row_col_support_of_eq
#print axioms upperTable_rowsum_le_one_of_injP
#print axioms upperTable_colsum_le_one_of_injR
#print axioms eq_upperTable_of_triple_additive
#check @active_slice_triple_or_orientation
#check @upperTable_row_support_of_orientationP
#check @upperTable_col_support_of_orientationR
#check @example78a2_orientation_352
#check @example78a2_row_col_53
#print axioms active_slice_triple_or_orientation
#print axioms upperTable_row_support_of_orientationP
#print axioms upperTable_col_support_of_orientationR
#print axioms example78a2_orientation_352
#print axioms example78a2_row_col_53
#check @not_mixed_orientation_of_comparers
#print axioms not_mixed_orientation_of_comparers

end PaqBRC.SquareBatch78A2
