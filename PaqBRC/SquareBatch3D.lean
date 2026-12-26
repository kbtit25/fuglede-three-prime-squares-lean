module

public import PaqBRC.SquareBatch2D
public import PaqBRC.ReverseV7
public import PaqBRC.SplittingHardCore

@[expose] public section

/-!
# 三平方支线第三批 D 路：反向 LL 三平方 (T2) 必要性——缩到最小硬核

## 来源 / 输入

- 任务入口：`REVERSE_SQUARE.md`、`BRANCH_MAP_SQUARE.md` 第二批、
  `PaqBRC/SquareBatch2D.lean` 反向节。目标供给
  `SquareBatch2D.SquareReverseSupply p q r`：三不同素数（含 2、
  无门槛、无排序），`Sq p q r` 非空铺砌集 ⇒ 修正版
  `ReverseT2.FiniteT2'`（只排除全零层级；旧 `FiniteT2` 空真不引）。
  (T1) 必要性与 (T1)+(T2') ⇒ 谱已在第二批无条件真接
  （`square_reverse_of_supply`），本文件只攻供给本体。
- 外部文献（精确子结论，不以定理名为公理）：
  * Łaba–Londner, *Splitting for integer tilings*,
    arXiv:2407.11374，Thm 1.2 / Cor 1.5：门槛
    `p₁ > p₂^{n₂-1} p₃^{n₃-1}`（三平方即最大素数 > 另两素数之积）
    下 (T2) 必要。**不覆盖**一般三平方三元组（如 (2,3,5)），
    故 Cor 1.5 特化不能当三平方供给（第二批已证）。
  * Łaba–Londner, *The Coven–Meyerowitz tiling conditions for
    3 odd prime factors*, arXiv:2106.14044（Invent. Math. 2023），
    Thm 1.2：`M = (p_i p_j p_k)²`、`p_i,p_j,p_k` 不同奇素数、
    `A ⊕ B = Z_M`、`|A| = |B| = p_i p_j p_k` ⇒ 两边满足 (T2)
    （70 余页，含分类）。
  * Łaba–Londner, *The Coven–Meyerowitz tiling conditions for
    3 prime factors: the even case*, arXiv:2207.11809：同结论
    含 2（49 页）。
  即三平方 (T2) 必要性的真正本体是后两篇的 `|A|=|B|=pqr`
  硬情形；其余情形（某素数不整除一边基数、指数 < 2、两素数
  约数）是 Coven–Meyerowitz B2 + Sands 子群约化 + Tijdeman
  膨胀，已在副本 `ReverseV7` 真证（CM B2 本体
  `twoPrimeT2Necessary_proved` 已关闭）。
- 副本内输入：`ReverseV7.maskT2Three_of_tiles_induction`
  （统一归纳，带门槛假设）、`ReverseT2` mask 桥
  （`tiles_cyclicRep_iff`、`maskT2Three_cyclicRep_iff_finiteT2'`）、
  `SplittingHardCore.splittingHardCore_proved`（门槛硬核，本路
  独立编译核验 exit 0、标准三公理）、
  `SquareBatch2D.square_reverse_of_supply`。

## 产物（本文件真证）

1. **无门槛统一归纳** `maskT2Three_of_tiles_induction_noThreshold`：
   核查 `ReverseV7` 归纳原文，门槛假设
   `p^(a-1) q^(b-1) < r` 只用于向归纳假设传播（`apply_IH`
   一处），硬核调用与全部约化步骤（Sands、膨胀、纤维/除法
   转移）均不用门槛。故删去门槛假设后同一证明成立；本文件
   复制该证明（393 行，逐字，仅删门槛行/`hthr` 并改名，
   出处即 `ReverseV7.lean` 第 2718–3116 行），不改已有文件。
2. **最小硬核签名** `SquareHardCore p q r`：恰为 LL 2106.14044
   Thm 1.2 / 2207.11809 主定理的 mask 形式——
   `A ⊕ B = ZMod (p²q²r²)`、`|A| = |B| = p*q*r` ⇒
   `MaskT2Three p q r A`。无排序、无门槛、含 2。
3. **供给缩到硬核** `squareReverseSupply_of_hardCore`：
   `SquareHardCore p q r` ⇒ `SquareReverseSupply p q r`。
   中间步真证：归纳硬核输入在指数 `a',b',c' ∈ {1,2}` 时，
   某指数为 1 则三素数同整除两边基数与基数乘积矛盾
   （`not_dvd_both_of_exp_one`）；全为 2 时由整除 + 乘积得
   `|A| = |B| = pqr`，恰落入硬核。故供给的全部剩余内容
   就是硬核本体，无多余假设。
4. **反向组装** `square_reverse_of_hardCore`：硬核 ⇒ 非空
   三平方铺砌集有非空谱（接第二批 (T1) + digit 谱集）。
5. **门槛子情形无条件关闭** `squareHardCore_of_threshold`
   （`p < q < r`、`p*q < r`，经已证
   `SplittingHardCore.splittingHardCore_proved` 的 Cor 1.5
   特化）及含 2 真调用例 `(2,3,7)`：供给、(T2')、谱存在
   全部无条件（`example_reverse_237`）。

## 剩余卡点（精确）

`SquareHardCore` 本体未证，即 LL 2106.14044 Thm 1.2（奇）+
2207.11809（偶）的 `|A|=|B|=pqr` 情形。副本内门槛机制
（`SplittingHardCore`：fiber splitting + uniform parity
Prop. 6.1 + slab reduction Thm. 5.1 + plane bound）在
`uniform_of_not_divMem` 一步需要平面交集 `≤ pq < r`；
三平方硬情形平面交集恰可达 `pq`（`|A|=pqr`、纯层级每轴
恰一），`pq ≥ r` 时（如 (2,3,5)：6>5）该步无矛盾，uniform
splitting 不成立——这正是 LL 三素数两篇用 grid/fibering
分类（2106.14044 §§3–9）替代 plane bound 的地方。形式化
硬核本体 = 形式化该分类，非本批可闭合；本文件把供给
诚实缩到这一个签名，不标三平方反向过 Lean。
-/

namespace PaqBRC.SquareBatch3D

open Finset Polynomial ReverseDirection ReverseT1 ReverseT2 ReverseV7

/-! ## 1. 无门槛统一归纳

复制自 `ReverseV7.maskT2Three_of_tiles_induction`
（`ReverseV7.lean` 2718–3116 行），仅删门槛假设
`p ^ (a - 1) * q ^ (b - 1) < r`、其 `intro` 名 `hthr` 与
`apply_IH` 中向归纳假设传播门槛的一条 bullet；其余逐字。
门槛在原文中除该传播外无其他使用（硬核参数本身不带门槛），
故删除后证明仍成立——下方编译即核验。 -/

theorem maskT2Three_of_tiles_induction_noThreshold {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ n a b c : ℕ, a + b + c = n →
      (∀ a' b' c' : ℕ, a' ≤ a → b' ≤ b → c' ≤ c →
        0 < a' → 0 < b' → 0 < c' →
        ∀ A B : Finset (ZMod (p ^ a' * q ^ b' * r ^ c')),
          TilesPair A B →
          p ∣ A.card → q ∣ A.card → r ∣ A.card →
          p ∣ B.card → q ∣ B.card → r ∣ B.card →
          MaskT2Three p q r A) →
      ∀ A : Finset (ZMod (p ^ a * q ^ b * r ^ c)),
        ReflectDigit.Tiles A → MaskT2Three p q r A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro a b c hn hhard A hTiles
    classical
    have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
        (pow_pos hr.pos c)
    haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
    obtain ⟨B, hAB⟩ := exists_tilesPair_of_tiles hTiles
    have hrangeA := range_of_tilesPair hp hq hr hpq hpr hqr hAB
    -- 归纳假设的便捷形式
    have apply_IH : ∀ {a' b' c' : ℕ}, a' ≤ a → b' ≤ b → c' ≤ c →
        a' + b' + c' < a + b + c →
        ∀ A' : Finset (ZMod (p ^ a' * q ^ b' * r ^ c')),
          ReflectDigit.Tiles A' → MaskT2Three p q r A' := by
      intro a' b' c' ha' hb' hc' hsum A' hTiles'
      apply IH (a' + b' + c') (by omega) a' b' c' rfl
      · intro a'' b'' c'' ha'' hb'' hc'' ha0 hb0 hc0
        exact hhard a'' b'' c'' (le_trans ha'' ha') (le_trans hb'' hb')
          (le_trans hc'' hc') ha0 hb0 hc0
      · exact hTiles'
    -- 除法约化（三轴）：`A₀ ⊂ ℓZ` 时由归纳+除法转移得 (T2)
    have div_fst {A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
        1 ≤ a → TilesPair A₀ B₀ →
        (∀ x ∈ A₀, ∃ y : ZMod (p ^ a * q ^ b * r ^ c),
          x = (p : ZMod _) * y) →
        MaskT2Three p q r A₀ := by
      intro ha hA₀B₀ hsub
      have hpM : p ∣ p ^ a * q ^ b * r ^ c :=
        dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a ≠ 0)) _) _
      haveI : NeZero ((p ^ a * q ^ b * r ^ c) / p) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd hMpos hpM) hp.pos).ne'⟩
      have hA₀eq : (dividedSet (ℓ := p) A₀).image
            (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := p)) = A₀ :=
        image_embedDiv_dividedSet hp.pos hMpos hpM hsub
      have hS_tilesPair : TilesPair (dividedSet (ℓ := p) A₀)
          (fiberSet (ℓ := p) B₀ 0) :=
        tilesPair_symm (tilesPair_fiberSet hp.pos hMpos hpM
          (tilesPair_symm hA₀B₀) hA₀eq 0)
      have hdivEq : (p ^ a * q ^ b * r ^ c) / p
          = p ^ (a - 1) * q ^ b * r ^ c := div_modulus_fst hp.pos ha
      have hT2S : MaskT2Three p q r (dividedSet (ℓ := p) A₀) :=
        (maskT2Three_castSet hdivEq hp.pos hq.pos hr.pos _).mp
          (apply_IH (by omega) le_rfl le_rfl (by omega) _
            (tiles_of_tilesPair (tilesPair_castSet hdivEq hS_tilesPair)))
      have hS_ne : (dividedSet (ℓ := p) A₀).Nonempty :=
        nonempty_of_tilesPair hS_tilesPair
      have hres := maskT2Three_image_embedDiv_fst hp hq hr hpq hpr hqr ha
        hS_ne hT2S (hA₀eq.symm ▸ range_of_tilesPair hp hq hr hpq hpr hqr hA₀B₀)
      rwa [hA₀eq] at hres
    have div_snd {A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
        1 ≤ b → TilesPair A₀ B₀ →
        (∀ x ∈ A₀, ∃ y : ZMod (p ^ a * q ^ b * r ^ c),
          x = (q : ZMod _) * y) →
        MaskT2Three p q r A₀ := by
      intro hb hA₀B₀ hsub
      have hqM : q ∣ p ^ a * q ^ b * r ^ c :=
        dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self q (by omega : b ≠ 0)) _) _
      haveI : NeZero ((p ^ a * q ^ b * r ^ c) / q) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd hMpos hqM) hq.pos).ne'⟩
      have hA₀eq : (dividedSet (ℓ := q) A₀).image
            (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := q)) = A₀ :=
        image_embedDiv_dividedSet hq.pos hMpos hqM hsub
      have hS_tilesPair : TilesPair (dividedSet (ℓ := q) A₀)
          (fiberSet (ℓ := q) B₀ 0) :=
        tilesPair_symm (tilesPair_fiberSet hq.pos hMpos hqM
          (tilesPair_symm hA₀B₀) hA₀eq 0)
      have hdivEq : (p ^ a * q ^ b * r ^ c) / q
          = p ^ a * q ^ (b - 1) * r ^ c := div_modulus_snd hq.pos hb
      have hT2S : MaskT2Three p q r (dividedSet (ℓ := q) A₀) :=
        (maskT2Three_castSet hdivEq hp.pos hq.pos hr.pos _).mp
          (apply_IH le_rfl (by omega) le_rfl (by omega) _
            (tiles_of_tilesPair (tilesPair_castSet hdivEq hS_tilesPair)))
      have hS_ne : (dividedSet (ℓ := q) A₀).Nonempty :=
        nonempty_of_tilesPair hS_tilesPair
      have hres := maskT2Three_image_embedDiv_snd hp hq hr hpq hpr hqr hb
        hS_ne hT2S (hA₀eq.symm ▸ range_of_tilesPair hp hq hr hpq hpr hqr hA₀B₀)
      rwa [hA₀eq] at hres
    have div_thd {A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
        1 ≤ c → TilesPair A₀ B₀ →
        (∀ x ∈ A₀, ∃ y : ZMod (p ^ a * q ^ b * r ^ c),
          x = (r : ZMod _) * y) →
        MaskT2Three p q r A₀ := by
      intro hc hA₀B₀ hsub
      have hrM : r ∣ p ^ a * q ^ b * r ^ c :=
        dvd_mul_of_dvd_right (dvd_pow_self r (by omega : c ≠ 0)) _
      haveI : NeZero ((p ^ a * q ^ b * r ^ c) / r) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd hMpos hrM) hr.pos).ne'⟩
      have hA₀eq : (dividedSet (ℓ := r) A₀).image
            (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := r)) = A₀ :=
        image_embedDiv_dividedSet hr.pos hMpos hrM hsub
      have hS_tilesPair : TilesPair (dividedSet (ℓ := r) A₀)
          (fiberSet (ℓ := r) B₀ 0) :=
        tilesPair_symm (tilesPair_fiberSet hr.pos hMpos hrM
          (tilesPair_symm hA₀B₀) hA₀eq 0)
      have hdivEq : (p ^ a * q ^ b * r ^ c) / r
          = p ^ a * q ^ b * r ^ (c - 1) := div_modulus_thd hr.pos hc
      have hT2S : MaskT2Three p q r (dividedSet (ℓ := r) A₀) :=
        (maskT2Three_castSet hdivEq hp.pos hq.pos hr.pos _).mp
          (apply_IH le_rfl le_rfl (by omega) (by omega) _
            (tiles_of_tilesPair (tilesPair_castSet hdivEq hS_tilesPair)))
      have hS_ne : (dividedSet (ℓ := r) A₀).Nonempty :=
        nonempty_of_tilesPair hS_tilesPair
      have hres := maskT2Three_image_embedDiv_thd hp hq hr hpq hpr hqr hc
        hS_ne hT2S (hA₀eq.symm ▸ range_of_tilesPair hp hq hr hpq hpr hqr hA₀B₀)
      rwa [hA₀eq] at hres
    -- 纤维约化（三轴）：`B₀ ⊂ ℓZ` 时由归纳+纤维转移得 (T2)
    have fiber_fst {A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
        1 ≤ a → TilesPair A₀ B₀ →
        (∀ x ∈ B₀, ∃ y : ZMod (p ^ a * q ^ b * r ^ c),
          x = (p : ZMod _) * y) →
        MaskT2Three p q r A₀ := by
      intro ha hA₀B₀ hsub
      have hpM : p ∣ p ^ a * q ^ b * r ^ c :=
        dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a ≠ 0)) _) _
      haveI : NeZero ((p ^ a * q ^ b * r ^ c) / p) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd hMpos hpM) hp.pos).ne'⟩
      have hB₀eq : (dividedSet (ℓ := p) B₀).image
            (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := p)) = B₀ :=
        image_embedDiv_dividedSet hp.pos hMpos hpM hsub
      have hdivEq : (p ^ a * q ^ b * r ^ c) / p
          = p ^ (a - 1) * q ^ b * r ^ c := div_modulus_fst hp.pos ha
      have hT2fiber : ∀ i : ℕ, i < p →
          MaskT2Three p q r (fiberSet (ℓ := p) A₀ i) := by
        intro i _
        have htiles_i : TilesPair (fiberSet (ℓ := p) A₀ i)
            (dividedSet (ℓ := p) B₀) :=
          tilesPair_fiberSet hp.pos hMpos hpM hA₀B₀ hB₀eq i
        exact (maskT2Three_castSet hdivEq hp.pos hq.pos hr.pos _).mp
          (apply_IH (by omega) le_rfl le_rfl (by omega) _
            (tiles_of_tilesPair (tilesPair_castSet hdivEq htiles_i)))
      exact maskT2Three_fiber_fst hp hq hr hpq hpr hqr ha hA₀B₀ hB₀eq
        hT2fiber
    have fiber_snd {A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
        1 ≤ b → TilesPair A₀ B₀ →
        (∀ x ∈ B₀, ∃ y : ZMod (p ^ a * q ^ b * r ^ c),
          x = (q : ZMod _) * y) →
        MaskT2Three p q r A₀ := by
      intro hb hA₀B₀ hsub
      have hqM : q ∣ p ^ a * q ^ b * r ^ c :=
        dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self q (by omega : b ≠ 0)) _) _
      haveI : NeZero ((p ^ a * q ^ b * r ^ c) / q) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd hMpos hqM) hq.pos).ne'⟩
      have hB₀eq : (dividedSet (ℓ := q) B₀).image
            (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := q)) = B₀ :=
        image_embedDiv_dividedSet hq.pos hMpos hqM hsub
      have hdivEq : (p ^ a * q ^ b * r ^ c) / q
          = p ^ a * q ^ (b - 1) * r ^ c := div_modulus_snd hq.pos hb
      have hT2fiber : ∀ i : ℕ, i < q →
          MaskT2Three p q r (fiberSet (ℓ := q) A₀ i) := by
        intro i _
        have htiles_i : TilesPair (fiberSet (ℓ := q) A₀ i)
            (dividedSet (ℓ := q) B₀) :=
          tilesPair_fiberSet hq.pos hMpos hqM hA₀B₀ hB₀eq i
        exact (maskT2Three_castSet hdivEq hp.pos hq.pos hr.pos _).mp
          (apply_IH le_rfl (by omega) le_rfl (by omega) _
            (tiles_of_tilesPair (tilesPair_castSet hdivEq htiles_i)))
      exact maskT2Three_fiber_snd hp hq hr hpq hpr hqr hb hA₀B₀ hB₀eq
        hT2fiber
    have fiber_thd {A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
        1 ≤ c → TilesPair A₀ B₀ →
        (∀ x ∈ B₀, ∃ y : ZMod (p ^ a * q ^ b * r ^ c),
          x = (r : ZMod _) * y) →
        MaskT2Three p q r A₀ := by
      intro hc hA₀B₀ hsub
      have hrM : r ∣ p ^ a * q ^ b * r ^ c :=
        dvd_mul_of_dvd_right (dvd_pow_self r (by omega : c ≠ 0)) _
      haveI : NeZero ((p ^ a * q ^ b * r ^ c) / r) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd hMpos hrM) hr.pos).ne'⟩
      have hB₀eq : (dividedSet (ℓ := r) B₀).image
            (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := r)) = B₀ :=
        image_embedDiv_dividedSet hr.pos hMpos hrM hsub
      have hdivEq : (p ^ a * q ^ b * r ^ c) / r
          = p ^ a * q ^ b * r ^ (c - 1) := div_modulus_thd hr.pos hc
      have hT2fiber : ∀ i : ℕ, i < r →
          MaskT2Three p q r (fiberSet (ℓ := r) A₀ i) := by
        intro i _
        have htiles_i : TilesPair (fiberSet (ℓ := r) A₀ i)
            (dividedSet (ℓ := r) B₀) :=
          tilesPair_fiberSet hr.pos hMpos hrM hA₀B₀ hB₀eq i
        exact (maskT2Three_castSet hdivEq hp.pos hq.pos hr.pos _).mp
          (apply_IH le_rfl le_rfl (by omega) (by omega) _
            (tiles_of_tilesPair (tilesPair_castSet hdivEq htiles_i)))
      exact maskT2Three_fiber_thd hp hq hr hpq hpr hqr hc hA₀B₀ hB₀eq
        hT2fiber
    -- 平移归一化：可设 `0 ∈ A₀ ∩ B₀`，(T2) 平移不变
    have translate : ∃ A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c)),
        TilesPair A₀ B₀ ∧ 0 ∈ A₀ ∧ 0 ∈ B₀ ∧
        (MaskT2Three p q r A₀ → MaskT2Three p q r A) := by
      obtain ⟨a₀, ha₀⟩ := nonempty_of_tilesPair hAB
      obtain ⟨b₀, hb₀⟩ := nonempty_of_tilesPair (tilesPair_symm hAB)
      refine ⟨A.image (fun x => x + -a₀), B.image (fun x => x + -b₀),
        tilesPair_image_add hAB (-a₀) (-b₀),
        Finset.mem_image.mpr ⟨a₀, ha₀, by simp⟩,
        Finset.mem_image.mpr ⟨b₀, hb₀, by simp⟩, ?_⟩
      intro hT2
      have heq : (A.image (fun x => x + -a₀)).image (fun x => x + a₀)
          = A := by
        rw [Finset.image_image]
        have hfun : (fun x => x + a₀) ∘ (fun x => x + -a₀) = id := by
          funext x
          simp [add_assoc]
        rw [hfun, Finset.image_id]
      have hres := maskT2Three_image_add hp hq hr hpq hpr hqr a₀ hT2
        (by rw [heq]; exact hrangeA)
      rwa [heq] at hres
    -- 情形分析
    rcases Nat.eq_zero_or_pos a with ha0 | ha
    · rcases Nat.eq_zero_or_pos b with hb0 | hb
      · -- a = b = 0：只有 r 轴
        intro α β γ hα hβ hγ hpos
        have hα0 : α = 0 := by
          by_contra hne
          rcases hα with h0 | hdvd
          · exact hne h0
          · rcases hrangeA p α hp (by omega) hdvd with
              ⟨-, hle⟩ | ⟨heq, -⟩ | ⟨heq, -⟩
            · omega
            · exact absurd heq hpq
            · exact absurd heq hpr
        have hβ0 : β = 0 := by
          by_contra hne
          rcases hβ with h0 | hdvd
          · exact hne h0
          · rcases hrangeA q β hq (by omega) hdvd with
              ⟨heq, -⟩ | ⟨-, hle⟩ | ⟨heq, -⟩
            · exact absurd heq (Ne.symm hpq)
            · omega
            · exact absurd heq hqr
        have hγdvd : cyclotomic (r ^ γ) ℤ ∣ mask A := by
          rcases hγ with h0 | hdvd
          · omega
          · exact hdvd
        simpa [hα0, hβ0] using hγdvd
      · rcases Nat.eq_zero_or_pos c with hc0 | hc
        · -- a = c = 0：只有 q 轴
          intro α β γ hα hβ hγ hpos
          have hα0 : α = 0 := by
            by_contra hne
            rcases hα with h0 | hdvd
            · exact hne h0
            · rcases hrangeA p α hp (by omega) hdvd with
                ⟨-, hle⟩ | ⟨heq, -⟩ | ⟨heq, -⟩
              · omega
              · exact absurd heq hpq
              · exact absurd heq hpr
          have hγ0 : γ = 0 := by
            by_contra hne
            rcases hγ with h0 | hdvd
            · exact hne h0
            · rcases hrangeA r γ hr (by omega) hdvd with
                ⟨heq, -⟩ | ⟨heq, -⟩ | ⟨-, hle⟩
              · exact absurd heq (Ne.symm hpr)
              · exact absurd heq (Ne.symm hqr)
              · omega
          have hβdvd : cyclotomic (q ^ β) ℤ ∣ mask A := by
            rcases hβ with h0 | hdvd
            · omega
            · exact hdvd
          simpa [hα0, hγ0] using hβdvd
        · -- a = 0, b c > 0：Sands (q, r)
          obtain ⟨A₀, B₀, hA₀B₀, h0A₀, h0B₀, hback⟩ := translate
          have hMdvd : p ^ a * q ^ b * r ^ c ∣ q ^ b * r ^ c := by
            rw [ha0]
            simp
          rcases sands_two_prime hq hr hqr hMpos hMdvd hA₀B₀ h0A₀ h0B₀ with
            h | h | h | h
          · exact hback (div_snd hb hA₀B₀ h)
          · exact hback (div_thd hc hA₀B₀ h)
          · exact hback (fiber_snd hb hA₀B₀ h)
          · exact hback (fiber_thd hc hA₀B₀ h)
    · rcases Nat.eq_zero_or_pos b with hb0 | hb
      · rcases Nat.eq_zero_or_pos c with hc0 | hc
        · -- b = c = 0：只有 p 轴
          intro α β γ hα hβ hγ hpos
          have hβ0 : β = 0 := by
            by_contra hne
            rcases hβ with h0 | hdvd
            · exact hne h0
            · rcases hrangeA q β hq (by omega) hdvd with
                ⟨heq, -⟩ | ⟨-, hle⟩ | ⟨heq, -⟩
              · exact absurd heq (Ne.symm hpq)
              · omega
              · exact absurd heq hqr
          have hγ0 : γ = 0 := by
            by_contra hne
            rcases hγ with h0 | hdvd
            · exact hne h0
            · rcases hrangeA r γ hr (by omega) hdvd with
                ⟨heq, -⟩ | ⟨heq, -⟩ | ⟨-, hle⟩
              · exact absurd heq (Ne.symm hpr)
              · exact absurd heq (Ne.symm hqr)
              · omega
          have hαdvd : cyclotomic (p ^ α) ℤ ∣ mask A := by
            rcases hα with h0 | hdvd
            · omega
            · exact hdvd
          simpa [hβ0, hγ0] using hαdvd
        · -- b = 0, a c > 0：Sands (p, r)
          obtain ⟨A₀, B₀, hA₀B₀, h0A₀, h0B₀, hback⟩ := translate
          have hMdvd : p ^ a * q ^ b * r ^ c ∣ p ^ a * r ^ c := by
            rw [hb0]
            simp [mul_assoc]
          rcases sands_two_prime hp hr hpr hMpos hMdvd hA₀B₀ h0A₀ h0B₀ with
            h | h | h | h
          · exact hback (div_fst ha hA₀B₀ h)
          · exact hback (div_thd hc hA₀B₀ h)
          · exact hback (fiber_fst ha hA₀B₀ h)
          · exact hback (fiber_thd hc hA₀B₀ h)
      · rcases Nat.eq_zero_or_pos c with hc0 | hc
        · -- c = 0, a b > 0：Sands (p, q)（CM B2 本体）
          obtain ⟨A₀, B₀, hA₀B₀, h0A₀, h0B₀, hback⟩ := translate
          have hMdvd : p ^ a * q ^ b * r ^ c ∣ p ^ a * q ^ b := by
            rw [hc0]
            simp
          rcases sands_two_prime hp hq hpq hMpos hMdvd hA₀B₀ h0A₀ h0B₀ with
            h | h | h | h
          · exact hback (div_fst ha hA₀B₀ h)
          · exact hback (div_snd hb hA₀B₀ h)
          · exact hback (fiber_fst ha hA₀B₀ h)
          · exact hback (fiber_snd hb hA₀B₀ h)
        · -- a b c > 0：子群约化或硬核
          by_cases hpA : p ∣ A.card
          · by_cases hqA : q ∣ A.card
            · by_cases hrA : r ∣ A.card
              · by_cases hpB : p ∣ B.card
                · by_cases hqB : q ∣ B.card
                  · by_cases hrB : r ∣ B.card
                    · exact hhard a b c le_rfl le_rfl le_rfl ha hb hc
                        A B hAB hpA hqA hrA hpB hqB hrB
                    · obtain ⟨hdil, -⟩ :=
                        tilesPair_image_dilate_of_prime_not_dvd_card
                          (tilesPair_symm hAB) hr hrB
                      apply fiber_thd hc (tilesPair_symm hdil)
                      intro x hx
                      obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.mp hx
                      exact ⟨b₀, nsmul_eq_mul _ b₀⟩
                  · obtain ⟨hdil, -⟩ :=
                      tilesPair_image_dilate_of_prime_not_dvd_card
                        (tilesPair_symm hAB) hq hqB
                    apply fiber_snd hb (tilesPair_symm hdil)
                    intro x hx
                    obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.mp hx
                    exact ⟨b₀, nsmul_eq_mul _ b₀⟩
                · obtain ⟨hdil, -⟩ :=
                    tilesPair_image_dilate_of_prime_not_dvd_card
                      (tilesPair_symm hAB) hp hpB
                  apply fiber_fst ha (tilesPair_symm hdil)
                  intro x hx
                  obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.mp hx
                  exact ⟨b₀, nsmul_eq_mul _ b₀⟩
              · obtain ⟨hdil, hinj⟩ :=
                  tilesPair_image_dilate_of_prime_not_dvd_card hAB hr hrA
                apply maskT2Three_of_image_dilate_thd hp hq hr hpq hpr hqr
                  _ hinj hrA hrangeA
                apply div_thd hc hdil
                intro x hx
                obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp hx
                exact ⟨a₀, nsmul_eq_mul _ a₀⟩
            · obtain ⟨hdil, hinj⟩ :=
                tilesPair_image_dilate_of_prime_not_dvd_card hAB hq hqA
              apply maskT2Three_of_image_dilate_snd hp hq hr hpq hpr hqr
                _ hinj hqA hrangeA
              apply div_snd hb hdil
              intro x hx
              obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp hx
              exact ⟨a₀, nsmul_eq_mul _ a₀⟩
          · obtain ⟨hdil, hinj⟩ :=
              tilesPair_image_dilate_of_prime_not_dvd_card hAB hp hpA
            apply maskT2Three_of_image_dilate_fst hp hq hr hpq hpr hqr
              _ hinj hpA hrangeA
            apply div_fst ha hdil
            intro x hx
            obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨a₀, nsmul_eq_mul _ a₀⟩

/-! ## 2. 最小硬核：LL 三平方 (T2) 本体签名 -/

/-- **三平方反向最小硬核**：Łaba–Londner 三素数 (T2) 必要性
（奇：arXiv:2106.14044 Thm 1.2；偶：arXiv:2207.11809 主定理）
的 mask 形式。`p q r` 两两不同素数（下文定理中假设，含 2、
无排序、无门槛），`A ⊕ B = ZMod (p²q²r²)` 且
`|A| = |B| = p*q*r` 时 `A` 满足 mask 版 (T2)
`ReverseT2.MaskT2Three`。这是供给
`SquareBatch2D.SquareReverseSupply` 的全部剩余内容
（`squareReverseSupply_of_hardCore`）；本体未证，卡点见文件头。 -/
def SquareHardCore (p q r : ℕ) : Prop :=
  ∀ A B : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
    TilesPair A B → A.card = p * q * r → B.card = p * q * r →
    MaskT2Three p q r A

/-- 铺砌对基数乘积 = 模数。 -/
theorem card_mul_eq_of_tilesPair {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (hAB : TilesPair A B) :
    A.card * B.card = p ^ a * q ^ b * r ^ c := by
  haveI : NeZero (p ^ a * q ^ b * r ^ c) :=
    ⟨Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c) |>.ne'⟩
  rw [card_mul_of_tilesPair hAB, ZMod.card]

/-- 指数为 1 的轴不可能三素数同整除两边基数：
`s ∣ A`、`s ∣ B` 给 `s² ∣ A*B = s * t^x * u^y`，故
`s ∣ t^x * u^y`，与素数两两不同矛盾。 -/
theorem not_dvd_both_of_exp_one {s t u x y A B : ℕ}
    (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (hst : s ≠ t) (hsu : s ≠ u)
    (hA : s ∣ A) (hB : s ∣ B)
    (hprod : A * B = s * t ^ x * u ^ y) : False := by
  have hss : s * s ∣ A * B := mul_dvd_mul hA hB
  rw [hprod] at hss
  obtain ⟨k, hk⟩ := hss
  have h1 : t ^ x * u ^ y = s * k :=
    Nat.eq_of_mul_eq_mul_left hs.pos (by
      calc s * (t ^ x * u ^ y) = s * t ^ x * u ^ y := by ring
        _ = s * s * k := hk
        _ = s * (s * k) := by ring)
  have hdvd : s ∣ t ^ x * u ^ y := ⟨k, h1⟩
  rcases hs.dvd_mul.mp hdvd with h | h
  · exact hst ((Nat.prime_dvd_prime_iff_eq hs ht).mp
      (hs.dvd_of_dvd_pow h))
  · exact hsu ((Nat.prime_dvd_prime_iff_eq hs hu).mp
      (hs.dvd_of_dvd_pow h))

/-- 三个不同素数同整除 `n` ⇒ 乘积整除 `n`。 -/
theorem mul_dvd_of_dvd_dvd_dvd {p q r n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpn : p ∣ n) (hqn : q ∣ n) (hrn : r ∣ n) :
    p * q * r ∣ n := by
  have hcop1 : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop2 : Nat.Coprime (p * q) r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).mpr hpr)
      ((Nat.coprime_primes hq hr).mpr hqr)
  exact hcop2.mul_dvd_of_dvd_of_dvd
    (hcop1.mul_dvd_of_dvd_of_dvd hpn hqn) hrn

/-- 归纳硬核输入在三平方范围内的化约：指数
`a' b' c' ∈ {1,2}`、三素数同整除两边基数时，或与基数乘积
矛盾（某指数为 1），或恰为硬核情形
（`a'=b'=c'=2`、`|A|=|B|=pqr`）。 -/
theorem hardCore_input_of_squareHardCore {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcore : SquareHardCore p q r)
    {a' b' c' : ℕ} (ha' : a' ≤ 2) (hb' : b' ≤ 2) (hc' : c' ≤ 2)
    (ha0 : 0 < a') (hb0 : 0 < b') (hc0 : 0 < c')
    {A B : Finset (ZMod (p ^ a' * q ^ b' * r ^ c'))}
    (hAB : TilesPair A B)
    (hpA : p ∣ A.card) (hqA : q ∣ A.card) (hrA : r ∣ A.card)
    (hpB : p ∣ B.card) (hqB : q ∣ B.card) (hrB : r ∣ B.card) :
    MaskT2Three p q r A := by
  have hprod := card_mul_eq_of_tilesPair hp hq hr hAB
  rcases (by omega : a' = 1 ∨ a' = 2) with rfl | rfl
  · exact False.elim (not_dvd_both_of_exp_one (x := b') (y := c')
      hp hq hr hpq hpr hpA hpB (hprod.trans (by simp)))
  rcases (by omega : b' = 1 ∨ b' = 2) with rfl | rfl
  · exact False.elim (not_dvd_both_of_exp_one (x := 2) (y := c')
      hq hp hr (Ne.symm hpq) hqr hqA hqB (hprod.trans (by ring)))
  rcases (by omega : c' = 1 ∨ c' = 2) with rfl | rfl
  · exact False.elim (not_dvd_both_of_exp_one (x := 2) (y := 2)
      hr hp hq (Ne.symm hpr) (Ne.symm hqr) hrA hrB
      (hprod.trans (by ring)))
  -- 全指数 2：整除 + 乘积 ⇒ |A| = |B| = pqr
  obtain ⟨s, hs⟩ := mul_dvd_of_dvd_dvd_dvd hp hq hr hpq hpr hqr
    hpA hqA hrA
  obtain ⟨t, ht⟩ := mul_dvd_of_dvd_dvd_dvd hp hq hr hpq hpr hqr
    hpB hqB hrB
  have hpqr : 0 < p * q * r :=
    Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hst : s * t = 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpqr hpqr) (by
      calc (p * q * r) * (p * q * r) * (s * t)
          = A.card * B.card := by rw [hs, ht]; ring
        _ = p ^ 2 * q ^ 2 * r ^ 2 := hprod
        _ = (p * q * r) * (p * q * r) * 1 := by ring)
  have hs1 : s = 1 := by
    have hle : s ≤ 1 := Nat.le_of_dvd one_pos ⟨t, hst.symm⟩
    have hne : s ≠ 0 := by rintro rfl; simp at hst
    omega
  have ht1 : t = 1 := by
    have hle : t ≤ 1 := Nat.le_of_dvd one_pos ⟨s, by rw [mul_comm]; exact hst.symm⟩
    have hne : t ≠ 0 := by rintro rfl; simp at hst
    omega
  exact hcore A B hAB (by rw [hs, hs1, mul_one])
    (by rw [ht, ht1, mul_one])

/-! ## 3. 供给缩到硬核 + 反向组装 -/

/-- 三平方循环铺砌 ⇒ mask (T2)，只剩硬核：
无门槛统一归纳 + 硬核输入化约。 -/
theorem maskT2Three_square_of_hardCore {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcore : SquareHardCore p q r)
    {A : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hTiles : ReflectDigit.Tiles A) :
    MaskT2Three p q r A :=
  maskT2Three_of_tiles_induction_noThreshold hp hq hr hpq hpr hqr
    6 2 2 2 rfl
    (fun a' b' c' ha' hb' hc' ha0 hb0 hc0 A B hAB
        hpA hqA hrA hpB hqB hrB =>
      hardCore_input_of_squareHardCore hp hq hr hpq hpr hqr hcore
        ha' hb' hc' ha0 hb0 hc0 hAB hpA hqA hrA hpB hqB hrB)
    A hTiles

/-- **供给缩到硬核**：`SquareHardCore p q r` ⇒ 第二批供给
`SquareBatch2D.SquareReverseSupply p q r`（三平方铺砌 ⇒
修正版 `FiniteT2'`）。经代表元 mask 桥
（`tiles_cyclicRep_iff` + `maskT2Three_cyclicRep_iff_finiteT2'`）。 -/
theorem squareReverseSupply_of_hardCore {p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcore : SquareHardCore p q r) :
    SquareBatch2D.SquareReverseSupply p q r := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  haveI : NeZero r := ⟨hr.ne_zero⟩
  intro X _hX hTiles
  have hrepTiles : ReflectDigit.Tiles
      (cyclicRep hp hq hr hpq hpr hqr X) :=
    (tiles_cyclicRep_iff hp hq hr hpq hpr hqr X).mp hTiles
  have hmask : MaskT2Three p q r
      (cyclicRep hp hq hr hpq hpr hqr X) :=
    maskT2Three_square_of_hardCore hp hq hr hpq hpr hqr hcore
      hrepTiles
  exact (maskT2Three_cyclicRep_iff_finiteT2' hp hq hr hpq hpr hqr
    hTiles).mp hmask

/-- **三平方反向组装（硬核条件版）**：硬核 ⇒ 非空三平方
铺砌集有非空谱。接第二批 `square_reverse_of_supply`
（(T1) 无门槛已证 + (T1)+(T2') digit 谱集已证）。
硬核本体未证前不标三平方反向过 Lean。 -/
theorem square_reverse_of_hardCore {p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcore : SquareHardCore p q r)
    {X : Finset (SquareBranches.Sq p q r)} (hX : X.Nonempty)
    (hTiles : SquareMissing.TilesG X) :
    ∃ Y : Finset (SquareBranches.Sq p q r),
      Y.Nonempty ∧ IsSpectralPair X Y := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  haveI : NeZero r := ⟨hr.ne_zero⟩
  exact SquareBatch2D.square_reverse_of_supply hp hq hr hpq hpr hqr
    (squareReverseSupply_of_hardCore hp hq hr hpq hpr hqr hcore)
    hX hTiles

/-! ## 4. 门槛子情形无条件关闭（LL Cor 1.5 特化） -/

/-- 门槛子情形硬核：`p < q < r`、`p * q < r` 时
`SquareHardCore p q r` 无条件成立，经已证门槛硬核
`SplittingHardCore.splittingHardCore_proved`
（LL arXiv:2407.11374 Thm 1.2 / Cor 1.5 在指数 (2,2,2)
的特化，门槛 `p^(2-1) * q^(2-1) = p * q < r`）。
一般三元组（如 (2,3,5)）不满足门槛，不在此列。 -/
theorem squareHardCore_of_threshold {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hthr : p * q < r) :
    SquareHardCore p q r := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  haveI : NeZero r := ⟨hr.ne_zero⟩
  intro A B hAB hAcard hBcard
  exact SplittingHardCore.splittingHardCore_proved p q r 2 2 2
    hp hq hr hpq hqr (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hthr) A B hAB
    (by rw [hAcard]; exact ⟨q * r, by ring⟩)
    (by rw [hAcard]; exact ⟨p * r, by ring⟩)
    (by rw [hAcard]; exact ⟨p * q, by ring⟩)
    (by rw [hBcard]; exact ⟨q * r, by ring⟩)
    (by rw [hBcard]; exact ⟨p * r, by ring⟩)
    (by rw [hBcard]; exact ⟨p * q, by ring⟩)

/-- 门槛子情形供给无条件：`p < q < r`、`p * q < r` ⇒
`SquareReverseSupply p q r`，进而该三元组反向无条件。 -/
theorem squareReverseSupply_of_threshold {p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hthr : p * q < r) :
    SquareBatch2D.SquareReverseSupply p q r :=
  squareReverseSupply_of_hardCore hp hq hr
    (Nat.ne_of_lt hpq) (Nat.ne_of_lt (lt_trans hpq hqr))
    (Nat.ne_of_lt hqr)
    (squareHardCore_of_threshold hp hq hr hpq hqr hthr)

/-! ## 5. 含 2 真调用例：(2,3,7) 门槛子情形全无条件 -/

/-- 例（含 2）：`2 * 3 < 7`，故 `(2,3,7)` 硬核、供给、
全群铺砌的 `FiniteT2'` 与非空谱全部无条件，真经本文件
硬核化约链（非平凡性在供给链本身：全群集基数
`2²·3²·7²`，归纳约化到硬核输入后由门槛硬核关闭）。 -/
theorem example_reverse_237 :
    SquareHardCore 2 3 7 ∧
    SquareBatch2D.SquareReverseSupply 2 3 7 ∧
    ReverseT2.FiniteT2' (p := 2) (q := 3) (r := 7)
      (a := 2) (b := 2) (c := 2) Finset.univ ∧
    ∃ Y : Finset (SquareBranches.Sq 2 3 7),
      Y.Nonempty ∧ IsSpectralPair Finset.univ Y := by
  have hcore : SquareHardCore 2 3 7 :=
    squareHardCore_of_threshold (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hsup : SquareBatch2D.SquareReverseSupply 2 3 7 :=
    squareReverseSupply_of_threshold (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hTiles : SquareMissing.TilesG
      (Finset.univ : Finset (SquareBranches.Sq 2 3 7)) :=
    SquareBatch2D.tilesG_iff_crtTiles.mpr ReflectDigit.tiles_univ
  have hT2 : ReverseT2.FiniteT2' (p := 2) (q := 3) (r := 7)
      (a := 2) (b := 2) (c := 2) Finset.univ :=
    hsup Finset.univ Finset.univ_nonempty
      (SquareBatch2D.tilesG_iff_crtTiles.mp hTiles)
  exact ⟨hcore, hsup, hT2,
    square_reverse_of_hardCore (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hcore
      Finset.univ_nonempty hTiles⟩

/-! ## 6. 验收：签名与公理 -/

#check @maskT2Three_of_tiles_induction_noThreshold
#check @SquareHardCore
#check @not_dvd_both_of_exp_one
#check @hardCore_input_of_squareHardCore
#check @maskT2Three_square_of_hardCore
#check @squareReverseSupply_of_hardCore
#check @square_reverse_of_hardCore
#check @squareHardCore_of_threshold
#check @squareReverseSupply_of_threshold
#check @example_reverse_237

#print axioms maskT2Three_of_tiles_induction_noThreshold
#print axioms hardCore_input_of_squareHardCore
#print axioms maskT2Three_square_of_hardCore
#print axioms squareReverseSupply_of_hardCore
#print axioms square_reverse_of_hardCore
#print axioms squareHardCore_of_threshold
#print axioms squareReverseSupply_of_threshold
#print axioms example_reverse_237

end PaqBRC.SquareBatch3D
