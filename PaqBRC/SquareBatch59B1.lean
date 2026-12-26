module

public import PaqBRC.SquareBatch58B

@[expose] public section

/-!
# 三平方 batch59 项 59B1：S3 note-215 §6 原行/图册硬核

派单：batch59 59B1（基线 `dcc6457`）。目标原签名
`ParallelS3.GraphAtlasUnitlessRow11` 与
`SquareBatch11A.AtlasCrossPeriodRow11`（note-215 §6）。
消费 58B 真比较二分 + 57B 双相对系数，不重造
54A/55B/56B/57B/58B 已真证部分，不新造 supply/axiom。

## 本批实际结果

1. **全局一元右支真关闭（对岸行，非仅 coindex 出口）**：
   纸稿 §6 在 `Y` 全局 `C` 低一元时走 `_207 §A`
   prime-power coindex 闭两岸铺砌；原签名
   `GraphAtlasUnitlessRow11` 需要的却是对岸 `X` 行。
   本批用 §A 同一纤维论证的本形状特化真证对岸行：
   固定 `(A 坐标 a, C 低 δ)` 的 `X` 纤维基数 `≤ q`
   （`card_fiberX_le_of_globalLowR`）——若 `> q`，
   或全同 `B` 低（`¬PureTopR X` 使 `topQ` 单射，
   基数 `≤ q`），或有异 `B` 低真点对，其正交和在
   `Y` 全局 `C` 低一元下 `C` 相位为常数、化为
   `Y` 的 `Q²` 纯零（`pureZeroQ2_of_globalLowR_pair`），
   与 `PureTopQ X` 给的 `Q¹` 纯零合流经 56B 预算给
   `q² ∣ p²qr`，矛盾。纤维共 `p²r` 个、总点数
   `p²qr`，饱和迫使每纤维非空，即每行 `(u,i,δ)`
   非空（`rowX_of_globalLowR`，与 `q,r` 大小无关）。
   镜像 `X` 全局 `B` 低一元 ⇒ `Y` 每行非空
   （`rowY_of_globalLowQ`，`swap23` 搬运）。
   故 coindex 出口在本签名内被加强为原行结论，
   不是把「有出口」冒充「行非空」；铺砌结论本身
   未在此重复导出。
2. **小岸行与周期行无条件化**：58B
   `rowX_or_globalLowR_of_lt` 的右支由 1 消去，
   `q < r` 时原上下文（两岸单位图、`¬CrossAnchor Y`、
   质量、片内平移封闭）下 `X` unitless 行真证
   （`rowX_of_lt59`）；镜像 `r < q` 的 `Y` 行
   （`rowY_of_lt59`）。周期行同理
   （`periodRowX59` / `periodRowY59`，即
   `AtlasCrossPeriodRow11` 周期分量在两岸图册 +
   对岸 `¬CrossAnchor` 情形关闭）。
3. **大岸行全比较支（`m=1` 计数输入下）**：
   57B 双相对分离核心的变体
   `row_nonempty_of_cross_comparison_top_ne`：
   比较点对的 `B` 顶差 `w` 不被 `q` 整除时，
   不需 `q < r` 的缺失标签——相对 `A/C` 分离给
   行相位和对一切 `C` 顶标签恒定；缺失标签支与
   57B 同，全标签出现支由出现标签的 `B` 低互异 +
   `ζ_q^{w·b}` 互异矛盾。经 `swap23` 得大岸
   `Y` 行：`m_(s,b)=1` 即 `massLowQ Y s b = r`
   （54A 计数：该 `(s,b)` 层恰 `pr` 点、出现
   `(i,c)` 对恰 `p` 个）+ 全 `A²B²`/顶 `C` 比较
   （`lowP` 异、`lowQ` 异、`lowR` 同、`topR` 异）
   ⇒ 行非空（`rowY_of_mass_and_fullComparison`，
   无 `q<r` 假设）；镜像 `X` 行
   （`rowX_of_mass_and_fullComparison`）。
   与 58B 比较二分合流：大岸行或只剩顶位相等
   （`Δ_C = 0`）的比较形状
   （`rowY_or_topEqComparison_of_mass` 及镜像）——
   这正是纸稿「无全比较 ⇒ 直接打包」支的精确
   残余形状，未冒充行结论。
4. **`AtlasCrossPeriodRow11` 交叉侧接回**：
   周期侧图册在小岸序（`atlasY_of_periodR_of_lt` /
   `atlasX_of_periodQ_of_lt`，周期行 + 11A 行计数
   饱和图册）与大岸 `m=1` + 全比较
   （`atlasY_of_periodR_mass_fullComparison` /
   `atlasX_of_periodQ_mass_fullComparison`）两情形
   真证 `CrossAnchor` 分量所需的 `AtlasSlice` 形状
   （以周期 + 质量/比较为输入，不假设图册本身）。

## 精确残余（未核销，不冒充）

* **`m_(s,b)=1` 本体**：纸稿 §6 后段经 `W_(u,s)`
  DFT 块迹整性 + 加性数组证 `m=1`；本批只消费
  `massLowQ = r` 这一等价计数形状，未形式化
  `m` 整性/`m=1` 导出。大岸行在无质量输入时
  仍残余。
* **无全比较直接打包支**：纸稿在无
  `A²B²`/顶 `C` 比较时直接打包 `Y` 铺砌
  （含 `B=2` 小包与 `B` 奇 207 支）；本批只登记
  精确残余形状（比较顶位相等），打包/铺砌出口
  未形式化，故原签名行结论在该支仍未关闭——
  若 GPT 路由要求原签名在此支也给行，须修路由
  为铺砌出口或补打包本体，保留原签名不改。
* **交叉侧图册缺席情形**：`AtlasCrossPeriodRow11`
  允许一岸以 `CrossAnchor` 代替单位图；本批周期
  图册仍假设两岸单位图 + 对岸 `¬CrossAnchor`
  （小岸序）或周期 + `m=1` + 全比较（大岸）。
  `CrossAnchor ⇒ Period`（§3 锚周期本体）与
  图册缺席时质量输入的来源未在本批形式化。
* 两原签名本体仍未全证，顶层正反仍条件，
  不标过 Lean。
-/

namespace PaqBRC.SquareBatch59B1

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch3A PaqBRC.SquareBatch4B
  PaqBRC.SquareBatch5A PaqBRC.SquareBatch6A
  PaqBRC.SquareBatch9A PaqBRC.SquareBatch54A
  PaqBRC.SquareBatch55B PaqBRC.SquareBatch56B
  PaqBRC.SquareBatch57B PaqBRC.SquareBatch58B
  PaqBRC.ParallelS3

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 全局一元：对岸纤维界与行饱和（207 §A 纤维论证） -/

/-- **`C` 相位化简**（57B `bphase_eq_of_lowQ_eq` 的
`C` 轴版）：`lowR x = lowR x'` 时比较的 `C` 相位
只依赖 `lowR y`。 -/
theorem cphase_eq_of_lowR_eq {x x' y : Sq p q r}
    (h : lowR x = lowR x') :
    ZMod.stdAddChar (y.2.2 * (x'.2.2 - x.2.2)) =
      (ZMod.stdAddChar (1 : ZMod r)) ^
        (((x'.2.2 - x.2.2).val / r) * lowR y) := by
  have hmod : (x'.2.2 - x.2.2).val % r = 0 :=
    sub_val_mod_eq_zero_of_eq h
  have hrpos : 0 < r := NeZero.pos r
  have hΔ : x'.2.2 - x.2.2 =
      ((r * ((x'.2.2 - x.2.2).val / r) : ℕ) :
        ZMod (r ^ 2)) := by
    calc x'.2.2 - x.2.2 =
          ((x'.2.2 - x.2.2).val : ZMod (r ^ 2)) :=
        (ZMod.natCast_zmod_val _).symm
      _ = ((r * ((x'.2.2 - x.2.2).val / r) : ℕ) :
          ZMod (r ^ 2)) := by
        rw [Nat.mul_div_cancel'
          (Nat.dvd_of_mod_eq_zero hmod)]
  rw [hΔ, mul_comm y.2.2, stdAddChar_top_mul]
  have hw : (x'.2.2 - x.2.2).val / r < r := by
    apply Nat.div_lt_of_lt_mul
    have hlt := ZMod.val_lt (x'.2.2 - x.2.2)
    simpa [pow_two] using hlt
  have hval : (((r * ((x'.2.2 - x.2.2).val / r) : ℕ) :
        ZMod (r ^ 2))).val =
      r * ((x'.2.2 - x.2.2).val / r) :=
    ZMod.val_natCast_of_lt (by
      have := (Nat.mul_lt_mul_left hrpos).mpr hw
      simpa [pow_two] using this)
  rw [hval, Nat.mul_div_cancel_left _ hrpos]
  simp only [lowR]

/-- **全局 `C` 低一元 + 异 `B` 低真点对 ⇒ `Y` 的
`Q²` 纯零**：同 `A` 坐标、同 `C` 低、异 `B` 低的
`x, x' ∈ X` 的正交和在 `Y` 全局 `C` 低一元下
`C` 相位为常数，化为一维 `∑ ζ_{q²}^{Δ·y_q} = 0`，
分圆整除去缩放（机制同 56B
`pureZeroQ2_of_pureQDiff`，`C` 坐标不必全同）。 -/
theorem pureZeroQ2_of_globalLowR_pair (hq : q.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {c₀ : ℕ} (hglobal : ∀ y ∈ Y, lowR y = c₀)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (h1 : x.1 = x'.1) (hR : lowR x = lowR x')
    (hQ : lowQ x ≠ lowQ x') :
    CRTBox.PureZero (p := p) (q := q) (r := r)
      (A := 2) (B := 2) (C := 2) Y 1 2 := by
  classical
  have hne : x ≠ x' := fun h => hQ (by rw [h])
  have hsum : ∑ y ∈ Y, productChar (x' - x) y = 0 := by
    have h := hs.symm.orthogonal x hx x' hx' hne
    unfold Selector.gram at h
    rw [← h]
    apply sum_congr rfl
    intro y _
    rw [SquareStar.productChar_sub_left,
      SquareStar.productChar_comm y x,
      SquareStar.productChar_comm y x']
  set K : ℂ := (ZMod.stdAddChar (1 : ZMod r)) ^
    (((x'.2.2 - x.2.2).val / r) * c₀) with hKdef
  have hterm : ∀ y ∈ Y, productChar (x' - x) y =
      K * (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^
        ((x' - x).2.1.val * y.2.1.val) := by
    intro y hy
    unfold productChar
    have e1 : (x' - x).1 = 0 := by
      show x'.1 - x.1 = 0
      rw [← h1, sub_self]
    have eC : ZMod.stdAddChar ((x' - x).2.2 * y.2.2) = K := by
      have h2 : (x' - x).2.2 = x'.2.2 - x.2.2 := rfl
      rw [h2, mul_comm, cphase_eq_of_lowR_eq hR,
        hglobal y hy]
    have hcast : (x' - x).2.1 * y.2.1 =
        (((x' - x).2.1.val * y.2.1.val : ℕ) :
          ZMod (q ^ 2)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    rw [e1, eC, hcast, stdAddChar_natCast_pow]
    simp only [zero_mul, AddChar.map_zero_eq_one, one_mul]
    ring
  have hsum1 : ∑ y ∈ Y,
      (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^
        ((x' - x).2.1.val * y.2.1.val) = 0 := by
    have hK : K ≠ 0 :=
      pow_ne_zero _ (stdAddChar_ne_zero _)
    have h2 : K * ∑ y ∈ Y,
        (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^
          ((x' - x).2.1.val * y.2.1.val) = 0 := by
      rw [Finset.mul_sum, ← hsum]
      exact sum_congr rfl fun y hy => (hterm y hy).symm
    exact (mul_eq_zero.mp h2).resolve_left hK
  have hgoal : ∑ y ∈ Y,
      (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^ y.2.1.val
      = 0 := by
    set M : Polynomial ℤ :=
      ∑ y ∈ Y, Polynomial.X ^ y.2.1.val with hMdef
    set ζ : ℂ := ZMod.stdAddChar (1 : ZMod (q ^ 2))
      with hζdef
    have hprim : IsPrimitiveRoot ζ (q ^ 2) :=
      CoarseChar.prim (q ^ 2)
    have hΔ : ¬ q ∣ (x' - x).2.1.val := by
      have hmod : (x' - x).2.1.val % q ≠ 0 :=
        sub_val_mod_ne_zero hQ
      intro hdvd
      exact hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)
    have hprimΔ :
        IsPrimitiveRoot (ζ ^ (x' - x).2.1.val) (q ^ 2) :=
      hprim.pow_of_coprime _
        (Nat.Coprime.pow_right 2
          (hq.coprime_iff_not_dvd.mpr hΔ).symm)
    have hevalΔ :
        Polynomial.aeval (ζ ^ (x' - x).2.1.val) M = 0 := by
      rw [hMdef]
      simp only [map_sum, map_pow, Polynomial.aeval_X]
      rw [← hsum1]
      apply sum_congr rfl
      intro y _
      rw [← pow_mul]
    have hdvd : Polynomial.cyclotomic (q ^ 2) ℤ ∣ M := by
      rw [Polynomial.cyclotomic_eq_minpoly hprimΔ
          (pow_pos hq.pos 2),
        ← minpoly.isIntegrallyClosed_dvd_iff
          (hprimΔ.isIntegral (pow_pos hq.pos 2))]
      exact hevalΔ
    obtain ⟨F, hF⟩ := hdvd
    have heval : Polynomial.aeval ζ M = 0 := by
      rw [hF]
      simp only [map_mul]
      rw [show Polynomial.aeval ζ
          (Polynomial.cyclotomic (q ^ 2) ℤ) = 0 from by
        rw [Polynomial.cyclotomic_eq_minpoly hprim
          (pow_pos hq.pos 2)]
        exact minpoly.aeval _ _]
      simp
    rw [hMdef] at heval
    simpa only [map_sum, map_pow, Polynomial.aeval_X]
      using heval
  rw [CRTBox.pureZero_iff]
  rw [← hgoal]
  apply sum_congr rfl
  intro y _
  have key : ∀ n : ℕ, n = q ^ 2 → ∀ [NeZero n],
      ZMod.stdAddChar ((y.2.1.val : ℕ) : ZMod n) =
        (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^ y.2.1.val := by
    intro n hn _
    subst hn
    rw [stdAddChar_natCast_pow]
  exact key _ (by simp [CRTBox.axes])

/-- **对岸纤维界**（207 §A 纤维论证本形状特化）：
`Y` 全局 `C` 低一元时，固定 `(A 坐标, C 低)` 的
`X` 纤维基数 `≤ q`。 -/
theorem card_fiberX_le_of_globalLowR (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hnRX : ¬ PureTopR X)
    (hcard : X.card = p ^ 2 * q * r)
    (hglobal : ∃ c₀ < r, ∀ y ∈ Y, lowR y = c₀)
    (a : ZMod (p ^ 2)) (δ : ℕ) :
    (X.filter fun x => x.1 = a ∧ lowR x = δ).card ≤ q := by
  classical
  obtain ⟨c₀, -, hglob⟩ := hglobal
  by_contra hgt
  push Not at hgt
  by_cases hpair : ∃ x ∈ X, ∃ x' ∈ X, x.1 = a ∧
      lowR x = δ ∧ x'.1 = a ∧ lowR x' = δ ∧
      lowQ x ≠ lowQ x'
  · obtain ⟨x, hx, x', hx', hxa, hxδ, hx'a, hx'δ, hQ⟩ :=
      hpair
    have hQ2 := pureZeroQ2_of_globalLowR_pair hq hs hglob
      hx hx' (by rw [hxa, hx'a]) (by rw [hxδ, hx'δ]) hQ
    have hQ1 := pureZeroQ_of_pureTopQ hq hs hQX
    have hdvd : q ^ 2 ∣ Y.card :=
      sq_dvd_card_of_pureZeroQ hq hQ1 hQ2
    rw [← hs.card_eq, hcard] at hdvd
    have hq2 : q ∣ p ^ 2 * r := by
      have h : q * q ∣ q * (p ^ 2 * r) := by
        convert hdvd using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h
    rcases (Nat.Prime.dvd_mul hq).mp hq2 with h | h
    · have h2 := Nat.Prime.dvd_of_dvd_pow hq h
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
        h2).symm
    · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)
  · -- 全同 B 低：topQ 单射
    have hsame : ∀ x ∈ X, x.1 = a → lowR x = δ →
        ∀ x' ∈ X, x'.1 = a → lowR x' = δ →
        lowQ x = lowQ x' := by
      intro x hx hxa hxδ x' hx' hx'a hx'δ
      by_contra hne
      exact hpair ⟨x, hx, x', hx', hxa, hxδ, hx'a, hx'δ,
        hne⟩
    have hle := card_le_card_of_injOn
      (s := X.filter fun x => x.1 = a ∧ lowR x = δ)
      (t := range q) (f := topQ)
      (fun x _ => mem_range.mpr (topQ_lt hq.pos x))
      (fun x hx x' hx' htop => by
        obtain ⟨hxX, hxa, hxδ⟩ := mem_filter.mp hx
        obtain ⟨hx'X, hx'a, hx'δ⟩ := mem_filter.mp hx'
        have hQ : lowQ x = lowQ x' :=
          hsame x hxX hxa hxδ x' hx'X hx'a hx'δ
        by_cases htopR : topR x = topR x'
        · exact eq_of_low_top
            (by unfold lowP; rw [hxa, hx'a])
            (by unfold topP; rw [hxa, hx'a])
            hQ htop (by rw [hxδ, hx'δ]) htopR
        · exfalso
          exact hnRX ⟨x, hxX, x', hx'X, by rw [hxa, hx'a],
            by rw [coordQ_eq_cast x, coordQ_eq_cast x',
              hQ, htop],
            by rw [hxδ, hx'δ], htopR⟩)
    rw [card_range] at hle
    omega

/-- **全局 `C` 低一元 ⇒ `X` 每行非空**（纤维饱和：
`p²r` 个纤维各 `≤ q`、总点数 `p²qr`，空纤维使
总和严格小于总点数）。与 `q, r` 大小无关，
原签名对岸行在此情形关闭。 -/
theorem rowX_of_globalLowR (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hnRX : ¬ PureTopR X)
    (hcard : X.card = p ^ 2 * q * r)
    (hglobal : ∃ c₀ < r, ∀ y ∈ Y, lowR y = c₀) :
    ∀ u < p, ∀ i < p, ∀ δ < r,
      ∃ x ∈ X, lowP x = u ∧ topP x = i ∧ lowR x = δ := by
  classical
  intro u hu i hi δ hδ
  set a : ZMod (p ^ 2) := ((u + p * i : ℕ) : ZMod (p ^ 2))
    with hadef
  by_contra hempty
  have hfiber0 : (X.filter fun x => x.1 = a ∧
      lowR x = δ).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx ⟨hxa, hxδ⟩
    exact hempty ⟨x, hx,
      ((coordP_eq_iff hu hi).mp hxa).1,
      ((coordP_eq_iff hu hi).mp hxa).2, hxδ⟩
  have hsum : X.card = ∑ z ∈ (univ : Finset (ZMod (p ^ 2)))
        ×ˢ range r,
      (X.filter fun x => x.1 = z.1 ∧ lowR x = z.2).card := by
    rw [card_eq_sum_card_fiberwise
      (s := X) (t := (univ : Finset (ZMod (p ^ 2)))
        ×ˢ range r) (f := fun x => (x.1, lowR x))
      (fun x _ => mem_product.mpr
        ⟨mem_univ _, mem_range.mpr (lowR_lt hr.pos x)⟩)]
    apply sum_congr rfl
    intro z _
    congr 1
  have hlt : ∑ z ∈ (univ : Finset (ZMod (p ^ 2)))
        ×ˢ range r,
      (X.filter fun x => x.1 = z.1 ∧ lowR x = z.2).card <
      ∑ _z ∈ (univ : Finset (ZMod (p ^ 2))) ×ˢ range r,
        q := by
    apply Finset.sum_lt_sum
    · intro z _
      exact card_fiberX_le_of_globalLowR hp hq hr hpq hqr
        hs hQX hnRX hcard hglobal z.1 z.2
    · exact ⟨(a, δ), mem_product.mpr
        ⟨mem_univ _, mem_range.mpr hδ⟩,
        by rw [hfiber0]; exact hq.pos⟩
  rw [Finset.sum_const, card_product, card_univ,
    ZMod.card, card_range, smul_eq_mul] at hlt
  rw [hcard] at hsum
  have hcomm : p ^ 2 * r * q = p ^ 2 * q * r := by ring
  omega

/-- **全局 `B` 低一元 ⇒ `Y` 每行非空（镜像）**：
经 `swap23` 消费 `rowX_of_globalLowR`。 -/
theorem rowY_of_globalLowQ (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hRY : PureTopR Y) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hglobal : ∃ b₀ < q, ∀ x ∈ X, lowQ x = b₀) :
    ∀ s < p, ∀ i < p, ∀ b < q,
      ∃ y ∈ Y, lowP y = s ∧ topP y = i ∧ lowQ y = b := by
  classical
  have hQ' : PureTopQ (Y.image swap23) := by
    obtain ⟨y, hy, y', hy', h1, h2, hlow, htop⟩ := hRY
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩,
      swap23 y', mem_image.mpr ⟨y', hy', rfl⟩, h1, h2,
      hlow, htop⟩
  have hnR' : ¬ PureTopR (Y.image swap23) := by
    rintro ⟨z, hz, z', hz', h1, h2, hlow, htop⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hz'
    exact hnQY ⟨y, hy, y', hy', h1, h2, hlow, htop⟩
  have hcard' : (Y.image swap23).card = p ^ 2 * r * q := by
    rw [card_image_of_injOn swap23_injective.injOn,
      ← hs.card_eq, hcard]
    ring
  obtain ⟨b₀, hb₀, hglob⟩ := hglobal
  have hglobal' : ∃ b₀ < q, ∀ z ∈ X.image swap23,
      lowR z = b₀ := by
    refine ⟨b₀, hb₀, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact hglob x hx
  intro s hslt i hi b hb
  obtain ⟨z, hz, hzs, hzi, hzb⟩ :=
    rowX_of_globalLowR (p := p) (q := r) (r := q)
      hp hr hq hpr (Ne.symm hqr)
      (spectralPair_swap23 hs.symm) hQ' hnR' hcard'
      hglobal' s hslt i hi b hb
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  exact ⟨y, hy, hzs, hzi, hzb⟩

/-! ## 2. 小岸行与周期行：58B 右支消去 -/

/-- **`X` unitless 行真证（`q < r`）**：58B 比较二分
右支（全局一元）由纤维饱和关闭，原上下文下行
无条件非空。 -/
theorem rowX_of_lt59 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hqrlt : q < r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hQX : PureTopQ X)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossY : ¬ CrossAnchor Y)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {u δ i₀ : ℕ} (hu : u < p) (hδ : δ < r) (hi₀ : i₀ < p)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    (hmass : massLowR X u δ = q) :
    ∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧ lowR x = δ := by
  rcases rowX_or_globalLowR_of_lt hp hq hr hpq hpr hqr
      hqrlt hs hPX hQX hnRX hnQY hcard hncrossY
      hgraphX hgraphY hu hδ hi₀ hshift hmass with
    hrow | hglobal
  · exact hrow
  · exact rowX_of_globalLowR hp hq hr hpq hqr hs hQX
      hnRX hcard hglobal u hu i₀ hi₀ δ hδ

/-- **`Y` unitless 行真证（镜像，`r < q`）**。 -/
theorem rowY_of_lt59 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hrqlt : r < q)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossX : ¬ CrossAnchor X)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {s b i₀ : ℕ} (hslt : s < p) (hb : b < q) (hi₀ : i₀ < p)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y)
    (hmass : massLowQ Y s b = r) :
    ∃ y ∈ Y, lowP y = s ∧ topP y = i₀ ∧ lowQ y = b := by
  rcases rowY_or_globalLowQ_of_lt hp hq hr hpq hpr hqr
      hrqlt hs hPY hRY hnRX hnQY hcard hncrossX
      hgraphX hgraphY hslt hb hi₀ hshift hmass with
    hrow | hglobal
  · exact hrow
  · exact rowY_of_globalLowQ hp hq hr hpr hqr hs hRY
      hnQY hcard hglobal s hslt i₀ hi₀ b hb

/-- **`X` 周期行真证（`q < r`）**：
`AtlasCrossPeriodRow11` 周期分量在两岸图册 +
`¬CrossAnchor Y` 情形关闭。 -/
theorem periodRowX59 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hqrlt : q < r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hQX : PureTopQ X)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossY : ¬ CrossAnchor Y)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hper : PeriodQ X)
    (hmass : ∀ u < p, ∀ δ < r, massLowR X u δ = q) :
    ∀ u < p, ∀ i < p, ∀ δ < r,
      ∃ x ∈ X, lowP x = u ∧ topP x = i ∧ lowR x = δ := by
  rcases periodRowX_or_globalLowR_of_lt hp hq hr hpq hpr
      hqr hqrlt hs hPX hQX hnRX hnQY hcard hncrossY
      hgraphX hgraphY hper hmass with hrow | hglobal
  · exact hrow
  · exact rowX_of_globalLowR hp hq hr hpq hqr hs hQX
      hnRX hcard hglobal

/-- **`Y` 周期行真证（镜像，`r < q`）**。 -/
theorem periodRowY59 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hrqlt : r < q)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossX : ¬ CrossAnchor X)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hper : PeriodR Y)
    (hmass : ∀ s < p, ∀ b < q, massLowQ Y s b = r) :
    ∀ s < p, ∀ i < p, ∀ b < q,
      ∃ y ∈ Y, lowP y = s ∧ topP y = i ∧ lowQ y = b := by
  rcases periodRowY_or_globalLowQ_of_lt hp hq hr hpq hpr
      hqr hrqlt hs hPY hRY hnRX hnQY hcard hncrossX
      hgraphX hgraphY hper hmass with hrow | hglobal
  · exact hrow
  · exact rowY_of_globalLowQ hp hq hr hpr hqr hs hRY
      hnQY hcard hglobal

/-! ## 3. 大岸全比较支：双相对分离变体（顶差非零代缺失标签） -/

/-- **双相对分离变体**（57B 核心改收尾）：真实比较
点对 `y, y' ∈ Y`（`lowP` 异、`lowQ` 同、`lowR` 异）
且 `B` 顶差 `w = (y'_B-y_B).val/q` 不被 `q` 整除时，
unitless 片行 `(i₀, δ)` 非空，**不需 `q < r`**。
相对 `A/C` 分离给行相位和对一切 `C` 顶标签恒定；
缺失标签支同 57B，全标签出现支由标签 `0,1` 的
出现 `B` 低互异与 `ζ_q^{w·b}` 互异矛盾。 -/
theorem row_nonempty_of_cross_comparison_top_ne
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hcard : X.card = p ^ 2 * q * r)
    {u δ i₀ : ℕ} (hu : u < p) (hδ : δ < r) (hi₀ : i₀ < p)
    (hnR : ¬ PureTopR X)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    {x₁ : Sq p q r} (hx₁ : x₁ ∈ X) (hx₁u : lowP x₁ = u)
    (hx₁δ : lowR x₁ = δ) (hx₁i : topP x₁ ≠ i₀)
    {y y' : Sq p q r} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hP : lowP y ≠ lowP y') (hQ : lowQ y = lowQ y')
    (hR : lowR y ≠ lowR y')
    (hw : ¬ q ∣ ((y'.2.1 - y.2.1).val / q)) :
    ∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧ lowR x = δ := by
  classical
  by_contra hmiss
  set i₁ := topP x₁ with hi₁def
  have hi₁ : i₁ < p := topP_lt hp.pos x₁
  set w := (y'.2.1 - y.2.1).val / q with hwdef
  -- B/C 相位与行相位
  set φ : Sq p q r → ℂ := fun x =>
    (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x) with hφdef
  set BC : Sq p q r → ℂ := fun x =>
    ZMod.stdAddChar (x.2.1 * (y'.2.1 - y.2.1)) *
      ZMod.stdAddChar (x.2.2 * (y'.2.2 - y.2.2)) with hBCdef
  have hB : ∀ x : Sq p q r,
      ZMod.stdAddChar (x.2.1 * (y'.2.1 - y.2.1)) = φ x :=
    fun x => bphase_eq_of_lowQ_eq hQ
  have hgram : ∑ x ∈ X, star (productChar x y) *
      productChar x y' = 0 :=
    hs.orthogonal y hy y' hy' (fun e => hP (by rw [e]))
  -- 相对 A 分离：行系数全相等
  have hcopA : Nat.Coprime p (q ^ 2 * r ^ 2) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hp hq).mpr hpq).pow_right 2)
      (((Nat.coprime_primes hp hr).mpr hpr).pow_right 2)
  have hzA : ∑ x : X, BC x.val *
      (ZMod.stdAddChar (y'.1 - y.1)) ^ x.val.1.val = 0 := by
    rw [Finset.sum_coe_sort X (fun x => BC x *
      (ZMod.stdAddChar (y'.1 - y.1)) ^ x.1.val), ← hgram]
    exact sum_congr rfl fun x _ => (gram_term_factor x y y').symm
  have hA := HeightSeparation.equal_top_digit_coefficients
    p 1 (q ^ 2 * r ^ 2) hp hcopA
    (ZMod.stdAddChar (y'.1 - y.1))
    (ZMod.stdAddChar (1 : ZMod (q ^ 2 * r ^ 2)))
    (CoarseChar.diffPrim (D := 1) hp y.1 y'.1 hP)
    (CoarseChar.prim _)
    (fun x : X => ⟨x.val.1.val, by
      simpa using ZMod.val_lt x.val.1⟩)
    (fun x : X => ⟨BC x.val, mul_mem
      (CoarseChar.memField (dvd_mul_right _ _) _)
      (CoarseChar.memField (dvd_mul_left _ _) _)⟩)
    hzA u i₁ i₀ (by simpa using hu) hi₁ hi₀
  have hA' : ∑ x ∈ X, (if x.1.val = u + p * i₁ then BC x
        else 0) =
      ∑ x ∈ X, (if x.1.val = u + p * i₀ then BC x else 0) := by
    rw [← Finset.sum_coe_sort X (fun x =>
        if x.1.val = u + p * i₁ then BC x else 0),
      ← Finset.sum_coe_sort X (fun x =>
        if x.1.val = u + p * i₀ then BC x else 0)]
    have hv := congrArg
      (IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (q ^ 2 * r ^ 2))} :
          Set ℂ)).val hA
    simp only [map_sum, apply_ite, map_zero, pow_one] at hv
    refine Eq.trans ?_ (Eq.trans hv ?_) <;>
      refine Finset.sum_congr rfl fun i _ => ?_ <;>
      split_ifs <;> simp
  -- 相对 C 分离：占据行与缺行之差
  have hcopC : Nat.Coprime r q :=
    (Nat.coprime_primes hr hq).mpr (Ne.symm hqr)
  have hφmem : ∀ x : Sq p q r, φ x ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ) :=
    fun x => pow_mem (IntermediateField.subset_adjoin _ _
      (Set.mem_singleton _)) _
  have hzC : ∑ x : X,
      (if lowP x.val = u ∧ topP x.val = i₁ then φ x.val
        else if lowP x.val = u ∧ topP x.val = i₀ then
          -φ x.val else 0) *
        (ZMod.stdAddChar (y'.2.2 - y.2.2)) ^ x.val.2.2.val
      = 0 := by
    rw [Finset.sum_coe_sort X (fun x =>
      (if lowP x = u ∧ topP x = i₁ then φ x
        else if lowP x = u ∧ topP x = i₀ then -φ x else 0) *
        (ZMod.stdAddChar (y'.2.2 - y.2.2)) ^ x.2.2.val)]
    have hterm : ∀ x ∈ X,
        (if lowP x = u ∧ topP x = i₁ then φ x
          else if lowP x = u ∧ topP x = i₀ then -φ x
            else 0) *
          (ZMod.stdAddChar (y'.2.2 - y.2.2)) ^ x.2.2.val =
        (if x.1.val = u + p * i₁ then BC x else 0) -
          (if x.1.val = u + p * i₀ then BC x else 0) := by
      intro x _
      rw [stdAddChar_pow_val]
      by_cases h1 : lowP x = u ∧ topP x = i₁
      · have h2 : ¬ (lowP x = u ∧ topP x = i₀) := by
          rintro ⟨-, htop⟩
          exact hx₁i (by rw [← h1.2, htop])
        rw [if_pos h1, if_pos ((valP_eq_iff hu hi₁).mpr h1),
          if_neg (fun hv => h2 ((valP_eq_iff hu hi₀).mp hv)),
          sub_zero]
        show φ x * _ = BC x
        rw [hBCdef]
        simp only [hB x]
      · by_cases h2 : lowP x = u ∧ topP x = i₀
        · rw [if_neg h1, if_pos h2,
            if_neg (fun hv => h1 ((valP_eq_iff hu hi₁).mp hv)),
            if_pos ((valP_eq_iff hu hi₀).mpr h2), zero_sub]
          show -φ x * _ = -BC x
          rw [hBCdef, neg_mul]
          simp only [hB x]
        · rw [if_neg h1, if_neg h2,
            if_neg (fun hv => h1 ((valP_eq_iff hu hi₁).mp hv)),
            if_neg (fun hv => h2 ((valP_eq_iff hu hi₀).mp hv)),
            sub_self, zero_mul]
    rw [sum_congr rfl hterm, Finset.sum_sub_distrib, hA',
      sub_self]
  have hcoeffmem : ∀ x : Sq p q r,
      (if lowP x = u ∧ topP x = i₁ then φ x
        else if lowP x = u ∧ topP x = i₀ then -φ x else 0) ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ) := by
    intro x
    split_ifs
    · exact hφmem _
    · exact neg_mem (hφmem _)
    · exact zero_mem _

  -- 相对 C 分离：行相位和对一切标签恒定
  have hmiss0 : ∀ t, rowPhaseSum X w u i₀ δ t = 0 := by
    intro t
    apply rowPhaseSum_eq_zero_of_forall_not
    intro x hx ⟨hxu, hxi, hxδ, _⟩
    exact hmiss ⟨x, hx, hxu, hxi, hxδ⟩
  have hpresent : rowPhaseSum X w u i₁ δ (topR x₁) =
      q * φ x₁ :=
    rowPhaseSum_present hp hq hr hpq hqr hs hQX hcard hnR
      hshift hx₁ hx₁u rfl hx₁δ
  have hconst : ∀ t < r,
      rowPhaseSum X w u i₁ δ t = q * φ x₁ := by
    intro t ht
    have hC := HeightSeparation.equal_top_digit_coefficients
      r 1 q hr hcopC
      (ZMod.stdAddChar (y'.2.2 - y.2.2))
      (ZMod.stdAddChar (1 : ZMod q))
      (CoarseChar.diffPrim (D := 1) hr y.2.2 y'.2.2 hR)
      (CoarseChar.prim _)
      (fun x : X => ⟨x.val.2.2.val, by
        simpa using ZMod.val_lt x.val.2.2⟩)
      (fun x : X => ⟨(if lowP x.val = u ∧ topP x.val = i₁
          then φ x.val
          else if lowP x.val = u ∧ topP x.val = i₀ then
            -φ x.val else 0), hcoeffmem x.val⟩)
      hzC δ (topR x₁) t (by simpa using hδ)
      (topR_lt hr.pos x₁) ht
    have hC' : ∀ t' < r,
        ∑ x ∈ X, (if x.2.2.val = δ + r * t' then
            (if lowP x = u ∧ topP x = i₁ then φ x
              else if lowP x = u ∧ topP x = i₀ then -φ x
                else 0) else 0) =
          rowPhaseSum X w u i₁ δ t' -
            rowPhaseSum X w u i₀ δ t' := by
      intro t' ht'
      unfold rowPhaseSum
      rw [Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      by_cases hδt : lowR x = δ ∧ topR x = t'
      · rw [if_pos ((valR_eq_iff hδ ht').mpr hδt)]
        by_cases h1 : lowP x = u ∧ topP x = i₁
        · have h2 : ¬ (lowP x = u ∧ topP x = i₀ ∧
              lowR x = δ ∧ topR x = t') := by
            rintro ⟨-, htop, -, -⟩
            exact hx₁i (by rw [← h1.2, htop])
          rw [if_pos h1,
            if_pos ⟨h1.1, h1.2, hδt.1, hδt.2⟩, if_neg h2,
            sub_zero]
        · by_cases h2 : lowP x = u ∧ topP x = i₀
          · rw [if_neg h1, if_pos h2,
              if_neg (fun h => h1 ⟨h.1, h.2.1⟩),
              if_pos ⟨h2.1, h2.2, hδt.1, hδt.2⟩, zero_sub]
          · rw [if_neg h1, if_neg h2,
              if_neg (fun h => h1 ⟨h.1, h.2.1⟩),
              if_neg (fun h => h2 ⟨h.1, h.2.1⟩), sub_self]
      · rw [if_neg (fun hv => hδt ((valR_eq_iff hδ ht').mp hv)),
          if_neg (fun h => hδt ⟨h.2.2.1, h.2.2.2⟩),
          if_neg (fun h => hδt ⟨h.2.2.1, h.2.2.2⟩), sub_self]
    have hv : (∑ x ∈ X, (if x.2.2.val = δ + r * topR x₁ then
          (if lowP x = u ∧ topP x = i₁ then φ x
            else if lowP x = u ∧ topP x = i₀ then -φ x
              else 0) else 0)) =
        ∑ x ∈ X, (if x.2.2.val = δ + r * t then
          (if lowP x = u ∧ topP x = i₁ then φ x
            else if lowP x = u ∧ topP x = i₀ then -φ x
              else 0) else 0) := by
      rw [← Finset.sum_coe_sort X (fun x =>
          if x.2.2.val = δ + r * topR x₁ then
            (if lowP x = u ∧ topP x = i₁ then φ x
              else if lowP x = u ∧ topP x = i₀ then -φ x
                else 0) else 0),
        ← Finset.sum_coe_sort X (fun x =>
          if x.2.2.val = δ + r * t then
            (if lowP x = u ∧ topP x = i₁ then φ x
              else if lowP x = u ∧ topP x = i₀ then -φ x
                else 0) else 0)]
      have hvv := congrArg
        (IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ)).val hC
      rw [map_sum, map_sum] at hvv
      simp only [pow_one] at hvv
      refine Eq.trans ?_ (Eq.trans hvv ?_) <;>
        refine Finset.sum_congr rfl fun i _ => ?_ <;>
        split_ifs <;> rfl
    rw [hC' (topR x₁) (topR_lt hr.pos x₁), hC' t ht,
      hmiss0, hmiss0, sub_zero, sub_zero, hpresent] at hv
    exact hv.symm
  by_cases hmisslabel : ∃ t < r, t ∉
      (presentB X u i₁ δ).image (rowTopRLabel X u i₁ δ)
  · obtain ⟨t, ht, ht_out⟩ := hmisslabel
    have hmissing : rowPhaseSum X w u i₁ δ t = 0 :=
      rowPhaseSum_eq_zero_of_missing_label hq.pos hnR hshift
        ht_out
    rw [hconst t ht] at hmissing
    have hne : (q : ℂ) * φ x₁ ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hq.pos.ne')
        (pow_ne_zero _ (stdAddChar_ne_zero _))
    exact absurd hmissing hne
  · -- 全标签出现：标签 0,1 的出现 B 低互异、根互异
    push Not at hmisslabel
    have hex : ∀ t < r, ∃ x ∈ X, lowP x = u ∧
        topP x = i₁ ∧ lowR x = δ ∧ topR x = t ∧
        lowQ x < q := by
      intro t ht
      obtain ⟨b, hb, hlabel⟩ :=
        mem_image.mp (hmisslabel t ht)
      unfold presentB at hb
      obtain ⟨hbq, x, hx, hxu, hxi, hxδ, hxb⟩ :=
        mem_filter.mp hb
      have hlab : rowTopRLabel X u i₁ δ (lowQ x) =
          topR x :=
        rowTopRLabel_eq_topR hq.pos hnR hshift hx hxu hxi
          hxδ
      rw [hxb, hlabel] at hlab
      exact ⟨x, hx, hxu, hxi, hxδ, hlab.symm,
        by rw [hxb]; exact mem_range.mp hbq⟩
    obtain ⟨xa, hxa, hxau, hxai, hxaδ, hxat, hxab⟩ :=
      hex 0 hr.pos
    obtain ⟨xb, hxb, hxbu, hxbi, hxbδ, hxbt, hxbb⟩ :=
      hex 1 hr.one_lt
    have hFa : rowPhaseSum X w u i₁ δ 0 = q * φ xa := by
      have h : rowPhaseSum X w u i₁ δ (topR xa) =
          q * φ xa :=
        rowPhaseSum_present hp hq hr hpq hqr hs
          hQX hcard hnR hshift hxa hxau hxai hxaδ
      rwa [hxat] at h
    have hFb : rowPhaseSum X w u i₁ δ 1 = q * φ xb := by
      have h : rowPhaseSum X w u i₁ δ (topR xb) =
          q * φ xb :=
        rowPhaseSum_present hp hq hr hpq hqr hs
          hQX hcard hnR hshift hxb hxbu hxbi hxbδ
      rwa [hxbt] at h
    have hφeq : φ xa = φ xb := by
      have h1 : (q : ℂ) * φ xa = (q : ℂ) * φ xb := by
        rw [← hFa, ← hFb, hconst 0 hr.pos,
          hconst 1 hr.one_lt]
      exact mul_left_cancel₀
        (by exact_mod_cast hq.pos.ne' : (q : ℂ) ≠ 0) h1
    have hpow : ((ZMod.stdAddChar (1 : ZMod q)) ^ w) ^
        lowQ xa =
        ((ZMod.stdAddChar (1 : ZMod q)) ^ w) ^ lowQ xb := by
      rw [← pow_mul, ← pow_mul]
      have hφeq' := hφeq
      rw [hφdef] at hφeq'
      exact hφeq'
    have hprimw : IsPrimitiveRoot
        ((ZMod.stdAddChar (1 : ZMod q)) ^ w) q :=
      (CoarseChar.prim q).pow_of_coprime w
        (hq.coprime_iff_not_dvd.mpr hw).symm
    have hb_eq : lowQ xa = lowQ xb :=
      hprimw.pow_inj hxab hxbb hpow
    have hlab_a : rowTopRLabel X u i₁ δ (lowQ xa) = 0 := by
      rw [rowTopRLabel_eq_topR hq.pos hnR hshift hxa hxau
        hxai hxaδ, hxat]
    have hlab_b : rowTopRLabel X u i₁ δ (lowQ xb) = 1 := by
      rw [rowTopRLabel_eq_topR hq.pos hnR hshift hxb hxbu
        hxbi hxbδ, hxbt]
    rw [hb_eq, hlab_b] at hlab_a
    exact absurd hlab_a (by norm_num)

/-- 顶位不同 ⇒ 差的顶位商不被素数整除（全比较
`hw` 输入的来源）。 -/
theorem not_dvd_div_sub_of_top_ne {m : ℕ} [NeZero m]
    {u v : ZMod (m ^ 2)} (hlow : u.val % m = v.val % m)
    (htop : u.val / m ≠ v.val / m) :
    ¬ m ∣ ((v - u).val / m) := by
  intro hdvd
  have hm : 0 < m := NeZero.pos m
  have hmod : (v - u).val % m = 0 :=
    sub_val_mod_eq_zero_of_eq hlow
  have hwlt : (v - u).val / m < m := by
    apply Nat.div_lt_of_lt_mul
    have hlt := ZMod.val_lt (v - u)
    simpa [pow_two] using hlt
  have hw0 : (v - u).val / m = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd hwlt
  have hval : (v - u).val = 0 := by
    have h := Nat.mul_div_cancel'
      (Nat.dvd_of_mod_eq_zero hmod)
    rw [hw0, mul_zero] at h
    exact h.symm
  have hsub : v - u = 0 := by
    calc v - u = (((v - u).val : ℕ) : ZMod (m ^ 2)) :=
          (ZMod.natCast_zmod_val _).symm
      _ = 0 := by rw [hval]; simp
  exact htop (by rw [sub_eq_zero.mp hsub])

/-- **大岸 `Y` 行（占据行 + 全比较）**：经 `swap23`
消费双相对分离变体；全比较为 `lowP` 异、`lowQ`
异、`lowR` 同、`topR` 异（纸稿 `A²B²` + 顶 `C`）。 -/
theorem rowY_of_occupied_and_fullComparison
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hRY : PureTopR Y) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    {s b i₀ : ℕ} (hslt : s < p) (hb : b < q) (hi₀ : i₀ < p)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y)
    {y₁ : Sq p q r} (hy₁ : y₁ ∈ Y) (hy₁s : lowP y₁ = s)
    (hy₁b : lowQ y₁ = b) (hy₁i : topP y₁ ≠ i₀)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hP : lowP x ≠ lowP x') (hQ : lowQ x ≠ lowQ x')
    (hR : lowR x = lowR x') (htop : topR x ≠ topR x') :
    ∃ y ∈ Y, lowP y = s ∧ topP y = i₀ ∧ lowQ y = b := by
  classical
  have hQ' : PureTopQ (Y.image swap23) := by
    obtain ⟨y, hy, y', hy', h1, h2, hlow, htop'⟩ := hRY
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩,
      swap23 y', mem_image.mpr ⟨y', hy', rfl⟩, h1, h2,
      hlow, htop'⟩
  have hnR' : ¬ PureTopR (Y.image swap23) := by
    rintro ⟨z, hz, z', hz', h1, h2, hlow, htop'⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hz'
    exact hnQY ⟨y, hy, y', hy', h1, h2, hlow, htop'⟩
  have hcard' : (Y.image swap23).card = p ^ 2 * r * q := by
    rw [card_image_of_injOn swap23_injective.injOn,
      ← hs.card_eq, hcard]
    ring
  have hshift' : ∀ z ∈ Y.image swap23, lowP z = s →
      ∀ j < r, shiftTopQ z j ∈ Y.image swap23 := by
    intro z hz hzs j hj
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    apply mem_image.mpr
    exact ⟨shiftTopR y j, hshift y hy hzs j hj, rfl⟩
  obtain ⟨z, hz, hzs, hzi, hzb⟩ :=
    row_nonempty_of_cross_comparison_top_ne (p := p)
      (q := r) (r := q) hp hr hq hpr hpq (Ne.symm hqr)
      (spectralPair_swap23 hs.symm) hQ' hcard' hslt hb hi₀
      hnR' hshift' (mem_image.mpr ⟨y₁, hy₁, rfl⟩) hy₁s
      hy₁b hy₁i (mem_image.mpr ⟨x, hx, rfl⟩)
      (mem_image.mpr ⟨x', hx', rfl⟩) hP hR hQ
      (not_dvd_div_sub_of_top_ne hR htop)
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  exact ⟨y, hy, hzs, hzi, hzb⟩

/-- **大岸 `Y` 行（`m_(s,b)=1` 计数 + 全比较）**：
`massLowQ Y s b = r` 经 54A 计数给占据行。 -/
theorem rowY_of_mass_and_fullComparison
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hRY : PureTopR Y) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    {s b i₀ : ℕ} (hslt : s < p) (hb : b < q) (hi₀ : i₀ < p)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y)
    (hmass : massLowQ Y s b = r)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hP : lowP x ≠ lowP x') (hQ : lowQ x ≠ lowQ x')
    (hR : lowR x = lowR x') (htop : topR x ≠ topR x') :
    ∃ y ∈ Y, lowP y = s ∧ topP y = i₀ ∧ lowQ y = b := by
  classical
  by_cases hocc : ∃ y ∈ Y, lowP y = s ∧ topP y = i₀ ∧
      lowQ y = b
  · exact hocc
  · rw [massLowQ_eq_card_div hp.pos hq.pos hr.pos Y s b
      hb] at hmass
    have hcardpos : 0 < (Y.filter fun y => lowP y = s ∧
        lowQ y = b).card := by
      by_contra h0
      push Not at h0
      interval_cases hcc : (Y.filter fun y => lowP y = s ∧
          lowQ y = b).card
      · simp only [Nat.cast_zero, zero_div] at hmass
        exact absurd hmass.symm
          (by exact_mod_cast hr.pos.ne')
    obtain ⟨y₁, hy₁⟩ := card_pos.mp hcardpos
    obtain ⟨hy₁Y, hy₁s, hy₁b⟩ := mem_filter.mp hy₁
    exact rowY_of_occupied_and_fullComparison hp hq hr
      hpq hpr hqr hs hRY hnQY hcard hslt hb hi₀ hshift
      hy₁Y hy₁s hy₁b
      (fun htop' => hocc ⟨y₁, hy₁Y, hy₁s, htop', hy₁b⟩)
      hx hx' hP hQ hR htop

/-- **大岸 `X` 行（占据行 + 全比较，镜像）**：
全比较为 `lowP` 异、`lowR` 异、`lowQ` 同、
`topQ` 异。 -/
theorem rowX_of_occupied_and_fullComparison
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hnRX : ¬ PureTopR X)
    (hcard : X.card = p ^ 2 * q * r)
    {u δ i₀ : ℕ} (hu : u < p) (hδ : δ < r) (hi₀ : i₀ < p)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    {x₁ : Sq p q r} (hx₁ : x₁ ∈ X) (hx₁u : lowP x₁ = u)
    (hx₁δ : lowR x₁ = δ) (hx₁i : topP x₁ ≠ i₀)
    {y y' : Sq p q r} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hP : lowP y ≠ lowP y') (hR : lowR y ≠ lowR y')
    (hQ : lowQ y = lowQ y') (htop : topQ y ≠ topQ y') :
    ∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧ lowR x = δ := by
  classical
  have hR' : PureTopR (X.image swap23) := by
    obtain ⟨x, hx, x', hx', h1, h2, hlow, htop'⟩ := hQX
    exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩,
      swap23 x', mem_image.mpr ⟨x', hx', rfl⟩, h1, h2,
      hlow, htop'⟩
  have hnQ' : ¬ PureTopQ (X.image swap23) := by
    rintro ⟨z, hz, z', hz', h1, h2, hlow, htop'⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hz'
    exact hnRX ⟨x, hx, x', hx', h1, h2, hlow, htop'⟩
  have hcard' : (Y.image swap23).card = p ^ 2 * r * q := by
    rw [card_image_of_injOn swap23_injective.injOn,
      ← hs.card_eq, hcard]
    ring
  have hshift' : ∀ z ∈ X.image swap23, lowP z = u →
      ∀ t < q, shiftTopR z t ∈ X.image swap23 := by
    intro z hz hzu t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    apply mem_image.mpr
    exact ⟨shiftTopQ x t, hshift x hx hzu t ht, rfl⟩
  obtain ⟨z, hz, hzu, hzi, hzδ⟩ :=
    rowY_of_occupied_and_fullComparison (p := p)
      (q := r) (r := q) hp hr hq hpr hpq (Ne.symm hqr)
      (spectralPair_swap23 hs.symm) hR' hnQ' hcard' hu hδ
      hi₀ hshift' (mem_image.mpr ⟨x₁, hx₁, rfl⟩) hx₁u
      hx₁δ hx₁i (mem_image.mpr ⟨y, hy, rfl⟩)
      (mem_image.mpr ⟨y', hy', rfl⟩) hP hR hQ htop
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  exact ⟨x, hx, hzu, hzi, hzδ⟩

/-- **大岸 `X` 行（`m=1` 计数 + 全比较，镜像）**。 -/
theorem rowX_of_mass_and_fullComparison
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hnRX : ¬ PureTopR X)
    (hcard : X.card = p ^ 2 * q * r)
    {u δ i₀ : ℕ} (hu : u < p) (hδ : δ < r) (hi₀ : i₀ < p)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    (hmass : massLowR X u δ = q)
    {y y' : Sq p q r} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hP : lowP y ≠ lowP y') (hR : lowR y ≠ lowR y')
    (hQ : lowQ y = lowQ y') (htop : topQ y ≠ topQ y') :
    ∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧ lowR x = δ := by
  classical
  by_cases hocc : ∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧
      lowR x = δ
  · exact hocc
  · rw [massLowR_eq_card_div hp.pos hq.pos hr.pos X u δ
      hδ] at hmass
    have hcardpos : 0 < (X.filter fun x => lowP x = u ∧
        lowR x = δ).card := by
      by_contra h0
      push Not at h0
      interval_cases hcc : (X.filter fun x => lowP x = u ∧
          lowR x = δ).card
      · simp only [Nat.cast_zero, zero_div] at hmass
        exact absurd hmass.symm
          (by exact_mod_cast hq.pos.ne')
    obtain ⟨x₁, hx₁⟩ := card_pos.mp hcardpos
    obtain ⟨hx₁X, hx₁u, hx₁δ⟩ := mem_filter.mp hx₁
    exact rowX_of_occupied_and_fullComparison hp hq hr
      hpq hpr hqr hs hQX hnRX hcard hu hδ hi₀ hshift
      hx₁X hx₁u hx₁δ
      (fun htop' => hocc ⟨x₁, hx₁X, hx₁u, htop', hx₁δ⟩)
      hy hy' hP hR hQ htop

/-! ## 4. 大岸二分：行或顶位相等比较（直接打包支残余形状） -/

/-- **大岸 `Y` 行二分**（`m=1` 计数 + 58B 比较二分）：
行非空，或只剩 `Δ_C = 0` 的比较形状（纸稿无全
比较直接打包支，未冒充行）。 -/
theorem rowY_or_topEqComparison_of_mass
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossX : ¬ CrossAnchor X)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {s b i₀ : ℕ} (hslt : s < p) (hb : b < q) (hi₀ : i₀ < p)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y)
    (hmass : massLowQ Y s b = r) :
    (∃ y ∈ Y, lowP y = s ∧ topP y = i₀ ∧ lowQ y = b) ∨
    (∃ x ∈ X, ∃ x' ∈ X, lowP x ≠ lowP x' ∧
      lowQ x ≠ lowQ x' ∧ lowR x = lowR x' ∧
      topR x = topR x') := by
  rcases exists_comparisonX_or_globalLowQ hp hq hr hqr hs
      hPY hnRX hcard hncrossX hgraphX hgraphY with
    ⟨x, hx, x', hx', hP, hR, hQ⟩ | hglobal
  · by_cases htop : topR x = topR x'
    · exact Or.inr ⟨x, hx, x', hx', hP, hQ, hR, htop⟩
    · exact Or.inl (rowY_of_mass_and_fullComparison hp hq
        hr hpq hpr hqr hs hRY hnQY hcard hslt hb hi₀
        hshift hmass hx hx' hP hQ hR htop)
  · exact Or.inl (rowY_of_globalLowQ hp hq hr hpr hqr hs
      hRY hnQY hcard hglobal s hslt i₀ hi₀ b hb)

/-- **大岸 `X` 行二分（镜像）**。 -/
theorem rowX_or_topEqComparison_of_mass
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hQX : PureTopQ X)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossY : ¬ CrossAnchor Y)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {u δ i₀ : ℕ} (hu : u < p) (hδ : δ < r) (hi₀ : i₀ < p)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    (hmass : massLowR X u δ = q) :
    (∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧ lowR x = δ) ∨
    (∃ y ∈ Y, ∃ y' ∈ Y, lowP y ≠ lowP y' ∧
      lowR y ≠ lowR y' ∧ lowQ y = lowQ y' ∧
      topQ y = topQ y') := by
  rcases exists_comparisonY_or_globalLowR hp hq hr hqr hs
      hPX hnQY hcard hncrossY hgraphX hgraphY with
    ⟨y, hy, y', hy', hP, hQ, hR⟩ | hglobal
  · by_cases htop : topQ y = topQ y'
    · exact Or.inr ⟨y, hy, y', hy', hP, hR, hQ, htop⟩
    · exact Or.inl (rowX_of_mass_and_fullComparison hp hq
        hr hpq hpr hqr hs hQX hnRX hcard hu hδ hi₀
        hshift hmass hy hy' hP hR hQ htop)
  · exact Or.inl (rowX_of_globalLowR hp hq hr hpq hqr hs
      hQX hnRX hcard hglobal u hu i₀ hi₀ δ hδ)

/-! ## 5. AtlasCrossPeriodRow11 交叉侧：周期图册接回 -/

/-- **`Y` 周期图册（小岸序 `r < q`）**：周期行真证
+ 11A 行计数饱和图册，给交叉侧 `AtlasSliceY` 形状。 -/
theorem atlasY_of_periodR_of_lt (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hrqlt : r < q)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossX : ¬ CrossAnchor X)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hper : PeriodR Y)
    (hmass : ∀ s < p, ∀ b < q, massLowQ Y s b = r) :
    ∀ s < p, AtlasSliceY Y s := by
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  intro s hslt
  exact SquareBatch11A.atlasSliceY_of_shiftR_row hp hq hr
    hslt (fun y hy _ t ht => hper y hy t ht)
    (slice_mass_eq_of_card hp hs.symm hPX hcardY hslt)
    (fun i hi b hb => periodRowY59 hp hq hr hpq hpr hqr
      hrqlt hs hPY hRY hnRX hnQY hcard hncrossX hgraphX
      hgraphY hper hmass s hslt i hi b hb)

/-- **`X` 周期图册（镜像，小岸序 `q < r`）**。 -/
theorem atlasX_of_periodQ_of_lt (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hqrlt : q < r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossY : ¬ CrossAnchor Y)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hper : PeriodQ X)
    (hmass : ∀ u < p, ∀ δ < r, massLowR X u δ = q) :
    ∀ u < p, AtlasSliceX X u := by
  intro u hu
  exact SquareBatch11A.atlasSliceX_of_shiftQ_row hp hq hr
    hu (fun x hx _ j hj => hper x hx j hj)
    (slice_mass_eq_of_card hp hs hPY hcard hu)
    (fun i hi δ hδ => periodRowX59 hp hq hr hpq hpr hqr
      hqrlt hs hPX hQX hnRX hnQY hcard hncrossY hgraphX
      hgraphY hper hmass u hu i hi δ hδ)

/-- **`Y` 周期图册（大岸 `m=1` + 全比较）**：
无大小序假设，交叉侧 `AtlasSliceY` 形状。 -/
theorem atlasY_of_periodR_mass_fullComparison
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hRY : PureTopR Y)
    (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hper : PeriodR Y)
    (hmass : ∀ s < p, ∀ b < q, massLowQ Y s b = r)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hP : lowP x ≠ lowP x') (hQ : lowQ x ≠ lowQ x')
    (hR : lowR x = lowR x') (htop : topR x ≠ topR x') :
    ∀ s < p, AtlasSliceY Y s := by
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  intro s hslt
  exact SquareBatch11A.atlasSliceY_of_shiftR_row hp hq hr
    hslt (fun y hy _ t ht => hper y hy t ht)
    (slice_mass_eq_of_card hp hs.symm hPX hcardY hslt)
    (fun i hi b hb => rowY_of_mass_and_fullComparison hp
      hq hr hpq hpr hqr hs hRY hnQY hcard hslt hb hi
      (fun y hy _ t ht => hper y hy t ht)
      (hmass s hslt b hb) hx hx' hP hQ hR htop)

/-- **`X` 周期图册（大岸 `m=1` + 全比较，镜像）**。 -/
theorem atlasX_of_periodQ_mass_fullComparison
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hQX : PureTopQ X)
    (hnRX : ¬ PureTopR X)
    (hcard : X.card = p ^ 2 * q * r)
    (hper : PeriodQ X)
    (hmass : ∀ u < p, ∀ δ < r, massLowR X u δ = q)
    {y y' : Sq p q r} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hP : lowP y ≠ lowP y') (hR : lowR y ≠ lowR y')
    (hQ : lowQ y = lowQ y') (htop : topQ y ≠ topQ y') :
    ∀ u < p, AtlasSliceX X u := by
  intro u hu
  exact SquareBatch11A.atlasSliceX_of_shiftQ_row hp hq hr
    hu (fun x hx _ j hj => hper x hx j hj)
    (slice_mass_eq_of_card hp hs hPY hcard hu)
    (fun i hi δ hδ => rowX_of_mass_and_fullComparison hp
      hq hr hpq hpr hqr hs hQX hnRX hcard hu hδ hi
      (fun x hx _ j hj => hper x hx j hj)
      (hmass u hu δ hδ) hy hy' hP hR hQ htop)

/-! ## 6. 真调用例（含 `2`）与验收 -/

/-- 例（含 `p = 2 < q = 3 < r = 5`）：全局一元对岸
行在具体素数真调用（假设为原上下文形状）。 -/
theorem example_global_row_235
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hnRX : ¬ PureTopR X)
    (hcard : X.card = 2 ^ 2 * 3 * 5)
    (hglobal : ∃ c₀ < 5, ∀ y ∈ Y, lowR y = c₀) :
    ∀ u < 2, ∀ i < 2, ∀ δ < 5,
      ∃ x ∈ X, lowP x = u ∧ topP x = i ∧ lowR x = δ :=
  rowX_of_globalLowR (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hQX
    hnRX hcard hglobal

/-- 例：58B 路由真消费（原签名形状不改，顶层仍
条件；本批消去小岸/周期右支并给大岸全比较支）。 -/
theorem example_routing59
    (hS3 : ParallelS3.GraphAtlasUnitlessRow11)
    (hCross : SquareBatch11A.AtlasCrossPeriodRow11) :
    SquareBatch5A.AtlasSupply215 :=
  example_routing58 hS3 hCross

#check @cphase_eq_of_lowR_eq
#check @pureZeroQ2_of_globalLowR_pair
#check @card_fiberX_le_of_globalLowR
#check @rowX_of_globalLowR
#check @rowY_of_globalLowQ
#check @rowX_of_lt59
#check @rowY_of_lt59
#check @periodRowX59
#check @periodRowY59
#check @row_nonempty_of_cross_comparison_top_ne
#check @not_dvd_div_sub_of_top_ne
#check @rowY_of_occupied_and_fullComparison
#check @rowY_of_mass_and_fullComparison
#check @rowX_of_occupied_and_fullComparison
#check @rowX_of_mass_and_fullComparison
#check @rowY_or_topEqComparison_of_mass
#check @rowX_or_topEqComparison_of_mass
#check @atlasY_of_periodR_of_lt
#check @atlasX_of_periodQ_of_lt
#check @atlasY_of_periodR_mass_fullComparison
#check @atlasX_of_periodQ_mass_fullComparison
#check @example_global_row_235
#check @example_routing59

#print axioms cphase_eq_of_lowR_eq
#print axioms pureZeroQ2_of_globalLowR_pair
#print axioms card_fiberX_le_of_globalLowR
#print axioms rowX_of_globalLowR
#print axioms rowY_of_globalLowQ
#print axioms rowX_of_lt59
#print axioms rowY_of_lt59
#print axioms periodRowX59
#print axioms periodRowY59
#print axioms row_nonempty_of_cross_comparison_top_ne
#print axioms not_dvd_div_sub_of_top_ne
#print axioms rowY_of_occupied_and_fullComparison
#print axioms rowY_of_mass_and_fullComparison
#print axioms rowX_of_occupied_and_fullComparison
#print axioms rowX_of_mass_and_fullComparison
#print axioms rowY_or_topEqComparison_of_mass
#print axioms rowX_or_topEqComparison_of_mass
#print axioms atlasY_of_periodR_of_lt
#print axioms atlasX_of_periodQ_of_lt
#print axioms atlasY_of_periodR_mass_fullComparison
#print axioms atlasX_of_periodQ_mass_fullComparison
#print axioms example_global_row_235
#print axioms example_routing59

end PaqBRC.SquareBatch59B1
