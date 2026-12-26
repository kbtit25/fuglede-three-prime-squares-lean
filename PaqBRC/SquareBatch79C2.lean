module

public import PaqBRC.SquareBatch79A1
public import PaqBRC.SquareBatch79A2
public import PaqBRC.SquareBatch79B1
public import PaqBRC.SquareBatch79B2
public import PaqBRC.SquareBatch79B3
public import PaqBRC.SquareBatch78C2

@[expose] public section

/-!
# 三平方 batch79 线 C2：hPQ 最终集成（无条件顶层 iff）

消费 A/B 已证分支组装 `p<q` 单支（78B5
`hPQ78_of_pq_lt` 输入逐字）⇒ 原 `hPQ` 无条件 ⇒
字面 `cyclic_spectral_iff_tiles79`：任意三不同素数
含 2、非空任意子集 `X ⊆ ZMod (p^2*q^2*r^2)`，普通
谱伴存在 ⇔ 铺砌，无残余参数。另正向分离版
`cyclic_spectral_forward79`。

分流（selector 公共线长 `m`）：
* nonfull `m<r`：79A1 包得 `X.card=4*m*q`、
  `¬r∣4*m*q`、`m∈{2,3}`（故 `r≠2`），79A2 奇
  spectator（`E=p,F=q,D=r`；`Sq p q r` 与
  `Amb79 p q r` 定义相等，桥免费）；
* full `m=r`：79B1 `full79_tiles_of_interfaces` 三
  接口——小 `L∈{1,p}` 经轴旋转 `rot23` 把 `q` 旋到
  spectator 位（`q∤N=p*r*L`）+ 79A2；`L=pq` 由
  `S79=univ` 供给 79B2 `hfullLpq`；`L=q` 由 B1
  图形 + 立方 `topR` 常数供给 79B3 `hfull_Lq`。

无 sorry/自定义公理/新 supply Prop；不改旧签名、
不改根导入/仓库。边写边编（Modal）。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch79C2

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 轴旋转桥（`q` 旋到 spectator 第三轴） -/

/-- 交换后两轴：`Sq p q r → Sq p r q`。 -/
def rot23 (x : Sq p q r) : Sq p r q := (x.1, x.2.2, x.2.1)

/-- `rot23` 是加法等价（自逆）。 -/
def rot23Equiv : Sq p q r ≃+ Sq p r q where
  toFun := rot23
  invFun := rot23 (p := p) (q := r) (r := q)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl

/-- `TilesG` 沿 `rot23` 双向搬运。 -/
theorem tilesG_rot23_iff {X : Finset (Sq p q r)} :
    SquareMissing.TilesG (X.image rot23) ↔
      SquareMissing.TilesG X :=
  SquareBatch2D.tilesG_image_addEquiv rot23Equiv

/-- 谱对沿 `rot23` 搬运（`productChar` 三因子重排）。 -/
theorem isSpectralPair_rot23 {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) :
    IsSpectralPair (X.image rot23) (Y.image rot23) := by
  have hinj : ∀ U : Finset (Sq p q r),
      Set.InjOn (rot23 (p := p) (q := q) (r := r))
        (↑U : Set (Sq p q r)) := by
    intro U a _ b _ hab
    simp only [rot23, Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (Prod.ext hab.2.2 hab.2.1)
  refine hs.image rot23 rot23 (hinj X) (hinj Y) ?_
  intro x _ y _
  unfold productChar rot23
  exact mul_right_comm _ _ _

/-! ## §2 full 三接口供给（79B1 `full79_tiles_of_interfaces`
的 `hSmallY/hPQY/hQY` 逐字形） -/

/-- **小 `L∈{1,p}` 接口**：`N=p*r*L`（79B1
`card_X_eq79`）⇒ `q∤N`，`rot23` 把 `q` 旋到
spectator 位后消费 79A2（`E=p,F=r,D=q`，`q` 奇因
`p<q`），`TilesG` 沿旋转拉回 `Y`。 -/
theorem smallY79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q)
    (hfull : SquareBatch79B1.FullLines79 X)
    (hL : (SquareBatch79B1.S79 X).card = 1 ∨
      (SquareBatch79B1.S79 X).card = p) :
    SquareMissing.TilesG Y := by
  have hhyps0 := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, -, -, -, -, -,
    -⟩ := hhyps
  have hcard := SquareBatch79B1.card_X_eq79 hhyps0 h01
    hstruct hpq_lt hfull
  have hq2 : q ≠ 2 := by
    have := hp.two_le; omega
  have hN : ¬ q ∣ X.card := by
    intro hdvd
    rw [hcard] at hdvd
    rcases hL with hL | hL <;> rw [hL] at hdvd
    · rw [mul_one] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
          h).symm
      · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)
    · rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
            h).symm
        · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp
            h)
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
          h).symm
  have hinj : Function.Injective
      (rot23 (p := p) (q := q) (r := r)) := by
    intro a b hab
    simp only [rot23, Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (Prod.ext hab.2.2 hab.2.1)
  have hN' : ¬ q ∣ (X.image rot23).card := by
    rw [Finset.card_image_of_injective _ hinj]; exact hN
  have h := SquareBatch79A2.odd_spectator_tilesG79
    (E := p) (F := r) (D := q) hp hr hq hq2 hpr
    (Ne.symm hpq) hqr
    ((SquareBatch79B1.X_nonempty79 hhyps0).image _)
    (isSpectralPair_rot23 hs) hN'
  exact tilesG_rot23_iff.mp h.2

/-- **`L=pq` 接口**：`S79` 基数 `pq` ⇒ `S79=univ` ⇒
每低位对有真点 ⇒ full 线供给 79B2 `hfullLpq`
（每 `a<p,b<q,c<r` 立方非空）⇒ `TilesG Y`。 -/
theorem pqY79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q)
    (hfull : SquareBatch79B1.FullLines79 X)
    (hL : (SquareBatch79B1.S79 X).card = p * q) :
    SquareMissing.TilesG Y := by
  have hhyps0 := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, -, -, -, -, -,
    -⟩ := hhyps
  have hSuniv : SquareBatch79B1.S79 X = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hL, Fintype.card_prod, ZMod.card p, ZMod.card q]
  refine SquareBatch79B2.tilesG_Y79_full_Lpq hhyps0 h01
    hstruct hpq_lt (fun a ha b hb c hc => ?_)
  have hmem : ((a : ZMod p), (b : ZMod q)) ∈
      SquareBatch79B1.S79 X := by
    rw [hSuniv]; exact Finset.mem_univ _
  obtain ⟨x, hx, h1, h2⟩ :=
    SquareBatch79B1.mem_S79.mp hmem
  exact SquareBatch79B1.cube_nonempty_of_low_mem79 hr.pos
    hfull ⟨x, hx, by rw [h1, ZMod.val_natCast_of_lt ha],
      by rw [h2, ZMod.val_natCast_of_lt hb]⟩ hc

/-- **`L=q` 接口**：79B1 package 图形
`S79 = univ.image (fun f => (e' f, f))` 给出
`e f = (e' f).val`；立方 `topR` 常数（79B1
`cube_data79`）给出 `z`；full 线给立方非空。
供给 79B3 `hfull_Lq` ⇒ `TilesG Y`。 -/
theorem qY79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q)
    (hfull : SquareBatch79B1.FullLines79 X)
    (hL : (SquareBatch79B1.S79 X).card = q) :
    SquareMissing.TilesG Y := by
  classical
  have hhyps0 := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, -, -, -, -, -,
    -⟩ := hhyps
  obtain ⟨-, C, -, -, -, -, hgraph_q, -⟩ :=
    SquareBatch79B1.full79_package hhyps0 h01 hstruct
      hpq_lt hfull
  obtain ⟨-, e', hSgraph⟩ := hgraph_q hL
  set e : ℕ → ℕ := fun f => (e' (f : ZMod q)).val with he_def
  have he : ∀ f < q, e f < p :=
    fun f _ => ZMod.val_lt _
  have hgraph : ∀ x ∈ X, lowP x = e (lowQ x) := by
    intro x hx
    have hmem : SquareBatch79B1.lowPair79 x ∈
        SquareBatch79B1.S79 X :=
      Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [hSgraph] at hmem
    obtain ⟨f', -, hf'⟩ := Finset.mem_image.mp hmem
    have hf'eq : f' = ((lowQ x : ℕ) : ZMod q) := by
      have h2 := congrArg Prod.snd hf'
      exact h2
    have h1 : (e' f').val = lowP x := by
      have h := congrArg (fun s : ZMod p × ZMod q =>
        s.1.val) hf'
      rw [SquareBatch79B1.lowPair79_fst_val
        (Nat.pos_of_neZero p)] at h
      exact h
    show lowP x = (e' ((lowQ x : ℕ) : ZMod q)).val
    rw [← hf'eq, h1]
  have hnonempty : ∀ f < q, ∀ d < r,
      (cube X (e f) f d).Nonempty := by
    intro f hf d hd
    have hmem : (e' (f : ZMod q), (f : ZMod q)) ∈
        SquareBatch79B1.S79 X := by
      rw [hSgraph]
      exact Finset.mem_image.mpr
        ⟨(f : ZMod q), Finset.mem_univ _, rfl⟩
    obtain ⟨x, hx, h1, h2⟩ :=
      SquareBatch79B1.mem_S79.mp hmem
    exact SquareBatch79B1.cube_nonempty_of_low_mem79
      hr.pos hfull ⟨x, hx, h1,
        by rw [h2, ZMod.val_natCast_of_lt hf]⟩ hd
  have htopR : ∀ f < q, ∀ d < r,
      ∀ x ∈ cube X (e f) f d,
        topR x = (if h : (cube X (e f) f d).Nonempty
          then topR (Classical.choose h) else 0) := by
    intro f hf d hd x hx
    rw [dite_eq_left (hnonempty f hf d hd)]
    exact (SquareBatch79B1.cube_data79 hhyps0 h01 hstruct
      hpq_lt (e f) f d (hnonempty f hf d hd)).2.2 x hx
      _ (Classical.choose_spec (hnonempty f hf d hd))
  exact (SquareBatch79B3.tilesG_of_hPQ_full_Lq79 hhyps0
    h01 hstruct hpq_lt
    ⟨e, fun f d => if h : (cube X (e f) f d).Nonempty
        then topR (Classical.choose h) else 0,
      he, hgraph, hnonempty, htopR⟩).2.1

/-! ## §3 `p<q` 单支组装 ⇒ 原 `hPQ` 无条件 -/

/-- **`p<q` 单支无条件**（78B5 `hPQ78_of_pq_lt`
输入逐字）：selector 公共线长 `m≤r` 分流——
`m=r` full 走 79B1 三接口（§2 供给）；`m<r`
nonfull 走 79A1 包（`X.card=4*m*q`、`¬r∣4*m*q`、
`m∈{2,3}` 故 `r≠2`）+ 79A2 奇 spectator
（`E=p,F=q,D=r`）。 -/
theorem hPQ_pq_lt79 :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      p < q →
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  intro p q r _ _ _ X Y hpq_lt hhyps h01 hstruct
  have hhyps0 := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, -, -, -, -, -,
    -⟩ := hhyps
  obtain ⟨a, b, m, d, hm, -, hmpos, -, -, hline_const, -,
    -⟩ := SquareBatch78B2.selector_pq_actual hhyps0 h01
      hstruct hpq_lt
  have hline_ne :
      (SquareBatch77B1.lineLabels X a b).Nonempty :=
    Finset.card_pos.mp (by rw [← hm]; exact hmpos)
  have hmle : m ≤ r := by
    rw [hm]
    calc (SquareBatch77B1.lineLabels X a b).card
        ≤ (Finset.range r).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = r := Finset.card_range r
  rcases eq_or_lt_of_le hmle with hmr | hmlt
  · -- full `m = r`
    have hfull : SquareBatch79B1.FullLines79 X :=
      SquareBatch79B1.fullLines79_of_m_eq_r hline_const hmr
    exact SquareBatch79B1.full79_tiles_of_interfaces
      (fun h1 h2 h3 h4 h5 h6 => smallY79 h1 h2 h3 h4 h5 h6)
      (fun h1 h2 h3 h4 h5 h6 => pqY79 h1 h2 h3 h4 h5 h6)
      (fun h1 h2 h3 h4 h5 h6 => qY79 h1 h2 h3 h4 h5 h6)
      hhyps0 h01 hstruct hpq_lt hfull
  · -- nonfull `m < r`
    have hcard_lt :
        (SquareBatch77B1.lineLabels X a b).card < r := by
      rw [← hm]; exact hmlt
    obtain ⟨τ0, -, -, -, -, hm23, -, -, -, -, -, -, -,
      hconsumer⟩ :=
      SquareBatch79A1.pq_nonfull_package79_a1 hhyps0 h01
        hstruct hpq_lt hline_ne hcard_lt
    obtain ⟨-, -, -, hndvd, -, -, -, -, -, hXcard4⟩ :=
      hconsumer (dd := 0) (by norm_num)
    have hr2 : r ≠ 2 := by
      rcases hm23 with h | h <;> omega
    have hN : ¬ r ∣ X.card := by
      rw [hXcard4]; exact hndvd
    exact SquareBatch79A2.odd_spectator_tilesG79
      (E := p) (F := q) (D := r) hp hq hr hr2 hpq
      (Ne.symm hpr) (Ne.symm hqr)
      (SquareBatch79B1.X_nonempty79 hhyps0) hs hN

/-- **原 `hPQ` 无条件**（77B2/78C2 参数逐字）：
`p<q` 单支经 78B5 `hPQ78_of_pq_lt`（`q<p` swap12
镜像）组装。 -/
theorem hPQ79 :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  SquareBatch78B5.hPQ78_of_pq_lt hPQ_pq_lt79

/-! ## §4 字面顶层 iff（无条件） -/

/-- **字面顶层 iff batch79 版（无条件）**：任意三
不同素数含 2、非空任意子集
`X ⊆ ZMod (p^2*q^2*r^2)`（无大小假设），普通谱伴
存在 ⇔ 铺砌。78C2 `cyclic_spectral_iff_tiles78`
代入无条件 `hPQ79`，无残余参数。 -/
theorem cyclic_spectral_iff_tiles79
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  SquareBatch78C2.cyclic_spectral_iff_tiles78 hPQ79
    hp hq hr hpq hpr hqr hX

/-- **正向分离版 batch79（无条件）**：谱伴存在 ⇒
铺砌，任意三不同素数含 2、非空任意子集。 -/
theorem cyclic_spectral_forward79
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty)
    (hspec : ∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) :
    ReflectDigit.Tiles X :=
  SquareBatch78C2.cyclic_spectral_forward78 hPQ79
    hp hq hr hpq hpr hqr hX hspec

/-- **反向分离版 batch79（无条件）**：铺砌 ⇒ 谱伴
存在（78C2/75B 真消费）。 -/
theorem cyclic_tiles_reverse79
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty) (hTiles : ReflectDigit.Tiles X) :
    ∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y :=
  SquareBatch78C2.cyclic_tiles_reverse78
    hp hq hr hpq hpr hqr hX hTiles

/-! ## 回归真调用（具体素数实例化，无残余参数） -/

/-- 回归：字面 iff 在 `(2,3,5)` 真调用。 -/
theorem example79c2_iff_235
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  cyclic_spectral_iff_tiles79
    Nat.prime_two (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hX

/-- 回归：正向分离版在 `(2,3,5)` 真调用。 -/
theorem example79c2_forward_235
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty)
    (hspec : ∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) :
    ReflectDigit.Tiles X :=
  cyclic_spectral_forward79
    Nat.prime_two (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hX hspec

/-- 回归：字面 iff 在 `(3,5,2)`（`r=2`）真调用。 -/
theorem example79c2_iff_352
    {X : Finset (ZMod (3 ^ 2 * 5 ^ 2 * 2 ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (3 ^ 2 * 5 ^ 2 * 2 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  cyclic_spectral_iff_tiles79
    (by decide) (by decide) Nat.prime_two
    (by norm_num) (by norm_num) (by norm_num) hX

/-- 回归：反向分离版在 `(2,3,5)` 真调用。 -/
theorem example79c2_reverse_235
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty) (hTiles : ReflectDigit.Tiles X) :
    ∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y :=
  cyclic_tiles_reverse79
    Nat.prime_two (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hX hTiles

#check @rot23Equiv
#check @tilesG_rot23_iff
#check @isSpectralPair_rot23
#check @smallY79
#check @pqY79
#check @qY79
#check @hPQ_pq_lt79
#check @hPQ79
#check @cyclic_spectral_iff_tiles79
#check @cyclic_spectral_forward79
#check @cyclic_tiles_reverse79
#print axioms tilesG_rot23_iff
#print axioms isSpectralPair_rot23
#print axioms smallY79
#print axioms pqY79
#print axioms qY79
#print axioms hPQ_pq_lt79
#print axioms hPQ79
#print axioms cyclic_spectral_iff_tiles79
#print axioms cyclic_spectral_forward79
#print axioms cyclic_tiles_reverse79
#print axioms example79c2_iff_235
#print axioms example79c2_forward_235
#print axioms example79c2_iff_352
#print axioms example79c2_reverse_235

/-! ## 残余登记（batch79 C2 集成，2026-12-26）

原 `hPQ` 已无条件闭合：`p<q` 单支 selector 线长
分流，nonfull 经 79A1+79A2，full 经 79B1 三接口
（小 `L` 旋转+79A2、`L=pq` 79B2、`L=q` 79B3）；
`q<p` 经 78B5 swap12 镜像。字面顶层
`cyclic_spectral_iff_tiles79` 无残余参数：任意三
不同素数含 2、非空任意子集、无大小假设。无新
supply Prop、不降前提、未改旧签名。根
`PaqBRC.lean` 未改、仓库未改（集成/根导入由协调
线处理）。 -/

end PaqBRC.SquareBatch79C2
