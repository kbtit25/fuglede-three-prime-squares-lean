module

public import PaqBRC.SquareBatch59C

@[expose] public section

/-!
# 三平方 batch60 项 60C2：Li §5 Prop 5.1 任意指数归纳步接收器

派单：batch60（对方 commit `61a29ec`，基线 batch59 `741f0d2`）60C2。
文献：Hu–Li–Wang–Wang–Wu–Zhu, arXiv:2609.14026v2 §4 Lemma 4.1/4.2、
§5 Prop 5.1。60C1（Lemma 4.1 传递本体）尚未交，本文件按派单
「C1 未到时先证精确归纳步接收器，标明待用 exact lemma，
不宣布无条件」执行：传递与分配两条 exact lemma 均以显式假设
参数出现（`hC1` / `hAlloc`），不是 axiom、不是已证条目，
本文件不声称 `SquareCyclicT2Spec52` 或三平方反向无条件闭合。

## 本批真证（无条件部分）

1. **单点 `S`**：`PolyT2Spec52` 在 `|S| = 1` 时平凡成立
   （乘积退化为纯因子本身）。
2. **纯素数整除群阶**：铺砌 `A ⊕ B = ZMod N`、`Φ_{q^e} ∣ mask A`
   （`q` 素数、`e ≥ 1`）⇒ `q ∣ N`（消费 52C
   `prime_dvd_card52` + `card_mul_card_of_tilesPair52`）。
3. **素数幂群阶无条件 (T2)**：`N = p^K` 时任意指数铺砌满足
   `TilingT2_60 N`（纯素数只能是 `p`，归到单点情形）。
   这是任意指数归纳的真基例岛，非三平方专造。
4. **CRT mask 运输**：`n, m` 互素、`u·m ≡ 1 [MOD n]`、
   `v·n ≡ 1 [MOD m]`、`ζ^{nm} = 1` 时，
   `maskEval (crtSet60 h S) ζ
     = ∑ y ∈ S, (ζ^m)^{u·y.1.val} · (ζ^n)^{v·y.2.val}`，
   其中 `crtSet60` 是乘积坐标集经 CRT 逆映射的字面像。
   另有 `TilesPair` 沿加法同构 / CRT 的运输。
5. **周期平移 ⇒ 混合整除**：`d ∣ N`、`A` 在平移 `t` 下不变、
   `d ∤ t.val` ⇒ `Φ_d ∣ mask A`（本原根求值 + 平移因子 ≠ 1）。
   这是 §5 分配二分中周期支的真消费形（如 `A = univ` 支）。

## 条件接收器（精确归纳步）

`CarrierDescent60 A B S e` 打包一次下降的实际数据：
`p ∈ S`、`N = n·p^K`、59C actual carrier 假设
`CarrierHyp59 p n K P Q`（`Q` 模 `p` 均布切片形 (3.5)）、
`A, B` 与乘积坐标 `P, Q` 的 CRT 字面识别。下降集是 59C 的
actual carrier `D59 P η`（全部 `η`），其与 `sliceC59 Q 0`
在小群 `ZMod n × ZMod (p^{K-1})` 的铺砌由 59C
`carrier_tiles59` 真给出，再经 CRT 运输到
`ZMod (n·p^{K-1})`，群阶严格变小，强归纳假设适用。

待用 exact lemma 两条（显式假设，未证）：
* **(C1 传递，Lemma 4.1/4.2)** `Transfer60`：纯零点跨 carrier
  保留（`q ≠ p` 层级不变、`p` 层级降一，全部 `η`）与混合
  提升（全部 `η` 的 `Φ_{d'} ∣ mask D_η` ⇒ `Φ_{p·d'} ∣ mask A`）。
  这正是 60C1 要交的本体；本文件只消费其精确形状。
* **(分配/周期二分，Lemma 2.2 + §5)** `hAlloc`：`|S| ≥ 2` 时
  或存在上述下降数据，或 `A` 有周期平移支（第 5 条的输入形）。
  本文件不声称此二分已证；若 GPT 纸面二分形状不同，
  接收器只需换 `hAlloc` 的产出形状，归纳组装不变。

在此二假设下：强归纳（对 `N`）给出任意 `N > 0` 的
`TilingT2_60 N`（`S'`/`e'` 簿记：`e p = 1` 时删 `p`，
`e p ≥ 2` 时 `p` 层级降一，两种情形 `p · ∏_{S'} = ∏_S`
均在此真证），进而 `UpstreamSpec52`（Boolean 群环元化回
有限集铺砌，消费 52C 适配 + 59C `tilesPair_of_elem59_mul59`）、
`SquareCyclicT2Spec52 p q r`（消费 52C
`spec52_of_upstreamSpec52`）与三平方反向（消费 59C
`square_reverse_of_spec59`）。全部标条件于 `hAlloc`、`hC1`；
三平方 showcase 由一般任意指数版本推出，不专造平方证明。

## 残余（精确登记）

`hC1`（Lemma 4.1 纯传递 + Lemma 4.2 混合提升，actual carrier
`D59`/`eval_D59`/`descent59` 上游）与 `hAlloc`（分配选择 +
周期支二分）未证，归 60C1 与 §5 纸面组装；二者一到，
`tilingT2_of_exact60` 即无条件化并经本文件链条闭合反向。
在此之前顶层反向仍条件，不标过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch60C2

open Finset Polynomial

/-! ## §1 一般任意指数 (T2) 陈述与单点/素数幂基例 -/

/-- 任意指数铺砌 (T2)：`ZMod N` 的任意铺砌对两岸 mask
都满足 52C 的完整多项式 (T2) `PolyT2Spec52`。 -/
def TilingT2_60 (N : ℕ) : Prop :=
  ∀ A B : Finset (ZMod N), ReverseV7.TilesPair A B →
    SquareBatch52C.PolyT2Spec52 (ReverseT2.mask A)
      ∧ SquareBatch52C.PolyT2Spec52 (ReverseT2.mask B)

/-- 单点 `S` 时 (T2) 平凡：乘积即纯因子本身。 -/
theorem polyT2_of_card_eq_one60 {M : ℕ} {A : Finset (ZMod M)}
    (S : Finset ℕ) (e : ℕ → ℕ) (hcard : S.card = 1)
    (hpure : ∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) :
    cyclotomic (∏ q ∈ S, q ^ e q) ℤ ∣ ReverseT2.mask A := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  rw [hq, Finset.prod_singleton]
  exact hpure q (by rw [hq]; exact Finset.mem_singleton_self q)

/-- 纯素数整除群阶：铺砌 + `Φ_{q^e} ∣ mask A` ⇒ `q ∣ N`。 -/
theorem prime_dvd_N_of_pure60 {N q e : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    {A B : Finset (ZMod N)} (hAB : ReverseV7.TilesPair A B)
    (hpure : cyclotomic (q ^ e) ℤ ∣ ReverseT2.mask A) : q ∣ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact dvd_zero q
  · haveI : NeZero N := ⟨hN.ne'⟩
    have hqA : q ∣ A.card :=
      SquareBatch52C.prime_dvd_card52 hq he hpure
    have hcard := SquareBatch52C.card_mul_card_of_tilesPair52 hAB
    rw [ZMod.card N] at hcard
    exact hcard ▸ Dvd.dvd.mul_right hqA B.card

/-- 唯一素因子群阶的无条件 (T2)：纯素数只能是 `p`，
`S` 非空 ⇒ `S = {p}`，归到单点情形。 -/
theorem tilingT2_of_unique_prime60 {N p : ℕ} (hp : p.Prime)
    (huniq : ∀ q : ℕ, q.Prime → q ∣ N → q = p) :
    TilingT2_60 N := by
  intro A B hAB
  constructor <;> intro S e hSne hprime hepos hpure
  · have hsub : S ⊆ {p} := by
      intro q hq
      rw [Finset.mem_singleton]
      exact huniq q (hprime q hq)
        (prime_dvd_N_of_pure60 (hprime q hq) (hepos q hq) hAB
          (hpure q hq))
    have hcard : S.card = 1 := by
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
      have h2 : S.card ≤ 1 := by
        calc S.card ≤ ({p} : Finset ℕ).card :=
              Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton p
      omega
    exact polyT2_of_card_eq_one60 S e hcard hpure
  · have hsub : S ⊆ {p} := by
      intro q hq
      rw [Finset.mem_singleton]
      exact huniq q (hprime q hq)
        (prime_dvd_N_of_pure60 (hprime q hq) (hepos q hq)
          (ReverseV7.tilesPair_symm hAB) (hpure q hq))
    have hcard : S.card = 1 := by
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
      have h2 : S.card ≤ 1 := by
        calc S.card ≤ ({p} : Finset ℕ).card :=
              Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton p
      omega
    exact polyT2_of_card_eq_one60 S e hcard hpure

/-- 素数幂群阶 `N = p^K`（任意指数 `K`）无条件 (T2)。 -/
theorem tilingT2_prime_pow60 {p K : ℕ} (hp : p.Prime) :
    TilingT2_60 (p ^ K) := by
  apply tilingT2_of_unique_prime60 hp
  intro q hq hqdvd
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [pow_zero] at hqdvd
    have h1 : q = 1 := Nat.dvd_one.mp hqdvd
    have h2 := hq.two_le
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow hqdvd)

/-! ## §2 CRT 运输：集合、铺砌与 mask Fourier -/

/-- 乘积坐标集经 CRT 逆映射的字面像（`ZMod (n*m)` 中）。 -/
noncomputable def crtSet60 {n m : ℕ} (h : Nat.Coprime n m)
    (S : Finset (ZMod n × ZMod m)) : Finset (ZMod (n * m)) :=
  S.image (ZMod.chineseRemainder h).symm

theorem card_crtSet60 {n m : ℕ} (h : Nat.Coprime n m)
    (S : Finset (ZMod n × ZMod m)) :
    (crtSet60 h S).card = S.card :=
  Finset.card_image_of_injective S
    (ZMod.chineseRemainder h).symm.injective

/-- `TilesPair` 沿任意加法同构运输。 -/
theorem tilesPair_image_addEquiv60 {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [DecidableEq G] [DecidableEq H] (e : G ≃+ H) {A B : Finset G}
    (h : ReverseV7.TilesPair A B) :
    ReverseV7.TilesPair (A.image e) (B.image e) := by
  classical
  constructor
  · intro x y hxy
    obtain ⟨a, ha, hxa⟩ := Finset.mem_image.mp x.1.property
    obtain ⟨a', ha', hxa'⟩ := Finset.mem_image.mp y.1.property
    obtain ⟨b, hb, hxb⟩ := Finset.mem_image.mp x.2.property
    obtain ⟨b', hb', hxb'⟩ := Finset.mem_image.mp y.2.property
    have hsum : a + b = a' + b' := by
      apply e.injective
      rw [map_add, map_add, hxa, hxb, hxa', hxb']
      exact hxy
    have hinj := h.injective
      (a₁ := (⟨a, ha⟩, ⟨b, hb⟩)) (a₂ := (⟨a', ha'⟩, ⟨b', hb'⟩)) hsum
    have h1 : a = a' := congrArg (fun p : A × B => p.1.val) hinj
    have h2 : b = b' := congrArg (fun p : A × B => p.2.val) hinj
    exact Prod.ext (Subtype.ext (by rw [← hxa, ← hxa', h1]))
      (Subtype.ext (by rw [← hxb, ← hxb', h2]))
  · intro z
    obtain ⟨⟨a, b⟩, hab⟩ := h.surjective (e.symm z)
    refine ⟨(⟨e a.val, Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩⟩,
      ⟨e b.val, Finset.mem_image.mpr ⟨b.val, b.property, rfl⟩⟩), ?_⟩
    show e a.val + e b.val = z
    have hab' : a.val + b.val = e.symm z := hab
    rw [← map_add, hab']
    exact e.apply_symm_apply z

/-- `TilesPair` 经 CRT 运输到字面循环群。 -/
theorem tilesPair_crtSet60 {n m : ℕ} (h : Nat.Coprime n m)
    {P Q : Finset (ZMod n × ZMod m)}
    (hPQ : ReverseV7.TilesPair P Q) :
    ReverseV7.TilesPair (crtSet60 h P) (crtSet60 h Q) :=
  tilesPair_image_addEquiv60 (ZMod.chineseRemainder h).symm.toAddEquiv
    hPQ

/-- CRT 坐标读出：`x ∈ ZMod (n*m)` 的代表元模 `n` / 模 `m`
即其 CRT 坐标的代表元。 -/
theorem val_modEq_fst60 {n m : ℕ} [NeZero n] [NeZero m]
    (h : Nat.Coprime n m) (x : ZMod (n * m)) :
    x.val ≡ (ZMod.chineseRemainder h x).1.val [MOD n] := by
  have h1 : (ZMod.chineseRemainder h x).1 = (x.val : ZMod n) := by
    have key : ZMod.chineseRemainder h x
        = ZMod.chineseRemainder h (x.val : ZMod (n * m)) := by
      rw [ZMod.natCast_zmod_val]
    rw [key, map_natCast]
    rfl
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h1]

theorem val_modEq_snd60 {n m : ℕ} [NeZero n] [NeZero m]
    (h : Nat.Coprime n m) (x : ZMod (n * m)) :
    x.val ≡ (ZMod.chineseRemainder h x).2.val [MOD m] := by
  have h1 : (ZMod.chineseRemainder h x).2 = (x.val : ZMod m) := by
    have key : ZMod.chineseRemainder h x
        = ZMod.chineseRemainder h (x.val : ZMod (n * m)) := by
      rw [ZMod.natCast_zmod_val]
    rw [key, map_natCast]
    rfl
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h1]

/-- 互素模数同余合并：模 `n` 与模 `m` 同余 ⇒ 模 `n*m` 同余。 -/
theorem modEq_mul_of_modEq60 {n m a b : ℕ} (h : Nat.Coprime n m)
    (hn : a ≡ b [MOD n]) (hm : a ≡ b [MOD m]) :
    a ≡ b [MOD n * m] := by
  have hdvd : (n * m : ℤ) ∣ (b : ℤ) - a := by
    have h1 : (n : ℤ) ∣ (b : ℤ) - a :=
      Int.modEq_iff_dvd.mp (by exact_mod_cast hn)
    have h2 : (m : ℤ) ∣ (b : ℤ) - a :=
      Int.modEq_iff_dvd.mp (by exact_mod_cast hm)
    have hcop : IsCoprime (n : ℤ) (m : ℤ) := by
      exact_mod_cast h.isCoprime
    have := hcop.mul_dvd h1 h2
    push_cast at this ⊢
    exact this
  rcases le_total a b with hab | hab
  · rw [Nat.modEq_iff_dvd' hab]
    have h3 : n * m ∣ b - a := by
      have h4 : ((n * m : ℕ) : ℤ) ∣ ((b - a : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hab]
        push_cast at hdvd
        exact hdvd
      exact_mod_cast h4
    exact h3
  · symm
    rw [Nat.modEq_iff_dvd' hab]
    have h3 : n * m ∣ a - b := by
      have h4 : ((n * m : ℕ) : ℤ) ∣ ((a - b : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hab]
        have h5 : (n * m : ℤ) ∣ (a : ℤ) - b := by
          have := dvd_neg.mpr hdvd
          rwa [neg_sub] at this
        push_cast at h5
        exact h5
      exact_mod_cast h4
    exact h3

/-- **CRT mask Fourier 运输**：`ζ^{nm} = 1`、`u·m ≡ 1 [MOD n]`、
`v·n ≡ 1 [MOD m]` 时，字面循环群 mask 求值分解为乘积坐标
求值（频率轴按互补模数逆元缩放，CRT 运输的正确形）。 -/
theorem maskEval_crtSet60 {n m u v : ℕ} [NeZero n] [NeZero m]
    (h : Nat.Coprime n m) (hu : u * m ≡ 1 [MOD n])
    (hv : v * n ≡ 1 [MOD m])
    (S : Finset (ZMod n × ZMod m)) {ζ : ℂ} (hζ : ζ ^ (n * m) = 1) :
    ReverseV7.maskEval (crtSet60 h S) ζ
      = ∑ y ∈ S, (ζ ^ m) ^ (u * y.1.val) * (ζ ^ n) ^ (v * y.2.val) := by
  classical
  rw [ReverseV7.maskEval, crtSet60,
    Finset.sum_image (fun x _ y _ hxy =>
      (ZMod.chineseRemainder h).symm.injective hxy)]
  apply Finset.sum_congr rfl
  intro y hy
  set x : ZMod (n * m) := (ZMod.chineseRemainder h).symm y with hx
  have hxy : ZMod.chineseRemainder h x = y :=
    (ZMod.chineseRemainder h).apply_symm_apply y
  have hmodn : m * (u * y.1.val) + n * (v * y.2.val)
      ≡ x.val [MOD n] := by
    have h1 : m * (u * y.1.val) ≡ y.1.val [MOD n] := by
      calc m * (u * y.1.val) = (u * m) * y.1.val := by ring
        _ ≡ 1 * y.1.val [MOD n] := Nat.ModEq.mul_right _ hu
        _ = y.1.val := one_mul _
    have h2 : n * (v * y.2.val) ≡ 0 [MOD n] := by
      simp [Nat.ModEq, Nat.mul_mod_right]
    calc m * (u * y.1.val) + n * (v * y.2.val)
        ≡ y.1.val + 0 [MOD n] := Nat.ModEq.add h1 h2
      _ = y.1.val := add_zero _
      _ ≡ x.val [MOD n] := by
          rw [← hxy]
          exact (val_modEq_fst60 h x).symm
  have hmodm : m * (u * y.1.val) + n * (v * y.2.val)
      ≡ x.val [MOD m] := by
    have h1 : n * (v * y.2.val) ≡ y.2.val [MOD m] := by
      calc n * (v * y.2.val) = (v * n) * y.2.val := by ring
        _ ≡ 1 * y.2.val [MOD m] := Nat.ModEq.mul_right _ hv
        _ = y.2.val := one_mul _
    have h2 : m * (u * y.1.val) ≡ 0 [MOD m] := by
      simp [Nat.ModEq, Nat.mul_mod_right]
    calc m * (u * y.1.val) + n * (v * y.2.val)
        ≡ 0 + y.2.val [MOD m] := Nat.ModEq.add h2 h1
      _ = y.2.val := zero_add _
      _ ≡ x.val [MOD m] := by
          rw [← hxy]
          exact (val_modEq_snd60 h x).symm
  have hmod : m * (u * y.1.val) + n * (v * y.2.val)
      ≡ x.val [MOD n * m] := modEq_mul_of_modEq60 h hmodn hmodm
  calc ζ ^ x.val
      = ζ ^ (m * (u * y.1.val) + n * (v * y.2.val)) :=
        (ReverseV7.pow_eq_of_modEq hζ hmod.symm)
    _ = (ζ ^ m) ^ (u * y.1.val) * (ζ ^ n) ^ (v * y.2.val) := by
        rw [pow_add, ← pow_mul, ← pow_mul]

/-! ## §3 周期平移支：平移不变 ⇒ 混合整除 -/

/-- `A` 在平移 `t` 下不变、`d ∣ N`、`d ∤ t.val`
⇒ `Φ_d ∣ mask A`。 -/
theorem cyclotomic_dvd_mask_of_periodic60 {N d : ℕ} [NeZero N]
    (hd : 0 < d) (hdN : d ∣ N) {A : Finset (ZMod N)} {t : ZMod N}
    (hper : A.image (· + t) = A) (ht : ¬ d ∣ t.val) :
    cyclotomic d ℤ ∣ ReverseT2.mask A := by
  classical
  obtain ⟨ζ, hζ⟩ := ReverseV7.exists_primitiveRoot d hd
  rw [ReverseV7.cyclotomic_dvd_mask_iff_maskEval hd hζ]
  have hζN : ζ ^ N = 1 := by
    obtain ⟨k, rfl⟩ := hdN
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  have hshift : ReverseV7.maskEval A ζ
      = ζ ^ t.val * ReverseV7.maskEval A ζ := by
    calc ReverseV7.maskEval A ζ
        = ∑ a ∈ A.image (· + t), ζ ^ a.val := by
          rw [hper]; rfl
      _ = ∑ a ∈ A, ζ ^ (a + t).val :=
          Finset.sum_image (fun x _ y _ hxy => by
            have := congrArg (· - t) hxy
            simpa using this)
      _ = ∑ a ∈ A, ζ ^ a.val * ζ ^ t.val :=
          Finset.sum_congr rfl (fun a _ =>
            ReverseV7.pow_val_add hζN a t)
      _ = ζ ^ t.val * ReverseV7.maskEval A ζ := by
          rw [ReverseV7.maskEval, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
  have hne : ζ ^ t.val ≠ 1 := by
    intro h1
    apply ht
    exact (hζ.pow_eq_one_iff_dvd t.val).mp h1
  have h0 : (1 - ζ ^ t.val) * ReverseV7.maskEval A ζ = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left
    (sub_ne_zero.mpr (Ne.symm hne))

/-! ## §4 下降数据与 C1 传递 exact lemma 的精确形状 -/

/-- 一次下降的实际数据（§5 Prop 5.1 归纳步输入）：
`p ∈ S`、`N = n·p^K`、59C actual carrier 假设、CRT 字面识别。
本结构只打包数据，不含任何未证断言；存在性归分配 exact lemma。 -/
structure CarrierDescent60 {N : ℕ} (A B : Finset (ZMod N))
    (S : Finset ℕ) (e : ℕ → ℕ) where
  p : ℕ
  n : ℕ
  K : ℕ
  P : Finset (ZMod n × ZMod (p ^ K))
  Q : Finset (ZMod n × ZMod (p ^ K))
  hpS : p ∈ S
  hN : N = n * p ^ K
  hCarrier : SquareBatch59C.CarrierHyp59 p n K P Q
  hA : ∃ hcop : Nat.Coprime n (p ^ K),
    ReverseV7.castSet hN A = crtSet60 hcop P
  hB : ∃ hcop : Nat.Coprime n (p ^ K),
    ReverseV7.castSet hN B = crtSet60 hcop Q

/-- carrier 假设给出小群 CRT 互素性 `Coprime n (p^{K-1})`。 -/
theorem coprime_of_carrier60 {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : SquareBatch59C.CarrierHyp59 p n K P Q) :
    Nat.Coprime n (p ^ (K - 1)) := by
  have h1 : Nat.Coprime p n :=
    (Nat.Prime.coprime_iff_not_dvd H.hp).mpr H.hn
  exact Nat.Coprime.pow_right _ h1.symm

/-- 下降集的字面循环群形：actual carrier `D59 P η`
经 CRT 运输到 `ZMod (n·p^{K-1})`。 -/
noncomputable def descentSet60 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e)
    (η : ℕ) : Finset (ZMod (data.n * data.p ^ (data.K - 1))) :=
  crtSet60 (coprime_of_carrier60 data.hCarrier)
    (SquareBatch59C.D59 data.P η)

/-- 下降集与切片补集在小群字面循环群中铺砌
（59C `carrier_tiles59` + CRT 运输，真消费）。 -/
theorem descent_tiles60 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e)
    (η : ℕ) :
    ∃ C : Finset (ZMod (data.n * data.p ^ (data.K - 1))),
      ReverseV7.TilesPair (descentSet60 data η) C := by
  haveI : NeZero data.p := ⟨data.hCarrier.hp.ne_zero⟩
  refine ⟨crtSet60 (coprime_of_carrier60 data.hCarrier)
    (SquareBatch59C.sliceC59 data.Q 0), ?_⟩
  apply tilesPair_crtSet60
  have h := (SquareBatch59C.carrier_tiles59 data.hCarrier η
    (0 : ZMod data.p)).1
  rwa [ZMod.val_zero] at h

/-- 小群阶严格小于原群阶（归纳测度真下降）。 -/
theorem descent_card_lt60 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e) :
    data.n * data.p ^ (data.K - 1) < N := by
  have hn : 0 < data.n := Nat.pos_of_ne_zero data.hCarrier.hn0
  have hp : 2 ≤ data.p := data.hCarrier.hp.two_le
  have hK : 1 ≤ data.K := data.hCarrier.hK
  have hlt : data.n * data.p ^ (data.K - 1)
      < data.n * data.p ^ data.K := by
    apply (Nat.mul_lt_mul_left hn).mpr
    calc data.p ^ (data.K - 1) < data.p ^ (data.K - 1) * data.p := by
          have hpos : 0 < data.p ^ (data.K - 1) :=
            pow_pos (by omega) _
          have h := (Nat.mul_lt_mul_left hpos).mpr
            (show 1 < data.p by omega)
          simpa using h
      _ = data.p ^ data.K := by
          rw [← pow_succ]
          congr 1
          omega
  rwa [← data.hN] at hlt

theorem descent_card_pos60 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e) :
    0 < data.n * data.p ^ (data.K - 1) :=
  Nat.mul_pos (Nat.pos_of_ne_zero data.hCarrier.hn0)
    (pow_pos data.hCarrier.hp.pos _)

/-- **C1 传递 exact lemma 的产出形状**（Lemma 4.1/4.2，
待 60C1 交本体；本结构只定形状，不含已证断言）：
纯零点跨 actual carrier 保留（全部 `η`）+ 混合提升。 -/
structure Transfer60 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e) where
  pure_ne : ∀ η : ℕ, ∀ q ∈ S, q ≠ data.p →
    cyclotomic (q ^ e q) ℤ
      ∣ ReverseT2.mask (descentSet60 data η)
  pure_p : ∀ η : ℕ, 2 ≤ e data.p →
    cyclotomic (data.p ^ (e data.p - 1)) ℤ
      ∣ ReverseT2.mask (descentSet60 data η)
  mixed_lift : ∀ d' : ℕ,
    (∀ η : ℕ, cyclotomic d' ℤ
      ∣ ReverseT2.mask (descentSet60 data η)) →
    cyclotomic (data.p * d') ℤ ∣ ReverseT2.mask A

/-! ## §5 精确归纳步接收器（条件于分配二分 + C1 传递） -/

/-- 归纳步一侧：强归纳假设 + 分配/周期二分（`hAlloc`，
待证 exact lemma）+ C1 传递（`hC1`，待证 exact lemma）
⇒ `A` 侧完整 (T2)。`S'`/`e'` 簿记与乘积恒等式在此真证。 -/
theorem polyT2_of_tiling_step60
    (hAlloc : ∀ {N : ℕ} {A B : Finset (ZMod N)} (S : Finset ℕ)
      (e : ℕ → ℕ), 0 < N → ReverseV7.TilesPair A B →
      2 ≤ S.card → (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
      (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) →
      (∃ data : CarrierDescent60 A B S e, True)
        ∨ (∃ t : ZMod N, (∏ q ∈ S, q ^ e q) ∣ N
            ∧ A.image (· + t) = A
            ∧ ¬ (∏ q ∈ S, q ^ e q) ∣ t.val))
    (hC1 : ∀ {N : ℕ} {A B : Finset (ZMod N)} {S : Finset ℕ}
      {e : ℕ → ℕ} (data : CarrierDescent60 A B S e),
      (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
      (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) →
      Transfer60 data)
    {N : ℕ} (hN : 0 < N)
    (hIH : ∀ M : ℕ, M < N → 0 < M → TilingT2_60 M)
    {A B : Finset (ZMod N)} (hAB : ReverseV7.TilesPair A B) :
    SquareBatch52C.PolyT2Spec52 (ReverseT2.mask A) := by
  intro S e hSne hprime hepos hpure
  by_cases hcard1 : S.card = 1
  · exact polyT2_of_card_eq_one60 S e hcard1 hpure
  · have hcard2 : 2 ≤ S.card := by
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
      omega
    rcases hAlloc S e hN hAB hcard2 hprime hepos hpure with
      ⟨data, -⟩ | ⟨t, hdN, hper, ht⟩
    · -- 下降支：C1 传递 + 小群归纳假设（全部 η）+ 混合提升
      have htr := hC1 data hprime hepos hpure
      have hp_prime : data.p.Prime := hprime data.p data.hpS
      have hep_pos : 0 < e data.p := hepos data.p data.hpS
      -- 每个 η 的下降集满足完整 (T2)（归纳假设真消费）
      have hD : ∀ η : ℕ, SquareBatch52C.PolyT2Spec52
          (ReverseT2.mask (descentSet60 data η)) := by
        intro η
        obtain ⟨C, htiles⟩ := descent_tiles60 data η
        exact (hIH _ (descent_card_lt60 data)
          (descent_card_pos60 data) _ C htiles).1
      by_cases hep1 : e data.p = 1
      · -- e p = 1：S' = S.erase p，e' = e，p · ∏_{S'} = ∏_S
        have hS'ne : (S.erase data.p).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem data.hpS]
          omega
        have hmixed : ∀ η : ℕ,
            cyclotomic (∏ q ∈ S.erase data.p, q ^ e q) ℤ
              ∣ ReverseT2.mask (descentSet60 data η) := by
          intro η
          apply hD η (S.erase data.p) e hS'ne
          · intro q hq
            exact hprime q (Finset.mem_of_mem_erase hq)
          · intro q hq
            exact hepos q (Finset.mem_of_mem_erase hq)
          · intro q hq
            exact htr.pure_ne η q (Finset.mem_of_mem_erase hq)
              (Finset.ne_of_mem_erase hq)
        have hprod : data.p * (∏ q ∈ S.erase data.p, q ^ e q)
            = ∏ q ∈ S, q ^ e q := by
          have h := Finset.mul_prod_erase S (fun q => q ^ e q)
            data.hpS
          rw [hep1, pow_one] at h
          exact h
        rw [← hprod]
        exact htr.mixed_lift _ hmixed
      · -- e p ≥ 2：S' = S，e' = update e p (e p - 1)
        have hep2 : 2 ≤ e data.p := by omega
        set e' : ℕ → ℕ := Function.update e data.p (e data.p - 1)
          with he'
        have hmixed : ∀ η : ℕ,
            cyclotomic (∏ q ∈ S, q ^ e' q) ℤ
              ∣ ReverseT2.mask (descentSet60 data η) := by
          intro η
          apply hD η S e' hSne hprime
          · intro q hq
            by_cases hqp : q = data.p
            · subst hqp
              rw [he', Function.update_self]
              omega
            · rw [he', Function.update_of_ne hqp]
              exact hepos q hq
          · intro q hq
            by_cases hqp : q = data.p
            · subst hqp
              rw [he', Function.update_self]
              exact htr.pure_p η hep2
            · rw [he', Function.update_of_ne hqp]
              exact htr.pure_ne η q hq hqp
        have hprod : data.p * (∏ q ∈ S, q ^ e' q)
            = ∏ q ∈ S, q ^ e q := by
          have h1 := Finset.mul_prod_erase S (fun q => q ^ e q)
            data.hpS
          have h2 := Finset.mul_prod_erase S (fun q => q ^ e' q)
            data.hpS
          have herase : (∏ q ∈ S.erase data.p, q ^ e' q)
              = ∏ q ∈ S.erase data.p, q ^ e q := by
            apply Finset.prod_congr rfl
            intro q hq
            rw [he', Function.update_of_ne
              (Finset.ne_of_mem_erase hq)]
          have he'p : e' data.p = e data.p - 1 := by
            rw [he', Function.update_self]
          rw [he'p, herase] at h2
          calc data.p * (∏ q ∈ S, q ^ e' q)
              = data.p * (data.p ^ (e data.p - 1)
                  * ∏ q ∈ S.erase data.p, q ^ e q) := by rw [← h2]
            _ = (data.p * data.p ^ (e data.p - 1))
                  * ∏ q ∈ S.erase data.p, q ^ e q := by ring
            _ = data.p ^ e data.p
                  * ∏ q ∈ S.erase data.p, q ^ e q := by
                congr 1
                rw [← pow_succ']
                congr 1
                omega
            _ = ∏ q ∈ S, q ^ e q := h1
        rw [← hprod]
        exact htr.mixed_lift _ hmixed
    · -- 周期支：第 5 条真消费
      haveI : NeZero N := ⟨hN.ne'⟩
      have hdpos : 0 < ∏ q ∈ S, q ^ e q := by
        apply Finset.prod_pos
        intro q hq
        exact pow_pos (hprime q hq).pos _
      exact cyclotomic_dvd_mask_of_periodic60 hdpos hdN hper ht

/-- **Prop 5.1 任意指数归纳组装（条件接收器）**：
分配二分 + C1 传递两条 exact lemma 一到，
任意 `N > 0` 铺砌 (T2) 闭合。强归纳对 `N`，两岸对称。 -/
theorem tilingT2_of_exact60
    (hAlloc : ∀ {N : ℕ} {A B : Finset (ZMod N)} (S : Finset ℕ)
      (e : ℕ → ℕ), 0 < N → ReverseV7.TilesPair A B →
      2 ≤ S.card → (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
      (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) →
      (∃ data : CarrierDescent60 A B S e, True)
        ∨ (∃ t : ZMod N, (∏ q ∈ S, q ^ e q) ∣ N
            ∧ A.image (· + t) = A
            ∧ ¬ (∏ q ∈ S, q ^ e q) ∣ t.val))
    (hC1 : ∀ {N : ℕ} {A B : Finset (ZMod N)} {S : Finset ℕ}
      {e : ℕ → ℕ} (data : CarrierDescent60 A B S e),
      (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
      (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) →
      Transfer60 data)
    (N : ℕ) (hN : 0 < N) : TilingT2_60 N := by
  induction N using Nat.strong_induction_on with
  | _ N hIH =>
    intro A B hAB
    have hIH' : ∀ M : ℕ, M < N → 0 < M → TilingT2_60 M :=
      fun M hM hMpos => hIH M hM hMpos
    exact ⟨polyT2_of_tiling_step60 hAlloc hC1 hN hIH' hAB,
      polyT2_of_tiling_step60 hAlloc hC1 hN hIH'
        (ReverseV7.tilesPair_symm hAB)⟩

/-! ## §6 反向消费：UpstreamSpec52 → SquareCyclicT2Spec52 → 三平方反向 -/

/-- 59C `elem59` 与 40C `elem` 同一构造。 -/
theorem elem59_eq_elem60 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) :
    SquareBatch59C.elem59 A = SquareBatch40C.elem A := rfl

theorem oneG59_eq_oneG60 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    (SquareBatch59C.oneG59 : AddMonoidAlgebra ℤ G)
      = SquareBatch40C.oneG := rfl

/-- 条件接收器 ⇒ `UpstreamSpec52`：Boolean 群环元化回有限集
铺砌（52C 适配），再消费任意指数归纳组装。 -/
theorem upstreamSpec52_of_exact60
    (hAlloc : ∀ {N : ℕ} {A B : Finset (ZMod N)} (S : Finset ℕ)
      (e : ℕ → ℕ), 0 < N → ReverseV7.TilesPair A B →
      2 ≤ S.card → (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
      (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) →
      (∃ data : CarrierDescent60 A B S e, True)
        ∨ (∃ t : ZMod N, (∏ q ∈ S, q ^ e q) ∣ N
            ∧ A.image (· + t) = A
            ∧ ¬ (∏ q ∈ S, q ^ e q) ∣ t.val))
    (hC1 : ∀ {N : ℕ} {A B : Finset (ZMod N)} {S : Finset ℕ}
      {e : ℕ → ℕ} (data : CarrierDescent60 A B S e),
      (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
      (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) →
      Transfer60 data) :
    SquareBatch52C.UpstreamSpec52 := by
  intro N _ A B hA hB hmul
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set A' : Finset (ZMod N) :=
    Finset.univ.filter (fun x => A.coeff x = 1) with hA'
  set B' : Finset (ZMod N) :=
    Finset.univ.filter (fun x => B.coeff x = 1) with hB'
  have hAeq : A = SquareBatch40C.elem A' :=
    SquareBatch52C.eq_elem_filter_of_boolean52 A hA
  have hBeq : B = SquareBatch40C.elem B' :=
    SquareBatch52C.eq_elem_filter_of_boolean52 B hB
  have htiles : ReverseV7.TilesPair A' B' := by
    apply SquareBatch59C.tilesPair_of_elem59_mul59
    rw [elem59_eq_elem60, elem59_eq_elem60, oneG59_eq_oneG60,
      ← hAeq, ← hBeq]
    exact hmul
  obtain ⟨hT2A, hT2B⟩ :=
    tilingT2_of_exact60 hAlloc hC1 N hN A' B' htiles
  constructor
  · rw [hAeq, SquareBatch52C.maskPolySpec_elem52]
    exact hT2A
  · rw [hBeq, SquareBatch52C.maskPolySpec_elem52]
    exact hT2B

/-- 条件接收器 ⇒ `SquareCyclicT2Spec52` 本体形状
（经一般任意指数版本 + 52C 弱化链，不专造平方证明；
仍条件于 `hAlloc`、`hC1`，不标无条件）。 -/
theorem squareCyclicT2Spec52_of_exact60
    (hAlloc : ∀ {N : ℕ} {A B : Finset (ZMod N)} (S : Finset ℕ)
      (e : ℕ → ℕ), 0 < N → ReverseV7.TilesPair A B →
      2 ≤ S.card → (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
      (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) →
      (∃ data : CarrierDescent60 A B S e, True)
        ∨ (∃ t : ZMod N, (∏ q ∈ S, q ^ e q) ∣ N
            ∧ A.image (· + t) = A
            ∧ ¬ (∏ q ∈ S, q ^ e q) ∣ t.val))
    (hC1 : ∀ {N : ℕ} {A B : Finset (ZMod N)} {S : Finset ℕ}
      {e : ℕ → ℕ} (data : CarrierDescent60 A B S e),
      (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
      (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) →
      Transfer60 data)
    {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    SquareBatch52C.SquareCyclicT2Spec52 p q r :=
  SquareBatch52C.spec52_of_upstreamSpec52 hp hq hr hpq hpr hqr
    (upstreamSpec52_of_exact60 hAlloc hC1)

/-- 条件接收器 ⇒ 三平方反向（消费 59C
`square_reverse_of_spec59`；仍条件于两条 exact lemma）。 -/
theorem square_reverse_of_exact60
    (hAlloc : ∀ {N : ℕ} {A B : Finset (ZMod N)} (S : Finset ℕ)
      (e : ℕ → ℕ), 0 < N → ReverseV7.TilesPair A B →
      2 ≤ S.card → (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
      (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) →
      (∃ data : CarrierDescent60 A B S e, True)
        ∨ (∃ t : ZMod N, (∏ q ∈ S, q ^ e q) ∣ N
            ∧ A.image (· + t) = A
            ∧ ¬ (∏ q ∈ S, q ^ e q) ∣ t.val))
    (hC1 : ∀ {N : ℕ} {A B : Finset (ZMod N)} {S : Finset ℕ}
      {e : ℕ → ℕ} (data : CarrierDescent60 A B S e),
      (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
      (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) →
      Transfer60 data)
    {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (SquareBranches.Sq p q r)} (hX : X.Nonempty)
    (hTiles : SquareMissing.TilesG X) :
    ∃ Y : Finset (SquareBranches.Sq p q r),
      Y.Nonempty ∧ IsSpectralPair X Y :=
  SquareBatch59C.square_reverse_of_spec59 hp hq hr hpq hpr hqr
    (squareCyclicT2Spec52_of_exact60 hAlloc hC1 hp hq hr hpq hpr hqr)
    hX hTiles

/-! ## §7 真例（含 2；真调用无条件岛与条件链） -/

/-- 真例：`ZMod 4` 铺砌 `{0,2} ⊕ {0,1}`，素数幂无条件 (T2)
真调用，`Φ_4 ∣ mask {0,2}`（`mask = 1 + X^2 = Φ_4`）。 -/
theorem example60_prime_pow :
    cyclotomic (2 ^ 2) ℤ
      ∣ ReverseT2.mask ({0, 2} : Finset (ZMod (2 ^ 2))) := by
  have htiles : ReverseV7.TilesPair
      ({0, 2} : Finset (ZMod (2 ^ 2))) ({0, 1} : Finset (ZMod (2 ^ 2))) := by
    constructor
    · intro x y hxy
      have hinj : ∀ x y : ({0, 2} : Finset (ZMod (2 ^ 2)))
          × ({0, 1} : Finset (ZMod (2 ^ 2))),
          x.1.val + x.2.val = y.1.val + y.2.val → x = y := by decide
      exact hinj x y hxy
    · intro g
      have hsurj : ∀ g : ZMod (2 ^ 2),
          ∃ a ∈ ({0, 2} : Finset (ZMod (2 ^ 2))),
          ∃ b ∈ ({0, 1} : Finset (ZMod (2 ^ 2))), a + b = g := by
        decide
      obtain ⟨a, ha, b, hb, hab⟩ := hsurj g
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  have hT2 := (tilingT2_prime_pow60 (p := 2) (K := 2)
    Nat.prime_two _ _ htiles).1
  have hpure : cyclotomic (2 ^ 2) ℤ
      ∣ ReverseT2.mask ({0, 2} : Finset (ZMod (2 ^ 2))) := by
    refine ⟨1, ?_⟩
    rw [mul_one, show (2 : ℕ) ^ 2 = 2 ^ (1 + 1) from rfl,
      Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp only [ReverseT2.mask, Finset.sum_range_succ,
      Finset.sum_insert (by decide : (0 : ZMod (2 ^ 2)) ∉ ({2} : Finset (ZMod (2 ^ 2)))),
      Finset.sum_singleton]
    have hv : (2 : ZMod (2 ^ 2)).val = 2 := by decide
    have hv0 : (0 : ZMod (2 ^ 2)).val = 0 := by decide
    rw [hv, hv0]
    ring
  exact hT2 {2} (fun _ => 2) (by simp) (by simp [Nat.prime_two])
    (by simp) (by
      intro q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      exact hpure)

/-- 真例：CRT mask 运输在 `n = 3, m = 4, u = 1, v = 3`、
单点集 `{(1,1)}`、本原 12 次根处的真调用。 -/
theorem example60_crt {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 12) :
    ReverseV7.maskEval
        (crtSet60 (by decide : Nat.Coprime 3 4)
          ({(1, 1)} : Finset (ZMod 3 × ZMod 4))) ζ
      = (ζ ^ 4) ^ (1 * (1 : ZMod 3).val)
        * (ζ ^ 3) ^ (3 * (1 : ZMod 4).val) := by
  have h := maskEval_crtSet60 (n := 3) (m := 4) (u := 1) (v := 3)
    (by decide) (by decide) (by decide)
    ({(1, 1)} : Finset (ZMod 3 × ZMod 4))
    (ζ := ζ) (by
      have h12 : ζ ^ 12 = 1 := hζ.pow_eq_one
      norm_num at h12 ⊢
      exact h12)
  rwa [Finset.sum_singleton] at h

/-- 真例（条件链真调用，含 2）：两条 exact lemma 到位时
`p = 2, q = 3, r = 5` 三平方反向经本文件链条闭合；
此处仅登记条件形，不标无条件。 -/
theorem example60_square_reverse_conditional
    (hAlloc : ∀ {N : ℕ} {A B : Finset (ZMod N)} (S : Finset ℕ)
      (e : ℕ → ℕ), 0 < N → ReverseV7.TilesPair A B →
      2 ≤ S.card → (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
      (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) →
      (∃ data : CarrierDescent60 A B S e, True)
        ∨ (∃ t : ZMod N, (∏ q ∈ S, q ^ e q) ∣ N
            ∧ A.image (· + t) = A
            ∧ ¬ (∏ q ∈ S, q ^ e q) ∣ t.val))
    (hC1 : ∀ {N : ℕ} {A B : Finset (ZMod N)} {S : Finset ℕ}
      {e : ℕ → ℕ} (data : CarrierDescent60 A B S e),
      (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
      (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) →
      Transfer60 data)
    {X : Finset (SquareBranches.Sq 2 3 5)} (hX : X.Nonempty)
    (hTiles : SquareMissing.TilesG X) :
    ∃ Y : Finset (SquareBranches.Sq 2 3 5),
      Y.Nonempty ∧ IsSpectralPair X Y :=
  square_reverse_of_exact60 hAlloc hC1 Nat.prime_two (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    hX hTiles

#check @TilingT2_60
#check @polyT2_of_card_eq_one60
#check @prime_dvd_N_of_pure60
#check @tilingT2_prime_pow60
#check @crtSet60
#check @tilesPair_crtSet60
#check @maskEval_crtSet60
#check @cyclotomic_dvd_mask_of_periodic60
#check @CarrierDescent60
#check @descentSet60
#check @descent_tiles60
#check @descent_card_lt60
#check @Transfer60
#check @polyT2_of_tiling_step60
#check @tilingT2_of_exact60
#check @upstreamSpec52_of_exact60
#check @squareCyclicT2Spec52_of_exact60
#check @square_reverse_of_exact60
#check @example60_prime_pow
#check @example60_crt
#check @example60_square_reverse_conditional
#print axioms polyT2_of_card_eq_one60
#print axioms prime_dvd_N_of_pure60
#print axioms tilingT2_prime_pow60
#print axioms tilesPair_crtSet60
#print axioms maskEval_crtSet60
#print axioms cyclotomic_dvd_mask_of_periodic60
#print axioms descent_tiles60
#print axioms descent_card_lt60
#print axioms polyT2_of_tiling_step60
#print axioms tilingT2_of_exact60
#print axioms upstreamSpec52_of_exact60
#print axioms squareCyclicT2Spec52_of_exact60
#print axioms square_reverse_of_exact60
#print axioms example60_prime_pow
#print axioms example60_crt
#print axioms example60_square_reverse_conditional

end PaqBRC.SquareBatch60C2
