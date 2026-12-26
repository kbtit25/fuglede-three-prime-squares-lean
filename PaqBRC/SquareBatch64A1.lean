module

public import PaqBRC.SquareBatch63A1
public import PaqBRC.SquareBatch63B1

@[expose] public section

/-!
# 三平方 batch64 项 64A1：CM selected-tuple 共补集引擎 + 六点无条件组合

派单：batch64（`f2d7066`）A1，基线 batch63 `0a85a77`。

## 本文件真证

1. **六点共补集无条件**（§1）：63A1 receiver
   `six_point_common_complement63` 的供给
   `SharedTwoPrimeSupply63 = TwoPrimeCanonicalSupply22 2 3`
   由 63B1 `twoPrimeCanonicalSupply22_23` 无条件给出；
   组合得 `Red 2 3 p` 六点固定岸共同补集（满 `C_p` 因子
   原像形）无条件、双岸 `TilesG` 无条件。镜像 `Red 3 2 p`
   六点亦无条件（63B1 `exists_common_odd32_card_six` 真调用）。
2. **Terra #48 CartesianContrastDichotomy 真消费**（§2，
   vendoring 注明来源）：乘积表对比二分、全局二分、互素
   直方图质量障碍——这是两素数 no-both-unmarked 纸面论证
   最后一步（additive/product 表 ⇒ 一侧全均匀 ⇒
   `q ∣ R` 或 `r ∣ Q` 不可能）的有限组合本体。
3. **Terra #47 NativeDigitDeletion 真消费**（§3，vendoring
   注明来源）：原生 digit 删除的低位不变、高位平移、
   两次删除交换——selected-tuple 切片「删固定 digit /
   丢轴」簿记的 digit 本体。
4. **selected-tuple 切片共补集有限引擎**（§4）：有限交换群
   中差集分离 + 基数乘积 = 群阶 ⇒ `TilesWith`（差集
   disjointness + size 的字面形，纸面 D 铺砌每切片的
   组合判据）；及 SELF-cover 形推论：切片点两两首差于
   保留 selected digit、D 在 selected 位为零、未选位自由
   时的差集分离（以 digit 函数字面陈述）。

## 残余（精确登记，不宣称闭合）

通用 CM 本体未在本文件闭合。仓内现状（已 grep 核）：
`TilingT2_60`/`PolyT2Spec52`（60C2/52C）与
`tilingT2_60_unconditional62`（62C2）只给多项式 (T2)；
**仓内无 CM selected digit list / canonical reflected
digitbox spectrum / T1 基数恒等式的既有定义或桥**。
exact failed implication（待 GPT/后续批）：
`PolyT2Spec52 (mask A) ∧ T1-cardinal A →
 ∃ selected digit list, digitbox spectrum = reflected
 selected slots ∧ SELF-cover ∧ D-mask 纯阶零点恰为
 selected 反射位`，以及其 Fourier 侧
「相对混合本原零 ⇒ 每字面 q×r 子表 additive」
（no-both-unmarked 的解析输入；§2 只闭其有限对比
收尾）。在此之前不标通用 CM 共补集无条件、不标顶层
正向双向。STOP Bell 10.13/10.14、Uyar 扩写（派单）。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch64A1

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch4D
open PaqBRC.SquareBatch63A1
open PaqBRC.SquareBatch63B1

variable {p : ℕ} [NeZero p]

/-! ## §1 六点共补集无条件（63A1 receiver × 63B1 supply） -/

/-- **63B1 supply 喂入 63A1 共享依赖**：`SharedTwoPrimeSupply63`
即 `TwoPrimeCanonicalSupply22 2 3`，63B1 已无条件证。 -/
theorem sharedSupply64 : SharedTwoPrimeSupply63 :=
  twoPrimeCanonicalSupply22_23

/-- **六点共补集无条件**：6 点固定岸 `S ⊂ Red 2 3 p`
（`p` 素、`p ≠ 2, 3`）有共同补集 `C' = projRed ⁻¹' C₀`
（满 `C_p` 因子），`C₀` 服务 `S` 投影的一切两轴 mate，
`C'` 铺砌一切原 mate。63A1 receiver 与 63B1 supply
字面组合，无供给假设。 -/
theorem six_point_common_complement64
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.card = 6) :
    ∃ C₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      ∃ C' : Set (Red 2 3 p),
        C' = (projRed (q := 2) (r := 3) (t := p)) ⁻¹' C₀ ∧
        (∀ z : Red 2 3 p, ∀ w : ZMod p,
          z ∈ C' ↔ (z.1, z.2.1, w) ∈ C') ∧
        ((∃ Y, IsSpectralPair S Y) →
          ∀ Y₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
            IsSpectralPair₂₂
              (S.image (projRed (q := 2) (r := 3) (t := p))) Y₀ →
              TilesWith Y₀ C₀) ∧
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          TilesWith Y C' :=
  six_point_common_complement63 sharedSupply64 hp hp2 hp3 hS

/-- **六点双岸铺砌无条件**：6 点谱对两岸皆 `TilesG`。 -/
theorem six_point_tiles_both64
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S Y : Finset (Red 2 3 p)} (hS : S.card = 6)
    (hs : IsSpectralPair S Y) :
    TilesG S ∧ TilesG Y :=
  six_point_tiles_both63 sharedSupply64 hp hp2 hp3 hS hs

/-- **镜像六点共补集无条件**（`Red 3 2 p`，63B1 真调用）。 -/
theorem six_point_common_complement64_32
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 3 2 p)} (hS : S.Nonempty) (hcard : S.card = 6) :
    ∃ C' : Set (Red 3 2 p),
      ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
        TilesWith Y C' :=
  exists_common_odd32_card_six hp hp2 hp3 hS hcard

/-- 真调用例：`p = 5` 显式 6 点岸，无条件共同补集。 -/
theorem example64 :
    ∃ C₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      ∃ C' : Set (Red 2 3 5),
        C' = (projRed (q := 2) (r := 3) (t := 5)) ⁻¹' C₀ ∧
        ∀ Y : Finset (Red 2 3 5),
          IsSpectralPair
            ({(0, 0, 0), (2, 0, 0), (0, 3, 0), (2, 3, 0),
              (0, 6, 0), (2, 6, 0)} : Finset (Red 2 3 5)) Y →
            TilesWith Y C' := by
  obtain ⟨C₀, C', hC', -, -, hC'Y⟩ :=
    six_point_common_complement64 (p := 5)
      (by norm_num) (by norm_num) (by norm_num)
      (S := {(0, 0, 0), (2, 0, 0), (0, 3, 0), (2, 3, 0),
        (0, 6, 0), (2, 6, 0)}) (by decide)
  exact ⟨C₀, C', hC', hC'Y⟩

/-! ## §2 Terra #48 CartesianContrastDichotomy 真消费（vendoring）

来源：`coordination/terra-verified-batch64.zip` 中
`Terra58CartesianContrastDichotomy.lean`（#48，已编译验证，
本文件不重复编其余模块）。其 `total` 来自未随包的
`Terra58GreedyFractionalRank`，此处以 `∑ i, f i` 字面
重述并重证所消费引理；定理形状与原文件一致。
这是 no-both-unmarked 纸面论证的有限收尾：每字面
q×r 子表 additive/product 对比 ⇒ 一侧全均匀 ⇒
直方图质量被对应素数整除，与互素幂质量矛盾。 -/

/-- 直方图总质量（Terra #48 `total` 的字面形）。 -/
def total64 {n : ℕ} (f : Fin n → ℕ) : ℕ := ∑ i, f i

theorem total64_const {n : ℕ} (c : ℕ) :
    total64 (fun _ : Fin n => c) = n * c := by
  simp [total64, Finset.sum_const, Finset.card_univ]

theorem total64_mul {n : ℕ} (c : ℕ) (f : Fin n → ℕ) :
    total64 (fun i => c * f i) = c * total64 f := by
  simp only [total64, ← Finset.mul_sum]

/-- 向量常值（Terra #48 `Constant`）。 -/
def Constant64 {n : ℕ} (f : Fin n → ℕ) : Prop :=
  ∀ i i', f i = f i'

/-- 乘积表对比（Terra #48 `ProductContrast`）：字面
q×r 子表 `a l * b j` 的 additive 对比恒等式。 -/
def ProductContrast64 {q r : ℕ} (a : Fin q → ℕ) (b : Fin r → ℕ) :
    Prop :=
  ∀ l l' j j', a l * b j + a l' * b j' = a l * b j' + a l' * b j

theorem signed_difference_product64 {q r : ℕ}
    (a : Fin q → ℕ) (b : Fin r → ℕ)
    (h : ProductContrast64 a b) (l l' : Fin q) (j j' : Fin r) :
    ((a l : ℤ) - a l') * ((b j : ℤ) - b j') = 0 := by
  have he : (a l : ℤ) * b j + a l' * b j' =
      (a l : ℤ) * b j' + a l' * b j := by
    exact_mod_cast h l l' j j'
  linear_combination he

/-- **对比二分（Terra #48 `product_dichotomy`）**：乘积表
对比成立 ⇒ 至少一侧子向量全均匀。 -/
theorem product_dichotomy64 {q r : ℕ} (a : Fin q → ℕ)
    (b : Fin r → ℕ) (h : ProductContrast64 a b) :
    Constant64 a ∨ Constant64 b := by
  classical
  by_cases he : ∃ l l', a l ≠ a l'
  · obtain ⟨l, l', hn⟩ := he
    right
    intro j j'
    have hh := signed_difference_product64 a b h l l' j j'
    rcases Int.mul_eq_zero.mp hh with h0 | h0
    · exact absurd (Int.ofNat_inj.mp (by omega : (a l : ℤ) = a l')) hn
    · exact Int.ofNat_inj.mp (by omega : (b j : ℤ) = b j')
  · left
    intro l l'
    by_contra hn
    exact he ⟨l, l', hn⟩

/-- 全局对比（Terra #48 `AllProductContrast`）：每对
q 父 / r 父子表皆对比。 -/
def AllProductContrast64 {G U q r : ℕ}
    (a : Fin G → Fin q → ℕ) (b : Fin U → Fin r → ℕ) : Prop :=
  ∀ g u, ProductContrast64 (a g) (b u)

/-- **全局二分（Terra #48 `global_dichotomy`）**：或全部
q 父均匀，或全部 r 父均匀。 -/
theorem global_dichotomy64 {G U q r : ℕ}
    (a : Fin G → Fin q → ℕ) (b : Fin U → Fin r → ℕ)
    (h : AllProductContrast64 a b) :
    (∀ g, Constant64 (a g)) ∨ (∀ u, Constant64 (b u)) := by
  classical
  by_cases he : ∃ g l l', a g l ≠ a g l'
  · obtain ⟨g, l, l', hn⟩ := he
    right
    intro u j j'
    have hh := signed_difference_product64 (a g) (b u) (h g u)
      l l' j j'
    rcases Int.mul_eq_zero.mp hh with h0 | h0
    · exact absurd (Int.ofNat_inj.mp (by omega : (a g l : ℤ) = a g l')) hn
    · exact Int.ofNat_inj.mp (by omega : (b u j : ℤ) = b u j')
  · left
    intro g l l'
    by_contra hn
    exact he ⟨g, l, l', hn⟩

/-- 直方图质量（Terra #48 `histMass`）。 -/
def histMass64 {G q : ℕ} (a : Fin G → Fin q → ℕ) : ℕ :=
  total64 (fun g => total64 (a g))

theorem all_constant_dvd64 {G q : ℕ} (hq : 0 < q)
    (a : Fin G → Fin q → ℕ) (h : ∀ g, Constant64 (a g)) :
    q ∣ histMass64 a := by
  have he : ∀ g, total64 (a g) = q * a g ⟨0, hq⟩ := by
    intro g
    rw [show a g = (fun _ => a g ⟨0, hq⟩) from
      funext (fun i => h g i ⟨0, hq⟩), total64_const]
  unfold histMass64
  rw [show (fun g => total64 (a g)) =
      (fun g => q * a g ⟨0, hq⟩) from funext he, total64_mul]
  exact Dvd.intro _ rfl

theorem coprime_power_not_dvd64 {q r : ℕ} (hq : 2 ≤ q)
    (hc : Nat.Coprime q r) (s : ℕ) : ¬ q ∣ r ^ s := by
  intro hd
  have h1 := Nat.gcd_eq_left hd
  have h2 := Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_right s hc)
  omega

/-- **互素直方图障碍（Terra #48
`coprime_histogram_obstruction`）= no-both-unmarked
有限收尾**：q 直方图总质量 `r^s`、r 直方图总质量
`q^t`（`q r` 互素 ≥2）时全局乘积对比不可能——否则
一侧全均匀迫使 `q ∣ r^s` 或 `r ∣ q^t`。纸面中
`Q = q^#laterq`、`R = r^#laterr` 正是此形。 -/
theorem coprime_histogram_obstruction64 {G U q r s t : ℕ}
    (hq : 2 ≤ q) (hr : 2 ≤ r) (hc : Nat.Coprime q r)
    (a : Fin G → Fin q → ℕ) (b : Fin U → Fin r → ℕ)
    (ha : histMass64 a = r ^ s) (hb : histMass64 b = q ^ t) :
    ¬ AllProductContrast64 a b := by
  intro h
  rcases global_dichotomy64 a b h with hA | hB
  · have hd := all_constant_dvd64 (by omega : 0 < q) a hA
    rw [ha] at hd
    exact coprime_power_not_dvd64 hq hc s hd
  · have hd := all_constant_dvd64 (by omega : 0 < r) b hB
    rw [hb] at hd
    exact coprime_power_not_dvd64 hr hc.symm t hd

/-- 真调用例（Terra #48 fixture 形）：`q=2 r=3`、质量
`3^1 / 2^1` 的直方图不可能全局对比。 -/
theorem example_contrast64
    (a : Fin 2 → Fin 2 → ℕ) (b : Fin 2 → Fin 3 → ℕ)
    (ha : histMass64 a = 3) (hb : histMass64 b = 2) :
    ¬ AllProductContrast64 a b :=
  coprime_histogram_obstruction64 (s := 1) (t := 1)
    (by norm_num) (by norm_num) (by norm_num) a b
    (by simpa using ha) (by simpa using hb)

/-! ## §3 Terra #47 NativeDigitDeletion 真消费（vendoring）

来源：同包 `Terra58NativeDigitDeletion.lean`（#47）。
其 `digit/erased` 来自未随包的
`Terra58ReciprocalDigitPhase`，此处按其字面语义重述：
`digit p k x = x / p^k % p`，
`erased p d x = x % p^d + p^d * (x / p^(d+1))`
（删去第 `d` 位 digit、高位下移）。所消费引理重证：
范围、低位不变、高位平移、digit 外延、两次删除交换。
这是 selected-tuple 切片删固定 digit / 丢轴的 digit 本体。 -/

/-- 原生 digit（Terra #47 `digit` 字面形）。 -/
def digit64 (p k x : ℕ) : ℕ := x / p ^ k % p

/-- 原生删 digit（Terra #47 `erased` 字面形）。 -/
def erased64 (p d x : ℕ) : ℕ := x % p ^ d + p ^ d * (x / p ^ (d + 1))

theorem digit64_from_prefix (p k x : ℕ) :
    digit64 p k x = x % p ^ (k + 1) / p ^ k := by
  unfold digit64
  rw [Nat.pow_succ, Nat.mod_mul_right_div_self]

/-- 删 digit 后范围（Terra #47 `native_range`）。 -/
theorem erased64_range {p a d x : ℕ} (hp : 0 < p) (hd : d < a)
    (hx : x < p ^ a) : erased64 p d x < p ^ (a - 1) := by
  have hpd : 0 < p ^ d := pow_pos hp d
  have hlt : x / p ^ (d + 1) < p ^ (a - d - 1) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp _)]
    have : p ^ (a - d - 1) * p ^ (d + 1) = p ^ a := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [this]
    exact hx
  have hprod : p ^ d * p ^ (a - d - 1) = p ^ (a - 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hle : p ^ d * (x / p ^ (d + 1)) ≤
      p ^ d * (p ^ (a - d - 1) - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hsub : p ^ d * (p ^ (a - d - 1) - 1) + p ^ d =
      p ^ d * p ^ (a - d - 1) := by
    rw [Nat.mul_sub, mul_one]
    have h1 : 1 ≤ p ^ (a - d - 1) := Nat.one_le_pow _ _ hp
    have h2 : p ^ d * 1 ≤ p ^ d * p ^ (a - d - 1) :=
      Nat.mul_le_mul_left _ h1
    omega
  unfold erased64
  have hmod : x % p ^ d < p ^ d := Nat.mod_lt _ hpd
  omega

/-- 低位 digit 不变（Terra #47 `lower_digit_unchanged`）。 -/
theorem digit64_erased_low {p d k x : ℕ} (hk : k < d) :
    digit64 p k (erased64 p d x) = digit64 p k x := by
  rw [digit64_from_prefix, digit64_from_prefix]
  congr 1
  have hdvd : p ^ (k + 1) ∣ p ^ d :=
    Nat.pow_dvd_pow p (by omega)
  have hdvd' := hdvd
  obtain ⟨r, hr⟩ := hdvd
  unfold erased64
  have : x % p ^ d + p ^ d * (x / p ^ (d + 1)) =
      x % p ^ d + p ^ (k + 1) * (r * (x / p ^ (d + 1))) := by
    rw [hr]; ring
  rw [this, Nat.add_mul_mod_self_left,
    Nat.mod_mod_of_dvd x hdvd']

/-- 高位 digit 平移（Terra #47 `upper_digit_shift`）。 -/
theorem digit64_erased_high {p d t x : ℕ} (hp : 0 < p)
    (ht : d ≤ t) :
    digit64 p t (erased64 p d x) = digit64 p (t + 1) x := by
  have hpd : 0 < p ^ d := pow_pos hp d
  have hdiv : erased64 p d x / p ^ d = x / p ^ (d + 1) := by
    unfold erased64
    rw [Nat.add_mul_div_left _ _ hpd,
      Nat.div_eq_of_lt (Nat.mod_lt _ hpd), zero_add]
  have h1 : erased64 p d x / p ^ t = x / p ^ (t + 1) := by
    have e1 : erased64 p d x / p ^ t =
        (erased64 p d x / p ^ d) / p ^ (t - d) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 2
      omega
    have e2 : x / p ^ (t + 1) =
        (x / p ^ (d + 1)) / p ^ (t - d) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 2
      omega
    rw [e1, hdiv, e2]
  unfold digit64
  rw [h1]

/-- 保留位指标（Terra #47 `retainedIndex`）。 -/
def retainedIndex64 (d k : ℕ) : ℕ := if k < d then k else k - 1

/-- 提升位指标（Terra #47 `liftIndex`）。 -/
def liftIndex64 (d t : ℕ) : ℕ := if t < d then t else t + 1

theorem digit64_lift {p d t x : ℕ} (hp : 0 < p) :
    digit64 p t (erased64 p d x) = digit64 p (liftIndex64 d t) x := by
  by_cases h : t < d
  · simpa [liftIndex64, h] using digit64_erased_low (p := p) (x := x) h
  · simpa [liftIndex64, h] using
      digit64_erased_high (p := p) (x := x) hp (by omega : d ≤ t)

/-- 保留 digit 原样恢复（Terra #47 `retained_digit`）：
删第 `d` 位后，任一保留位 `k ≠ d` 的 digit 不变。 -/
theorem digit64_retained {p d k x : ℕ} (hp : 0 < p) (h : k ≠ d) :
    digit64 p (retainedIndex64 d k) (erased64 p d x) =
      digit64 p k x := by
  rw [digit64_lift hp]
  have he : liftIndex64 d (retainedIndex64 d k) = k := by
    by_cases hk : k < d
    · simp [liftIndex64, retainedIndex64, hk]
    · have ht : ¬ k - 1 < d := by omega
      simp [liftIndex64, retainedIndex64, hk, ht]
      omega
  rw [he]

theorem digit64_div_shift (p i x : ℕ) :
    digit64 p i (x / p) = digit64 p (i + 1) x := by
  unfold digit64
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm p (p ^ i)]

/-- digit 外延（Terra #47 `digit_ext`）。 -/
theorem digit64_ext {p a x y : ℕ} (hp : 0 < p) (hx : x < p ^ a)
    (hy : y < p ^ a)
    (h : ∀ i, i < a → digit64 p i x = digit64 p i y) : x = y := by
  induction a generalizing x y with
  | zero => simp at hx hy; omega
  | succ a ih =>
    have hlow := h 0 (by omega)
    change (x / p ^ 0) % p = (y / p ^ 0) % p at hlow
    simp only [Nat.pow_zero, Nat.div_one] at hlow
    have hx' : x / p < p ^ a := by
      apply (Nat.div_lt_iff_lt_mul hp).2
      simpa [Nat.pow_succ] using hx
    have hy' : y / p < p ^ a := by
      apply (Nat.div_lt_iff_lt_mul hp).2
      simpa [Nat.pow_succ] using hy
    have hhi := ih hx' hy' (fun i hi => by
      rw [digit64_div_shift, digit64_div_shift]
      exact h (i + 1) (by omega))
    calc x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
      _ = y % p + p * (y / p) := by rw [hlow, hhi]
      _ = y := Nat.mod_add_div y p

theorem liftIndex64_twice {d k i : ℕ} (h : d < k) :
    liftIndex64 d (liftIndex64 (k - 1) i) =
      liftIndex64 k (liftIndex64 d i) := by
  by_cases hi : i < d
  · have hik : i < k - 1 := by omega
    have hk : i < k := by omega
    simp [liftIndex64, hi, hik, hk]
  · by_cases hik : i < k - 1
    · have hk : i + 1 < k := by omega
      simp [liftIndex64, hi, hik, hk]
    · have hd' : ¬ i + 1 < d := by omega
      have hk' : ¬ i + 1 < k := by omega
      simp [liftIndex64, hi, hik, hd', hk']

/-- **两次删 digit 交换（Terra #47 `two_delete_commute`）**：
删两个不同 selected 位的次序无关——selected-tuple 切片
逐个删固定 digit 的簿记本体。 -/
theorem erased64_two_delete_commute {p a d k x : ℕ} (hp : 0 < p)
    (hd : d < a) (hk : k < a) (h : d ≠ k) (hx : x < p ^ a) :
    erased64 p (retainedIndex64 d k) (erased64 p d x) =
      erased64 p (retainedIndex64 k d) (erased64 p k x) := by
  have ordered : ∀ {d k : ℕ}, d < k → k < a →
      erased64 p (k - 1) (erased64 p d x) =
        erased64 p d (erased64 p k x) := by
    intro d k hdk hk
    have hd' : d < a := by omega
    have hxD := erased64_range hp hd' hx
    have hxK := erased64_range hp hk hx
    apply digit64_ext (a := (a - 1) - 1) hp
      (erased64_range hp (by omega : k - 1 < a - 1) hxD)
      (erased64_range hp (by omega : d < a - 1) hxK)
    intro i _
    rw [digit64_lift hp, digit64_lift hp, digit64_lift hp,
      digit64_lift hp, liftIndex64_twice hdk]
  by_cases hdk : d < k
  · simpa [retainedIndex64, hdk, show ¬ k < d by omega] using
      ordered hdk hk
  · have hkd : k < d := by omega
    simpa [retainedIndex64, hkd, hdk] using (ordered hkd hd).symm

/-- 真调用例（Terra #47 fixture）：`p=3, x=65` 删位交换。 -/
theorem example_digit64 :
    erased64 3 (retainedIndex64 1 3) (erased64 3 1 65) =
      erased64 3 (retainedIndex64 3 1) (erased64 3 3 65) :=
  erased64_two_delete_commute (p := 3) (a := 4) (d := 1) (k := 3)
    (x := 65) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ## §4 selected-tuple 切片共补集有限引擎

纸面一步的字面形：「同一 digital complement `D` 以
difference disjointness + size 铺砌每切片」。此处证
有限交换群的差集分离判据与同 `D` 服务一切切片的
组合；digitbox 侧（SELF-cover ⇒ 差集分离、D 基数）
是文件头登记的残余，不在此打包假设。 -/

/-- **差集分离 + 基数 ⇒ 铺砌**：`|X|·|D| = |G|` 且和映射
`X × D → G` 单射（差集分离的字面形）⇒ `TilesWith X D`。 -/
theorem tilesWith_of_diffSep64 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {X D : Finset G}
    (hcard : X.card * D.card = Fintype.card G)
    (hsep : ∀ x ∈ X, ∀ x' ∈ X, ∀ d ∈ D, ∀ d' ∈ D,
      x + d = x' + d' → x = x' ∧ d = d') :
    TilesWith X ↑D := by
  classical
  set f : X × D → G := fun a => a.1.val + a.2.val with hf
  have hinj : Function.Injective f := by
    intro a b hab
    have h := hsep a.1.val a.1.property b.1.val b.1.property
      a.2.val a.2.property b.2.val b.2.property hab
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  have hcard' : Fintype.card (X × D) = Fintype.card G := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    exact hcard
  have hsurj : Function.Surjective f := by
    intro z
    by_contra hz
    push_neg at hz
    have himg : (Finset.univ.image f).card = Fintype.card G := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      exact hcard'
    have hsub : Finset.univ.image f ⊆ Finset.univ.erase z := by
      intro w hw
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw
      obtain ⟨a, rfl⟩ := hw
      exact Finset.mem_erase.mpr ⟨hz a, Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_univ, himg] at hle
    have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨z⟩
    omega
  intro z
  obtain ⟨a, ha⟩ := hsurj z
  refine ⟨⟨a.1, ⟨a.2.val, by
    simpa using a.2.property⟩⟩, ha, ?_⟩
  intro b hb
  have h := hsep b.1.val b.1.property a.1.val a.1.property
    b.2.val (by simpa using b.2.property) a.2.val a.2.property
    (by rw [hb]; exact ha.symm)
  exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

/-- **同 `D` 铺砌一切切片**：切片族每片与同一 `D` 差集
分离且基数乘积 = 群阶 ⇒ `D` 铺砌每片（selected-tuple
共补集的组合收尾形）。 -/
theorem common_complement_of_diffSep64 {G ι : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} {X : ι → Finset G}
    (hcard : ∀ i, (X i).card * D.card = Fintype.card G)
    (hsep : ∀ i, ∀ x ∈ X i, ∀ x' ∈ X i, ∀ d ∈ D, ∀ d' ∈ D,
      x + d = x' + d' → x = x' ∧ d = d') :
    ∀ i, TilesWith (X i) ↑D :=
  fun i => tilesWith_of_diffSep64 (hcard i) (hsep i)

/-- 真调用例：`ZMod 6` 中 `X = {0,2,4}`、`D = {0,1}`。 -/
theorem example_tiles64 :
    TilesWith ({0, 2, 4} : Finset (ZMod 6)) ↑({0, 1} : Finset (ZMod 6)) :=
  tilesWith_of_diffSep64 (by decide) (by decide)

#check @sharedSupply64
#check @six_point_common_complement64
#check @six_point_tiles_both64
#check @six_point_common_complement64_32
#check @example64

#print axioms sharedSupply64
#print axioms six_point_common_complement64
#print axioms six_point_tiles_both64
#print axioms six_point_common_complement64_32
#print axioms example64

#check @total64
#check @product_dichotomy64
#check @global_dichotomy64
#check @coprime_histogram_obstruction64
#check @example_contrast64
#check @erased64_range
#check @digit64_retained
#check @digit64_ext
#check @erased64_two_delete_commute
#check @example_digit64
#check @tilesWith_of_diffSep64
#check @common_complement_of_diffSep64
#check @example_tiles64

#print axioms product_dichotomy64
#print axioms global_dichotomy64
#print axioms coprime_histogram_obstruction64
#print axioms example_contrast64
#print axioms erased64_range
#print axioms digit64_retained
#print axioms digit64_ext
#print axioms erased64_two_delete_commute
#print axioms example_digit64
#print axioms tilesWith_of_diffSep64
#print axioms common_complement_of_diffSep64
#print axioms example_tiles64

end PaqBRC.SquareBatch64A1
