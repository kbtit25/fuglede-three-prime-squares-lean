module

public import PaqBRC.SquareBatch78B2

@[expose] public section

/-!
# 三平方 batch79 线 B3：full `L=q` 实际 Y shear 打包

纸稿 `coordination/papers/batch79-root-hpq-final-packing.md` §5
（及 §3 `L=q` 图）。`E=p<F=q`、`D=r` 任意序含 2、无 `p<r`；
`z` 值域纠正为 `ZMod r`（此处 ℕ 数字 `<r`）。`phi` 仅两选：
`e` 变则 `phi=t`，否则 `phi=0`。四种非零差情形
`(b,h)=(≠0,≠0),(≠0,0),(0,≠0),(0,0)` 全精确。

接口：主定理 `tilesG_of_hPQ_full_Lq79` 取 hPQ 原假设
（`Peeled221Hyps + PairType01 + PQ 平面结构`，77B2/78C2
逐字）+ `p<q` + full/`L=q` 的实际结构输出显式拼写
（`∃ e z`，`e:ℕ→ℕ` 图、`z:ℕ→ℕ→ℕ` 立方 R 顶、每
`(f,d)` 立方非空、图覆盖 `X`）——即 B1 §3 饱和后应
供给的形状，不新造 supply Prop、不加其他假设。立方
card `=p`、R 顶常数由 78B2 `pq_cube_full_image78` 真
消费，`topP` 单射由原平面结构。结论 `TilesG X ∧
TilesG Y` 供 C2 消费。中间定理
`tilesG_YX_of_graph79` 为纯结构形（谱对 + 图立方数据）。

方法：补集 `C_phi={(p*t, f+q*phi, d)}` 原平方坐标；
碰撞 `y+c=y'+c'` ⇒ `X` Fourier 在 `c'-c≠0` 为零；
四情形用相对提取的加权槽形（`weighted_slot79`，
`HeightSeparation.equal_top_digit_coefficients` 的
`D=1` 形 + 权 `ζ^{-b}`）与素数根和计数
（`prime_dvd_card_of_root_sum79`）逐一排除；基数
`|Y|·|C_phi|=p²q²r²` 填充。`X` 侧补集
`{(a, q*j, r*k)}` 直接碰撞。无 sorry/自定义公理。
边写边编（Modal）。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch79B3

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 通用工具：加权槽提取 / 素数根和计数 / 碰撞铺砌 -/

/-- **加权槽提取**（相对 `s²` 提取的槽形）：`s` 素、
系数在 `ℚ(ζ_H)`（`gcd(s,H)=1`）、`∑ c_i ζ_{s²}^{E_i}=0`
⇒ 对每 `a<s` 与权 `g`（`∑_{b<s} g b=0`），
`∑_{E_i≡a (s)} c_i g(⌊E_i/s⌋ mod s)=0`。经
`equal_top_digit_coefficients`（`D=1`）：固定低位 `a`
的各顶位槽系数和全等，加权求和即零。 -/
theorem weighted_slot79 {s H : ℕ} [NeZero s] [NeZero H] (hs : s.Prime)
    (hcop : Nat.Coprime s H)
    {I : Type*} [Fintype I]
    {c : I → IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ)}
    {E : I → ℕ}
    (hz : ∑ i, (c i : ℂ) *
      (ZMod.stdAddChar (1 : ZMod (s ^ 2))) ^ (E i) = 0)
    {a : ℕ} (ha : a < s) {g : ℕ → ℂ}
    (hg : ∑ b ∈ range s, g b = 0) :
    ∑ i, (if E i % s = a then (c i : ℂ) * g ((E i / s) % s)
      else 0) = 0 := by
  classical
  set ω : ℂ := ZMod.stdAddChar (1 : ZMod (s ^ 2)) with hωdef
  have hspos : 0 < s := hs.pos
  have hωpow : ω ^ (s ^ 2) = 1 :=
    (PaqBRC.CoarseChar.prim (s ^ 2)).pow_eq_one
  have hpowmod : ∀ n : ℕ, ω ^ (n % (s ^ 2)) = ω ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n (s ^ 2)]
    rw [pow_add, pow_mul, hωpow, one_pow, one_mul]
  set h : I → Fin (s ^ (1 + 1)) := fun i =>
    ⟨E i % (s ^ 2), by
      have := Nat.mod_lt (E i) (pow_pos hspos 2)
      simpa using this⟩ with hhdef
  have hz' : ∑ i, (c i : ℂ) * ω ^ (h i).val = 0 := by
    rw [← hz]
    exact sum_congr rfl fun i _ => by rw [hhdef]; simp [hpowmod]
  have heq := PaqBRC.HeightSeparation.equal_top_digit_coefficients
    s 1 H hs hcop ω (ZMod.stdAddChar (1 : ZMod H))
    (by simpa using PaqBRC.CoarseChar.prim (s ^ 2))
    (PaqBRC.CoarseChar.prim H) h c hz'
  -- 槽和 S b（b<s）全等
  set S : ℕ → ℂ := fun b =>
    ∑ i, (if (h i).val = a + s ^ 1 * b then (c i : ℂ) else 0)
    with hSdef
  have hSeq : ∀ b < s, S b = S 0 := by
    intro b hb
    have hv := congrArg
      (IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ)).val
      (heq a b 0 (by simpa using ha) hb hspos)
    simp only [map_sum, apply_ite, map_zero] at hv
    simpa [hSdef] using hv
  -- 左边 = ∑_b g b * S b
  have hdecomp : ∀ i : I, E i % s = a →
      (h i).val = a + s ^ 1 * ((E i / s) % s) := by
    intro i hi
    have h1 : (E i % (s ^ 2)) % s = a := by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self s (by norm_num : 2 ≠ 0))]
      exact hi
    have h2 : (E i % (s ^ 2)) / s = (E i / s) % s := by
      rw [pow_two, Nat.mod_mul_right_div_self _ _ _]
    have h3 := Nat.mod_add_div (E i % (s ^ 2)) s
    rw [h1, h2] at h3
    simp only [hhdef]
    rw [pow_one]
    omega
  have hdecomp' : ∀ i : I, ∀ b < s,
      (h i).val = a + s ^ 1 * b →
      E i % s = a ∧ (E i / s) % s = b := by
    intro i b hb hi
    have hval : E i % (s ^ 2) = a + s * b := by
      simpa [hhdef] using hi
    constructor
    · have := congrArg (· % s) hval
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self s (by norm_num : 2 ≠ 0)),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha] at this
      exact this
    · have h2 : (E i % (s ^ 2)) / s = (E i / s) % s := by
        rw [pow_two, Nat.mod_mul_right_div_self _ _ _]
      rw [hval, Nat.add_mul_div_left _ _ hspos,
        Nat.div_eq_of_lt ha, zero_add] at h2
      exact h2.symm
  have hleft : (∑ i, (if E i % s = a then
        (c i : ℂ) * g ((E i / s) % s) else 0)) =
      ∑ b ∈ range s, g b * S b := by
    rw [hSdef]
    simp only [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases hi : E i % s = a
    · rw [if_pos hi]
      rw [sum_eq_single ((E i / s) % s)]
      · rw [if_pos (hdecomp i hi)]; ring
      · intro b hb hbne
        rw [if_neg (fun hcon =>
          hbne (hdecomp' i b (mem_range.mp hb) hcon).2.symm)]
        simp
      · intro hmem
        exact absurd (mem_range.mpr (Nat.mod_lt _ hspos)) hmem
    · rw [if_neg hi]
      symm
      apply sum_eq_zero
      intro b hb
      rw [if_neg (fun hcon =>
        hi (hdecomp' i b (mem_range.mp hb) hcon).1)]
      simp
  rw [hleft]
  have : (∑ b ∈ range s, g b * S b) =
      (∑ b ∈ range s, g b) * S 0 := by
    rw [Finset.sum_mul]
    exact sum_congr rfl fun b hb => by
      rw [hSeq b (mem_range.mp hb)]
  rw [this, hg, zero_mul]

/-- **素数根和计数**：`s` 素、`∑_i ζ_s^{g i}=0` ⇒
`s ∣ |I|`（系数全等 + 计数；含重根、无需相异）。 -/
theorem prime_dvd_card_of_root_sum79 {s : ℕ} [NeZero s] (hs : s.Prime)
    {I : Type*} [Fintype I] {g : I → ℕ}
    (hz : ∑ i, (ZMod.stdAddChar (1 : ZMod s)) ^ (g i) = 0) :
    s ∣ Fintype.card I := by
  classical
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod s) with hζdef
  have hspos : 0 < s := hs.pos
  have hζpow : ζ ^ s = 1 := (PaqBRC.CoarseChar.prim s).pow_eq_one
  have hpowmod : ∀ n : ℕ, ζ ^ (n % s) = ζ ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n s]
    rw [pow_add, pow_mul, hζpow, one_pow, one_mul]
  set C : ℕ → ℂ := fun j =>
    ((Finset.univ.filter fun i => g i % s = j).card : ℂ) with hCdef
  have hz' : ∑ j ∈ range s, (ζ ^ 1) ^ j * C j = 0 := by
    have hgroup : (∑ j ∈ range s, (ζ ^ 1) ^ j * C j) =
        ∑ i, ζ ^ (g i) := by
      rw [← sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset I)) (t := range s)
        (g := fun i => g i % s) (f := fun i => ζ ^ (g i))
        (fun i _ => mem_range.mpr (Nat.mod_lt _ hspos))]
      apply sum_congr rfl
      intro j _
      rw [hCdef]
      simp only [pow_one]
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      apply sum_congr rfl
      intro i hi
      rw [mem_filter] at hi
      rw [← hpowmod (g i), hi.2]
    rw [hgroup]; exact hz
  have hCeq : ∀ j < s, C j = C 0 := by
    intro j hj
    exact coeff_eq_of_prime_sum hs (Nat.coprime_one_right s) C
      (fun i _ => by
        rw [hCdef]; exact natCast_mem_adjoin _)
      1 (fun hd => by
        have h1 := Nat.le_of_dvd (by norm_num) hd
        have h2 := hs.two_le; omega)
      hz' hj hspos
  have hcard : Fintype.card I =
      s * (Finset.univ.filter fun i => g i % s = 0).card := by
    rw [Fintype.card,
      Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset I)) (t := range s)
        (f := fun i => g i % s)
        (fun i _ => mem_range.mpr (Nat.mod_lt _ hspos))]
    have hconst : ∀ j ∈ range s,
        (Finset.univ.filter fun i => g i % s = j).card =
          (Finset.univ.filter fun i => g i % s = 0).card := by
      intro j hj
      have hjeq := hCeq j (mem_range.mp hj)
      rw [hCdef] at hjeq
      simp only at hjeq
      exact_mod_cast hjeq
    rw [sum_congr rfl hconst, Finset.sum_const, card_range,
      smul_eq_mul]
  exact ⟨_, hcard⟩

/-- **碰撞 + 基数填充 ⇒ 铺砌**（精确 collision-to-tiling）。 -/
theorem tilesWith_of_collision79 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {Y C : Finset G}
    (hcard : Y.card * C.card = Fintype.card G)
    (hcol : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ c ∈ C, ∀ c' ∈ C,
      y + c = y' + c' → y = y' ∧ c = c') :
    SquareMissing.TilesWith Y (↑C : Set G) := by
  classical
  set f : Y × C → G := fun a => a.1.val + a.2.val with hfdef
  have hinj : Function.Injective f := by
    intro a a' haa
    obtain ⟨y, c⟩ := a; obtain ⟨y', c'⟩ := a'
    have h := hcol y.val y.property y'.val y'.property
      c.val c.property c'.val c'.property haa
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  have hcard' : Fintype.card (Y × C) = Fintype.card G := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    exact hcard
  have hsurj : Function.Surjective f := by
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, hcard'⟩
    exact hbij.2
  intro z
  obtain ⟨⟨y, c⟩, hz⟩ := hsurj z
  refine ⟨(y, ⟨c.val, by
    rw [Finset.mem_coe]; exact c.property⟩), by exact hz, ?_⟩
  intro a ha
  obtain ⟨y', c'⟩ := a
  have hc' : c'.val ∈ C := by
    have := c'.property; rwa [Finset.mem_coe] at this
  have h := hcol y'.val y'.property y.val y.property
    c'.val hc' c.val c.property (by rw [ha]; exact hz.symm)
  exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

/-- Gram = 差的 Fourier 和（原坐标）。 -/
theorem gram_eq_fourier79 {X : Finset (Sq p q r)}
    (y y' : Sq p q r) :
    Selector.gram productChar X y' y =
      ∑ x ∈ X, productChar x (y - y') := by
  have key : ∀ {n : ℕ} [NeZero n] (u v w : ZMod n),
      star (ZMod.stdAddChar (u * v)) * ZMod.stdAddChar (u * w) =
        ZMod.stdAddChar (u * (w - v)) := by
    intro n _ u v w
    rw [star_stdAddChar_mul]
    congr 1
    rw [mul_sub]
  unfold Selector.gram productChar
  apply sum_congr rfl
  intro x _
  show star (ZMod.stdAddChar (x.1 * y'.1) *
        ZMod.stdAddChar (x.2.1 * y'.2.1) *
        ZMod.stdAddChar (x.2.2 * y'.2.2)) *
      (ZMod.stdAddChar (x.1 * y.1) *
        ZMod.stdAddChar (x.2.1 * y.2.1) *
        ZMod.stdAddChar (x.2.2 * y.2.2)) =
    ZMod.stdAddChar (x.1 * (y.1 - y'.1)) *
      ZMod.stdAddChar (x.2.1 * (y.2.1 - y'.2.1)) *
      ZMod.stdAddChar (x.2.2 * (y.2.2 - y'.2.2))
  calc star (ZMod.stdAddChar (x.1 * y'.1) *
          ZMod.stdAddChar (x.2.1 * y'.2.1) *
          ZMod.stdAddChar (x.2.2 * y'.2.2)) *
        (ZMod.stdAddChar (x.1 * y.1) *
          ZMod.stdAddChar (x.2.1 * y.2.1) *
          ZMod.stdAddChar (x.2.2 * y.2.2))
      = (star (ZMod.stdAddChar (x.1 * y'.1)) *
          ZMod.stdAddChar (x.1 * y.1)) *
        (star (ZMod.stdAddChar (x.2.1 * y'.2.1)) *
          ZMod.stdAddChar (x.2.1 * y.2.1)) *
        (star (ZMod.stdAddChar (x.2.2 * y'.2.2)) *
          ZMod.stdAddChar (x.2.2 * y.2.2)) := by
        simp only [star_mul]; ring
    _ = ZMod.stdAddChar (x.1 * (y.1 - y'.1)) *
          ZMod.stdAddChar (x.2.1 * (y.2.1 - y'.2.1)) *
          ZMod.stdAddChar (x.2.2 * (y.2.2 - y'.2.2)) := by
        rw [key, key, key]

/-! ## §2 shear 点数字 / Fourier 项公式 / 系数全等矛盾 -/

/-- shear 补集点（原平方坐标）：`(p*t, f+q*φ, d)`。 -/
def shearPt79 (φ t f d : ℕ) : Sq p q r :=
  (((p * t : ℕ) : ZMod (p ^ 2)),
    ((f + q * φ : ℕ) : ZMod (q ^ 2)),
    ((d : ℕ) : ZMod (r ^ 2)))

theorem val_cast_lt79 {n m : ℕ} (h : m < n ^ 2) :
    (((m : ℕ) : ZMod (n ^ 2))).val = m :=
  ZMod.val_natCast_of_lt h

theorem shearPt_digits79 {φ t f d : ℕ} (ht : t < p)
    (hf : f < q) (hφ : φ < q) (hd : d < r) :
    lowP (shearPt79 (p := p) (q := q) (r := r) φ t f d) = 0 ∧
    topP (shearPt79 (p := p) (q := q) (r := r) φ t f d) = t ∧
    lowQ (shearPt79 (p := p) (q := q) (r := r) φ t f d) = f ∧
    topQ (shearPt79 (p := p) (q := q) (r := r) φ t f d) = φ ∧
    lowR (shearPt79 (p := p) (q := q) (r := r) φ t f d) = d ∧
    topR (shearPt79 (p := p) (q := q) (r := r) φ t f d) = 0 := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le t) ht
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le f) hf
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le d) hd
  have hvP : (((p * t : ℕ) : ZMod (p ^ 2))).val = p * t :=
    val_cast_lt79 (by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left ht hp)
  have hvQ : (((f + q * φ : ℕ) : ZMod (q ^ 2))).val =
      f + q * φ :=
    val_cast_lt79 (by
      rw [pow_two]
      nlinarith [Nat.mul_lt_mul_of_lt_of_le hφ hf.le hq])
  have hvR : (((d : ℕ) : ZMod (r ^ 2))).val = d :=
    val_cast_lt79 (by
      rw [pow_two]
      nlinarith)
  unfold shearPt79 lowP topP lowQ topQ lowR topR
  simp only [hvP, hvQ, hvR]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_mod_right p t
  · exact Nat.mul_div_cancel_left t hp
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]
  · rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hf,
      zero_add]
  · exact Nat.mod_eq_of_lt hd
  · exact Nat.div_eq_of_lt (by nlinarith)

/-- `(a+n-b)%n=0 ↔ a=b`（`a,b<n`）。 -/
theorem mod_sub_eq_zero_iff79 {a b n : ℕ} (ha : a < n)
    (hb : b < n) : (a + n - b) % n = 0 ↔ a = b := by
  by_cases h : b ≤ a
  · have h1 : a + n - b = n + (a - b) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : a + n - b < n := by omega
    have h2 : 0 < a + n - b := by omega
    rw [Nat.mod_eq_of_lt h1]
    omega

/-- **Fourier 项公式**：差 `δ` 数字形
`(p*S, B+q*K, H+r*KR)`、图 `lowP x=e(lowQ x)` 时
`productChar x δ` 的五因子分解（`z` 顶在 `ζ_r` 因子，
值域 `r`）。 -/
theorem fourier_term79 {e : ℕ → ℕ} {x : Sq p q r}
    (hxgraph : lowP x = e (lowQ x))
    {S B K H KR : ℕ} {δ : Sq p q r}
    (hδP : δ.1 = ((p * S : ℕ) : ZMod (p ^ 2)))
    (hδQ : δ.2.1 = ((B + q * K : ℕ) : ZMod (q ^ 2)))
    (hδR : δ.2.2 = ((H + r * KR : ℕ) : ZMod (r ^ 2))) :
    productChar x δ =
      (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e (lowQ x)) *
      (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^ (B * lowQ x) *
      (ZMod.stdAddChar (1 : ZMod q)) ^ (K * lowQ x + B * topQ x) *
      (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^ (H * lowR x) *
      (ZMod.stdAddChar (1 : ZMod r)) ^ (KR * lowR x + H * topR x) := by
  have hP : ZMod.stdAddChar (x.1 * δ.1) =
      (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e (lowQ x)) := by
    rw [hδP, mul_comm, stdAddChar_top_mul]
    congr 1
    rw [show x.1.val % p = lowP x from rfl, hxgraph]
  have hQ : ZMod.stdAddChar (x.2.1 * δ.2.1) =
      (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^ (B * lowQ x) *
      (ZMod.stdAddChar (1 : ZMod q)) ^
        (K * lowQ x + B * topQ x) := by
    rw [coordQ_eq_cast, hδQ, ← Nat.cast_mul,
      stdAddChar_natCast_pow]
    have hexp : (lowQ x + q * topQ x) * (B + q * K) =
        B * lowQ x + q * (K * lowQ x + B * topQ x) +
          q ^ 2 * (topQ x * K) := by ring
    rw [hexp, pow_add, pow_add,
      show (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^
          (q * (K * lowQ x + B * topQ x)) =
        (ZMod.stdAddChar (1 : ZMod q)) ^
          (K * lowQ x + B * topQ x) by
        rw [pow_mul, zeta_sq_pow],
      show (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^
          (q ^ 2 * (topQ x * K)) = 1 by
        rw [pow_mul,
          (PaqBRC.CoarseChar.prim (q ^ 2)).pow_eq_one, one_pow],
      mul_one]
  have hR : ZMod.stdAddChar (x.2.2 * δ.2.2) =
      (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^ (H * lowR x) *
      (ZMod.stdAddChar (1 : ZMod r)) ^
        (KR * lowR x + H * topR x) := by
    rw [coordR_eq_cast, hδR, ← Nat.cast_mul,
      stdAddChar_natCast_pow]
    have hexp : (lowR x + r * topR x) * (H + r * KR) =
        H * lowR x + r * (KR * lowR x + H * topR x) +
          r ^ 2 * (topR x * KR) := by ring
    rw [hexp, pow_add, pow_add,
      show (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^
          (r * (KR * lowR x + H * topR x)) =
        (ZMod.stdAddChar (1 : ZMod r)) ^
          (KR * lowR x + H * topR x) by
        rw [pow_mul, zeta_sq_pow],
      show (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^
          (r ^ 2 * (topR x * KR)) = 1 by
        rw [pow_mul,
          (PaqBRC.CoarseChar.prim (r ^ 2)).pow_eq_one, one_pow],
      mul_one]
  unfold productChar
  rw [hP, hQ, hR]
  ring

/-- **系数全等矛盾核**：`ζ_p^{S·e f}ζ_r^{u f}` 两点相等、
`S∈(0,p)`、`e f≠e f'`（皆 `<p`）、`p≠r` 素 ⇒ `False`
（升 `r` 次消 `ζ_r`，`p∤rS`）。 -/
theorem coeff_eq_contra79 (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) {S : ℕ} (hS0 : S ≠ 0) (hSp : S < p)
    {e u : ℕ → ℕ} {f f' : ℕ} (hef : e f < p) (hef' : e f' < p)
    (hne : e f ≠ e f')
    (heq : (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e f) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (u f) =
      (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e f') *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (u f')) : False := by
  have hpow := congrArg (· ^ r) heq
  have hζr : ∀ n : ℕ,
      ((ZMod.stdAddChar (1 : ZMod r)) ^ n) ^ r = 1 := by
    intro n
    rw [← pow_mul, mul_comm n r, pow_mul,
      (PaqBRC.CoarseChar.prim r).pow_eq_one, one_pow]
  simp only [mul_pow, hζr, mul_one] at hpow
  rw [← pow_mul, ← pow_mul] at hpow
  -- ζ_p^{r*(S*e f)} = ζ_p^{r*(S*e f')}，降指数 mod p
  have hmod : ∀ n : ℕ,
      (ZMod.stdAddChar (1 : ZMod p)) ^ n =
        (ZMod.stdAddChar (1 : ZMod p)) ^ (n % p) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul,
      (PaqBRC.CoarseChar.prim p).pow_eq_one, one_pow, one_mul]
  rw [hmod (S * e f * r), hmod (S * e f' * r)] at hpow
  have hinj := (PaqBRC.CoarseChar.prim p).pow_inj
    (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos) hpow
  have hcast : ((S * e f * r : ℕ) : ZMod p) =
      ((S * e f' * r : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hinj
  push_cast at hcast
  have hr0 : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp hdvd)
  have hS0' : (S : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hS0) hdvd
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  have hcancel : (e f : ZMod p) = (e f' : ZMod p) := by
    have h1 : (r : ZMod p) * S * e f = (r : ZMod p) * S * e f' := by
      linear_combination hcast
    exact mul_left_cancel₀ (mul_ne_zero hr0 hS0') h1
  have : e f % p = e f' % p :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcancel
  rw [Nat.mod_eq_of_lt hef, Nat.mod_eq_of_lt hef'] at this
  exact hne this

/-! ## §3 图立方纤维计数 -/

/-- 立方 = `(lowQ,lowR)` 纤维（图覆盖下）。 -/
theorem cube_eq_filter79 {X : Finset (Sq p q r)} {e : ℕ → ℕ}
    (hgraph : ∀ x ∈ X, lowP x = e (lowQ x)) (f d : ℕ) :
    cube X (e f) f d =
      X.filter (fun x => lowQ x = f ∧ lowR x = d) := by
  ext x
  simp only [cube, mem_filter]
  constructor
  · rintro ⟨hx, -, h2, h3⟩
    exact ⟨hx, h2, h3⟩
  · rintro ⟨hx, h2, h3⟩
    exact ⟨hx, by rw [hgraph x hx, h2], h2, h3⟩

/-- `lowQ=f` 纤维 card `=r*p`。 -/
theorem card_filter_lowQ79 {X : Finset (Sq p q r)} {e : ℕ → ℕ}
    (hr : 0 < r) (hgraph : ∀ x ∈ X, lowP x = e (lowQ x))
    (hcube : ∀ f < q, ∀ d < r, (cube X (e f) f d).card = p)
    {f : ℕ} (hf : f < q) :
    (X.filter (fun x => lowQ x = f)).card = r * p := by
  rw [Finset.card_eq_sum_card_fiberwise
    (s := X.filter (fun x => lowQ x = f)) (t := range r)
    (f := lowR)
    (fun x hx => mem_range.mpr (lowR_lt hr x))]
  rw [sum_congr rfl (g := fun _ => p) (fun d hd => ?_)]
  · rw [Finset.sum_const, card_range, smul_eq_mul]
  · have hdeq : (X.filter (fun x => lowQ x = f)).filter
        (fun x => lowR x = d) = cube X (e f) f d := by
      rw [cube_eq_filter79 hgraph]
      ext x
      simp [and_assoc]
    rw [hdeq, hcube f hf d (mem_range.mp hd)]

/-- `lowR=d` 纤维 card `=q*p`。 -/
theorem card_filter_lowR79 {X : Finset (Sq p q r)} {e : ℕ → ℕ}
    (hq : 0 < q) (hgraph : ∀ x ∈ X, lowP x = e (lowQ x))
    (hcube : ∀ f < q, ∀ d < r, (cube X (e f) f d).card = p)
    {d : ℕ} (hd : d < r) :
    (X.filter (fun x => lowR x = d)).card = q * p := by
  rw [Finset.card_eq_sum_card_fiberwise
    (s := X.filter (fun x => lowR x = d)) (t := range q)
    (f := lowQ)
    (fun x hx => mem_range.mpr (lowQ_lt hq x))]
  rw [sum_congr rfl (g := fun _ => p) (fun f hf => ?_)]
  · rw [Finset.sum_const, card_range, smul_eq_mul]
  · have hfeq : (X.filter (fun x => lowR x = d)).filter
        (fun x => lowQ x = f) = cube X (e f) f d := by
      rw [cube_eq_filter79 hgraph]
      ext x
      simp [and_comm, and_assoc, and_left_comm]
    rw [hfeq, hcube f (mem_range.mp hf) d hd]

/-- 只依赖 `lowQ` 的和按纤维分组。 -/
theorem sum_lowQ_fiber79 {X : Finset (Sq p q r)} {e : ℕ → ℕ}
    (hq : 0 < q) (hr : 0 < r)
    (hgraph : ∀ x ∈ X, lowP x = e (lowQ x))
    (hcube : ∀ f < q, ∀ d < r, (cube X (e f) f d).card = p)
    (F : ℕ → ℂ) :
    ∑ x ∈ X, F (lowQ x) = ∑ f ∈ range q, (r * p : ℕ) * F f := by
  rw [← sum_fiberwise_of_maps_to (s := X) (t := range q)
    (g := lowQ) (f := fun x => F (lowQ x))
    (fun x _ => mem_range.mpr (lowQ_lt hq x))]
  apply sum_congr rfl
  intro f hf
  have hconst : ∀ x ∈ X.filter (fun x => lowQ x = f),
      F (lowQ x) = F f := fun x hx => by
    rw [(mem_filter.mp hx).2]
  rw [sum_congr rfl hconst, Finset.sum_const,
    card_filter_lowQ79 hr hgraph hcube (mem_range.mp hf),
    nsmul_eq_mul]

/-- `lowR=0` 切片上只依赖 `lowQ` 的和按纤维分组。 -/
theorem sum_lowR0_lowQ_fiber79 {X : Finset (Sq p q r)}
    {e : ℕ → ℕ} (hq : 0 < q) (hr : 0 < r)
    (hgraph : ∀ x ∈ X, lowP x = e (lowQ x))
    (hcube : ∀ f < q, ∀ d < r, (cube X (e f) f d).card = p)
    (F : ℕ → ℂ) :
    ∑ x ∈ X.filter (fun x => lowR x = 0), F (lowQ x) =
      ∑ f ∈ range q, (p : ℕ) * F f := by
  rw [← sum_fiberwise_of_maps_to
    (s := X.filter (fun x => lowR x = 0)) (t := range q)
    (g := lowQ) (f := fun x => F (lowQ x))
    (fun x _ => mem_range.mpr (lowQ_lt hq x))]
  apply sum_congr rfl
  intro f hf
  have hfeq : (X.filter (fun x => lowR x = 0)).filter
      (fun x => lowQ x = f) = cube X (e f) f 0 := by
    rw [cube_eq_filter79 hgraph]
    ext x
    simp [and_comm, and_assoc, and_left_comm]
  have hconst : ∀ x ∈ (X.filter (fun x => lowR x = 0)).filter
      (fun x => lowQ x = f), F (lowQ x) = F f := fun x hx => by
    rw [(mem_filter.mp hx).2]
  rw [sum_congr rfl hconst, Finset.sum_const, hfeq,
    hcube f (mem_range.mp hf) 0 hr, nsmul_eq_mul]

/-! ## §4 full `L=q` shear Fourier 四情形（§5 本体） -/

/-- cast 差的平方模代表：`↑(a+n²-b)=↑a-↑b`。 -/
theorem cast_add_sq_sub79 {n a b : ℕ} (hb : b ≤ a + n ^ 2) :
    (((a + n ^ 2 - b : ℕ) : ZMod (n ^ 2))) =
      ((a : ℕ) : ZMod (n ^ 2)) - ((b : ℕ) : ZMod (n ^ 2)) := by
  rw [Nat.cast_sub hb, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- **shear 差 Fourier 非零**（纸稿 §5 四情形全精确）：
图立方结构 + `phi` 两选（`e` 变则 `phi=t`，否则
`phi=0`）下，任意相异 shear 点差 `δ=c'-c` 有
`∑_{x∈X} productChar x δ ≠ 0`。`r` 任意序含 2、
无 `p<r`；`z` 值域 `r`。 -/
theorem fourier_shear_ne79 {X : Finset (Sq p q r)}
    {e : ℕ → ℕ} {z : ℕ → ℕ → ℕ} {φ : ℕ → ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq_lt : p < q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he : ∀ f < q, e f < p)
    (hgraph : ∀ x ∈ X, lowP x = e (lowQ x))
    (hcube : ∀ f < q, ∀ d < r, (cube X (e f) f d).card = p)
    (hcube_topR : ∀ f < q, ∀ d < r,
      ∀ x ∈ cube X (e f) f d, topR x = z f d)
    (hφlt : ∀ t < p, φ t < q)
    (hφcases : ((∀ t < p, φ t = t) ∧
        ∃ f < q, ∃ f' < q, e f ≠ e f') ∨
      ((∀ t < p, φ t = 0) ∧
        ∀ f < q, ∀ f' < q, e f = e f'))
    {t f d t' f' d' : ℕ} (ht : t < p) (hf : f < q)
    (hd : d < r) (ht' : t' < p) (hf' : f' < q) (hd' : d' < r)
    (hdistinct : ¬ (t = t' ∧ f = f' ∧ d = d')) :
    ∑ x ∈ X, productChar x
      (shearPt79 (p := p) (q := q) (r := r) (φ t') t' f' d' -
        shearPt79 (p := p) (q := q) (r := r) (φ t) t f d) ≠ 0 := by
  classical
  intro hzsum
  have hppos : 0 < p := hp.pos
  have hqpos : 0 < q := hq.pos
  have hrpos : 0 < r := hr.pos
  -- phi 两选的推论
  have hφ_or : (∀ t < p, φ t = t) ∨ ∀ t < p, φ t = 0 := by
    rcases hφcases with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hevar_of_φid : (∀ t < p, φ t = t) →
      ∃ f < q, ∃ f' < q, e f ≠ e f' := by
    intro hid
    rcases hφcases with ⟨-, h⟩ | ⟨h0, -⟩
    · exact h
    · exfalso
      have h1 : (1 : ℕ) < p := hp.one_lt
      have h2 := h0 1 h1
      rw [hid 1 h1] at h2
      exact absurd h2 (by norm_num)
  have heconst_of_φ0 : (∀ t < p, φ t = 0) →
      ∀ f < q, ∀ f' < q, e f = e f' := by
    intro h0
    rcases hφcases with ⟨hid, -⟩ | ⟨-, h⟩
    · exfalso
      have h1 : (1 : ℕ) < p := hp.one_lt
      have h2 := hid 1 h1
      rw [h0 1 h1] at h2
      exact absurd h2 (by norm_num)
    · exact h
  -- 差的数字参数
  set δ : Sq p q r :=
    shearPt79 (p := p) (q := q) (r := r) (φ t') t' f' d' -
      shearPt79 (p := p) (q := q) (r := r) (φ t) t f d with hδdef
  set S : ℕ := (t' + p - t) % p with hSdef
  set B : ℕ := (f' + q - f) % q with hBdef
  set H : ℕ := (d' + r - d) % r with hHdef
  set K : ℕ := δ.2.1.val / q with hKdef
  set KR : ℕ := δ.2.2.val / r with hKRdef
  have hSlt : S < p := Nat.mod_lt _ hppos
  have hBlt : B < q := Nat.mod_lt _ hqpos
  have hHlt : H < r := Nat.mod_lt _ hrpos
  have hKlt : K < q := by
    rw [hKdef, Nat.div_lt_iff_lt_mul hqpos]
    have := ZMod.val_lt δ.2.1
    nlinarith
  have hS0iff : S = 0 ↔ t' = t := mod_sub_eq_zero_iff79 ht' ht
  have hB0iff : B = 0 ↔ f' = f := mod_sub_eq_zero_iff79 hf' hf
  have hH0iff : H = 0 ↔ d' = d := mod_sub_eq_zero_iff79 hd' hd
  -- δ 三坐标数字形
  have hδP : δ.1 = ((p * S : ℕ) : ZMod (p ^ 2)) := by
    show ((p * t' : ℕ) : ZMod (p ^ 2)) -
        ((p * t : ℕ) : ZMod (p ^ 2)) = _
    by_cases hle : t ≤ t'
    · have hSeq : S = t' - t := by
        rw [hSdef, show t' + p - t = p + (t' - t) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hSeq, Nat.mul_sub, Nat.cast_sub
        (Nat.mul_le_mul_left p hle)]
    · have hSeq : S = t' + p - t := by
        rw [hSdef, Nat.mod_eq_of_lt (by omega)]
      rw [hSeq, show p * (t' + p - t) = p * t' + p ^ 2 - p * t by
        rw [Nat.mul_sub, pow_two]; ring_nf]
      exact (cast_add_sq_sub79 (by
        have h1 : p * t < p ^ 2 := by
          rw [pow_two]
          exact Nat.mul_lt_mul_of_pos_left ht hppos
        omega)).symm
  have hδQval : δ.2.1.val % q = B := by
    have hrep : δ.2.1 =
        (((f' + q * φ t') + q ^ 2 - (f + q * φ t) : ℕ) :
          ZMod (q ^ 2)) := by
      show ((f' + q * φ t' : ℕ) : ZMod (q ^ 2)) -
          ((f + q * φ t : ℕ) : ZMod (q ^ 2)) = _
      exact (cast_add_sq_sub79 (by
        have h1 : f + q * φ t < q ^ 2 := by
          rw [pow_two]
          calc f + q * φ t < q + q * φ t := by omega
            _ = q * (φ t + 1) := by ring
            _ ≤ q * q := Nat.mul_le_mul_left q (hφlt t ht)
        omega)).symm
    rw [hrep, ZMod.val_natCast, Nat.mod_mod_of_dvd _
      (dvd_pow_self q (by norm_num : 2 ≠ 0))]
    have hmod : ((f' + q * φ t') + q ^ 2 - (f + q * φ t)) % q =
        (f' + q - f) % q := by
      have hle : f + q * φ t ≤ (f' + q * φ t') + q ^ 2 := by
        have h1 : f + q * φ t < q ^ 2 := by
          rw [pow_two]
          calc f + q * φ t < q + q * φ t := by omega
            _ = q * (φ t + 1) := by ring
            _ ≤ q * q := Nat.mul_le_mul_left q (hφlt t ht)
        omega
      apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
      rw [Nat.cast_sub hle, Nat.cast_sub (by omega)]
      push_cast
      simp [pow_two]
    rw [hmod, hBdef]
  have hδQ : δ.2.1 = ((B + q * K : ℕ) : ZMod (q ^ 2)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val δ.2.1]
    congr 1
    rw [hKdef, ← hδQval]
    exact (Nat.mod_add_div δ.2.1.val q).symm
  have hδRval : δ.2.2.val % r = H := by
    have hrep : δ.2.2 =
        ((d' + r ^ 2 - d : ℕ) : ZMod (r ^ 2)) := by
      show ((d' : ℕ) : ZMod (r ^ 2)) -
          ((d : ℕ) : ZMod (r ^ 2)) = _
      exact (cast_add_sq_sub79 (by
        have h1 : d < r ^ 2 := by
          rw [pow_two]; nlinarith
        omega)).symm
    rw [hrep, ZMod.val_natCast, Nat.mod_mod_of_dvd _
      (dvd_pow_self r (by norm_num : 2 ≠ 0))]
    have hmod : (d' + r ^ 2 - d) % r = (d' + r - d) % r := by
      have hle : d ≤ d' + r ^ 2 := by
        have h1 : d < r ^ 2 := by
          rw [pow_two]; nlinarith
        omega
      apply (ZMod.natCast_eq_natCast_iff _ _ r).mp
      rw [Nat.cast_sub hle, Nat.cast_sub (by omega)]
      push_cast
      simp [pow_two]
    rw [hmod, hHdef]
  have hδR : δ.2.2 = ((H + r * KR : ℕ) : ZMod (r ^ 2)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val δ.2.2]
    congr 1
    rw [hKRdef, ← hδRval]
    exact (Nat.mod_add_div δ.2.2.val r).symm
  -- B=0 时 K 的显式形
  have hK_of_B0 : B = 0 → K = (φ t' + q - φ t) % q := by
    intro hB0
    have hff : f' = f := hB0iff.mp hB0
    have hδQ' : δ.2.1 =
        ((q * ((φ t' + q - φ t) % q) : ℕ) : ZMod (q ^ 2)) := by
      show ((f' + q * φ t' : ℕ) : ZMod (q ^ 2)) -
          ((f + q * φ t : ℕ) : ZMod (q ^ 2)) = _
      rw [hff]
      have hcast : ∀ a : ℕ, ((f + q * a : ℕ) : ZMod (q ^ 2)) =
          (f : ZMod (q ^ 2)) + ((q * a : ℕ) : ZMod (q ^ 2)) := by
        intro a; push_cast; ring
      rw [hcast, hcast, add_sub_add_left_eq_sub]
      by_cases hle : φ t ≤ φ t'
      · have h1 : (φ t' + q - φ t) % q = φ t' - φ t := by
          rw [show φ t' + q - φ t = q + (φ t' - φ t) by omega,
            Nat.add_mod_left,
            Nat.mod_eq_of_lt (by
              have := hφlt t' ht'; omega)]
        rw [h1, Nat.mul_sub, Nat.cast_sub
          (Nat.mul_le_mul_left q hle)]
      · have h1 : (φ t' + q - φ t) % q = φ t' + q - φ t :=
          Nat.mod_eq_of_lt (by
            have h1 := hφlt t' ht'
            have h2 := hφlt t ht
            omega)
        rw [h1, show q * (φ t' + q - φ t) =
            q * φ t' + q ^ 2 - q * φ t by
          rw [Nat.mul_sub, pow_two]; ring_nf]
        exact (cast_add_sq_sub79 (by
          have h1 : q * φ t < q ^ 2 := by
            rw [pow_two]
            exact Nat.mul_lt_mul_of_pos_left (hφlt t ht) hqpos
          omega)).symm
    have hval : δ.2.1.val = q * ((φ t' + q - φ t) % q) := by
      rw [hδQ', ZMod.val_natCast_of_lt]
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.mod_lt _ hqpos) hqpos
    rw [hKdef, hval, Nat.mul_div_cancel_left _ hqpos]
  -- 项公式
  have hterm : ∀ x ∈ X, productChar x δ =
      (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e (lowQ x)) *
      (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^ (B * lowQ x) *
      (ZMod.stdAddChar (1 : ZMod q)) ^ (K * lowQ x + B * topQ x) *
      (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^ (H * lowR x) *
      (ZMod.stdAddChar (1 : ZMod r)) ^
        (KR * lowR x + H * topR x) :=
    fun x hx => fourier_term79 (hgraph x hx) hδP hδQ hδR
  -- 加权槽应用的通用形（权 ζ_s^b，a=0）
  have slot_apply : ∀ {s Hc : ℕ} [NeZero s] [NeZero Hc],
      s.Prime → Nat.Coprime s Hc →
      ∀ {I : Type} [Fintype I]
        {c : I → IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod Hc)} : Set ℂ)}
        {E : I → ℕ},
        (∑ i, (c i : ℂ) *
          (ZMod.stdAddChar (1 : ZMod (s ^ 2))) ^ (E i) = 0) →
        ∑ i, (if E i % s = 0 then (c i : ℂ) *
          (ZMod.stdAddChar (1 : ZMod s)) ^ ((E i / s) % s)
          else 0) = 0 := by
    intro s Hc _ _ hs hcop I _ c E hz
    exact weighted_slot79 hs hcop hz hs.pos
      (g := fun b => (ZMod.stdAddChar (1 : ZMod s)) ^ b)
      ((PaqBRC.CoarseChar.prim s).geom_sum_eq_zero hs.one_lt)
  -- 根幂降指数
  have hpowmod : ∀ {s : ℕ} [NeZero s] (n : ℕ),
      (ZMod.stdAddChar (1 : ZMod s)) ^ (n % s) =
        (ZMod.stdAddChar (1 : ZMod s)) ^ n := by
    intro s _ n
    conv_rhs => rw [← Nat.div_add_mod n s]
    rw [pow_add, pow_mul,
      (PaqBRC.CoarseChar.prim s).pow_eq_one, one_pow, one_mul]
  have hroot_ne : ∀ {s : ℕ} [NeZero s] (n : ℕ),
      (ZMod.stdAddChar (1 : ZMod s)) ^ n ≠ 0 :=
    fun n => pow_ne_zero n (stdAddChar_ne_zero 1)
  by_cases hB : B = 0
  · -- B=0：f'=f
    by_cases hH : H = 0
    · -- 情形 (iv) b=h=0，t'≠t
      have hff : f' = f := hB0iff.mp hB
      have hdd : d' = d := hH0iff.mp hH
      have htt : t' ≠ t := by
        intro h
        exact hdistinct ⟨h.symm, hff.symm, hdd.symm⟩
      have hKR0 : KR = 0 := by
        have : δ.2.2 = 0 := by
          show ((d' : ℕ) : ZMod (r ^ 2)) -
              ((d : ℕ) : ZMod (r ^ 2)) = 0
          rw [hdd, sub_self]
        rw [hKRdef, this]
        simp
      -- 总和按 lowQ 分组
      have hsumF : ∑ f0 ∈ range q,
          (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e f0) *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (K * f0) = 0 := by
        have h1 : ∑ x ∈ X,
            (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e (lowQ x)) *
              (ZMod.stdAddChar (1 : ZMod q)) ^ (K * lowQ x) = 0 := by
          rw [← hzsum]
          apply sum_congr rfl
          intro x hx
          rw [hterm x hx, hB, hH, hKR0]
          simp
        rw [sum_lowQ_fiber79 hqpos hrpos hgraph hcube
          (fun f0 => (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e f0) *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (K * f0))] at h1
        have h2 : ((r * p : ℕ) : ℂ) *
            ∑ f0 ∈ range q,
              (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e f0) *
                (ZMod.stdAddChar (1 : ZMod q)) ^ (K * f0) = 0 := by
          rw [Finset.mul_sum]
          exact h1
        exact (mul_eq_zero.mp h2).resolve_left (by
          exact_mod_cast Nat.mul_ne_zero hrpos.ne' hppos.ne')
      by_cases hK : K = 0
      · -- phi'=phi 且 t'≠t ⇒ phi=0 支，e 常数
        have hφeq : φ t' = φ t := by
          have := hK_of_B0 hB
          rw [hK] at this
          exact (mod_sub_eq_zero_iff79 (hφlt t' ht')
            (hφlt t ht)).mp this.symm
        have hφ0 : ∀ t0 < p, φ t0 = 0 := by
          rcases hφ_or with hid | h0
          · exfalso
            rw [hid t' ht', hid t ht] at hφeq
            exact htt hφeq
          · exact h0
        have heconst := heconst_of_φ0 hφ0
        rw [sum_congr rfl (g := fun _ =>
          (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e 0))
          (fun f0 hf0 => by
            rw [hK, heconst f0 (mem_range.mp hf0) 0 hqpos]
            simp)] at hsumF
        rw [Finset.sum_const, card_range, nsmul_eq_mul] at hsumF
        exact (mul_ne_zero (by exact_mod_cast hqpos.ne')
          (hroot_ne _)) hsumF
      · -- K≠0：系数全等 + e 变矛盾
        have hφne : φ t' ≠ φ t := by
          intro hφeq
          apply hK
          rw [hK_of_B0 hB, hφeq]
          simp [Nat.add_sub_cancel_left]
        have hid : ∀ t0 < p, φ t0 = t0 := by
          rcases hφ_or with hid | h0
          · exact hid
          · exfalso
            rw [h0 t' ht', h0 t ht] at hφne
            exact hφne rfl
        obtain ⟨f1, hf1, f2, hf2, hene⟩ := hevar_of_φid hid
        have hS0 : S ≠ 0 := by
          rw [Ne, hS0iff]
          exact htt
        have hCeq := coeff_eq_of_prime_sum hq
          ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq_lt.ne))
          (fun f0 => (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e f0))
          (fun i _ => zeta_pow_mem_adjoin (dvd_refl p) _)
          K (fun hdvd => by
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hK) hdvd
            omega)
          (by
            rw [← hsumF]
            apply sum_congr rfl
            intro f0 _
            rw [← pow_mul, mul_comm K f0]
            ring)
          hf1 hf2
        exact coeff_eq_contra79 hp hr hpr hS0 hSlt
          (he f1 hf1) (he f2 hf2) hene (u := fun _ => 0) (by
            simpa using hCeq)
    · -- 情形 (iii) b=0,h≠0：r 槽提取
      have hcop_r : Nat.Coprime r (p * q) :=
        Nat.Coprime.mul_right
          ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
          ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr))
      set cR : Sq p q r → IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (p * q))} : Set ℂ) :=
        fun x => ⟨(ZMod.stdAddChar (1 : ZMod p)) ^
            (S * e (lowQ x)) *
          (ZMod.stdAddChar (1 : ZMod q)) ^ (K * lowQ x),
          mul_mem (zeta_pow_mem_adjoin (dvd_mul_right p q) _)
            (zeta_pow_mem_adjoin (dvd_mul_left q p) _)⟩ with hcRdef
      set ER : Sq p q r → ℕ := fun x =>
        H * lowR x + r * (KR * lowR x + H * topR x)
        with hERdef
      have hzR : ∑ i : X, (cR i.val : ℂ) *
          (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^ (ER i.val) = 0 := by
        rw [Finset.sum_coe_sort X (fun x => (cR x : ℂ) *
          (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^ (ER x)), ← hzsum]
        apply sum_congr rfl
        intro x hx
        rw [hterm x hx, hB,
          show (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^ (ER x) =
            (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^ (H * lowR x) *
            (ZMod.stdAddChar (1 : ZMod r)) ^
              (KR * lowR x + H * topR x) by
            simp only [hERdef]
            rw [pow_add,
              show (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^
                  (r * (KR * lowR x + H * topR x)) =
                (ZMod.stdAddChar (1 : ZMod r)) ^
                  (KR * lowR x + H * topR x) by
                rw [pow_mul, zeta_sq_pow]]]
        simp only [hcRdef, zero_mul, pow_zero, mul_one, add_zero]
        ring
      have hslot := slot_apply hr hcop_r hzR
      -- 转 lowR=0 切片方程
      have hslice : ∑ x ∈ X.filter (fun x => lowR x = 0),
          (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e (lowQ x)) *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (K * lowQ x) *
            (ZMod.stdAddChar (1 : ZMod r)) ^
              (H * z (lowQ x) 0) = 0 := by
        rw [Finset.sum_coe_sort X (fun x =>
          if ER x % r = 0 then (cR x : ℂ) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ ((ER x / r) % r)
          else 0)] at hslot
        rw [← hslot, Finset.sum_filter]
        apply sum_congr rfl
        intro x hx
        have hERmod : ER x % r = (H * lowR x) % r := by
          simp [hERdef, Nat.add_mul_mod_self_left]
        by_cases hdx : lowR x = 0
        · rw [if_pos hdx, if_pos (by rw [hERmod, hdx]; simp)]
          have htopR : topR x = z (lowQ x) 0 := by
            apply hcube_topR (lowQ x) (lowQ_lt hqpos x) 0 hrpos
            simp only [cube, mem_filter]
            exact ⟨hx, hgraph x hx, trivial, hdx⟩
          have hdiv : (ER x / r) % r =
              (H * z (lowQ x) 0) % r := by
            have h1 : ER x / r =
                H * lowR x / r + (KR * lowR x + H * topR x) := by
              simp only [hERdef]
              exact Nat.add_mul_div_left _ _ hrpos
            rw [h1, hdx, htopR]
            simp
          rw [hdiv, hpowmod]
        · rw [if_neg hdx, if_neg]
          intro hcon
          rw [hERmod] at hcon
          have hdvd : r ∣ H * lowR x :=
            Nat.dvd_of_mod_eq_zero hcon
          rcases (Nat.Prime.dvd_mul hr).mp hdvd with h1 | h1
          · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hH) h1
            omega
          · have hlt := lowR_lt hrpos x
            have : lowR x = 0 := by
              by_contra hne
              have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h1
              omega
            exact hdx this
      -- 按 lowQ 分组
      have hsumF : ∑ f0 ∈ range q,
          (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e f0) *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (K * f0) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (H * z f0 0) = 0 := by
        rw [sum_lowR0_lowQ_fiber79 hqpos hrpos hgraph hcube
          (fun f0 => (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e f0) *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (K * f0) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (H * z f0 0))]
          at hslice
        have h2 : ((p : ℕ) : ℂ) * ∑ f0 ∈ range q,
            (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e f0) *
              (ZMod.stdAddChar (1 : ZMod q)) ^ (K * f0) *
              (ZMod.stdAddChar (1 : ZMod r)) ^
                (H * z f0 0) = 0 := by
          rw [Finset.mul_sum]
          exact hslice
        exact (mul_eq_zero.mp h2).resolve_left (by
          exact_mod_cast hppos.ne')
      by_cases hK : K = 0
      · -- ζ_p^{S e f} 常数 ⇒ r∣q 矛盾
        have hconst : ∀ f0 < q,
            (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e f0) =
              (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e 0) := by
          intro f0 hf0
          rcases hφ_or with hid | h0
          · -- phi=t 支：K=0 ⇒ t'=t ⇒ S=0
            have hφeq : φ t' = φ t := by
              have h1 := hK_of_B0 hB
              rw [hK] at h1
              exact (mod_sub_eq_zero_iff79 (hφlt t' ht')
                (hφlt t ht)).mp h1.symm
            rw [hid t' ht', hid t ht] at hφeq
            have hS0 : S = 0 := hS0iff.mpr hφeq
            rw [hS0]
            simp
          · have heconst := heconst_of_φ0 h0
            rw [heconst f0 hf0 0 hqpos]
        rw [sum_congr rfl (g := fun f0 =>
          (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e 0) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (H * z f0 0))
          (fun f0 hf0 => by
            rw [hK, hconst f0 (mem_range.mp hf0)]
            simp)] at hsumF
        rw [← Finset.mul_sum] at hsumF
        have hrootsum : ∑ f0 ∈ range q,
            (ZMod.stdAddChar (1 : ZMod r)) ^ (H * z f0 0) = 0 :=
          (mul_eq_zero.mp hsumF).resolve_left (hroot_ne _)
        have hdvd : r ∣ q := by
          have h1 := prime_dvd_card_of_root_sum79 hr
            (I := Fin q) (g := fun f0 => H * z f0.val 0)
            (by rw [Fin.sum_univ_eq_sum_range
              (fun n => (ZMod.stdAddChar (1 : ZMod r)) ^
                (H * z n 0)) q]; exact hrootsum)
          simpa using h1
        exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hdvd).symm
      · -- K≠0：q 系数全等 + e 变矛盾
        have hφne : φ t' ≠ φ t := by
          intro hφeq
          apply hK
          rw [hK_of_B0 hB, hφeq]
          simp [Nat.add_sub_cancel_left]
        have hid : ∀ t0 < p, φ t0 = t0 := by
          rcases hφ_or with hid | h0
          · exact hid
          · exfalso
            rw [h0 t' ht', h0 t ht] at hφne
            exact hφne rfl
        obtain ⟨f1, hf1, f2, hf2, hene⟩ := hevar_of_φid hid
        have htt : t' ≠ t := by
          intro h
          apply hφne
          rw [hid t' ht', hid t ht, h]
        have hS0 : S ≠ 0 := by
          rw [Ne, hS0iff]
          exact htt
        have hCeq := coeff_eq_of_prime_sum hq
          (Nat.Coprime.mul_right
            ((Nat.coprime_primes hq hp).mpr
              (Ne.symm hpq_lt.ne))
            ((Nat.coprime_primes hq hr).mpr hqr))
          (fun f0 => (ZMod.stdAddChar (1 : ZMod p)) ^
              (S * e f0) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (H * z f0 0))
          (fun i _ => mul_mem
            (zeta_pow_mem_adjoin (dvd_mul_right p r) _)
            (zeta_pow_mem_adjoin (dvd_mul_left r p) _))
          K (fun hdvd => by
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hK) hdvd
            omega)
          (by
            rw [← hsumF]
            apply sum_congr rfl
            intro f0 _
            rw [← pow_mul, mul_comm K f0]
            ring)
          hf1 hf2
        exact coeff_eq_contra79 hp hr hpr hS0 hSlt
          (he f1 hf1) (he f2 hf2) hene
          (u := fun f0 => H * z f0 0) hCeq
  · -- B≠0：q 槽提取到 lowQ=0 切片
    have hcop_q : Nat.Coprime q (p * r ^ 2) :=
      Nat.Coprime.mul_right
        ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq_lt.ne))
        (((Nat.coprime_primes hq hr).mpr hqr).pow_right 2)
    set cQ : Sq p q r → IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (p * r ^ 2))} : Set ℂ) :=
      fun x => ⟨(ZMod.stdAddChar (1 : ZMod p)) ^
            (S * e (lowQ x)) *
          (ZMod.stdAddChar (1 : ZMod r)) ^
            (KR * lowR x + H * topR x) *
          (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^ (H * lowR x),
        mul_mem (mul_mem
          (zeta_pow_mem_adjoin (dvd_mul_right p (r ^ 2)) _)
          (zeta_pow_mem_adjoin
            (Dvd.dvd.mul_left (dvd_pow_self r
              (by norm_num : 2 ≠ 0)) p) _))
          (zeta_pow_mem_adjoin (dvd_mul_left (r ^ 2) p) _)⟩
      with hcQdef
    set EQ : Sq p q r → ℕ := fun x =>
      B * lowQ x + q * (K * lowQ x + B * topQ x)
      with hEQdef
    have hzQ : ∑ i : X, (cQ i.val : ℂ) *
        (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^ (EQ i.val) = 0 := by
      rw [Finset.sum_coe_sort X (fun x => (cQ x : ℂ) *
        (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^ (EQ x)), ← hzsum]
      apply sum_congr rfl
      intro x hx
      rw [hterm x hx,
        show (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^ (EQ x) =
          (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^ (B * lowQ x) *
          (ZMod.stdAddChar (1 : ZMod q)) ^
            (K * lowQ x + B * topQ x) by
          simp only [hEQdef]
          rw [pow_add,
            show (ZMod.stdAddChar (1 : ZMod (q ^ 2))) ^
                (q * (K * lowQ x + B * topQ x)) =
              (ZMod.stdAddChar (1 : ZMod q)) ^
                (K * lowQ x + B * topQ x) by
              rw [pow_mul, zeta_sq_pow]]]
      simp only [hcQdef]
      ring
    have hslot := slot_apply hq hcop_q hzQ
    have hslice : ∑ x ∈ X.filter (fun x => lowQ x = 0),
        ((ZMod.stdAddChar (1 : ZMod p)) ^ (S * e 0) *
          (ZMod.stdAddChar (1 : ZMod r)) ^
            (KR * lowR x + H * topR x) *
          (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^ (H * lowR x)) *
          (ZMod.stdAddChar (1 : ZMod q)) ^ (B * topQ x) = 0 := by
      rw [Finset.sum_coe_sort X (fun x =>
        if EQ x % q = 0 then (cQ x : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q)) ^ ((EQ x / q) % q)
        else 0)] at hslot
      rw [← hslot, Finset.sum_filter]
      apply sum_congr rfl
      intro x hx
      have hEQmod : EQ x % q = (B * lowQ x) % q := by
        simp [hEQdef, Nat.add_mul_mod_self_left]
      by_cases hfx : lowQ x = 0
      · rw [if_pos hfx, if_pos (by rw [hEQmod, hfx]; simp)]
        have hdiv : (EQ x / q) % q = (B * topQ x) % q := by
          have h1 : EQ x / q =
              B * lowQ x / q + (K * lowQ x + B * topQ x) := by
            simp only [hEQdef]
            exact Nat.add_mul_div_left _ _ hqpos
          rw [h1, hfx]
          simp
        rw [hdiv, hpowmod]
        simp [hcQdef, hfx]
      · rw [if_neg hfx, if_neg]
        intro hcon
        rw [hEQmod] at hcon
        have hdvd : q ∣ B * lowQ x := Nat.dvd_of_mod_eq_zero hcon
        rcases (Nat.Prime.dvd_mul hq).mp hdvd with h1 | h1
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hB) h1
          omega
        · have hlt := lowQ_lt hqpos x
          have : lowQ x = 0 := by
            by_contra hne
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h1
            omega
          exact hfx this
    by_cases hH : H = 0
    · -- 情形 (ii) b≠0,h=0：q∣r*p 矛盾
      have hdd : d' = d := hH0iff.mp hH
      have hKR0 : KR = 0 := by
        have h0 : δ.2.2 = 0 := by
          show ((d' : ℕ) : ZMod (r ^ 2)) -
              ((d : ℕ) : ZMod (r ^ 2)) = 0
          rw [hdd, sub_self]
        rw [hKRdef, h0]
        simp
      rw [sum_congr rfl (g := fun x =>
        (ZMod.stdAddChar (1 : ZMod p)) ^ (S * e 0) *
          (ZMod.stdAddChar (1 : ZMod q)) ^ (B * topQ x))
        (fun x _ => by rw [hH, hKR0]; simp)] at hslice
      rw [← Finset.mul_sum] at hslice
      have hrootsum : ∑ x ∈ X.filter (fun x => lowQ x = 0),
          (ZMod.stdAddChar (1 : ZMod q)) ^ (B * topQ x) = 0 :=
        (mul_eq_zero.mp hslice).resolve_left (hroot_ne _)
      have hdvd : q ∣ r * p := by
        have h1 := prime_dvd_card_of_root_sum79 hq
          (I := X.filter (fun x => lowQ x = 0))
          (g := fun x => B * topQ x.val)
          (by rw [Finset.sum_coe_sort
            (X.filter (fun x => lowQ x = 0))
            (fun x => (ZMod.stdAddChar (1 : ZMod q)) ^
              (B * topQ x))]; exact hrootsum)
        rwa [Fintype.card_coe,
          card_filter_lowQ79 hrpos hgraph hcube hqpos] at h1
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with h1 | h1
      · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h1)
      · have := Nat.le_of_dvd hppos h1
        omega
    · -- 情形 (i) b≠0,h≠0：再 r 槽提取到立方
      have hcop_r : Nat.Coprime r (p * q) :=
        Nat.Coprime.mul_right
          ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
          ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr))
      set Y0 : Finset (Sq p q r) :=
        X.filter (fun x => lowQ x = 0) with hY0def
      set cR : Sq p q r → IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (p * q))} : Set ℂ) :=
        fun x => ⟨(ZMod.stdAddChar (1 : ZMod p)) ^ (S * e 0) *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (B * topQ x),
          mul_mem (zeta_pow_mem_adjoin (dvd_mul_right p q) _)
            (zeta_pow_mem_adjoin (dvd_mul_left q p) _)⟩
        with hcRdef
      set ER : Sq p q r → ℕ := fun x =>
        H * lowR x + r * (KR * lowR x + H * topR x)
        with hERdef
      have hzR : ∑ i : Y0, (cR i.val : ℂ) *
          (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^ (ER i.val) = 0 := by
        rw [Finset.sum_coe_sort Y0 (fun x => (cR x : ℂ) *
          (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^ (ER x)), ← hslice]
        apply sum_congr rfl
        intro x hx
        rw [show (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^ (ER x) =
            (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^ (H * lowR x) *
            (ZMod.stdAddChar (1 : ZMod r)) ^
              (KR * lowR x + H * topR x) by
            simp only [hERdef]
            rw [pow_add,
              show (ZMod.stdAddChar (1 : ZMod (r ^ 2))) ^
                  (r * (KR * lowR x + H * topR x)) =
                (ZMod.stdAddChar (1 : ZMod r)) ^
                  (KR * lowR x + H * topR x) by
                rw [pow_mul, zeta_sq_pow]]]
        simp only [hcRdef]
        ring
      have hslotR := slot_apply hr hcop_r hzR
      have hcube_sum : ∑ x ∈ cube X (e 0) 0 0,
          (ZMod.stdAddChar (1 : ZMod q)) ^ (B * topQ x) = 0 := by
        have h1 : ∑ x ∈ Y0.filter (fun x => lowR x = 0),
            ((ZMod.stdAddChar (1 : ZMod p)) ^ (S * e 0) *
              (ZMod.stdAddChar (1 : ZMod q)) ^ (B * topQ x)) *
              (ZMod.stdAddChar (1 : ZMod r)) ^ (H * z 0 0) = 0 := by
          rw [Finset.sum_coe_sort Y0 (fun x =>
            if ER x % r = 0 then (cR x : ℂ) *
              (ZMod.stdAddChar (1 : ZMod r)) ^ ((ER x / r) % r)
            else 0)] at hslotR
          rw [← hslotR, Finset.sum_filter]
          apply sum_congr rfl
          intro x hx
          have hERmod : ER x % r = (H * lowR x) % r := by
            simp [hERdef, Nat.add_mul_mod_self_left]
          by_cases hdx : lowR x = 0
          · rw [if_pos hdx, if_pos (by rw [hERmod, hdx]; simp)]
            have hxX : x ∈ X := (mem_filter.mp hx).1
            have hfx : lowQ x = 0 := (mem_filter.mp hx).2
            have htopR : topR x = z 0 0 := by
              apply hcube_topR 0 hqpos 0 hrpos
              simp only [cube, mem_filter]
              exact ⟨hxX, by rw [hgraph x hxX, hfx], hfx, hdx⟩
            have hdiv : (ER x / r) % r =
                (H * z 0 0) % r := by
              have h2 : ER x / r =
                  H * lowR x / r + (KR * lowR x + H * topR x) := by
                simp only [hERdef]
                exact Nat.add_mul_div_left _ _ hrpos
              rw [h2, hdx, htopR]
              simp
            rw [hdiv, hpowmod]
          · rw [if_neg hdx, if_neg]
            intro hcon
            rw [hERmod] at hcon
            have hdvd : r ∣ H * lowR x :=
              Nat.dvd_of_mod_eq_zero hcon
            rcases (Nat.Prime.dvd_mul hr).mp hdvd with h2 | h2
            · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hH) h2
              omega
            · have hlt := lowR_lt hrpos x
              have : lowR x = 0 := by
                by_contra hne
                have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h2
                omega
              exact hdx this
        have hfilter_eq : Y0.filter (fun x => lowR x = 0) =
            cube X (e 0) 0 0 := by
          rw [cube_eq_filter79 hgraph, hY0def]
          ext x
          simp [and_assoc]
        rw [hfilter_eq] at h1
        rw [sum_congr rfl (g := fun x =>
          ((ZMod.stdAddChar (1 : ZMod p)) ^ (S * e 0) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (H * z 0 0)) *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (B * topQ x))
          (fun x _ => by ring)] at h1
        rw [← Finset.mul_sum] at h1
        exact (mul_eq_zero.mp h1).resolve_left
          (mul_ne_zero (hroot_ne _) (hroot_ne _))
      have hdvd : q ∣ p := by
        have h1 := prime_dvd_card_of_root_sum79 hq
          (I := cube X (e 0) 0 0)
          (g := fun x => B * topQ x.val)
          (by rw [Finset.sum_coe_sort (cube X (e 0) 0 0)
            (fun x => (ZMod.stdAddChar (1 : ZMod q)) ^
              (B * topQ x))]; exact hcube_sum)
        rwa [Fintype.card_coe, hcube 0 hqpos 0 hrpos] at h1
      have := Nat.le_of_dvd hppos hdvd
      omega


/-- **X 侧补集** `{(a,q*j,r*k)}` 直接碰撞铺砌（§3 lift
的原坐标形）：低位定立方、`a` 与 `topP` 由 P 坐标定、
立方内 `topP` 单射定点。 -/
theorem tilesG_X_of_graph79 {X : Finset (Sq p q r)}
    {e : ℕ → ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq_lt : p < q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he : ∀ f < q, e f < p)
    (hgraph : ∀ x ∈ X, lowP x = e (lowQ x))
    (hcube : ∀ f < q, ∀ d < r, (cube X (e f) f d).card = p)
    (htopP_inj : ∀ f < q, ∀ d < r,
      Set.InjOn topP (↑(cube X (e f) f d) : Set (Sq p q r)))
    (hXcard : X.card = p * q * r)
    (hgroup_card : Fintype.card (Sq p q r) =
      p ^ 2 * q ^ 2 * r ^ 2) :
    SquareMissing.TilesG X := by
  classical
  have hppos : 0 < p := hp.pos
  have hqpos : 0 < q := hq.pos
  have hrpos : 0 < r := hr.pos
  set C : Finset (Sq p q r) :=
    (range p ×ˢ range q ×ˢ range r).image
      (fun a => (((a.1 : ℕ) : ZMod (p ^ 2)),
        ((q * a.2.1 : ℕ) : ZMod (q ^ 2)),
        ((r * a.2.2 : ℕ) : ZMod (r ^ 2)))) with hCdef
  have hCcard : C.card = p * q * r := by
    rw [hCdef, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_product, card_range,
        card_range, card_range]
      ring
    · intro a ha a' ha' haa
      have ha : a.1 < p ∧ a.2.1 < q ∧ a.2.2 < r := by
        simpa using ha
      have ha' : a'.1 < p ∧ a'.2.1 < q ∧ a'.2.2 < r := by
        simpa using ha'
      have ha_eq : a.1 = a'.1 := by
        have h1 := congrArg Prod.fst haa
        simp only at h1
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (by
          rw [pow_two]; nlinarith),
          ZMod.val_natCast_of_lt (by
            rw [pow_two]; nlinarith)] at h2
        exact h2
      have hj_eq : a.2.1 = a'.2.1 := by
        have h1 := congrArg (fun w : Sq p q r => topQ w) haa
        simp only [topQ] at h1
        rw [ZMod.val_natCast_of_lt (by
          rw [pow_two]
          exact Nat.mul_lt_mul_of_pos_left ha.2.1 hqpos),
          ZMod.val_natCast_of_lt (by
            rw [pow_two]
            exact Nat.mul_lt_mul_of_pos_left ha'.2.1 hqpos),
          Nat.mul_div_cancel_left _ hqpos,
          Nat.mul_div_cancel_left _ hqpos] at h1
        exact h1
      have hk_eq : a.2.2 = a'.2.2 := by
        have h1 := congrArg (fun w : Sq p q r => topR w) haa
        simp only [topR] at h1
        rw [ZMod.val_natCast_of_lt (by
          rw [pow_two]
          exact Nat.mul_lt_mul_of_pos_left ha.2.2 hrpos),
          ZMod.val_natCast_of_lt (by
            rw [pow_two]
            exact Nat.mul_lt_mul_of_pos_left ha'.2.2 hrpos),
          Nat.mul_div_cancel_left _ hrpos,
          Nat.mul_div_cancel_left _ hrpos] at h1
        exact h1
      exact Prod.ext ha_eq (Prod.ext hj_eq hk_eq)
  refine ⟨↑C, tilesWith_of_collision79 (Y := X) (C := C)
    (by rw [hXcard, hCcard, hgroup_card]; ring) ?_⟩
  intro x hx x' hx' c hc c' hc' hcol
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
  obtain ⟨a', ha', rfl⟩ := mem_image.mp hc'
  have ha : a.1 < p ∧ a.2.1 < q ∧ a.2.2 < r := by
    simpa using ha
  have ha' : a'.1 < p ∧ a'.2.1 < q ∧ a'.2.2 < r := by
    simpa using ha'
  -- lowQ / lowR 不变
  have hlowQ : ∀ (w : Sq p q r) (j : ℕ)
      (u : ZMod (p ^ 2)) (v : ZMod (r ^ 2)),
      lowQ (w + (u, ((q * j : ℕ) : ZMod (q ^ 2)), v)) =
        lowQ w := by
    intro w j u v
    show (w.2.1 + ((q * j : ℕ) : ZMod (q ^ 2))).val % q =
      lowQ w
    rw [coordQ_eq_cast, ← Nat.cast_add, ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (dvd_pow_self q (by norm_num : 2 ≠ 0)),
      show lowQ w + q * topQ w + q * j =
        lowQ w + q * (topQ w + j) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lowQ_lt hqpos w)]
  have hlowR : ∀ (w : Sq p q r) (k : ℕ)
      (u : ZMod (p ^ 2)) (v : ZMod (q ^ 2)),
      lowR (w + (u, v, ((r * k : ℕ) : ZMod (r ^ 2)))) =
        lowR w := by
    intro w k u v
    show (w.2.2 + ((r * k : ℕ) : ZMod (r ^ 2))).val % r =
      lowR w
    rw [coordR_eq_cast, ← Nat.cast_add, ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (dvd_pow_self r (by norm_num : 2 ≠ 0)),
      show lowR w + r * topR w + r * k =
        lowR w + r * (topR w + k) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lowR_lt hrpos w)]
  have hf_eq : lowQ x = lowQ x' := by
    have h1 := congrArg lowQ hcol
    rw [hlowQ x a.2.1 _ _, hlowQ x' a'.2.1 _ _] at h1
    exact h1
  have hd_eq : lowR x = lowR x' := by
    have h1 := congrArg lowR hcol
    rw [hlowR x a.2.2 _ _, hlowR x' a'.2.2 _ _] at h1
    exact h1
  -- P 坐标定 a 与 topP
  have hP : ((e (lowQ x) + p * topP x + a.1 : ℕ) :
        ZMod (p ^ 2)) =
      ((e (lowQ x) + p * topP x' + a'.1 : ℕ) :
        ZMod (p ^ 2)) := by
    have h1 := congrArg Prod.fst hcol
    simp only [Prod.fst_add] at h1
    rw [coordP_eq_cast, coordP_eq_cast, hgraph x hx,
      hgraph x' hx', ← hf_eq, ← Nat.cast_add, ← Nat.cast_add]
      at h1
    convert h1 using 2 <;> ring
  have ha_eq : a.1 = a'.1 := by
    have h2 := congrArg ZMod.val hP
    rw [ZMod.val_natCast, ZMod.val_natCast] at h2
    have h3 := congrArg (· % p) h2
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by norm_num : 2 ≠ 0)),
      Nat.mod_mod_of_dvd _ (dvd_pow_self p (by norm_num : 2 ≠ 0))]
      at h3
    have e1 : (e (lowQ x) + p * topP x + a.1) % p =
        (e (lowQ x) + a.1) % p := by
      rw [show e (lowQ x) + p * topP x + a.1 =
          (e (lowQ x) + a.1) + p * topP x by ring,
        Nat.add_mul_mod_self_left]
    have e2 : (e (lowQ x) + p * topP x' + a'.1) % p =
        (e (lowQ x) + a'.1) % p := by
      rw [show e (lowQ x) + p * topP x' + a'.1 =
          (e (lowQ x) + a'.1) + p * topP x' by ring,
        Nat.add_mul_mod_self_left]
    rw [e1, e2] at h3
    have hmod : a.1 % p = a'.1 % p :=
      Nat.ModEq.add_left_cancel' (e (lowQ x)) h3
    rw [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt ha'.1] at hmod
    exact hmod
  have htopP_eq : topP x = topP x' := by
    rw [ha_eq] at hP
    have h2 : ((e (lowQ x) + p * topP x : ℕ) : ZMod (p ^ 2)) =
        ((e (lowQ x) + p * topP x' : ℕ) : ZMod (p ^ 2)) := by
      have h3 : ∀ u : ℕ, ((e (lowQ x) + p * u + a'.1 : ℕ) :
            ZMod (p ^ 2)) =
          ((e (lowQ x) + p * u : ℕ) : ZMod (p ^ 2)) +
            ((a'.1 : ℕ) : ZMod (p ^ 2)) := by
        intro u
        rw [← Nat.cast_add]
      rw [h3, h3] at hP
      exact add_right_cancel hP
    have h4 := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt, ZMod.val_natCast_of_lt] at h4
    · have h5 : p * topP x = p * topP x' := by omega
      exact Nat.mul_left_cancel hppos h5
    · rw [pow_two]
      calc e (lowQ x) + p * topP x'
          < p + p * topP x' := by
            have := he (lowQ x) (lowQ_lt hqpos x)
            omega
        _ = p * (topP x' + 1) := by ring
        _ ≤ p * p := Nat.mul_le_mul_left p (topP_lt hppos x')
    · rw [pow_two]
      calc e (lowQ x) + p * topP x
          < p + p * topP x := by
            have := he (lowQ x) (lowQ_lt hqpos x)
            omega
        _ = p * (topP x + 1) := by ring
        _ ≤ p * p := Nat.mul_le_mul_left p (topP_lt hppos x)
  have hx_eq : x = x' := by
    apply htopP_inj (lowQ x) (lowQ_lt hqpos x) (lowR x)
      (lowR_lt hrpos x)
    · simp only [cube, mem_filter, Finset.mem_coe]
      exact ⟨hx, hgraph x hx, trivial, trivial⟩
    · simp only [cube, mem_filter, Finset.mem_coe]
      exact ⟨hx', by rw [hgraph x' hx', ← hf_eq], hf_eq.symm,
        hd_eq.symm⟩
    · exact htopP_eq
  refine ⟨hx_eq, ?_⟩
  rw [hx_eq] at hcol
  exact add_left_cancel hcol

/-! ## §5 主定理：结构形 `TilesG Y ∧ TilesG X` -/

/-- **full `L=q` shear 打包（结构形）**：谱对 + 图立方
数据（`e` 图、`z` 立方 R 顶、每立方 card `p`、
`topP` 立方内单射）⇒ `TilesG Y ∧ TilesG X` 且
`|X|=|Y|=p*q*r`。`Y` 补集 `C_phi`（`phi` 两选），
碰撞经 `fourier_shear_ne79`；`X` 补集
`{(a,q*j,r*k)}` 直接碰撞。 -/
theorem tilesG_YX_of_graph79 {X Y : Finset (Sq p q r)}
    {e : ℕ → ℕ} {z : ℕ → ℕ → ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq_lt : p < q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hspec : IsSpectralPair X Y)
    (he : ∀ f < q, e f < p)
    (hgraph : ∀ x ∈ X, lowP x = e (lowQ x))
    (hcube : ∀ f < q, ∀ d < r, (cube X (e f) f d).card = p)
    (hcube_topR : ∀ f < q, ∀ d < r,
      ∀ x ∈ cube X (e f) f d, topR x = z f d)
    (htopP_inj : ∀ f < q, ∀ d < r,
      Set.InjOn topP (↑(cube X (e f) f d) : Set (Sq p q r))) :
    SquareMissing.TilesG Y ∧ SquareMissing.TilesG X ∧
      X.card = p * q * r ∧ Y.card = p * q * r := by
  classical
  have hppos : 0 < p := hp.pos
  have hqpos : 0 < q := hq.pos
  have hrpos : 0 < r := hr.pos
  -- 基数
  have hXcard : X.card = p * q * r := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := X) (t := range q) (f := lowQ)
      (fun x _ => mem_range.mpr (lowQ_lt hqpos x))]
    rw [sum_congr rfl (g := fun _ => r * p) (fun f hf =>
      card_filter_lowQ79 hrpos hgraph hcube (mem_range.mp hf))]
    rw [Finset.sum_const, card_range, smul_eq_mul]
    ring
  have hYcard : Y.card = p * q * r := by
    rw [← hspec.card_eq, hXcard]
  have hgroup_card : Fintype.card (Sq p q r) =
      p ^ 2 * q ^ 2 * r ^ 2 := by
    simp only [Sq, Fintype.card_prod, ZMod.card]
    ring
  -- phi 两选
  by_cases hevar : ∃ f < q, ∃ f' < q, e f ≠ e f'
  · -- phi = t
    set φ : ℕ → ℕ := fun t => t with hφdef
    have hφlt : ∀ t < p, φ t < q :=
      fun t ht => lt_trans ht hpq_lt
    have hφcases : ((∀ t < p, φ t = t) ∧
          ∃ f < q, ∃ f' < q, e f ≠ e f') ∨
        ((∀ t < p, φ t = 0) ∧
          ∀ f < q, ∀ f' < q, e f = e f') :=
      Or.inl ⟨fun t _ => rfl, hevar⟩
    refine ⟨?_, ?_, hXcard, hYcard⟩
    · -- TilesG Y
      set C : Finset (Sq p q r) :=
        (range p ×ˢ range q ×ˢ range r).image
          (fun a => shearPt79 (p := p) (q := q) (r := r)
            (φ a.1) a.1 a.2.1 a.2.2) with hCdef
      have hCcard : C.card = p * q * r := by
        rw [hCdef, Finset.card_image_of_injOn]
        · rw [Finset.card_product, Finset.card_product,
            card_range, card_range, card_range]
          ring
        · intro a ha a' ha' haa
          have ha : a.1 < p ∧ a.2.1 < q ∧ a.2.2 < r := by
            simpa using ha
          have ha' : a'.1 < p ∧ a'.2.1 < q ∧ a'.2.2 < r := by
            simpa using ha'
          have hdig := shearPt_digits79 (p := p) (q := q)
            (r := r) ha.1 ha.2.1 (hφlt a.1 ha.1) ha.2.2
          have hdig' := shearPt_digits79 (p := p) (q := q)
            (r := r) ha'.1 ha'.2.1 (hφlt a'.1 ha'.1) ha'.2.2
          have ht_eq : a.1 = a'.1 := by
            have := congrArg topP haa
            rw [hdig.2.1, hdig'.2.1] at this
            exact this
          have hf_eq : a.2.1 = a'.2.1 := by
            have := congrArg lowQ haa
            rw [hdig.2.2.1, hdig'.2.2.1] at this
            exact this
          have hd_eq : a.2.2 = a'.2.2 := by
            have := congrArg lowR haa
            rw [hdig.2.2.2.2.1, hdig'.2.2.2.2.1] at this
            exact this
          exact Prod.ext ht_eq (Prod.ext hf_eq hd_eq)
      refine ⟨↑C, tilesWith_of_collision79 (Y := Y) (C := C)
        (by rw [hYcard, hCcard, hgroup_card]; ring) ?_⟩
      intro y hy y' hy' c hc c' hc' hcol
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
      obtain ⟨a', ha', rfl⟩ := mem_image.mp hc'
      have ha : a.1 < p ∧ a.2.1 < q ∧ a.2.2 < r := by
        simpa using ha
      have ha' : a'.1 < p ∧ a'.2.1 < q ∧ a'.2.2 < r := by
        simpa using ha'
      by_cases hpar : a = a'
      · subst hpar
        exact ⟨add_right_cancel hcol, rfl⟩
      · exfalso
        have hne_triple : ¬ (a.1 = a'.1 ∧ a.2.1 = a'.2.1 ∧
            a.2.2 = a'.2.2) := by
          intro h
          exact hpar (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
        have hfourier := fourier_shear_ne79 hp hq hr hpq_lt
          hpr hqr he hgraph hcube hcube_topR hφlt hφcases
          ha.1 ha.2.1 ha.2.2 ha'.1 ha'.2.1 ha'.2.2
          hne_triple
        -- 碰撞 ⇒ y≠y' 且 gram=0 ⇒ Fourier=0
        have hyy : y ≠ y' := by
          intro h
          subst h
          have hcc : shearPt79 (p := p) (q := q) (r := r)
                (φ a.1) a.1 a.2.1 a.2.2 =
              shearPt79 (p := p) (q := q) (r := r)
                (φ a'.1) a'.1 a'.2.1 a'.2.2 :=
            add_left_cancel hcol
          have hdig := shearPt_digits79 (p := p) (q := q)
            (r := r) ha.1 ha.2.1 (hφlt a.1 ha.1) ha.2.2
          have hdig' := shearPt_digits79 (p := p) (q := q)
            (r := r) ha'.1 ha'.2.1 (hφlt a'.1 ha'.1) ha'.2.2
          apply hpar
          have ht_eq : a.1 = a'.1 := by
            have := congrArg topP hcc
            rw [hdig.2.1, hdig'.2.1] at this
            exact this
          have hf_eq : a.2.1 = a'.2.1 := by
            have := congrArg lowQ hcc
            rw [hdig.2.2.1, hdig'.2.2.1] at this
            exact this
          have hd_eq : a.2.2 = a'.2.2 := by
            have := congrArg lowR hcc
            rw [hdig.2.2.2.2.1, hdig'.2.2.2.2.1] at this
            exact this
          exact Prod.ext ht_eq (Prod.ext hf_eq hd_eq)
        have hgram : Selector.gram productChar X y' y = 0 :=
          hspec.orthogonal y' hy' y hy (Ne.symm hyy)
        rw [gram_eq_fourier79] at hgram
        apply hfourier
        have hdiff : y - y' =
            shearPt79 (p := p) (q := q) (r := r)
                (φ a'.1) a'.1 a'.2.1 a'.2.2 -
              shearPt79 (p := p) (q := q) (r := r)
                (φ a.1) a.1 a.2.1 a.2.2 := by
          exact sub_eq_sub_iff_add_eq_add.mpr
            (by rw [hcol, add_comm])
        rw [hdiff] at hgram
        exact hgram
    · -- TilesG X（与 phi 选择无关，下同）
      exact tilesG_X_of_graph79 hp hq hr hpq_lt hpr hqr
        he hgraph hcube htopP_inj hXcard hgroup_card
  · -- phi = 0，e 常数
    have hevar : ∀ f < q, ∀ f' < q, e f = e f' := by
      intro f hf f' hf'
      by_contra hne
      exact hevar ⟨f, hf, f', hf', hne⟩
    set φ : ℕ → ℕ := fun _ => 0 with hφdef
    have hφlt : ∀ t < p, φ t < q := fun t _ => hqpos
    have hφcases : ((∀ t < p, φ t = t) ∧
          ∃ f < q, ∃ f' < q, e f ≠ e f') ∨
        ((∀ t < p, φ t = 0) ∧
          ∀ f < q, ∀ f' < q, e f = e f') :=
      Or.inr ⟨fun t _ => rfl, hevar⟩
    refine ⟨?_, ?_, hXcard, hYcard⟩
    · set C : Finset (Sq p q r) :=
        (range p ×ˢ range q ×ˢ range r).image
          (fun a => shearPt79 (p := p) (q := q) (r := r)
            (φ a.1) a.1 a.2.1 a.2.2) with hCdef
      have hCcard : C.card = p * q * r := by
        rw [hCdef, Finset.card_image_of_injOn]
        · rw [Finset.card_product, Finset.card_product,
            card_range, card_range, card_range]
          ring
        · intro a ha a' ha' haa
          have ha : a.1 < p ∧ a.2.1 < q ∧ a.2.2 < r := by
            simpa using ha
          have ha' : a'.1 < p ∧ a'.2.1 < q ∧ a'.2.2 < r := by
            simpa using ha'
          have hdig := shearPt_digits79 (p := p) (q := q)
            (r := r) ha.1 ha.2.1 (hφlt a.1 ha.1) ha.2.2
          have hdig' := shearPt_digits79 (p := p) (q := q)
            (r := r) ha'.1 ha'.2.1 (hφlt a'.1 ha'.1) ha'.2.2
          have ht_eq : a.1 = a'.1 := by
            have := congrArg topP haa
            rw [hdig.2.1, hdig'.2.1] at this
            exact this
          have hf_eq : a.2.1 = a'.2.1 := by
            have := congrArg lowQ haa
            rw [hdig.2.2.1, hdig'.2.2.1] at this
            exact this
          have hd_eq : a.2.2 = a'.2.2 := by
            have := congrArg lowR haa
            rw [hdig.2.2.2.2.1, hdig'.2.2.2.2.1] at this
            exact this
          exact Prod.ext ht_eq (Prod.ext hf_eq hd_eq)
      refine ⟨↑C, tilesWith_of_collision79 (Y := Y) (C := C)
        (by rw [hYcard, hCcard, hgroup_card]; ring) ?_⟩
      intro y hy y' hy' c hc c' hc' hcol
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
      obtain ⟨a', ha', rfl⟩ := mem_image.mp hc'
      have ha : a.1 < p ∧ a.2.1 < q ∧ a.2.2 < r := by
        simpa using ha
      have ha' : a'.1 < p ∧ a'.2.1 < q ∧ a'.2.2 < r := by
        simpa using ha'
      by_cases hpar : a = a'
      · subst hpar
        exact ⟨add_right_cancel hcol, rfl⟩
      · exfalso
        have hne_triple : ¬ (a.1 = a'.1 ∧ a.2.1 = a'.2.1 ∧
            a.2.2 = a'.2.2) := by
          intro h
          exact hpar (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
        have hfourier := fourier_shear_ne79 hp hq hr hpq_lt
          hpr hqr he hgraph hcube hcube_topR hφlt hφcases
          ha.1 ha.2.1 ha.2.2 ha'.1 ha'.2.1 ha'.2.2
          hne_triple
        have hyy : y ≠ y' := by
          intro h
          subst h
          have hcc : shearPt79 (p := p) (q := q) (r := r)
                (φ a.1) a.1 a.2.1 a.2.2 =
              shearPt79 (p := p) (q := q) (r := r)
                (φ a'.1) a'.1 a'.2.1 a'.2.2 :=
            add_left_cancel hcol
          have hdig := shearPt_digits79 (p := p) (q := q)
            (r := r) ha.1 ha.2.1 (hφlt a.1 ha.1) ha.2.2
          have hdig' := shearPt_digits79 (p := p) (q := q)
            (r := r) ha'.1 ha'.2.1 (hφlt a'.1 ha'.1) ha'.2.2
          apply hpar
          have ht_eq : a.1 = a'.1 := by
            have := congrArg topP hcc
            rw [hdig.2.1, hdig'.2.1] at this
            exact this
          have hf_eq : a.2.1 = a'.2.1 := by
            have := congrArg lowQ hcc
            rw [hdig.2.2.1, hdig'.2.2.1] at this
            exact this
          have hd_eq : a.2.2 = a'.2.2 := by
            have := congrArg lowR hcc
            rw [hdig.2.2.2.2.1, hdig'.2.2.2.2.1] at this
            exact this
          exact Prod.ext ht_eq (Prod.ext hf_eq hd_eq)
        have hgram : Selector.gram productChar X y' y = 0 :=
          hspec.orthogonal y' hy' y hy (Ne.symm hyy)
        rw [gram_eq_fourier79] at hgram
        apply hfourier
        have hdiff : y - y' =
            shearPt79 (p := p) (q := q) (r := r)
                (φ a'.1) a'.1 a'.2.1 a'.2.2 -
              shearPt79 (p := p) (q := q) (r := r)
                (φ a.1) a.1 a.2.1 a.2.2 := by
          exact sub_eq_sub_iff_add_eq_add.mpr
            (by rw [hcol, add_comm])
        rw [hdiff] at hgram
        exact hgram
    · exact tilesG_X_of_graph79 hp hq hr hpq_lt hpr hqr
        he hgraph hcube htopP_inj hXcard hgroup_card

/-! ## §6 hPQ 原假设 wrapper（C2 消费形） -/

/-- **full `L=q` 支 hPQ 结论**：hPQ 原假设
（`Peeled221Hyps + PairType01 + PQ 平面结构`，77B2/
78C2 逐字）+ `p<q` + full/`L=q` 实际结构输出
`hfull_Lq`（显式拼写：图 `e`、立方 R 顶 `z`、每
`(f,d)` 立方非空、图覆盖；即 B1 §3 饱和的供给形，
不新造 supply Prop）⇒ `TilesG X ∧ TilesG Y` 且
`|X|=|Y|=p*q*r`。立方 card `=p` 由 78B2
`pq_cube_full_image78` 真消费，`topP` 单射由原平面
结构。`r` 任意序含 2、无 `p<r`。 -/
theorem tilesG_of_hPQ_full_Lq79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q)
    (hfull_Lq : ∃ e : ℕ → ℕ, ∃ z : ℕ → ℕ → ℕ,
      (∀ f < q, e f < p) ∧
      (∀ x ∈ X, lowP x = e (lowQ x)) ∧
      (∀ f < q, ∀ d < r, (cube X (e f) f d).Nonempty) ∧
      (∀ f < q, ∀ d < r,
        ∀ x ∈ cube X (e f) f d, topR x = z f d)) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y ∧
      X.card = p * q * r ∧ Y.card = p * q * r := by
  obtain ⟨e, z, he, hgraph, hnonempty, hcube_topR⟩ := hfull_Lq
  obtain ⟨cP, cQ, cR, -, -, hfull⟩ :=
    SquareBatch78B2.pq_cube_full_image78 hhyps h01 hstruct
      hpq_lt
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hspec, -, -, -, -, -,
    -, -⟩ := hhyps
  have hcube : ∀ f < q, ∀ d < r,
      (cube X (e f) f d).card = p :=
    fun f hf d hd =>
      (hfull (e f) f d (hnonempty f hf d hd)).1
  have htopP_inj : ∀ f < q, ∀ d < r,
      Set.InjOn topP (↑(cube X (e f) f d) : Set (Sq p q r)) := by
    intro f hf d hd x hx y hy htop
    rw [Finset.mem_coe] at hx hy
    by_contra hne
    exact ((hstruct (e f) f d).1 x hx y hy hne).1 htop
  obtain ⟨hY, hX, hXcard, hYcard⟩ :=
    tilesG_YX_of_graph79 hp hq hr hpq_lt hpr hqr hspec he
      hgraph hcube hcube_topR htopP_inj
  exact ⟨hX, hY, hXcard, hYcard⟩

/-! ## 回归真调用 -/

/-- 回归：wrapper 在 `(p,q,r)=(2,3,5)` 真调用。 -/
theorem example79b3_235 {X Y : Finset (Sq 2 3 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 2 3 5 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min 2 3)
    (hfull_Lq : ∃ e : ℕ → ℕ, ∃ z : ℕ → ℕ → ℕ,
      (∀ f < 3, e f < 2) ∧
      (∀ x ∈ X, lowP x = e (lowQ x)) ∧
      (∀ f < 3, ∀ d < 5, (cube X (e f) f d).Nonempty) ∧
      (∀ f < 3, ∀ d < 5,
        ∀ x ∈ cube X (e f) f d, topR x = z f d)) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y ∧
      X.card = 2 * 3 * 5 ∧ Y.card = 2 * 3 * 5 :=
  tilesG_of_hPQ_full_Lq79 hhyps h01 hstruct (by norm_num)
    hfull_Lq

/-- 回归：`r=2` 最小序 `(p,q,r)=(3,5,2)` 真调用
（无 `p<r`）。 -/
theorem example79b3_352 {X Y : Finset (Sq 3 5 2)}
    (hhyps : SquareBatch6C.Peeled221Hyps 3 5 2 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min 3 5)
    (hfull_Lq : ∃ e : ℕ → ℕ, ∃ z : ℕ → ℕ → ℕ,
      (∀ f < 5, e f < 3) ∧
      (∀ x ∈ X, lowP x = e (lowQ x)) ∧
      (∀ f < 5, ∀ d < 2, (cube X (e f) f d).Nonempty) ∧
      (∀ f < 5, ∀ d < 2,
        ∀ x ∈ cube X (e f) f d, topR x = z f d)) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y ∧
      X.card = 3 * 5 * 2 ∧ Y.card = 3 * 5 * 2 :=
  tilesG_of_hPQ_full_Lq79 hhyps h01 hstruct (by norm_num)
    hfull_Lq

#check @weighted_slot79
#check @prime_dvd_card_of_root_sum79
#check @tilesWith_of_collision79
#check @fourier_shear_ne79
#check @tilesG_X_of_graph79
#check @tilesG_YX_of_graph79
#check @tilesG_of_hPQ_full_Lq79
#check @example79b3_235
#check @example79b3_352

#print axioms weighted_slot79
#print axioms prime_dvd_card_of_root_sum79
#print axioms tilesWith_of_collision79
#print axioms gram_eq_fourier79
#print axioms fourier_term79
#print axioms coeff_eq_contra79
#print axioms fourier_shear_ne79
#print axioms tilesG_X_of_graph79
#print axioms tilesG_YX_of_graph79
#print axioms tilesG_of_hPQ_full_Lq79
#print axioms example79b3_235
#print axioms example79b3_352

/-! ## 残余登记（batch79 B3，2026-12-26）

本线已真证：full `L=q` shear 打包本体——`phi` 两选
（`e` 变则 `t`，否则 `0`）、四种非零差情形全精确、
`z` 值域 `r`、任意 `r` 序含 2、无 `p<r`、原平方
坐标补集、精确 collision-to-tiling + 基数填充；
`TilesG Y` 与 `TilesG X` 及 `|X|=|Y|=p*q*r`。

接口残余（非本线卡点，C2 接线项）：wrapper 的
`hfull_Lq` 显式结构输入须由 B1 从 full（线长
`m=r`）+ `L=q` + §3 饱和槽/S 谱端点导出（图 `e`、
每 `(f,d)` 立方非空、立方 R 顶 `z`）；本线未重复
B1 的饱和论证。`q<p` 支经 78B5 `hPQ78_of_pq_lt`
的 swap12 镜像在 C2 层归约到本线 `p<q` 支。
根 `PaqBRC.lean` 未改、仓库未改（集成由协调线处理）。
-/

end PaqBRC.SquareBatch79B3
