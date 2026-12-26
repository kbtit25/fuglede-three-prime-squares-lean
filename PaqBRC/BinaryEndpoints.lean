module

public import PaqBRC.TwoPrimeEndpoint

@[expose] public section

/-!
# F3 待接端点 (1)：二元端点 B1 / B2

纸稿：note-172 §3（B1：C_(2^a)×C_(q^b)×C_(r^c)、点数 q·r^f，
无素数大小条件）、note-121（B2：一奇轴指数 1、任意奇点数）、
note-115（低十字消去与混合线正常形）、note-117（公共线素数赋值
障碍 q²∣N）、note-118（奇区间 n≤r·s² 与反射）；私稿 threshold.tex
§4 (B1)/(B2)。待接签名是 `BranchCover.BinaryOddQrEndpoint` /
`BranchCover.BinaryOneOddExponentEndpoint`。

原始输入：三轴谱对、q<r 奇素数、正指数、点数形状/奇性逐定理写明。
不预设纤维规则、补集已知或 H 投影先谱。

证明产物（无条件子结论）：
* 奇点数 ⇒ 奇坐标投影单射（`FiberSaturation.odd_snd_injective`）
  与二元纯标记为空；
* 公共线障碍（note-117 §1 的 pureCount 形式）：两岸都含字面
  top-q 线且 b≥2 ⇒ q²∣N（top-r 镜像）；故 B1 中 b≥2 时混合线
  正常形不可能；
* 图形终端：N=q^b·r^c（满奇群）两岸以整个二元因子铺砌；
* B1 的 b=c=1 全证（f=0 删 r 后图形、f=1 图形、f≥2 与 H 单射矛盾）；
* B2 的 c=1 全证（旁观者删一轴后二元×单奇轴奇点数、或满奇群图形）；
  更一般 B2 在 r∤N 时闭合（删 r 后二元×C_q 奇点数）；
* 精确剩余签名：B1 只剩 b≥2（b=1 由 B2 覆盖）；
  B2 只剩 c≥2 且 q∣N、r∣N。两者一旦供给即得端点签名。

下一站（纸稿缺口，见文末签名注释）：note-109/115 正常形
（同尺寸切割 / 字面周期 / 混合线三择一）的形式化、周期商与
公共补集 carry（note-117 §2、note-118 §4）、note-121 的
P-packet 秩一相干性。项目内尚无 _109/_110/_111/_112/_113/_114/
_119/_120 的 Lean 对应物，B1/B2 本体不能只靠已给五篇笔记拼出；
缺口逐项标在 `BinaryOddQrRemainingGap` /
`BinaryOneOddRemainingGap` 的注释里，不以外部定理名当公理。
-/

namespace PaqBRC.Binary

open Finset PaqBRC.PrefixRankNorm PaqBRC.FiberSaturation PaqBRC.TwoPrime

/-! ## 字面 top 线与公共线障碍（note-115/117） -/

/-- 字面 top-q 线：某点沿 q 轴顶位子群的整条陪集都在 X 内。
顶位子群元素是 `t·q^(b-1)`（t∈ZMod q 经 val 提升）。 -/
def TopLineQ {q r a b c : ℕ} (X : Finset (CRTBox.Crt 2 q r a b c)) : Prop :=
  ∃ x ∈ X, ∀ t : ZMod q,
    (x.1, x.2.1 + ((t.val * q ^ (b - 1) : ℕ) : ZMod (q ^ b)), x.2.2) ∈ X

/-- 字面 top-r 线（镜像）。 -/
def TopLineR {q r a b c : ℕ} (X : Finset (CRTBox.Crt 2 q r a b c)) : Prop :=
  ∃ x ∈ X, ∀ t : ZMod r,
    (x.1, x.2.1, x.2.2 + ((t.val * r ^ (c - 1) : ℕ) : ZMod (r ^ c))) ∈ X

/-- 混合线正常形（note-115 分支 3）：两岸都含两种字面线方向。 -/
def MixedLines {q r a b c : ℕ}
    (X Y : Finset (CRTBox.Crt 2 q r a b c)) : Prop :=
  TopLineQ X ∧ TopLineR X ∧ TopLineQ Y ∧ TopLineR Y

/-- 顶位子群生成元 `(q^(b-1) : ZMod (q^b))` 的加法阶是 q。 -/
theorem addOrderOf_cast_pow_pred {q b : ℕ} [NeZero q] (hq : q.Prime)
    (hb : 1 ≤ b) :
    addOrderOf ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) = q := by
  have hne : ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) ≠ 0 := by
    intro h0
    have h4 : q ^ b ∣ q ^ (b - 1) :=
      (ZMod.natCast_eq_zero_iff _ _).mp h0
    have h6 : q ^ (b - 1) < q ^ b :=
      Nat.pow_lt_pow_right hq.one_lt (by omega)
    have h7 : q ^ b ≤ q ^ (b - 1) :=
      Nat.le_of_dvd (pow_pos hq.pos _) h4
    omega
  have hdvd : addOrderOf ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) ∣ q := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul]
    have h1 : (q : ZMod (q ^ b)) * ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))
        = ((q ^ b : ℕ) : ZMod (q ^ b)) := by
      push_cast
      rw [← pow_succ']
      congr 1
      omega
    rw [h1]
    exact ZMod.natCast_self _
  rcases (Nat.dvd_prime hq).mp hdvd with h | h
  · exfalso
    apply hne
    have h1 : (1 : ℕ) • ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h])
    simpa using h1
  · exact h

/-- top-q 线给出对岸纯 q 标记 1：线上两点同 H、q 差阶为 q。 -/
theorem pureMark_one_of_topLineQ {q r a b c : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hb : 1 ≤ b)
    {X Y : Finset (CRTBox.Crt 2 q r a b c)}
    (hs : IsSpectralPair X Y) (hX : TopLineQ X) :
    PureMark (Y.image (axisSwap23 2 q r a b c)) 1 := by
  obtain ⟨x, hx, hline⟩ := hX
  have h0 : x ∈ X := by
    have h := hline 0
    simpa using h
  have h1 : (x.1, x.2.1 + ((1 * q ^ (b - 1) : ℕ) : ZMod (q ^ b)), x.2.2)
      ∈ X := by
    have h := hline 1
    have hval : (1 : ZMod q).val = 1 := ZMod.val_one'' hq.ne_one
    rwa [hval] at h
  -- 交换第二、三轴后两点同 H 标签，第三坐标差阶 q。
  have hs' := spectralPair_swap23 hs
  have hx' : axisSwap23 2 q r a b c x
      ∈ X.image (axisSwap23 2 q r a b c) :=
    Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have h1' : axisSwap23 2 q r a b c
        (x.1, x.2.1 + ((1 * q ^ (b - 1) : ℕ) : ZMod (q ^ b)), x.2.2)
      ∈ X.image (axisSwap23 2 q r a b c) :=
    Finset.mem_image.mpr ⟨_, h1, rfl⟩
  have hne : axisSwap23 2 q r a b c
        (x.1, x.2.1 + ((1 * q ^ (b - 1) : ℕ) : ZMod (q ^ b)), x.2.2)
      ≠ axisSwap23 2 q r a b c x := by
    intro he
    have h2 := congrArg (fun w : CRTBox.Crt 2 r q a c b => w.2.2) he
    simp only [axisSwap23_apply] at h2
    have h3 : ((1 * q ^ (b - 1) : ℕ) : ZMod (q ^ b)) = 0 :=
      add_eq_left.mp h2
    have h4 : q ^ b ∣ 1 * q ^ (b - 1) := by
      have h5 : ((1 * q ^ (b - 1) : ℕ) : ZMod (q ^ b)) = 0 := h3
      exact (ZMod.natCast_eq_zero_iff _ _).mp h5
    have h6 : q ^ (b - 1) < q ^ b := by
      apply Nat.pow_lt_pow_right hq.one_lt
      omega
    rw [one_mul] at h4
    have h7 : q ^ b ≤ q ^ (b - 1) :=
      Nat.le_of_dvd (pow_pos hq.pos _) h4
    omega
  have hord : addOrderOf ((axisSwap23 2 q r a b c
        (x.1, x.2.1 + ((1 * q ^ (b - 1) : ℕ) : ZMod (q ^ b)), x.2.2)).2.2
      - (axisSwap23 2 q r a b c x).2.2) = q ^ 1 := by
    show addOrderOf ((x.2.1 + ((1 * q ^ (b - 1) : ℕ) : ZMod (q ^ b)))
      - x.2.1) = q ^ 1
    rw [add_sub_cancel_left, one_mul, pow_one]
    exact addOrderOf_cast_pow_pred hq hb
  exact pureMark_of_same_H hq hs' h1' hx' hne rfl rfl le_rfl hb hord


/-- top-r 线给出对岸纯 r 标记 1（第三轴直接用同 H 反射）。 -/
theorem pureMark_one_of_topLineR {q r a b c : ℕ} [NeZero q] [NeZero r]
    (hr : r.Prime) (hc : 1 ≤ c)
    {X Y : Finset (CRTBox.Crt 2 q r a b c)}
    (hs : IsSpectralPair X Y) (hX : TopLineR X) :
    PureMark Y 1 := by
  obtain ⟨x, hx, hline⟩ := hX
  have h1 : (x.1, x.2.1, x.2.2 + ((1 * r ^ (c - 1) : ℕ) : ZMod (r ^ c)))
      ∈ X := by
    have h := hline 1
    have hval : (1 : ZMod r).val = 1 := ZMod.val_one'' hr.ne_one
    rwa [hval] at h
  have hne : (x.1, x.2.1, x.2.2 + ((1 * r ^ (c - 1) : ℕ) : ZMod (r ^ c)))
      ≠ x := by
    intro he
    have h2 := congrArg (fun w : CRTBox.Crt 2 q r a b c => w.2.2) he
    simp only at h2
    have h3 : ((1 * r ^ (c - 1) : ℕ) : ZMod (r ^ c)) = 0 :=
      add_eq_left.mp h2
    rw [one_mul] at h3
    have h4 : r ^ c ∣ r ^ (c - 1) :=
      (ZMod.natCast_eq_zero_iff _ _).mp h3
    have h6 : r ^ (c - 1) < r ^ c :=
      Nat.pow_lt_pow_right hr.one_lt (by omega)
    have h7 : r ^ c ≤ r ^ (c - 1) :=
      Nat.le_of_dvd (pow_pos hr.pos _) h4
    omega
  have hord : addOrderOf ((x.2.2 + ((1 * r ^ (c - 1) : ℕ) : ZMod (r ^ c)))
      - x.2.2) = r ^ 1 := by
    rw [add_sub_cancel_left, one_mul, pow_one]
    exact addOrderOf_cast_pow_pred hr hc
  exact pureMark_of_same_H hr hs h1 hx hne rfl rfl le_rfl hc hord

/-- 纯标记 1 ⇒ pureCount 在深度 ≥1 处至少 1。 -/
theorem one_le_pureCount_of_pureMark_one {m n ℓ B d : ℕ}
    [NeZero m] [NeZero n] [NeZero ℓ]
    {Z : Finset (G m n ℓ B)} (h : PureMark Z 1) (hd : 1 ≤ d) :
    1 ≤ pureCount Z d := by
  unfold pureCount
  apply Finset.card_pos.mpr
  exact ⟨1, mem_pureMarks.mpr ⟨⟨le_rfl, hd⟩, h⟩⟩

/-- **公共线障碍（note-117 §1）**：两岸都含字面 top-q 线且 b≥2
⇒ q²∣N。证明：两岸纯 q 标记 1 经反射赋值不等式
`pureCount X' 1 + pureCount Y' (b-1) ≤ v_q(N)` 给出 v_q(N)≥2。 -/
theorem q_sq_dvd_of_topLineQ_both {q r a b c : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hq2 : q ≠ 2)
    (hb : 2 ≤ b)
    {X Y : Finset (CRTBox.Crt 2 q r a b c)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hLX : TopLineQ X) (hLY : TopLineQ Y) :
    q ^ 2 ∣ X.card := by
  have hcop : Nat.Coprime q (2 ^ a * r ^ c) := by
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_right a
    · exact ((Nat.coprime_primes hq hr).mpr hqr).pow_right c
  have h := PureListReflection.pureCount_add_le_padicValNat hq hcop
    (spectralPair_swap23 hs) (hX.image _) (d := 1) (by omega)
  have hm1 : 1 ≤ pureCount (X.image (axisSwap23 2 q r a b c)) 1 :=
    one_le_pureCount_of_pureMark_one
      (pureMark_one_of_topLineQ hq (by omega) hs.symm hLY) le_rfl
  have hm2 : 1 ≤ pureCount (Y.image (axisSwap23 2 q r a b c)) (b - 1) :=
    one_le_pureCount_of_pureMark_one
      (pureMark_one_of_topLineQ hq (by omega) hs hLX) (by omega)
  rw [Finset.card_image_of_injective _
    (axisSwap23 2 q r a b c).injective] at h
  have hval : 2 ≤ padicValNat q X.card := by omega
  exact dvd_trans (pow_dvd_pow q hval) (pow_padicValNat_dvd)

/-- 公共线障碍 r 版：两岸 top-r 线且 c≥2 ⇒ r²∣N。 -/
theorem r_sq_dvd_of_topLineR_both {q r a b c : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hr2 : r ≠ 2)
    (hc : 2 ≤ c)
    {X Y : Finset (CRTBox.Crt 2 q r a b c)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hLX : TopLineR X) (hLY : TopLineR Y) :
    r ^ 2 ∣ X.card := by
  have hcop : Nat.Coprime r (2 ^ a * q ^ b) := by
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right a
    · exact ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)).pow_right b
  have h := PureListReflection.pureCount_add_le_padicValNat hr hcop
    hs hX (d := 1) (by omega)
  have hm1 : 1 ≤ pureCount X 1 :=
    one_le_pureCount_of_pureMark_one
      (pureMark_one_of_topLineR hr (by omega) hs.symm hLY) le_rfl
  have hm2 : 1 ≤ pureCount Y (c - 1) :=
    one_le_pureCount_of_pureMark_one
      (pureMark_one_of_topLineR hr (by omega) hs hLX) (by omega)
  have hval : 2 ≤ padicValNat r X.card := by omega
  exact dvd_trans (pow_dvd_pow r hval) (pow_padicValNat_dvd)

/-- B1 中混合线不可能（b≥2）：q²∣N=q·r^f 与 q≠r 矛盾。
这正是 note-172 §3 排除 note-115 分支 3 的一步。 -/
theorem not_mixedLines_of_card_q_mul_pow {q r a b c f : ℕ}
    [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hq2 : q ≠ 2)
    (hb : 2 ≤ b)
    {X Y : Finset (CRTBox.Crt 2 q r a b c)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hcard : X.card = q * r ^ f) :
    ¬ MixedLines X Y := by
  rintro ⟨hLX, -, hLY, -⟩
  have h2 := q_sq_dvd_of_topLineQ_both hq hr hqr hq2 hb hs hX hLX hLY
  rw [hcard] at h2
  have h3 : q ∣ r ^ f := by
    have h4 : q * q ∣ q * r ^ f := by
      have : q ^ 2 = q * q := by ring
      rwa [this] at h2
    exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h4
  rcases (Nat.Prime.dvd_of_dvd_pow hq h3) with h5
  exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h5)

/-! ## 图形终端与二元×单奇轴 -/

/-- 满奇群图形：N=q^b·r^c 且奇 ⇒ H 投影双射，两岸以整个二元
因子铺砌（note-172 §4 v=b 终端的一般 a 版）。 -/
theorem tiles_of_card_eq_odd_card {q r a b c : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    {X Y : Finset (CRTBox.Crt 2 q r a b c)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hcard : X.card = q ^ b * r ^ c) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  have hodd : Odd X.card := by
    rw [hcard]
    exact Odd.mul (Odd.pow (hq.odd_of_ne_two hq2))
      (Odd.pow (hr.odd_of_ne_two hr2))
  have hbij : ∀ Z : Finset (CRTBox.Crt 2 q r a b c),
      Z.Nonempty → Z.card = q ^ b * r ^ c →
      (∃ W, IsSpectralPair Z W) →
      Function.Bijective (fun z : Z => z.val.2) := by
    intro Z hZ hZcard ⟨W, hZW⟩
    have hoddZ : Odd Z.card := by
      rw [hZcard]
      exact Odd.mul (Odd.pow (hq.odd_of_ne_two hq2))
        (Odd.pow (hr.odd_of_ne_two hr2))
    have hinj := odd_snd_injective hq hr hq2 hr2 hZW hZ hoddZ
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro u v huv
      apply Subtype.ext
      apply hinj u.property v.property
      exact huv
    · simp [Fintype.card_coe, hZcard, Fintype.card_prod, ZMod.card]
  exact ⟨GraphTiling.crt_tiles_of_bijective_odd
      (hbij X hX hcard ⟨Y, hs⟩),
    GraphTiling.crt_tiles_of_bijective_odd
      (hbij Y hY (by rw [← hs.card_eq]; exact hcard) ⟨X, hs.symm⟩)⟩

/-- 二元×单奇轴、奇点数 ⇒ 两岸铺砌：q∤N 旁观者删 q；
q∣N 时 snd 投影单射（奇）+ 计数得 N=q 图形。 -/
theorem binary_one_odd_tiles {q a : ℕ} [NeZero q]
    (hq : q.Prime) (hq2 : q ≠ 2)
    {X Y : Finset (ZMod (2 ^ a) × ZMod (q ^ 1))}
    (hs : BranchCover.IsSpectralPair₂ X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hodd : Odd X.card) :
    BranchCover.Tiles₂ X ∧ BranchCover.Tiles₂ Y := by
  classical
  -- snd 投影单射（任意奇点数岸）：嵌入三轴 (2,q,q,a,1,0)。
  have hinj : ∀ Z : Finset (ZMod (2 ^ a) × ZMod (q ^ 1)),
      Z.Nonempty → Odd Z.card →
      (∃ W, BranchCover.IsSpectralPair₂ Z W) →
      Set.InjOn Prod.snd (↑Z : Set (ZMod (2 ^ a) × ZMod (q ^ 1))) := by
    intro Z hZ hoddZ ⟨W, hZW⟩
    have hs3 : IsSpectralPair
        (Z.image (fun z => (z.1, z.2, (0 : ZMod (q ^ 0)))))
        (W.image (fun z => (z.1, z.2, (0 : ZMod (q ^ 0))))) := by
      refine hZW.image _ _ embed_zero_injective.injOn
        embed_zero_injective.injOn (fun u _ v _ => ?_)
      simp only [productChar, CRTBridge.productChar₂, mul_zero,
        AddChar.map_zero_eq_one, mul_one]
    have hoddZ' : Odd (Z.image
        (fun z => (z.1, z.2, (0 : ZMod (q ^ 0))))).card := by
      rwa [Finset.card_image_of_injective _ embed_zero_injective]
    have hinj3 : Set.InjOn Prod.snd
        (↑(Z.image (fun z => (z.1, z.2, (0 : ZMod (q ^ 0))))) :
          Set (CRTBox.Crt 2 q q a 1 0)) :=
      odd_snd_injective hq hq hq2 hq2 hs3
        (hZ.image (fun z => (z.1, z.2, (0 : ZMod (q ^ 0))))) hoddZ'
    intro u hu v hv huv
    have h1 : (u.1, u.2, (0 : ZMod (q ^ 0)))
        = (v.1, v.2, (0 : ZMod (q ^ 0))) := by
      apply hinj3
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
      show (u.2, (0 : ZMod (q ^ 0))) = (v.2, 0)
      exact Prod.ext huv rfl
    injection h1 with h1 h2
    exact Prod.ext h1 (congrArg Prod.fst h2)
  by_cases hqN : q ∣ X.card
  · have hcard : ∀ Z : Finset (ZMod (2 ^ a) × ZMod (q ^ 1)),
        Z.Nonempty → Odd Z.card → q ∣ Z.card →
        (∃ W, BranchCover.IsSpectralPair₂ Z W) → Z.card = q := by
      intro Z hZ hoddZ hqZ hZW
      have hle : Z.card ≤ q := by
        have h1 : (Z.image Prod.snd).card = Z.card :=
          Finset.card_image_of_injOn (hinj Z hZ hoddZ hZW)
        have h2 : (Z.image Prod.snd).card
            ≤ Fintype.card (ZMod (q ^ 1)) :=
          Finset.card_le_univ _
        simp [ZMod.card] at h2
        omega
      obtain ⟨t, ht⟩ := hqZ
      have htpos : 0 < t := by
        rcases Nat.eq_zero_or_pos t with rfl | h
        · have hpos := Finset.card_pos.mpr hZ
          rw [mul_zero] at ht
          omega
        · exact h
      have : t ≤ 1 := by
        rw [ht] at hle
        nlinarith [hq.pos]
      interval_cases t
      · simp at ht; exact ht
    have htiles : ∀ Z : Finset (ZMod (2 ^ a) × ZMod (q ^ 1)),
        Z.Nonempty → Odd Z.card → q ∣ Z.card →
        (∃ W, BranchCover.IsSpectralPair₂ Z W) →
        BranchCover.Tiles₂ Z := by
      intro Z hZ hoddZ hqZ hZW
      have hZcard := hcard Z hZ hoddZ hqZ hZW
      have hinjZ := hinj Z hZ hoddZ hZW
      -- 补集 = 整个二元因子 × {0}。
      apply ReflectDigit.tiles_of_bijective_sum
        (T := Finset.univ ×ˢ {0})
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      constructor
      · intro u v huv
        have hsnd : u.1.val.2 = v.1.val.2 := by
          have hu2 : u.2.val.2 = 0 :=
            Finset.mem_singleton.mp (Finset.mem_product.mp
              u.2.property).2
          have hv2 : v.2.val.2 = 0 :=
            Finset.mem_singleton.mp (Finset.mem_product.mp
              v.2.property).2
          have h := congrArg Prod.snd huv
          simpa [hu2, hv2] using h
        have hx : u.1 = v.1 := Subtype.ext
          (hinjZ u.1.property v.1.property hsnd)
        have ht : u.2 = v.2 := by
          apply Subtype.ext
          have h2 : u.1.val + u.2.val = v.1.val + v.2.val := huv
          rw [hx] at h2
          exact add_left_cancel h2
        exact Prod.ext hx ht
      · simp only [Fintype.card_prod, Fintype.card_coe, hZcard,
          Finset.card_product, Finset.card_univ, Finset.card_singleton,
          ZMod.card, pow_one, mul_one]
        ring
    exact ⟨htiles X hX hodd hqN ⟨Y, hs⟩,
      htiles Y hY (by rwa [← hs.card_eq]) (by rwa [← hs.card_eq])
        ⟨X, spectralPair₂_symm hs⟩⟩
  · exact tiles₂_of_spectator_snd Nat.prime_two hq (by
      intro h
      exact hq2 h.symm) hq2 hs hX hY hqN


/-- 删第三奇轴后剩二元×C_q、奇点数 ⇒ 两岸铺砌（B2 的 r∤N 路线，
也是 B1 b=c=1、f=0 的路线）。 -/
theorem tiles_of_spectator_third_binary_one {q r a c : ℕ}
    [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    {X Y : Finset (CRTBox.Crt 2 q r a 1 c)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hodd : Odd X.card) (hN : ¬ r ∣ X.card) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  classical
  have hcop : Nat.Coprime r (2 ^ a * q ^ 1) := by
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right a
    · simpa using (Nat.coprime_primes hr hq).mpr (Ne.symm hqr)
  obtain ⟨hs0, -, -, hinjX, hinjY⟩ := spectator_delete_third
    hr hr2 hcop c hs hN
  have hs2 := spectralPair₂_of_projThird hs0
  have himg : ∀ Z : Finset (CRTBox.Crt 2 q r a 1 c),
      (Z.image projThird).image projTwo = Z.image projTwo := by
    intro Z
    rw [Finset.image_image]
    apply Finset.image_congr
    intro z _
    rfl
  have hcardX : ((X.image projThird).image projTwo).card = X.card := by
    rw [himg, Finset.card_image_of_injOn
      (injOn_projTwo_of_injOn_projThird hinjX)]
  obtain ⟨htX, htY⟩ := binary_one_odd_tiles hq hq2 hs2
    ((hX.image _).image _) ((hY.image _).image _)
    (by rw [hcardX]; exact hodd)
  rw [himg X] at htX
  rw [himg Y] at htY
  exact ⟨tiles_of_tiles_projTwo
      (injOn_projTwo_of_injOn_projThird hinjX) htX,
    tiles_of_tiles_projTwo
      (injOn_projTwo_of_injOn_projThird hinjY) htY⟩

/-- **B1 的 b=c=1 全证**：f=0 删 r 图形、f=1 满奇群图形、
f≥2 与奇投影单射计数矛盾。 -/
theorem binaryOddQr_b_c_eq_one {q r a f : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hqr : q < r) (hq2 : q ≠ 2)
    {X Y : Finset (CRTBox.Crt 2 q r a 1 1)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hcard : X.card = q * r ^ f) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  have hr2 : r ≠ 2 := by
    intro h
    subst h
    have := hq.two_le
    omega
  rcases Nat.lt_trichotomy f 1 with hf | hf | hf
  · interval_cases f
    apply tiles_of_spectator_third_binary_one hq hr (ne_of_lt hqr)
      hq2 hr2 hs hX hY
    · rw [hcard]
      simpa using hq.odd_of_ne_two hq2
    · rw [hcard]
      simp only [pow_zero, mul_one]
      intro hdvd
      exact (ne_of_lt hqr) ((Nat.prime_dvd_prime_iff_eq hr hq).mp
        hdvd).symm
  · subst hf
    apply tiles_of_card_eq_odd_card hq hr hq2 hr2 hs hX hY
    rw [hcard]
    simp [pow_one]
  · exfalso
    have hodd : Odd X.card := by
      rw [hcard]
      exact Odd.mul (hq.odd_of_ne_two hq2)
        (Odd.pow (hr.odd_of_ne_two hr2))
    have hinj := odd_snd_injective hq hr hq2 hr2 hs hX hodd
    have hle : X.card ≤ q * r := by
      have h1 : (X.image Prod.snd).card = X.card :=
        Finset.card_image_of_injOn hinj
      have h2 : (X.image Prod.snd).card
          ≤ Fintype.card (ZMod (q ^ 1) × ZMod (r ^ 1)) :=
        Finset.card_le_univ _
      simp [Fintype.card_prod, ZMod.card] at h2
      omega
    rw [hcard] at hle
    have h3 : r ^ f ≤ r := by
      exact Nat.le_of_mul_le_mul_left hle hq.pos
    have h4 : r ^ 2 ≤ r ^ f :=
      Nat.pow_le_pow_right hr.pos hf
    have h5 : r < r ^ 2 := by
      nth_rewrite 1 [← pow_one r]
      exact Nat.pow_lt_pow_right hr.one_lt (by norm_num)
    omega

/-- **B2 的 c=1 全证**，且一般 c 下 r∤N 时闭合：
删 r 剩二元×C_q；c=1 且 q∤N 时交换轴删 q；
c=1 且 q,r 都整除 N 时满奇群图形。 -/
theorem binaryOneOdd_c_eq_one {q r a : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hqr : q < r) (hq2 : q ≠ 2)
    {X Y : Finset (CRTBox.Crt 2 q r a 1 1)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hodd : Odd X.card) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  have hr2 : r ≠ 2 := by
    intro h
    subst h
    have := hq.two_le
    omega
  by_cases hrN : r ∣ X.card
  · by_cases hqN : q ∣ X.card
    · -- qr∣N 且 H 单射 N≤qr ⇒ N=qr 图形。
      have hinj := odd_snd_injective hq hr hq2 hr2 hs hX hodd
      have hle : X.card ≤ q * r := by
        have h1 : (X.image Prod.snd).card = X.card :=
          Finset.card_image_of_injOn hinj
        have h2 : (X.image Prod.snd).card
            ≤ Fintype.card (ZMod (q ^ 1) × ZMod (r ^ 1)) :=
          Finset.card_le_univ _
        simp [Fintype.card_prod, ZMod.card] at h2
        omega
      have hcard : X.card = q * r := by
        obtain ⟨t, ht⟩ := (Nat.Coprime.mul_dvd_of_dvd_of_dvd
          ((Nat.coprime_primes hq hr).mpr (ne_of_lt hqr)) hqN hrN)
        have htpos : 0 < t := by
          rcases Nat.eq_zero_or_pos t with rfl | h
          · rw [mul_zero] at ht
            have hpos := Finset.card_pos.mpr hX
            omega
          · exact h
        have ht1 : t ≤ 1 := by
          rw [ht] at hle
          nlinarith [hq.pos, hr.pos]
        interval_cases t
        simpa using ht
      apply tiles_of_card_eq_odd_card hq hr hq2 hr2 hs hX hY
      rw [hcard]
      simp [pow_one]
    · -- 交换轴后删 q（第三轴），剩二元×C_r。
      have hcardX : (X.image (axisSwap23 2 q r a 1 1)).card = X.card :=
        Finset.card_image_of_injective _
          (axisSwap23 2 q r a 1 1).injective
      obtain ⟨htX, htY⟩ := tiles_of_spectator_third_binary_one
        hr hq (Ne.symm (ne_of_lt hqr)) hr2 hq2
        (spectralPair_swap23 hs) (hX.image _) (hY.image _)
        (by rw [hcardX]; exact hodd)
        (by rw [hcardX]; exact hqN)
      exact ⟨tiles_swap23_iff.mpr htX, tiles_swap23_iff.mpr htY⟩
  · exact tiles_of_spectator_third_binary_one hq hr (ne_of_lt hqr)
      hq2 hr2 hs hX hY hodd hrN

/-- B2 一般 c、r∤N 闭合（删 r 剩二元×C_q 奇点数）。 -/
theorem binaryOneOdd_of_not_dvd_r {q r a c : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hqr : q < r) (hq2 : q ≠ 2)
    {X Y : Finset (CRTBox.Crt 2 q r a 1 c)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hodd : Odd X.card) (hN : ¬ r ∣ X.card) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  have hr2 : r ≠ 2 := by
    intro h
    subst h
    have := hq.two_le
    omega
  exact tiles_of_spectator_third_binary_one hq hr (ne_of_lt hqr)
    hq2 hr2 hs hX hY hodd hN

/-! ## 精确剩余签名与装配

B1 只剩 b≥2（b=1 是 B2 形状，点数 q·r^f 为奇）；
B2 只剩 c≥2 且 r∣N（c=1 全证、r∤N 全证）。
剩余部分的纸稿路线与缺口：
* B1 b≥2：note-115 正常形三择一（同尺寸切割 / 字面周期 /
  混合线）；混合线已由 `not_mixedLines_of_card_q_mul_pow` 排除；
  切割与周期商的公共补集 carry 在 note-117 §2、note-118 §4，
  依赖 note-109/111/112/113/114 的低十字与反射机械，
  项目内无 Lean 对应物。
* B2 c≥2、r∣N：note-121 的 P-packet 秩一相干性与二元标签
  一致性，依赖 note-115 正常形与 note-120 packet 事实，
  项目内无 Lean 对应物。
故以下两个 Gap 是最小卡点签名：输入输出与端点同型，
只删去已证子情形；供给任一 Gap（连同 B2）即得端点签名，
但 Gap 本身未证明，不标为端点已证。 -/

/-- B1 剩余：b≥2，或端点签名未排除的 q=2（纸稿 B1 中 q 为奇素数，
分支上下文 p=2<q 保证；签名本身须另行覆盖）。 -/
def BinaryOddQrRemainingGap : Prop :=
  ∀ (q r a b c f : ℕ) [NeZero q] [NeZero r],
    q.Prime → r.Prime → q < r → 0 < a → (q = 2 ∨ 2 ≤ b) → 0 < c →
    ∀ X Y : Finset (CRTBox.Crt 2 q r a b c),
      X.Nonempty → Y.Nonempty → IsSpectralPair X Y →
      X.card = q * r ^ f →
      CRTBox.Tiles X ∧ CRTBox.Tiles Y

/-- B2 剩余：c≥2 且 r∣N，或 q=2（同上）。 -/
def BinaryOneOddRemainingGap : Prop :=
  ∀ (q r a c : ℕ) [NeZero q] [NeZero r],
    q.Prime → r.Prime → q < r → 0 < a →
    ∀ X Y : Finset (CRTBox.Crt 2 q r a 1 c),
      X.Nonempty → Y.Nonempty → IsSpectralPair X Y →
      Odd X.card → (q = 2 ∨ (2 ≤ c ∧ r ∣ X.card)) →
      CRTBox.Tiles X ∧ CRTBox.Tiles Y

/-- B2 端点 ⇐ B2 剩余（c=1 与 r∤N 已证）。 -/
theorem binaryOneOddExponentEndpoint_of_remaining
    (hgap : BinaryOneOddRemainingGap) :
    BranchCover.BinaryOneOddExponentEndpoint := by
  intro q r a c _ _ hq hr hqr ha hc X Y hX hY hs hodd
  by_cases hq2 : q = 2
  · exact hgap q r a c hq hr hqr ha X Y hX hY hs hodd (Or.inl hq2)
  · by_cases hc1 : c = 1
    · subst hc1
      exact binaryOneOdd_c_eq_one hq hr hqr hq2 hs hX hY hodd
    · by_cases hrN : r ∣ X.card
      · exact hgap q r a c hq hr hqr ha X Y hX hY hs hodd
          (Or.inr ⟨by omega, hrN⟩)
      · exact binaryOneOdd_of_not_dvd_r hq hr hqr hq2 hs hX hY hodd hrN

/-- B1 端点 ⇐ B1 剩余 + B2 端点（b=1 时点数奇，B2 形状）。 -/
theorem binaryOddQrEndpoint_of_remaining
    (hgap : BinaryOddQrRemainingGap)
    (hB2 : BranchCover.BinaryOneOddExponentEndpoint) :
    BranchCover.BinaryOddQrEndpoint := by
  intro q r a b c f _ _ hq hr hqr ha hb hc X Y hX hY hs hcard
  by_cases hq2 : q = 2
  · exact hgap q r a b c f hq hr hqr ha (Or.inl hq2) hc X Y hX hY hs
      hcard
  · by_cases hb1 : b = 1
    · subst hb1
      apply hB2 q r a c hq hr hqr ha hc X Y hX hY hs
      rw [hcard]
      have hr2 : r ≠ 2 := by
        intro h
        subst h
        have := hq.two_le
        omega
      exact Odd.mul (hq.odd_of_ne_two hq2)
        (Odd.pow (hr.odd_of_ne_two hr2))
    · exact hgap q r a b c f hq hr hqr ha (Or.inr (by omega)) hc
        X Y hX hY hs hcard

#print axioms pureMark_one_of_topLineQ
#print axioms q_sq_dvd_of_topLineQ_both
#print axioms r_sq_dvd_of_topLineR_both
#print axioms not_mixedLines_of_card_q_mul_pow
#print axioms tiles_of_card_eq_odd_card
#print axioms binary_one_odd_tiles
#print axioms tiles_of_spectator_third_binary_one
#print axioms binaryOddQr_b_c_eq_one
#print axioms binaryOneOdd_c_eq_one
#print axioms binaryOneOdd_of_not_dvd_r
#print axioms binaryOneOddExponentEndpoint_of_remaining
#print axioms binaryOddQrEndpoint_of_remaining

end PaqBRC.Binary
