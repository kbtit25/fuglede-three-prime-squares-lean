module

public import PaqBRC.BinaryEndpoints
public import PaqBRC.ActiveSupply

@[expose] public section

/-!
# v7 子任务2：Song–Wang 两素数端点精确子结论 + B1/B2 替代路线

纸稿/文献：Song–Wang, *Fuglede's conjecture holds on Z_{p^a q^b}*,
arXiv:2611.38476v1（摘要核对存 `refs/song-wang-2611.38476-abstract.md`；
PDF 全文取回失败 HTTP 429，本文件不搬整篇、不以定理名当公理）；
note-172 §§1–4（水平范数/纯阶表反射、inactive 删除、§3 二元形状）、
note-115（混合线正常形）、note-117 §1（公共线障碍）、note-118
（奇区间）、note-121（B2）、note-114（供给目录实际存在，与任务
描述「缺 109/111–114/120」不符，此处如实标注；109/111/112/113/120
仍缺）。

原始输入：两轴/三轴普通谱对、素数与点数条件逐定理写明；不预设
纤维规则、补集已知、点数整除群阶或纯阶表先满。

证明产物（无条件子结论，均为已有机械的新组装）：
* **纯表全满 ⇒ Support**：三轴谱对若对岸 q、r 两轴纯阶表全满，
  则 `CRTBox.Support X Y`（q/r 差由全满表分离；同 H 的 p 差由
  `pureMark_of_same_H` 分离）。纯表全满由点数下界
  `N > p^A·r^C·q^(B-1)`（ resp. r 版）经
  `FiberSaturation.card_le_of_pureCount` 迫出。
* **两素数大点数端点（新情形）**：`N > p^a·q^(b-1)` 或
  `N > q^b·p^(a-1)` 时两岸铺砌（哑轴指数 0，r 表空真全满）。
  这在 v6 的旁观者/饱和/a=b=1 之外：如 a=b=2、p,q 均整除 N
  且 N>p²q 的剩余情形由此闭合。剩余缺口随之收缩为
  `SongWangCoreGap`（两下界同时失败），且已证
  `SongWangCoreGap → SongWangRemainingGap`。
* **极小反例约化阶段（阈值 trim）**：q 奇、N=q^f·M、q∤M、
  p^a<q·M、f≤b 时，inactive 删除迭代（`trim_to_f_of_threshold`）
  给出指数 f 的真实谱对、同点数、两岸铺砌（f≥1 时由大点数
  端点，f=0 时一轴端点）。原集铺砌的提回仍缺共同补集供给，
  不冒充已接。
* **B2 大点数子情形**（c≥2、r∣N 含在内）：点数同时超过
  q、r 两轴全满下界时两岸铺砌。B1 b≥2 时 q 表全满被
  v_q(N)=1 排除（纯计数 ≤ 赋值），该路线对 B1 空转，
  精确缺口签名见文末注释与 `BinaryEndpoints` 的剩余 Gap。

下一站：`SongWangCoreGap` 本体（Song–Wang 极大谱对/带权投影
分母限制/吸收自由性，或等价的共同补集 canonical 供给归纳）；
B1 b≥2 需 note-109/111/112/113 的低十字与反射机械
（note-114 已供给但其证明依赖 109/112/113），B2 c≥2∧r∣N
需 note-120 packet 事实 + note-115 正常形形式化。
-/

namespace PaqBRC.TwoPrimeV7

open Finset PaqBRC.PrefixRankNorm PaqBRC.FiberSaturation PaqBRC.TwoPrime

/-! ## PureZero（CRTBox 轴形式）↔ PureMark（第三轴形式）翻译 -/

theorem pureZero_axis_two_iff {p q r A B C : ℕ} [NeZero p] [NeZero q]
    [NeZero r] {Y : Finset (CRTBox.Crt p q r A B C)} {k : ℕ} :
    CRTBox.PureZero Y 2 k ↔ PureMark Y k := by
  rw [CRTBox.pureZero_iff]
  rfl

theorem pureZero_axis_one_iff {p q r A B C : ℕ} [NeZero p] [NeZero q]
    [NeZero r] {Y : Finset (CRTBox.Crt p q r A B C)} {k : ℕ} :
    CRTBox.PureZero Y 1 k ↔
      PureMark (Y.image (axisSwap23 p q r A B C)) k := by
  rw [CRTBox.pureZero_iff]
  unfold PureMark
  rw [Finset.sum_image (fun x _ z _ h =>
    (axisSwap23 p q r A B C).injective h)]
  rfl

theorem pureZero_axis_zero_iff {p q r A B C : ℕ} [NeZero p] [NeZero q]
    [NeZero r] {Y : Finset (CRTBox.Crt p q r A B C)} {k : ℕ} :
    CRTBox.PureZero Y 0 k ↔
      PureMark (Y.image (axisRotate p q r A B C)) k := by
  rw [CRTBox.pureZero_iff]
  unfold PureMark
  rw [Finset.sum_image (fun x _ z _ h =>
    (axisRotate p q r A B C).injective h)]
  rfl

/-! ## 纯表全满：定义与点数下界供给 -/

/-- q 轴（第二轴）纯阶表全满：每层 `1≤k≤B` 都是纯零点。 -/
def FullAxisOne {p q r A B C : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (Y : Finset (CRTBox.Crt p q r A B C)) : Prop :=
  ∀ k, 1 ≤ k → k ≤ B → CRTBox.PureZero Y 1 k

/-- r 轴（第三轴）纯阶表全满。 -/
def FullAxisTwo {p q r A B C : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (Y : Finset (CRTBox.Crt p q r A B C)) : Prop :=
  ∀ k, 1 ≤ k → k ≤ C → CRTBox.PureZero Y 2 k

/-- 纯计数达到指数 ⇒ 每层皆标记（`pureMarks ⊆ Icc 1 B` 计数相等）。 -/
theorem pureMark_of_pureCount_eq {m n ℓ B : ℕ} [NeZero m] [NeZero n]
    [NeZero ℓ] {Z : Finset (G m n ℓ B)}
    (h : pureCount Z B = B) {k : ℕ} (hk1 : 1 ≤ k) (hkB : k ≤ B) :
    PureMark Z k := by
  have hsub : pureMarks Z B ⊆ Finset.Icc 1 B := by
    intro j hj
    exact Finset.mem_Icc.mpr (mem_pureMarks.mp hj).1
  have heq : pureMarks Z B = Finset.Icc 1 B := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Nat.card_Icc]
    unfold pureCount at h
    omega
  have : k ∈ pureMarks Z B := by
    rw [heq]
    exact Finset.mem_Icc.mpr ⟨hk1, hkB⟩
  exact (mem_pureMarks.mp this).2

/-- **r 表全满的点数供给**：`N > p^A·q^B·r^(C-1)` ⇒ 对岸 r 纯表全满。
路线：`card_le_of_pureCount` 给 `N ≤ p^A q^B r^(pureCount Y C)`，
纯计数 ≤C 且下界排除 ≤C-1。 -/
theorem fullAxisTwo_of_card_gt {p q r A B C : ℕ} [NeZero p] [NeZero q]
    [NeZero r] (hr : r.Prime) (hC : 1 ≤ C)
    {X Y : Finset (CRTBox.Crt p q r A B C)}
    (hs : IsSpectralPair X Y)
    (hN : p ^ A * q ^ B * r ^ (C - 1) < X.card) :
    FullAxisTwo Y := by
  have hle := card_le_of_pureCount (m := p ^ A) (n := q ^ B) (ℓ := r)
    (B := C) hr hs
  have hpc_le : pureCount Y C ≤ C := pureCount_le Y
  have hpc : pureCount Y C = C := by
    by_contra hne
    have hlt : pureCount Y C ≤ C - 1 := by omega
    have hpow : r ^ pureCount Y C ≤ r ^ (C - 1) :=
      Nat.pow_le_pow_right hr.pos hlt
    have : X.card ≤ p ^ A * q ^ B * r ^ (C - 1) :=
      le_trans hle (Nat.mul_le_mul_left _ hpow)
    omega
  intro k hk1 hkC
  rw [pureZero_axis_two_iff]
  exact pureMark_of_pureCount_eq hpc hk1 hkC

/-- **q 表全满的点数供给**（交换第二、三轴后同上）。 -/
theorem fullAxisOne_of_card_gt {p q r A B C : ℕ} [NeZero p] [NeZero q]
    [NeZero r] (hq : q.Prime) (hB : 1 ≤ B)
    {X Y : Finset (CRTBox.Crt p q r A B C)}
    (hs : IsSpectralPair X Y)
    (hN : p ^ A * r ^ C * q ^ (B - 1) < X.card) :
    FullAxisOne Y := by
  have hs' := spectralPair_swap23 hs
  have hle := card_le_of_pureCount (m := p ^ A) (n := r ^ C) (ℓ := q)
    (B := B) hq hs'
  rw [Finset.card_image_of_injective _
    (axisSwap23 p q r A B C).injective] at hle
  have hpc_le : pureCount (Y.image (axisSwap23 p q r A B C)) B ≤ B :=
    pureCount_le _
  have hpc : pureCount (Y.image (axisSwap23 p q r A B C)) B = B := by
    by_contra hne
    have hlt : pureCount (Y.image (axisSwap23 p q r A B C)) B ≤ B - 1 := by
      omega
    have hpow : q ^ pureCount (Y.image (axisSwap23 p q r A B C)) B
        ≤ q ^ (B - 1) := Nat.pow_le_pow_right hq.pos hlt
    have : X.card ≤ p ^ A * r ^ C * q ^ (B - 1) :=
      le_trans hle (Nat.mul_le_mul_left _ hpow)
    omega
  intro k hk1 hkB
  rw [pureZero_axis_one_iff]
  exact pureMark_of_pureCount_eq hpc hk1 hkB

#print axioms pureZero_axis_two_iff
#print axioms pureZero_axis_one_iff
#print axioms pureZero_axis_zero_iff
#print axioms pureMark_of_pureCount_eq
#print axioms fullAxisTwo_of_card_gt
#print axioms fullAxisOne_of_card_gt


/-! ## 纯表全满 ⇒ Support ⇒ 铺砌（三轴） -/

/-- 素数幂轴上不同两点的差阶是素数的正幂。 -/
theorem exists_order_pow_of_ne {ℓ B : ℕ} (hℓ : ℓ.Prime)
    {u v : ZMod (ℓ ^ B)} (h : u ≠ v) :
    ∃ k, 1 ≤ k ∧ k ≤ B ∧ addOrderOf (u - v) = ℓ ^ k := by
  haveI : NeZero (ℓ ^ B) := ⟨pow_ne_zero B hℓ.ne_zero⟩
  have hdvd : addOrderOf (u - v) ∣ ℓ ^ B := by
    have h1 := addOrderOf_dvd_card (x := u - v)
    rwa [ZMod.card] at h1
  obtain ⟨k, hkB, hk⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
  refine ⟨k, ?_, hkB, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exfalso
    simp only [pow_zero] at hk
    have h1 : (1 : ℕ) • (u - v) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hk])
    simp at h1
    exact h (sub_eq_zero.mp h1)
  · exact hpos

/-- **Support 组装**：对岸 q、r 两轴纯表全满 ⇒ `Support X Y`。
q 差、r 差由全满表分离；q、r 皆同而 p 差时，同 H 正交给出
对岸纯 p 标记（`pureMark_of_same_H`，轮换轴后）。 -/
theorem support_of_fullAxisOne_axisTwo {p q r A B C : ℕ}
    [NeZero p] [NeZero q] [NeZero r] (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime)
    {X Y : Finset (CRTBox.Crt p q r A B C)}
    (hs : IsSpectralPair X Y)
    (h1 : FullAxisOne Y) (h2 : FullAxisTwo Y) :
    CRTBox.Support X Y := by
  rw [CRTBox.support_iff]
  intro x hx z hz hne
  by_cases hqeq : x.2.1 = z.2.1
  · by_cases hreq : x.2.2 = z.2.2
    · have hpeq : x.1 ≠ z.1 := by
        intro h
        exact hne (Prod.ext h (Prod.ext hqeq hreq))
      obtain ⟨t, ht1, htA, htord⟩ := exists_order_pow_of_ne hp hpeq
      refine ⟨0, t, ht1, by simpa [CRTBox.axes] using htA, ?_, ?_⟩
      · show addOrderOf (x.1 - z.1) = p ^ t
        exact htord
      · rw [pureZero_axis_zero_iff]
        have hs' := spectralPair_rotate hs
        have hx' : axisRotate p q r A B C x
            ∈ X.image (axisRotate p q r A B C) :=
          Finset.mem_image.mpr ⟨x, hx, rfl⟩
        have hz' : axisRotate p q r A B C z
            ∈ X.image (axisRotate p q r A B C) :=
          Finset.mem_image.mpr ⟨z, hz, rfl⟩
        have hne' : axisRotate p q r A B C x
            ≠ axisRotate p q r A B C z :=
          fun h => hne ((axisRotate p q r A B C).injective h)
        exact pureMark_of_same_H hp hs' hx' hz' hne' hqeq hreq ht1 htA htord
    · obtain ⟨k, hk1, hkC, hkord⟩ := exists_order_pow_of_ne hr hreq
      refine ⟨2, k, hk1, by simpa [CRTBox.axes] using hkC, ?_, h2 k hk1 hkC⟩
      show addOrderOf (x.2.2 - z.2.2) = r ^ k
      exact hkord
  · obtain ⟨k, hk1, hkB, hkord⟩ := exists_order_pow_of_ne hq hqeq
    refine ⟨1, k, hk1, by simpa [CRTBox.axes] using hkB, ?_, h1 k hk1 hkB⟩
    show addOrderOf (x.2.1 - z.2.1) = q ^ k
    exact hkord

/-- 两岸 q、r 纯表皆全满 ⇒ 两岸铺砌（SupportNoSize 终端）。 -/
theorem tiles_both_of_fullAxisOne_axisTwo {p q r A B C : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (CRTBox.Crt p q r A B C)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    (h1Y : FullAxisOne Y) (h2Y : FullAxisTwo Y)
    (h1X : FullAxisOne X) (h2X : FullAxisTwo X) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  have hprime : ∀ i, Nat.Prime (CRTBox.axes p q r i) := by
    intro i
    fin_cases i
    · simpa [CRTBox.axes] using hp
    · simpa [CRTBox.axes] using hq
    · simpa [CRTBox.axes] using hr
  have hinj := BranchCover.axes_injective_of_ne hpq hpr hqr
  exact ⟨CRTBox.tiles_of_support_no_size hprime hinj hX hs.card_eq
      (support_of_fullAxisOne_axisTwo hp hq hr hs h1Y h2Y),
    CRTBox.tiles_of_support_no_size hprime hinj hY hs.card_eq.symm
      (support_of_fullAxisOne_axisTwo hp hq hr hs.symm h1X h2X)⟩

/-- **三轴大点数端点**：点数同时超过 q、r 两轴全满下界 ⇒ 两岸铺砌。 -/
theorem tiles_both_of_card_gt_axisOneTwo {p q r A B C : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hB : 1 ≤ B) (hC : 1 ≤ C)
    {X Y : Finset (CRTBox.Crt p q r A B C)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hN1 : p ^ A * r ^ C * q ^ (B - 1) < X.card)
    (hN2 : p ^ A * q ^ B * r ^ (C - 1) < X.card) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  have hcardY : Y.card = X.card := hs.card_eq.symm
  exact tiles_both_of_fullAxisOne_axisTwo hp hq hr hpq hpr hqr hs hX hY
    (fullAxisOne_of_card_gt hq hB hs hN1)
    (fullAxisTwo_of_card_gt hr hC hs hN2)
    (fullAxisOne_of_card_gt hq hB hs.symm (hcardY ▸ hN1))
    (fullAxisTwo_of_card_gt hr hC hs.symm (hcardY ▸ hN2))

#print axioms exists_order_pow_of_ne
#print axioms support_of_fullAxisOne_axisTwo
#print axioms tiles_both_of_fullAxisOne_axisTwo
#print axioms tiles_both_of_card_gt_axisOneTwo

/-! ## 两素数大点数端点（v6 子情形之外的新情形） -/

/-- 两轴嵌入哑第三轴（指数 0）保持谱对。 -/
theorem spectralPair_embed_zero₂ {p q s a b : ℕ} [NeZero p] [NeZero q]
    [NeZero s]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hs : BranchCover.IsSpectralPair₂ X Y) :
    IsSpectralPair
      (X.image (fun x => ((x.1, x.2, 0) : CRTBox.Crt p q s a b 0)))
      (Y.image (fun x => ((x.1, x.2, 0) : CRTBox.Crt p q s a b 0))) := by
  refine hs.image _ _ embed_zero_injective.injOn
    embed_zero_injective.injOn (fun u _ v _ => ?_)
  simp only [productChar, CRTBridge.productChar₂, mul_zero,
    AddChar.map_zero_eq_one, mul_one]

/-- **两素数大点数端点（q 侧）**：`N > p^a·q^(b-1)` ⇒ 两岸铺砌。
哑轴 r 表空真全满，q 表由点数下界全满，Support 组装后走
`tiles₂_both_of_support₂`。不要求 p,q 是否整除 N、指数大小关系。 -/
theorem tiles₂_of_card_gt_snd {p q a b : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hs : BranchCover.IsSpectralPair₂ X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hN : p ^ a * q ^ (b - 1) < X.card) :
    BranchCover.Tiles₂ X ∧ BranchCover.Tiles₂ Y := by
  obtain ⟨s, hsge, hsprime⟩ := Nat.exists_infinite_primes (p + q + 1)
  haveI : NeZero s := ⟨hsprime.ne_zero⟩
  have hps : p ≠ s := by omega
  have hqs : q ≠ s := by omega
  have hs' := spectralPair_embed_zero₂ (s := s) hs
  have hcardX : (X.image (fun x => ((x.1, x.2, 0) :
      CRTBox.Crt p q s a b 0))).card = X.card :=
    Finset.card_image_of_injective _ embed_zero_injective
  have hcardY : (Y.image (fun x => ((x.1, x.2, 0) :
      CRTBox.Crt p q s a b 0))).card = X.card := by
    rw [Finset.card_image_of_injective _ embed_zero_injective,
      ← hs.card_eq]
  have hbound : ∀ Z : Finset (CRTBox.Crt p q s a b 0),
      Z.card = X.card → p ^ a * s ^ 0 * q ^ (b - 1) < Z.card := by
    intro Z hZ
    rw [hZ]
    simpa using hN
  have hfullY : FullAxisOne
      (Y.image (fun x => ((x.1, x.2, 0) : CRTBox.Crt p q s a b 0))) :=
    fullAxisOne_of_card_gt hq hb hs' (hbound _ hcardX)
  have hfullX : FullAxisOne
      (X.image (fun x => ((x.1, x.2, 0) : CRTBox.Crt p q s a b 0))) :=
    fullAxisOne_of_card_gt hq hb hs'.symm (hbound _ hcardY)
  have hvac : ∀ Z : Finset (CRTBox.Crt p q s a b 0), FullAxisTwo Z := by
    intro Z k hk1 hk0
    omega
  have hsupXY : BranchCover.Support₂ s X Y :=
    support_of_fullAxisOne_axisTwo hp hq hsprime hs' hfullY (hvac _)
  have hsupYX : BranchCover.Support₂ s Y X :=
    support_of_fullAxisOne_axisTwo hp hq hsprime hs'.symm hfullX (hvac _)
  exact BranchCover.tiles₂_both_of_support₂ hp hq hsprime hpq hps hqs
    hX hY hs.card_eq hsupXY hsupYX

/-- **两素数大点数端点（p 侧，镜像）**：`N > q^b·p^(a-1)`。 -/
theorem tiles₂_of_card_gt_fst {p q a b : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ha : 1 ≤ a)
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hs : BranchCover.IsSpectralPair₂ X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hN : q ^ b * p ^ (a - 1) < X.card) :
    BranchCover.Tiles₂ X ∧ BranchCover.Tiles₂ Y := by
  obtain ⟨htX, htY⟩ := tiles₂_of_card_gt_snd hq hp (Ne.symm hpq) ha
    (spectralPair₂_swap hs) (hX.image _) (hY.image _)
    (by rwa [Finset.card_image_of_injective _
      (swap₂ p q a b).injective])
  exact ⟨tiles₂_swap_iff.mpr htX, tiles₂_swap_iff.mpr htY⟩

#print axioms spectralPair_embed_zero₂
#print axioms tiles₂_of_card_gt_snd
#print axioms tiles₂_of_card_gt_fst

/-! ## 剩余缺口收缩：核心情形 -/

/-- **Song–Wang 核心缺口（未证明）**：v6 剩余情形再删去大点数
两情形后剩下的部分——两下界同时失败
`N ≤ p^a·q^(b-1) ∧ N ≤ q^b·p^(a-1)`。这是本文件之后
Song–Wang 本体需要补的最小剩余陈述（与极小反例约化中
「两阈值同时失败」的核心同型：阈值 q·M>p^a 在 v_q(N)=b 时
恰等价于大点数下界）。 -/
def SongWangCoreGap : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q],
    p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ∀ X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → Y.Nonempty → BranchCover.IsSpectralPair₂ X Y →
      ¬ (a = 1 ∧ b = 1) →
      ((p ≠ 2 ∧ q ≠ 2 ∧ p ∣ X.card ∧ q ∣ X.card) ∨
        (p = 2 ∧ q ∣ X.card) ∨ (q = 2 ∧ p ∣ X.card)) →
      X.card ≤ p ^ a * q ^ (b - 1) →
      X.card ≤ q ^ b * p ^ (a - 1) →
      BranchCover.Tiles₂ X ∧ BranchCover.Tiles₂ Y

/-- 核心缺口 ⇒ v6 剩余缺口（大点数情形本文件已证）。 -/
theorem songWangRemainingGap_of_coreGap (h : SongWangCoreGap) :
    SongWangRemainingGap := by
  intro p q a b _ _ hp hq hpq ha hb X Y hX hY hs hab hdiv
  by_cases hN1 : p ^ a * q ^ (b - 1) < X.card
  · exact tiles₂_of_card_gt_snd hp hq hpq hb hs hX hY hN1
  · by_cases hN2 : q ^ b * p ^ (a - 1) < X.card
    · exact tiles₂_of_card_gt_fst hp hq hpq ha hs hX hY hN2
    · exact h p q a b hp hq hpq ha hb X Y hX hY hs hab hdiv
        (Nat.le_of_not_lt hN1) (Nat.le_of_not_lt hN2)

/-- 核心缺口 ⇒ 完整两素数端点（经 v6 装配）。 -/
theorem songWangTwoPrime_of_coreGap (h : SongWangCoreGap) :
    BranchCover.SongWangTwoPrime :=
  songWangTwoPrime_of_remainingGap (songWangRemainingGap_of_coreGap h)

#print axioms songWangRemainingGap_of_coreGap
#print axioms songWangTwoPrime_of_coreGap


/-! ## 极小反例约化阶段：阈值 trim 到赋值指数 -/

/-- **阈值 trim 阶段（note-172 §2 的两素数形式）**：q 奇、
`N=q^f·M`、`q∤M`、阈值 `p^a<q·M`、`f≤b` 时，inactive 删除
迭代给出指数 `f` 处的真实两轴谱对、同点数、两岸铺砌
（f≥1 由大点数端点：`q^f·M>q^(f-1)·p^a`；f=0 由一轴端点）。
这是极小反例约化的一阶段：环境指数降到赋值。**原集**铺砌的
提回需要共同补集供给（`ActiveSupply.CanonicalFamilySupply`
在中间指数处），不在此冒充。 -/
theorem exists_trimmed_tiles₂_of_threshold {p q a b f M : ℕ}
    [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hq2 : q ≠ 2)
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hs : BranchCover.IsSpectralPair₂ X Y) (hX : X.Nonempty)
    (hN : X.card = q ^ f * M) (hM : ¬ q ∣ M)
    (hK : p ^ a < q * M) (hfB : f ≤ b) :
    ∃ X' Y' : Finset (ZMod (p ^ a) × ZMod (q ^ f)),
      X'.Nonempty ∧ Y'.Nonempty ∧
      BranchCover.IsSpectralPair₂ X' Y' ∧ X'.card = X.card ∧
      BranchCover.Tiles₂ X' ∧ BranchCover.Tiles₂ Y' := by
  classical
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  have hcop : Nat.Coprime q (p ^ a * p ^ 0) := by
    simpa using ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq)).pow_right a
  have hcardemb : (X.image embedSndAxis).card = X.card :=
    Finset.card_image_of_injective _ embedSndAxis_injective
  obtain ⟨X'', Y'', hs'', hcard'', hne'', -, -, -, -, -, -, -, -⟩ :=
    ActiveSupply.trim_to_f_of_threshold (r := q) (m := p ^ a)
      (n := p ^ 0) (E := b) (f := f) (M := M) hq hq2 hcop
      (spectralPair_embedSndAxis hs) (hX.image _)
      (by rw [hcardemb]; exact hN) hM (by simpa using hK) hfB
  -- 投影掉平凡中间坐标，得到两轴对。
  set proj : (ZMod (p ^ a) × ZMod (p ^ 0) × ZMod (q ^ f)) →
      ZMod (p ^ a) × ZMod (q ^ f) := fun u => (u.1, u.2.2) with hproj
  haveI : Subsingleton (ZMod (p ^ 0)) := by
    rw [pow_zero]; infer_instance
  have hinj : Set.InjOn proj (↑X'' : Set _) ∧
      Set.InjOn proj (↑Y'' : Set _) := by
    constructor <;> intro u _ v _ huv <;> rw [hproj] at huv <;>
      dsimp only at huv
    · exact Prod.ext (congrArg (fun w : ZMod (p ^ a) × ZMod (q ^ f) =>
          w.1) huv)
        (Prod.ext (Subsingleton.elim _ _)
          (congrArg (fun w : ZMod (p ^ a) × ZMod (q ^ f) => w.2) huv))
    · exact Prod.ext (congrArg (fun w : ZMod (p ^ a) × ZMod (q ^ f) =>
          w.1) huv)
        (Prod.ext (Subsingleton.elim _ _)
          (congrArg (fun w : ZMod (p ^ a) × ZMod (q ^ f) => w.2) huv))
  have hs' : BranchCover.IsSpectralPair₂ (X''.image proj)
      (Y''.image proj) := by
    refine hs''.image _ _ hinj.1 hinj.2 (fun u _ v _ => ?_)
    show CRTBridge.productChar₂ (u.1, u.2.2) (v.1, v.2.2)
        = productChar u v
    simp only [CRTBridge.productChar₂, productChar,
      show u.2.1 * v.2.1 = 0 from Subsingleton.elim _ _,
      AddChar.map_zero_eq_one, mul_one]
  have hcard' : (X''.image proj).card = X.card := by
    rw [Finset.card_image_of_injOn hinj.1, hcard'', hcardemb]
  have hX' : (X''.image proj).Nonempty := hne''.image _
  have hY' : (Y''.image proj).Nonempty := by
    have : Y''.Nonempty := by
      rw [← Finset.card_pos, ← hs''.card_eq]
      exact Finset.card_pos.mpr hne''
    exact this.image _
  refine ⟨X''.image proj, Y''.image proj, hX', hY', hs', hcard', ?_⟩
  rcases Nat.eq_zero_or_pos f with rfl | hfpos
  · exact tiles₂_of_b_eq_zero hp hq hs' hX' hY'
  · apply tiles₂_of_card_gt_snd hp hq hpq hfpos hs' hX' hY'
    rw [hcard', hN]
    have h1 : q ^ (f - 1) * p ^ a < q ^ (f - 1) * (q * M) :=
      (Nat.mul_lt_mul_left (pow_pos hq.pos _)).mpr hK
    have h2 : q ^ (f - 1) * (q * M) = q ^ f * M := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hfpos]
    calc p ^ a * q ^ (f - 1) = q ^ (f - 1) * p ^ a := by ring
      _ < q ^ (f - 1) * (q * M) := h1
      _ = q ^ f * M := h2

#print axioms exists_trimmed_tiles₂_of_threshold

#check @tiles₂_of_card_gt_snd
#check @tiles₂_of_card_gt_fst
#check @SongWangCoreGap
#check @songWangTwoPrime_of_coreGap
#check @exists_trimmed_tiles₂_of_threshold
#check @support_of_fullAxisOne_axisTwo
#check @tiles_both_of_card_gt_axisOneTwo

end PaqBRC.TwoPrimeV7
