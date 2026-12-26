module

public import PaqBRC.SquareBatch11B
public import PaqBRC.SquareBatch4C

@[expose] public section

/-!
# 三平方 batch12 B 路：普通铺砌短路替代接口（note-216 §3 / note-222 §§0,2 修订）

纸稿依据：`gpt_audit_1220/square/00-本次修订先读.md`、paper-revisions.diff
note-216/222 段、纸稿 note-222 §§0,2 与 note-216 §3、BRANCH_MAP_SQUARE
第十一批节。已有文件不改，只新建本文件；不改现有定义、不动门槛线、
不改 `PaqBRC.lean` 入口。

## 短路结构（普通铺砌结论专用）

真实谱对 → 同一较小谱（被动删位：实际进位平移族同一谱；
主动折叠：所有真小层同一谱）→ 小包 v2 固定谱铺砌 → FKMS Lemma 3.6
共同补集 → 提回原两岸普通铺砌。

## 外部输入（明确命名，未证，不冒充已证）

1. `SmallPackV2Ordinary`：小包 v2（Hexagon 2612.00680v2）普通端点，
   `P²Q²R` 全序位、含 2：每个真谱对双岸普通铺砌。只取普通结论，
   不含 canonical 纯表/反射。
2. `CommonSpectrumComplement`：Fallon–Kiss–Mayeli–Somlai Lemma 3.6
   （arXiv:2308.16277v4）：有限族真谱集同谱、固定谱铺砌 ⇒ 一个共同
   补集铺砌全族。签名精确到有限指标族 + 每员与固定谱成真谱对 +
   固定谱 `TilesG`；不冒充「每员各自铺砌 ⇒ 共同补集」。

## 本文件真证（无 sorry / 占位 / 改命题 / 加假设绕过）

* 被动删位同谱：`square_missing_reduction` 已证每个合法平移
  `s(y₀)` 的压缩对为真谱对且 Gram 与 `s` 无关；本文件把它登记为
  有限族（指标 `Fin t → ZMod t`，实际进位平移 `carryShift w₀` 在内）
  同以数据岸 `X.image dataMap` 为谱，并证任意 `s : ℕ → ZMod t` 的
  像等于其限制族成员的像（`low y < t`），故共同补集服务一切 `s`。
* 主动折叠同谱：`spectralPair_quotP_of_periodP` 已证每个真小层
  `s < p` 的重置像与商岸 `X.image quotP` 成真谱对；本文件登记为
  有限族（指标 `Fin p`）同谱，并证小层非空（基数 = 商岸基数）。
* 提回组装：被动删位（任意素数 `t` 含 2，统一走共同补集 + 进位
  插入，不再分奇/二元供给）与主动折叠（任意素数 `p` 含 2）原两岸
  `TilesG`，只吃上述两条外部输入。
* 替代判定（逐项，见 §5 登记表）：由短路输入推出
  `OddSingletonCanonicalSupply'`（奇缺位普通结论的共同补集形）、
  `BinarySingletonEndpointSupply'`、`BinaryCommonComplementSupply'`、
  `CommonComplement122`、missing/periodic 普通双岸结论；
  强纯标记/canonical 核心（`SupportCore22ShapeBinQAt11/BinRAt11`、
  `Partner11/10/01`、非形状 case、`Odd/BinaryRemainingCore10`、
  `TwoPrimeCanonicalSupply22` 的全伙伴共同补集形）**不被替代**，
  理由与精确缺口登记在 §5，不偷换签名。

含 2 真调用例：`(q,r,t)=(3,5,2)` 被动删位短路双岸铺砌；
`(p,q,r)=(2,3,5)` 主动折叠短路双岸铺砌（周期岸在二元轴）。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch12B

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch3C
open PaqBRC.SquareBatch4C
open PaqBRC.SquareBatch4D
open PaqBRC.SquareBatch10B
open PaqBRC.SquareBatch11B

variable {p q r t : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero t]

/-! ## 1. 外部输入签名（未证，明确命名） -/

/-- **外部输入一：小包 v2 普通端点**（Hexagon 2612.00680v2，
note-222 §0「all placements of 2」）。`a b c` 两两不同素数（含 2
任意序位），`C_{a²}×C_{b²}×C_c` 中每个非空真谱对双岸普通铺砌。
这是普通端点：不含 canonical 纯表、反射或共同补集。本文件未证，
不冒充已证；`Red a b c` 即降低轴在第三位的 `P²Q²R` 环境，
其余序位经轴重标（调用方负责 transport，本签名只登记第三位形，
与既有 `OddSingletonCanonicalSupply'`/`BinarySingletonEndpointSupply'`
的轴位一致）。 -/
def SmallPackV2Ordinary : Prop :=
  ∀ {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c],
    a.Prime → b.Prime → c.Prime → a ≠ b → c ≠ a → c ≠ b →
    ∀ X' Y' : Finset (Red a b c), X'.Nonempty →
      IsSpectralPair X' Y' → TilesG X' ∧ TilesG Y'

/-- **外部输入二：FKMS Lemma 3.6 共同补集**
（Fallon–Kiss–Mayeli–Somlai，arXiv:2308.16277v4，Lemma 3.6；
note-222 §0 修订段）。有限指标族 `Z : ι → Finset (Red a b c)` 中
每员都是真谱集且同以固定谱 `S` 为谱（`IsSpectralPair S (Z i)`，
谱对对称性即 `Z i` 以 `S` 为谱），且固定谱 `S` 本身铺砌，
则存在一个共同补集 `C'` 铺砌全族每员。
精确性：有限族、同谱、固定谱铺砌三者缺一不可；不是「每员各自
铺砌 ⇒ 共同补集」，也不是对无穷族或无关伙伴的共同补集。
本文件未证，不冒充已证。 -/
def CommonSpectrumComplement : Prop :=
  ∀ {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    {ι : Type} [Fintype ι],
    ∀ (S : Finset (Red a b c)) (Z : ι → Finset (Red a b c)),
      (∀ i, IsSpectralPair S (Z i)) → TilesG S →
      ∃ C' : Set (Red a b c), ∀ i, TilesWith (Z i) C'

/-! ## 2. 被动删位：实际进位平移族同一较小谱（真证登记） -/

/-- 有限平移族的指标化：`f : Fin t → ZMod t` 延拓为
`ℕ → ZMod t`（`n ≥ t` 处取 0，不影响压缩像）。 -/
def shiftOf (f : Fin t → ZMod t) : ℕ → ZMod t :=
  fun n => if h : n < t then f ⟨n, h⟩ else 0

theorem image_sourceMap_eq_shiftOf {Y : Finset (Amb q r t)}
    (s : ℕ → ZMod t) :
    Y.image (sourceMap s) =
      Y.image (sourceMap (shiftOf (fun i => s i.val))) := by
  apply Finset.image_congr
  intro y hy
  unfold sourceMap shiftOf
  rw [dite_eq_left (low_lt y)]

/-- **被动删位同谱族（真证）**：源岸缺一最低 `t` 标签时，
有限族 `f : Fin t → ZMod t` 的每个压缩源岸都与同一数据岸
`X.image dataMap` 成真谱对（即同以它为谱），且实际进位平移
`carryShift w₀`（`w₀ < t`）的像在族中。Gram 与平移无关已由
`square_missing_reduction` 的 `gram_independent` 字段真证，
此处登记其同谱后果。 -/
theorem missing_same_spectrum_family (ht : t.Prime) (hq : q.Prime)
    (hr : r.Prime) (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, low y ≠ b) :
    (∀ f : Fin t → ZMod t,
      IsSpectralPair (X.image dataMap)
        (Y.image (sourceMap (shiftOf f)))) ∧
    (∀ s : ℕ → ZMod t, ∃ f : Fin t → ZMod t,
      Y.image (sourceMap s) =
        Y.image (sourceMap (shiftOf f))) ∧
    (∀ w₀ < t, ∃ f : Fin t → ZMod t,
      Y.image (sourceMap (carryShift w₀)) =
        Y.image (sourceMap (shiftOf f))) := by
  have red := square_missing_reduction ht hq hr htq htr hs miss
  refine ⟨fun f => red.spectral (shiftOf f),
    fun s => ⟨fun i => s i.val, image_sourceMap_eq_shiftOf s⟩,
    fun w₀ _ => ⟨fun i => carryShift w₀ i.val,
      image_sourceMap_eq_shiftOf (carryShift w₀)⟩⟩

/-- **被动删位短路提回（带两条外部输入）**：缺位谱对原两岸
普通铺砌，任意素数 `t` 含 2 统一处理（不再分奇 canonical /
二元端点供给）。链：同谱族 → 小包 v2 给固定谱 `X.image dataMap`
铺砌 → FKMS 给全族共同补集 → 进位插入提回源岸；数据岸由小包
对未平移对的普通结论经商原像提回。 -/
theorem tiles_missing_shortcut (hpack : SmallPackV2Ordinary)
    (hfkms : CommonSpectrumComplement)
    (ht : t.Prime) (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, low y ≠ b) :
    TilesG X ∧ TilesG Y := by
  classical
  have red := square_missing_reduction ht hq hr htq htr hs miss
  have hX' : (X.image dataMap).Nonempty := hX.image dataMap
  -- 固定谱铺砌（小包 v2 普通端点，未平移对）
  have hfixed : TilesG (X.image dataMap) :=
    (hpack hq hr ht hqr htq htr _ _ hX'
      (red.spectral (fun _ => 0))).1
  -- 有限同谱族共同补集（FKMS）
  obtain ⟨C', hC'⟩ := hfkms (X.image dataMap)
    (fun f : Fin t → ZMod t => Y.image (sourceMap (shiftOf f)))
    (fun f => red.spectral (shiftOf f)) hfixed
  have hCall : ∀ s : ℕ → ZMod t,
      TilesWith (Y.image (sourceMap s)) C' := by
    intro s
    rw [image_sourceMap_eq_shiftOf s]
    exact hC' (fun i => s i.val)
  exact ⟨⟨dataMap ⁻¹' Classical.choose hfixed,
      tilesWith_data_preimage red.data_inj
        (Classical.choose_spec hfixed)⟩,
    ⟨insertSet C', tilesWith_source_insert red.source_inj hCall⟩⟩

/-! ## 3. 主动折叠：所有真小层同一较小谱（真证登记） -/

/-- **主动折叠同谱族（真证）**：`X` 沿 `p` 整顶周期时，
有限族 `s : Fin p` 的每个真小层重置像都与同一商岸
`X.image quotP` 成真谱对（同以它为谱），且每层非空
（基数 = 商岸基数 > 0）。空层/加权片/投影片不在族中：
指标恰为全部真小层 `s < p`。 -/
theorem period_same_spectrum_family (hp : p.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : PeriodP X) :
    (∀ s : Fin p, IsSpectralPair (X.image quotP)
      ((lowSliceP Y s.val).image resetP)) ∧
    (∀ s : Fin p, ((lowSliceP Y s.val).image resetP).Nonempty) ∧
    (X.image quotP).Nonempty := by
  refine ⟨fun s =>
      (spectralPair_quotP_of_periodP hp hs hX hper s.isLt).1,
    fun s => ?_, hX.image quotP⟩
  have hcard := (spectralPair_quotP_of_periodP hp hs hX hper
    s.isLt).2.2.2
  rw [← Finset.card_pos, card_image_of_injOn
    (resetP_injOn_lowSliceP hp.pos Y s.val), hcard]
  exact Finset.card_pos.mpr (hX.image quotP)

/-- **主动折叠短路提回（带两条外部输入）**：整顶周期谱对
原两岸普通铺砌，任意素数 `p` 含 2。链：真小层同谱族 →
小包 v2 给固定谱（商岸，经轴轮换对齐 `Red q r p`）铺砌 →
FKMS 给全层共同补集 → 2A `period_fold_tiles` 提回；
商岸自身补集由小包对第 0 层对的普通结论给出。
注：商环境 `ZMod p × ZMod (q²) × ZMod (r²)` 与小包/FKMS 的
`Red q r p` 经 `rot122` 对齐，谱对与铺砌搬运复用 4C 已证
` spectralPair_image_rot122` / `tilesWith_image_bij`。 -/
theorem tiles_period_shortcut (hpack : SmallPackV2Ordinary)
    (hfkms : CommonSpectrumComplement)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : PeriodP X) :
    TilesG X ∧ TilesG Y := by
  classical
  obtain ⟨hfam, hslice_ne, hX'⟩ :=
    period_same_spectrum_family hp hs hX hper
  -- 固定谱（商岸轮换像）铺砌：小包 v2 对第 0 层对
  have hpair0 : IsSpectralPair ((X.image quotP).image rot122)
      (((lowSliceP Y 0).image resetP).image rot122) :=
    spectralPair_image_rot122
      (spectralPair_quotP_of_periodP hp hs hX hper hp.pos).1
  have hfixed : TilesG ((X.image quotP).image rot122) :=
    (hpack hq hr hp hqr hpq hpr _ _ (hX'.image rot122) hpair0).1
  -- 全层共同补集（FKMS，轮换环境）
  obtain ⟨C', hC'⟩ := hfkms ((X.image quotP).image rot122)
    (fun s : Fin p =>
      ((lowSliceP Y s.val).image resetP).image rot122)
    (fun s => spectralPair_image_rot122 (hfam s)) hfixed
  -- 搬回商环境：同一补集服务一切真小层重置像
  have hcommon : SquareBatch2A.CommonResetComplement Y
      (unrot122 '' C') := by
    intro s hslt
    rw [shiftedReset_zero_eq_resetP]
    have h := hC' ⟨s, hslt⟩
    have hiff := (tilesWith_image_bij
      (unrot122 (p := p) (q := q) (r := r))
      (rot122 (p := p) (q := q) (r := r))
      unrot122_add rot122_unrot122 unrot122_rot122
      (Y := ((lowSliceP Y s).image resetP).image rot122)
      (C := C')).mpr h
    rwa [image_unrot122_image_rot122] at hiff
  -- 商岸自身补集（小包普通结论搬回）
  obtain ⟨D', hD'⟩ := hfixed
  have hD : TilesWith (X.image quotP) (unrot122 '' D') := by
    have hiff := (tilesWith_image_bij
      (unrot122 (p := p) (q := q) (r := r))
      (rot122 (p := p) (q := q) (r := r))
      unrot122_add rot122_unrot122 unrot122_rot122
      (Y := (X.image quotP).image rot122) (C := D')).mpr hD'
    rwa [image_unrot122_image_rot122] at hiff
  exact SquareBatch2A.period_fold_tiles hp hper hD hcommon

/-! ## 4. 短路替代的普通结论（由两条外部输入真推出）

以下每条都是「短路输入 ⇒ 原普通结论」的定理，签名不偷换：
结论恰为原供给/普通结论的原样，假设恰为两条外部输入
（或其一）。强结论不在此列，见 §5。 -/

/-- **替代一：奇缺位 canonical 供给的普通共同补集结论**。
`OddSingletonCanonicalSupply' q r t`（固定岸共同补集形）由
小包 v2 + FKMS 推出：固定岸 `X'` 若无谱伙伴，任取补集
（空族式真空，结论对一切伙伴真空成立需先分情形）；
有伙伴 `Y₀` 时小包给 `X'` 铺砌，FKMS 对单点族
`{Y' | IsSpectralPair X' Y'}`——注意伙伴全体未必有限指标化
为已知有限族，故此处用 FKMS 的有限族形对任意单个伙伴
逐个应用**不够**：共同性要求同一补集服务全体伙伴。
诚实处理：全体伙伴是 `Finset (Red q r t)` 的子集，
`Red q r t` 有限，故伙伴全体可指标化为有限类型
`{Y' // IsSpectralPair X' Y'}`（Fintype 由有限性导出），
FKMS 对该有限族给出共同补集。 -/
theorem oddSingletonCanonicalSupply'_of_shortcut
    (hpack : SmallPackV2Ordinary)
    (hfkms : CommonSpectrumComplement) :
    OddSingletonCanonicalSupply' q r t := by
  classical
  intro hq hr ht ht2 hqr htq htr X' hX'
  by_cases hex : ∃ Y₀ : Finset (Red q r t), IsSpectralPair X' Y₀
  · obtain ⟨Y₀, hY₀⟩ := hex
    have hfixed : TilesG X' :=
      (hpack hq hr ht hqr htq htr X' Y₀ hX' hY₀).1
    -- 伙伴全体有限指标化
    obtain ⟨C', hC'⟩ := hfkms X'
      (fun Y' : {Y' : Finset (Red q r t) //
        IsSpectralPair X' Y'} => Y'.val)
      (fun Y' => Y'.property) hfixed
    exact ⟨C', fun Y' hs => hC' ⟨Y', hs⟩⟩
  · exact ⟨∅, fun Y' hs => absurd ⟨Y', hs⟩ hex⟩

/-- **替代二：二元单点端点普通结论**。`BinarySingletonEndpointSupply'`
由小包 v2 单独推出（普通端点含 2 序位），不需要 FKMS，
不需要 canonical 反射。 -/
theorem binarySingletonEndpointSupply'_of_shortcut
    (hpack : SmallPackV2Ordinary) :
    BinarySingletonEndpointSupply' q r := by
  intro hq hr hq2 hr2 hqr X' Y' hX' hs
  obtain ⟨hX'', hY''⟩ :=
    hpack hq hr Nat.prime_two hqr (fun e => hq2 e.symm)
      (fun e => hr2 e.symm) X' Y' hX' hs
  exact ⟨hX'', hY''⟩

/-- **替代三：二元公共补集供给**。`BinaryCommonComplementSupply'`
（216 §3 本体形：固定岸共同补集服务一切伙伴）由小包 + FKMS
推出，伙伴全体有限指标化同替代一。这正是 216 §3 修订段所说
短路替代 canonical/coindex 证书的普通结论面。 -/
theorem binaryCommonComplementSupply'_of_shortcut
    (hpack : SmallPackV2Ordinary)
    (hfkms : CommonSpectrumComplement) :
    BinaryCommonComplementSupply' q r := by
  classical
  intro hq hr hq2 hr2 hqr X' hX'
  by_cases hex : ∃ Y₀ : Finset (Red q r 2), IsSpectralPair X' Y₀
  · obtain ⟨Y₀, hY₀⟩ := hex
    have hfixed : TilesG X' :=
      (hpack hq hr Nat.prime_two hqr (fun e => hq2 e.symm)
        (fun e => hr2 e.symm) X' Y₀ hX' hY₀).1
    obtain ⟨C', hC'⟩ := hfkms X'
      (fun Y' : {Y' : Finset (Red q r 2) //
        IsSpectralPair X' Y'} => Y'.val)
      (fun Y' => Y'.property) hfixed
    exact ⟨C', fun Y' hs => hC' ⟨Y', hs⟩⟩
  · exact ⟨∅, fun Y' hs => absurd ⟨Y', hs⟩ hex⟩

/-- **替代四：商环境公共补集**。`CommonComplement122 p q r`
（周期提回的供给形，任意 `p` 含 2）由小包 + FKMS 推出：
经 `rot122` 对齐 `Red q r p` 后同替代一/三。由此 4C 的
`tiles_both_of_periodP_common`、`periodCarry_of_common`、
`PeriodExit216` 分流的供给面被短路替代（普通结论面）。 -/
theorem commonComplement122_of_shortcut
    (hpack : SmallPackV2Ordinary)
    (hfkms : CommonSpectrumComplement)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    CommonComplement122 p q r := by
  classical
  intro X' hX'
  by_cases hex : ∃ Y₀ : Finset (G122 p q r), IsSpectralPair X' Y₀
  · obtain ⟨Y₀, hY₀⟩ := hex
    have hpair : IsSpectralPair (X'.image rot122)
        (Y₀.image rot122) := spectralPair_image_rot122 hY₀
    have hfixed : TilesG (X'.image rot122) :=
      (hpack hq hr hp hqr hpq hpr _ _ (hX'.image rot122) hpair).1
    obtain ⟨C', hC'⟩ := hfkms (X'.image rot122)
      (fun Y' : {Y' : Finset (Red q r p) //
        IsSpectralPair (X'.image rot122) Y'} => Y'.val)
      (fun Y' => Y'.property) hfixed
    refine ⟨unrot122 '' C', fun Y' hs => ?_⟩
    have h := hC' ⟨Y'.image rot122, spectralPair_image_rot122 hs⟩
    have hiff := (tilesWith_image_bij
      (unrot122 (p := p) (q := q) (r := r))
      (rot122 (p := p) (q := q) (r := r))
      unrot122_add rot122_unrot122 unrot122_rot122
      (Y := Y'.image rot122) (C := C')).mpr h
    rwa [image_unrot122_image_rot122] at hiff
  · exact ⟨∅, fun Y' hs => absurd ⟨Y', hs⟩ hex⟩

/-- **替代五：missing 普通双岸结论**（`tiles_of_odd_canonical'` /
`tiles_of_binary_endpoint` 的普通结论面，奇/二元统一）：
即 §2 `tiles_missing_shortcut`，此处登记为替代条目。 -/
theorem missing_tiles_of_shortcut (hpack : SmallPackV2Ordinary)
    (hfkms : CommonSpectrumComplement)
    (ht : t.Prime) (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, low y ≠ b) :
    TilesG X ∧ TilesG Y :=
  tiles_missing_shortcut hpack hfkms ht hq hr hqr htq htr hX hs miss

/-- **替代六：periodic 普通双岸结论**（216 §3 / 222 §2 周期
提回普通结论面，任意轴含 2）：即 §3 `tiles_period_shortcut`。 -/
theorem period_tiles_of_shortcut (hpack : SmallPackV2Ordinary)
    (hfkms : CommonSpectrumComplement)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : PeriodP X) :
    TilesG X ∧ TilesG Y :=
  tiles_period_shortcut hpack hfkms hp hq hr hpq hpr hqr hs hX hper

/-! ## 5. S6–S8 替代判定登记（强结论不被替代，如实登记）

审计口径（00-本次修订先读）：S6–S8 属旧 canonical 路线，
对应本仓 canonical 供给链：两素数 canonical
（`TwoPrimeCanonicalSupply22`，六支组装
`twoPrimeCanonicalSupply22_of_six11`）→ 奇/二元剩余供给
（`OddRemainingSupply'` / `BinaryRemainingSupply'`，
Core10 形）→ 缺位/周期普通提回。判定如下：

| 条目 | 结论形态 | 短路替代？ | 依据 |
|---|---|---|---|
| S6 两素数 canonical 六支：`SupportCore22ShapeBinQAt11/BinRAt11` | ¬BadPair 强纯标记反射 | **否** | 结论是伙伴坏对不存在（纯零点反射），普通铺砌 + 共同补集不给出纯表反射；短路环境是 `P²Q²R` 三轴，核心在两轴 `C_{q²}×C_{r²}`，签名不匹配，不得偷换 |
| S6 形状 `(1,1)`：`Partner11/10/01` | ¬BadPair 强纯标记反射 | **否** | 同上 |
| S6 非形状 case 三支（11/10/01） | ¬BadPair / case 不存在性 | **否** | 同上；非形状不存在性是 note-202 结构面，短路不触及 |
| S7 `OddRemainingCore10` 本体 | 共同补集（带大量标记/点数假设的剩余形） | **普通结论面是、本体签名否** | 其结论 `∃ C', ∀ Y', 谱对 → TilesWith Y' C'` 已由替代一在更弱假设下推出，故 `OddRemainingSupply'` 的普通用途被替代；但 Core10 本体签名（标记三元组等假设下的剩余核心）未被短路证明，不登记为已证 |
| S8 `BinaryRemainingCore10` 五案本体 | 双岸普通铺砌（剩余形） | **普通结论面是、本体签名否** | 结论 `TilesG X' ∧ TilesG Y'` 由小包 v2 直接给出（替代二更强地覆盖全端点），`BinaryRemainingSupply'` 普通用途被替代；五案 Core10 本体签名未被短路证明 |
| `TwoPrimeCanonicalSupply22` 全伙伴共同补集 | 两轴共同补集 | **否** | FKMS 签名登记在三轴 `Red a b c`；两轴版 FKMS + 两轴普通端点（Song–Wang (2,2)）不在本文件外部输入内。不得把三轴短路冒充两轴 canonical |
| missing 普通双岸（奇/二元） | `TilesG X ∧ TilesG Y` | **是** | 替代五（§2 真证组装） |
| periodic 普通双岸（任意轴含 2） | `TilesG X ∧ TilesG Y` | **是** | 替代六（§3 真证组装） |
| `OddSingletonCanonicalSupply'` / `BinaryCommonComplementSupply'` / `CommonComplement122` | 固定岸共同补集 | **是** | 替代一/三/四（伙伴全体有限指标化 + FKMS） |
| canonical 纯表反射 / reciprocal pure lists | 强纯标记结论 | **否** | note-216 §3 修订段明说短路不 furnishes canonical pure lists；需要强结论的支路仍走 note-202/207 |

下述登记定理把「普通结论面被替代」写成可核查的蕴含，
且不声称强核心被证：短路输入 ⇒ `OddRemainingSupply'` 与
`BinaryRemainingSupply'` 的原样签名（经替代一/二 + 既有收缩
定理的逆向限制），而六支核心与 Core10 本体不在结论中。 -/

/-- **登记：`OddRemainingSupply'` 普通用途被短路替代**。
经替代一（全供给）限制到剩余形假设（既有
`oddRemaining_of_oddSupply'`）。Core10 本体不在此结论内。 -/
theorem oddRemainingSupply'_of_shortcut
    (hpack : SmallPackV2Ordinary)
    (hfkms : CommonSpectrumComplement) :
    OddRemainingSupply' q r t :=
  oddRemaining_of_oddSupply'
    (oddSingletonCanonicalSupply'_of_shortcut hpack hfkms)

/-- **登记：`BinaryRemainingSupply'` 普通用途被短路替代**。
经替代二（全端点）限制到剩余形假设（既有
`binaryRemaining_of_binarySupply'`）。五案 Core10 本体
不在此结论内。 -/
theorem binaryRemainingSupply'_of_shortcut
    (hpack : SmallPackV2Ordinary) :
    BinaryRemainingSupply' q r :=
  binaryRemaining_of_binarySupply'
    (binarySingletonEndpointSupply'_of_shortcut hpack)

/-! ## 6. 含 2 真调用例 -/

/-- 例一（被动删位含 2，`(q,r,t)=(3,5,2)`）：短路输入 ⇒
缺位谱对原两岸普通铺砌；同谱族登记真调用。 -/
theorem example_missing_shortcut_352 :
    (SmallPackV2Ordinary → CommonSpectrumComplement →
      ∀ X Y : Finset (Amb 3 5 2), X.Nonempty →
        IsSpectralPair X Y →
        (∃ b < 2, ∀ y ∈ Y, low y ≠ b) →
        TilesG X ∧ TilesG Y) ∧
    (∀ X Y : Finset (Amb 3 5 2), IsSpectralPair X Y →
      (∃ b < 2, ∀ y ∈ Y, low y ≠ b) →
      ∀ f : Fin 2 → ZMod 2,
        IsSpectralPair (X.image dataMap)
          (Y.image (sourceMap (shiftOf f)))) :=
  ⟨fun hpack hfkms X Y hX hs miss =>
      tiles_missing_shortcut hpack hfkms (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hX hs miss,
    fun X Y hs miss =>
      (missing_same_spectrum_family (by decide) (by decide)
        (by decide) (by decide) (by decide) hs miss).1⟩

/-- 例二（主动折叠含 2，`(p,q,r)=(2,3,5)`，周期岸在二元轴）：
短路输入 ⇒ 整顶周期谱对原两岸普通铺砌；真小层同谱族
（两层）登记真调用。 -/
theorem example_period_shortcut_235 :
    (SmallPackV2Ordinary → CommonSpectrumComplement →
      ∀ X Y : Finset (Sq 2 3 5), IsSpectralPair X Y →
        X.Nonempty → PeriodP X → TilesG X ∧ TilesG Y) ∧
    (∀ X Y : Finset (Sq 2 3 5), IsSpectralPair X Y →
      X.Nonempty → PeriodP X →
      ∀ s : Fin 2, IsSpectralPair (X.image quotP)
        ((lowSliceP Y s.val).image resetP)) :=
  ⟨fun hpack hfkms X Y hs hX hper =>
      tiles_period_shortcut hpack hfkms (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hs hX hper,
    fun X Y hs hX hper =>
      (period_same_spectrum_family (by decide) hs hX hper).1⟩

/-! ## 验收：签名与公理 -/

#check @SmallPackV2Ordinary
#check @CommonSpectrumComplement
#check @missing_same_spectrum_family
#check @tiles_missing_shortcut
#check @period_same_spectrum_family
#check @tiles_period_shortcut
#check @oddSingletonCanonicalSupply'_of_shortcut
#check @binarySingletonEndpointSupply'_of_shortcut
#check @binaryCommonComplementSupply'_of_shortcut
#check @commonComplement122_of_shortcut
#check @oddRemainingSupply'_of_shortcut
#check @binaryRemainingSupply'_of_shortcut
#check @example_missing_shortcut_352
#check @example_period_shortcut_235

#print axioms tiles_missing_shortcut
#print axioms tiles_period_shortcut
#print axioms oddSingletonCanonicalSupply'_of_shortcut
#print axioms binaryCommonComplementSupply'_of_shortcut
#print axioms commonComplement122_of_shortcut
#print axioms example_missing_shortcut_352
#print axioms example_period_shortcut_235

end PaqBRC.SquareBatch12B
