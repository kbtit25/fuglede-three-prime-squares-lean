module

public import PaqBRC.ThresholdStatement
public import PaqBRC.ThresholdArith
public import PaqBRC.SupportNoSize
public import PaqBRC.GraphTiling
public import PaqBRC.CRTBridge
public import PaqBRC.DeleteSupply
public import PaqBRC.PureListReflection

@[expose] public section

/-!
# F3: 全分支覆盖表与算术封口（note-172 §4 / threshold.tex §4）

纸稿节：`note-172.md` §4（分支论证）、§3（二元奇点数 `q·r^f`，即 (B1)）、
`note-121.md`（一奇轴指数 1、奇点数，即 (B2)）；私稿 `threshold.tex` §4。
输入：`ThresholdStatement.lean`（顶层声明与特化）、`ThresholdArith.lean`
（分支算术）、`SupportNoSize.tiles_of_support_no_size`、`GraphTiling`、
`CRTBridge`（两轴/三轴 CRT 桥）、`DeleteSupply`（奇旁观者删位）、
`PureListReflection.reflected_of_mul_gt`（`rM>K` 时纯阶表反射）。
产物：五分支算术全覆盖 + 两两不交（恰落入一分支）、每分支 `r*M>K`
是否成立的判定与算术结论、公开接口的可编译特化调用、两素数端点
（Song–Wang arXiv:2611.38476）的精确待接签名与可达子结论。
下一站：coordinator 把本模块并入 `PaqBRC.lean`，并按 `BRANCH_TABLE.md`
逐分支接谱侧供给（旁观者整轴删除+carry、active 选择、纤维 cap 的谱侧
输入、(B1)/(B2) 与 Song–Wang 端点）。

## 分支表（优先序即纸稿顺序：先旁观者，后其余）

设 `p<q<r` 素数、`a,b≥1`、门槛 `p^(a-1)*q^(b-1)<r`、`N=r^f*M`、
`r∤M`、`M>0`、`K=p^a*q^b`。`c`（`r` 轴指数）不参与算术分支判定。

| 分支 | 条件 | `r*M>K` | 最终调用（已有 / 待接） |
|---|---|---|---|
| (i) `BranchSpectator` | `f=0`（即 `r∤N`）∨ `q∤M` ∨ (`p≠2` ∧ `p∤M`) | **不保证**（反例见下） | 已有单 digit 删位 `DeleteSupply.delete_spectral_pair_of_not_dvd`；待接：轴置换到第三轴、整轴迭代删除、carry 提回、两素数端点 `SongWangTwoPrime` |
| (ii) `BranchPqActive` | 非 (i)，`pq∣M`，`a,b≥2` | **成立**；且 `pq<r`、`K<r*(r-1)` | 已有 `PureListReflection.reflected_of_mul_gt`（反射）、`InactiveCarry.tiles_of_canonical_recursion`（条件版 carry）；待接：inactive 裁剪到 `B=f` 的 CP 范数供给、active 选择（`K<r*(r-1)` 排除 private）、下层两素数端点 |
| (iii) `BranchPqFibre` | 非 (i)，`pq∣M`，`a=1∨b=1` | **成立** | 已有算术 `ThresholdArith.fibre_cap_eq`（cap 输入 ⇒ `M=p*q^v` 型）；待接：谱侧纤维 cap `M≤p*q^min(v,b)`（及镜像）的供给、纤维饱和 ⇒ 规范补集铺砌 |
| (iv) `BranchBinaryQ` | 非 (i)，`p=2`，`M` 奇，`q∣M`，`M=q` | **不保证**（反例见下）；§3 路线无 `r` 大小条件 | 待接签名 `BinaryOddQrEndpoint`（note-172 §3 (B1)；规范补集/公共补集的强形式未在此签名内） |
| (v) `BranchBinaryLarge` | 非 (i)，`p=2`，`M` 奇，`q∣M`，`M≥3q` | **成立**（`M≥3q>pq`） | 再分：`a,b≥2` 同 (ii) active 路线（且 `2q<r`、`K<r*(r-1)`）；`b=1` 待接签名 `BinaryOneOddExponentEndpoint`（note-121 (B2)）；`a=1,b≥2` 纤维 cap（已有 `ThresholdArith.binary_fibre_cap_eq`）⇒ `M=q^v,v≤b`，`v<b` 时 `M<r` 走 active，`v=b` 时 `M=q^b` 走已有终端 `GraphTiling.crt_tiles_of_bijective_odd`（奇坐标投影双射的谱侧供给待接） |

注意 (v) 中 `a=1` 时 `v=v_q(M)` 与 `b` 的大小关系**纯算术不能定**：
`v>b` 算术上可能（如 `p=2,q=3,r=7,a=1,b=2,M=27`），是谱侧纤维 cap
`M≤2*q^min(v,b)` 把它排除并给出 `v≤b ∧ M=q^v`。本模块把三歧
`v<b ∨ v=b ∨ b<v` 与「cap ⇒ 排除 `b<v`」分开写明，不冒充无条件结论。
同理 (iii) 的 `M=p*q^v` 型结论以 cap 为显式输入，整除性
`p*q^v∣M` 本身无条件成立。

覆盖本身不需要门槛（纯整除/奇偶/指数 dichotomy）；门槛只用于
`r*M>K`、`pq<r`、`K<r*(r-1)`、`M<r` 等结论。顶层定理
`ThresholdSpectralTiling` 仍未证明，本模块不声称它成立。
-/

namespace PaqBRC.BranchCover

/-! ## 五分支谓词（优先序：(i) 先行，其余皆含 `¬BranchSpectator`） -/

/-- (i) 奇旁观者：`f=0`（在 `N=r^f*M, r∤M` 下即 `r∤N`）、`q∤M`、
或 `p` 奇且 `p∤M`。三子情形内部可重叠，作为一个分支计。 -/
def BranchSpectator (p q f M : ℕ) : Prop :=
  f = 0 ∨ ¬ q ∣ M ∨ (p ≠ 2 ∧ ¬ p ∣ M)

/-- (ii) `pq∣M` 且 `a,b≥2`：active confinement 分支。 -/
def BranchPqActive (p q a b f M : ℕ) : Prop :=
  ¬ BranchSpectator p q f M ∧ p * q ∣ M ∧ 2 ≤ a ∧ 2 ≤ b

/-- (iii) `pq∣M` 且 `a=1` 或 `b=1`：纤维饱和分支（`a=b=1` 时两镜像
结论同时适用，仍属同一分支）。 -/
def BranchPqFibre (p q a b f M : ℕ) : Prop :=
  ¬ BranchSpectator p q f M ∧ p * q ∣ M ∧ (a = 1 ∨ b = 1)

/-- (iv) `p=2`、`M` 奇、`q∣M`、`M=q`：§3 二元奇点数 `q·r^f` 分支。 -/
def BranchBinaryQ (p q _a _b f M : ℕ) : Prop :=
  ¬ BranchSpectator p q f M ∧ p = 2 ∧ Odd M ∧ q ∣ M ∧ M = q

/-- (v) `p=2`、`M` 奇、`q∣M`、`M≥3q`，再分 `a,b≥2` / `b=1` /
`a=1∧b≥2`（三子情形两两不交、并为全部正指数）。 -/
def BranchBinaryLarge (p q a b f M : ℕ) : Prop :=
  ¬ BranchSpectator p q f M ∧ p = 2 ∧ Odd M ∧ q ∣ M ∧ 3 * q ≤ M ∧
    ((2 ≤ a ∧ 2 ≤ b) ∨ b = 1 ∨ (a = 1 ∧ 2 ≤ b))

/-! ## 覆盖：每种情形恰落入一分支 -/

/-- **算术分支全覆盖**（note-172 §4 / threshold.tex §4 的 case split）。
无额外条件：门槛、`q<r`、`r∤M`、`N=r^f*M` 写在签名里与顶层接口对齐，
覆盖证明实际只用素数、`p<q`、正指数与 `M>0`。 -/
theorem branch_cover {p q r a b f M N : ℕ}
    (hp : p.Prime) (hq : q.Prime) (_hr : r.Prime) (hpq : p < q) (_hqr : q < r)
    (ha : 0 < a) (hb : 0 < b)
    (_hthr : p ^ (a - 1) * q ^ (b - 1) < r)
    (_hM : 0 < M) (_hrM : ¬ r ∣ M) (_hN : N = r ^ f * M) :
    BranchSpectator p q f M ∨ BranchPqActive p q a b f M ∨
      BranchPqFibre p q a b f M ∨ BranchBinaryQ p q a b f M ∨
      BranchBinaryLarge p q a b f M := by
  by_cases hs : BranchSpectator p q f M
  · exact Or.inl hs
  · -- 非旁观者：`f≠0`、`q∣M`，且 `p=2 ∨ p∣M`。
    have hqM : q ∣ M := by
      by_contra h
      exact hs (Or.inr (Or.inl h))
    have hp2M : p = 2 ∨ p ∣ M := by
      by_contra h
      push Not at h
      exact hs (Or.inr (Or.inr ⟨h.1, h.2⟩))
    by_cases hpM : p ∣ M
    · have hpqM : p * q ∣ M :=
        ((Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)).mul_dvd_of_dvd_of_dvd hpM hqM
      by_cases hab : 2 ≤ a ∧ 2 ≤ b
      · exact Or.inr (Or.inl ⟨hs, hpqM, hab.1, hab.2⟩)
      · have h1 : a = 1 ∨ b = 1 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨hs, hpqM, h1⟩))
    · -- `p∤M` 且非旁观者 ⇒ `p=2`、`M` 奇。
      have hp2 : p = 2 := hp2M.resolve_right hpM
      have hModd : Odd M := by
        rcases Nat.even_or_odd M with h | h
        · exact absurd (hp2 ▸ even_iff_two_dvd.mp h) hpM
        · exact h
      by_cases hMq : M = q
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, hp2, hModd, hqM, hMq⟩)))
      · have hqodd : Odd q := hq.odd_of_ne_two (by omega)
        have h3q : 3 * q ≤ M :=
          ThresholdArith.three_q_le_of_odd_multiple hqodd hModd hqM hMq
        have hsub : (2 ≤ a ∧ 2 ≤ b) ∨ b = 1 ∨ (a = 1 ∧ 2 ≤ b) := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, hp2, hModd, hqM, h3q, hsub⟩)))

/-- 五分支两两不交（只需 `0<q`；(ii)/(iii) 与 (iv)/(v) 靠 `pq∣M` 时
`2∣M` 与 `M` 奇矛盾，(ii)/(iii) 靠指数，(iv)/(v) 靠 `M=q` 与 `M≥3q`）。 -/
theorem branch_pairwise_disjoint {p q a b f M : ℕ} (hq : 0 < q) :
    ¬ (BranchSpectator p q f M ∧ BranchPqActive p q a b f M) ∧
    ¬ (BranchSpectator p q f M ∧ BranchPqFibre p q a b f M) ∧
    ¬ (BranchSpectator p q f M ∧ BranchBinaryQ p q a b f M) ∧
    ¬ (BranchSpectator p q f M ∧ BranchBinaryLarge p q a b f M) ∧
    ¬ (BranchPqActive p q a b f M ∧ BranchPqFibre p q a b f M) ∧
    ¬ (BranchPqActive p q a b f M ∧ BranchBinaryQ p q a b f M) ∧
    ¬ (BranchPqActive p q a b f M ∧ BranchBinaryLarge p q a b f M) ∧
    ¬ (BranchPqFibre p q a b f M ∧ BranchBinaryQ p q a b f M) ∧
    ¬ (BranchPqFibre p q a b f M ∧ BranchBinaryLarge p q a b f M) ∧
    ¬ (BranchBinaryQ p q a b f M ∧ BranchBinaryLarge p q a b f M) := by
  have hodd : ∀ {M : ℕ}, p = 2 → Odd M → ¬ p * q ∣ M := by
    intro M hp2 hModd hdvd
    have h2 : 2 ∣ M := hp2 ▸ dvd_trans (dvd_mul_right p q) hdvd
    exact Nat.not_even_iff_odd.mpr hModd (even_iff_two_dvd.mpr h2)
  refine ⟨fun h => h.2.1 h.1, fun h => h.2.1 h.1, fun h => h.2.1 h.1,
    fun h => h.2.1 h.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨-, -, ha2, hb2⟩, -, -, h1⟩
    rcases h1 with h1 | h1 <;> omega
  · rintro ⟨h1, h2⟩; exact hodd h2.2.1 h2.2.2.1 h1.2.1
  · rintro ⟨h1, h2⟩; exact hodd h2.2.1 h2.2.2.1 h1.2.1
  · rintro ⟨h1, h2⟩; exact hodd h2.2.1 h2.2.2.1 h1.2.1
  · rintro ⟨h1, h2⟩; exact hodd h2.2.1 h2.2.2.1 h1.2.1
  · rintro ⟨h1, h2⟩
    have hMq : M = q := h1.2.2.2.2
    have h3q : 3 * q ≤ M := h2.2.2.2.2.1
    omega

/-- 恰落入一分支：覆盖 + 两两不交的合取形式。 -/
theorem branch_exactly_one {p q r a b f M N : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (ha : 0 < a) (hb : 0 < b)
    (hthr : p ^ (a - 1) * q ^ (b - 1) < r)
    (hM : 0 < M) (hrM : ¬ r ∣ M) (hN : N = r ^ f * M) :
    (BranchSpectator p q f M ∨ BranchPqActive p q a b f M ∨
      BranchPqFibre p q a b f M ∨ BranchBinaryQ p q a b f M ∨
      BranchBinaryLarge p q a b f M) ∧
    ¬ (BranchSpectator p q f M ∧ BranchPqActive p q a b f M) ∧
    ¬ (BranchSpectator p q f M ∧ BranchPqFibre p q a b f M) ∧
    ¬ (BranchSpectator p q f M ∧ BranchBinaryQ p q a b f M) ∧
    ¬ (BranchSpectator p q f M ∧ BranchBinaryLarge p q a b f M) ∧
    ¬ (BranchPqActive p q a b f M ∧ BranchPqFibre p q a b f M) ∧
    ¬ (BranchPqActive p q a b f M ∧ BranchBinaryQ p q a b f M) ∧
    ¬ (BranchPqActive p q a b f M ∧ BranchBinaryLarge p q a b f M) ∧
    ¬ (BranchPqFibre p q a b f M ∧ BranchBinaryQ p q a b f M) ∧
    ¬ (BranchPqFibre p q a b f M ∧ BranchBinaryLarge p q a b f M) ∧
    ¬ (BranchBinaryQ p q a b f M ∧ BranchBinaryLarge p q a b f M) :=
  ⟨branch_cover hp hq hr hpq hqr ha hb hthr hM hrM hN,
    branch_pairwise_disjoint hq.pos⟩

/-! ## `r*M>K` 的逐分支判定 -/

/-- 一般引理：`pq≤M` 时门槛给出 `K<r*M`（(v) 用 `M≥3q>2q=pq`，
不需 `pq∣M`）。 -/
theorem r_mul_gt_K_of_pq_le {p q r a b M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 0 < a) (hb : 0 < b)
    (hthr : p ^ (a - 1) * q ^ (b - 1) < r) (hM : p * q ≤ M) :
    p ^ a * q ^ b < r * M := by
  calc p ^ a * q ^ b < p * q * r := threshold_K_lt hp hq ha hb hthr
    _ ≤ M * r := Nat.mul_le_mul hM le_rfl
    _ = r * M := Nat.mul_comm M r

/-- (ii)/(iii)/(v) 三分支 `r*M>K` 恒成立；(i)/(iv) 不在此列（见反例）。 -/
theorem r_mul_gt_K_of_branch {p q r a b f M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (_hpq : p < q)
    (ha : 0 < a) (hb : 0 < b)
    (hthr : p ^ (a - 1) * q ^ (b - 1) < r) (hM : 0 < M)
    (h : BranchPqActive p q a b f M ∨ BranchPqFibre p q a b f M ∨
      BranchBinaryLarge p q a b f M) :
    p ^ a * q ^ b < r * M := by
  rcases h with h | h | h
  · exact ThresholdArith.rM_gt_K_of_pq_dvd hp.pos hq.pos ha hb hthr h.2.1 hM
  · exact ThresholdArith.rM_gt_K_of_pq_dvd hp.pos hq.pos ha hb hthr h.2.1 hM
  · apply r_mul_gt_K_of_pq_le hp hq ha hb hthr
    have hp2 : p = 2 := h.2.1
    have h3q : 3 * q ≤ M := h.2.2.2.2.1
    rw [hp2]; omega

/-- (i) 中 `r*M>K` **不保证**：`p=2,q=3,r=7,a=b=2`（门槛 `6<7`）、
`f=1,M=1`（`q∤M`，旁观者）时 `K=36>7=r*M`。旁观者路线不靠此不等式，
靠奇素数整轴删除 + 两素数端点。 -/
theorem branch_spectator_rM_not_guaranteed :
    BranchSpectator 2 3 1 1 ∧ ¬ (2 ^ 2 * 3 ^ 2 < 7 * 1) := by
  constructor <;> norm_num [BranchSpectator]

/-- (iv) 中 `r*M>K` **不保证**：同上参数、`f=1,M=3=q` 时
`K=36>21=r*M`。§3 (B1) 路线无 `r` 大小条件，不靠此不等式。 -/
theorem branch_binary_q_rM_not_guaranteed :
    BranchBinaryQ 2 3 2 2 1 3 ∧ ¬ (2 ^ 2 * 3 ^ 2 < 7 * 3) := by
  constructor <;> norm_num [BranchBinaryQ, BranchSpectator]

/-! ## (i) 旁观者：子情形给出奇素数不整除 `N` -/

/-- `ℓ≠r` 的素数 `ℓ∤M` 蕴含 `ℓ∤N=r^f*M`（`q`、`p` 子情形用）。 -/
theorem not_dvd_N_of_not_dvd_M {ℓ r f M : ℕ} (hℓ : ℓ.Prime) (hr : r.Prime)
    (hℓr : ℓ ≠ r) (hM : ¬ ℓ ∣ M) : ¬ ℓ ∣ r ^ f * M := by
  intro h
  rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
  · have hℓr' : ℓ ∣ r := hℓ.dvd_of_dvd_pow h
    rcases (Nat.dvd_prime hr).mp hℓr' with h1 | h1
    · exact hℓ.ne_one h1
    · exact hℓr h1
  · exact hM h

/-- `r∤N ↔ f=0`（在 `N=r^f*M, r∤M, M>0` 下）：(i) 的 `f=0` 子情形
正是纸稿的「`r∤N` 删 `r` 旁观者」。 -/
theorem not_dvd_N_iff {r f M N : ℕ} (_hr : r.Prime) (_hM : 0 < M)
    (hrM : ¬ r ∣ M) (hN : N = r ^ f * M) : ¬ r ∣ N ↔ f = 0 := by
  constructor
  · intro h
    by_contra hf
    apply h
    rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow_self r hf) M
  · intro hf
    rw [hN, hf, pow_zero, one_mul]
    exact hrM

/-- (i) 子情形展开：每种都给出一个奇素数 `ℓ∈{r,q,p}` 使 `ℓ∤N`，
正是 `DeleteSupply.delete_spectral_pair_of_not_dvd`（奇轴、素数不整除
点数时无条件删位）的输入形状；该定理的被删轴在第三轴位置，
`ℓ=q,p` 时需先做轴置换（待接，见分支表）。 -/
theorem branch_spectator_not_dvd {p q r f M N : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hM : 0 < M) (hrM : ¬ r ∣ M) (hN : N = r ^ f * M)
    (h : BranchSpectator p q f M) :
    (Odd r ∧ ¬ r ∣ N) ∨ (Odd q ∧ ¬ q ∣ N) ∨ (Odd p ∧ ¬ p ∣ N) := by
  have hp2le : 2 ≤ p := hp.two_le
  have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  rcases h with hf | hqM | ⟨hp2, hpM⟩
  · exact Or.inl ⟨hr_odd, (not_dvd_N_iff hr hM hrM hN).mpr hf⟩
  · refine Or.inr (Or.inl ⟨hq_odd, ?_⟩)
    rw [hN]
    exact not_dvd_N_of_not_dvd_M hq hr (ne_of_lt hqr) hqM
  · refine Or.inr (Or.inr ⟨hp.odd_of_ne_two hp2, ?_⟩)
    rw [hN]
    exact not_dvd_N_of_not_dvd_M hp hr (ne_of_lt (lt_trans hpq hqr)) hpM

/-! ## (ii) `pq∣M, a,b≥2`：active confinement 的算术输入 -/

/-- (ii) 算术结论：`pq<r`、`K<r*(r-1)`（active 排除 private 的预算）、
`K<r*M`（裁剪 inactive 的反射条件）。谱侧下一步：已有
`PureListReflection.reflected_of_mul_gt` 给纯阶表反射；CP 范数
`‖K_local‖²≤K/M<r` 供给 inactive 删位、active 选择与下层两素数
端点+carry 待接（见分支表）。 -/
theorem branch_pq_active_conclusions {p q r a b f M : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hthr : p ^ (a - 1) * q ^ (b - 1) < r) (hM : 0 < M)
    (h : BranchPqActive p q a b f M) :
    p * q < r ∧ p ^ a * q ^ b < r * (r - 1) ∧ p ^ a * q ^ b < r * M := by
  obtain ⟨-, hpqM, ha2, hb2⟩ := h
  exact ⟨ThresholdArith.pq_lt_r_of_two_le hp.two_le hq.two_le ha2 hb2 hthr,
    ThresholdArith.K_lt_r_mul_r_sub_one hp.two_le hq.two_le ha2 hb2 hthr,
    ThresholdArith.rM_gt_K_of_pq_dvd hp.pos hq.pos (by omega) (by omega)
      hthr hpqM hM⟩

/-! ## (iii) `pq∣M, a=1∨b=1`：纤维饱和的算术部分 -/

/-- (iii) `a=1` 侧：记 `v=v_q(M)`。无条件有 `p*q^v∣M` 与 `1≤v`
（因 `q∣M`）；谱侧纤维 cap `M≤p*q^min(v,b)` 一旦供给，算术即给出
`v≤b ∧ M=p*q^v`（`ThresholdArith.fibre_cap_eq`）。cap 的谱侧供给
（每条固定其余坐标的 `q` 纤维至多 `q^min(v,b)` 点）与饱和纤维的
规范补集铺砌待接。 -/
theorem branch_pq_fibre_a_eq_one {p q a b f M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hM : 0 < M)
    (h : BranchPqFibre p q a b f M) (_ha : a = 1) :
    p * q ^ padicValNat q M ∣ M ∧ 1 ≤ padicValNat q M ∧
      (M ≤ p * q ^ min (padicValNat q M) b →
        padicValNat q M ≤ b ∧ M = p * q ^ padicValNat q M) := by
  have hqM : q ∣ M := dvd_trans (dvd_mul_left q p) h.2.1
  have hpM : p ∣ M := dvd_trans (dvd_mul_right p q) h.2.1
  have hdvd : p * q ^ padicValNat q M ∣ M :=
    (((Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)).pow_right _).mul_dvd_of_dvd_of_dvd
      hpM pow_padicValNat_dvd
  have hv1 : 1 ≤ padicValNat q M := by
    haveI : Fact q.Prime := ⟨hq⟩
    have h1 : q ^ 1 ∣ M := by simpa using hqM
    exact (padicValNat_dvd_iff_le hM.ne').mp h1
  exact ⟨hdvd, hv1, fun hcap =>
    ThresholdArith.fibre_cap_eq hp.one_le hq.two_le hM hdvd hcap⟩

/-- (iii) `b=1` 侧（镜像）：记 `u=v_p(M)`。无条件有 `q*p^u∣M` 与
`1≤u`；镜像 cap `M≤q*p^min(u,a)` 一旦供给，算术给出
`u≤a ∧ M=q*p^u`。`a=b=1` 时本条与上一条同时适用（两式都给出
`M=p*q` 型结论，相容）。 -/
theorem branch_pq_fibre_b_eq_one {p q a b f M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hM : 0 < M)
    (h : BranchPqFibre p q a b f M) (_hb : b = 1) :
    q * p ^ padicValNat p M ∣ M ∧ 1 ≤ padicValNat p M ∧
      (M ≤ q * p ^ min (padicValNat p M) a →
        padicValNat p M ≤ a ∧ M = q * p ^ padicValNat p M) := by
  have hqM : q ∣ M := dvd_trans (dvd_mul_left q p) h.2.1
  have hpM : p ∣ M := dvd_trans (dvd_mul_right p q) h.2.1
  have hdvd : q * p ^ padicValNat p M ∣ M :=
    (((Nat.coprime_primes hq hp).mpr (ne_of_gt hpq)).pow_right _).mul_dvd_of_dvd_of_dvd
      hqM pow_padicValNat_dvd
  have hu1 : 1 ≤ padicValNat p M := by
    haveI : Fact p.Prime := ⟨hp⟩
    have h1 : p ^ 1 ∣ M := by simpa using hpM
    exact (padicValNat_dvd_iff_le hM.ne').mp h1
  exact ⟨hdvd, hu1, fun hcap =>
    ThresholdArith.fibre_cap_eq hq.one_le hp.two_le hM hdvd hcap⟩

/-! ## (iv) `p=2, M=q`：§3 二元奇点数 -/

/-- (iv) 算术结论：`N=q*r^f`，即 note-172 §3 的点数形状（无 `r`
大小条件）。最终调用待接签名 `BinaryOddQrEndpoint`（见下）。 -/
theorem branch_binary_q_card {p q r a b f M N : ℕ}
    (h : BranchBinaryQ p q a b f M) (hN : N = r ^ f * M) :
    N = q * r ^ f := by
  rw [hN, h.2.2.2.2, Nat.mul_comm]

/-! ## (v) `p=2, M≥3q`：三子情形的算术结论 -/

/-- (v) 算术结论合取：`K<r*M` 恒成立；`a,b≥2` 子情形另有
`2q<r` 与 `K<r*(r-1)`（同 (ii) active 路线）；`b=1` 子情形门槛化为
`2^(a-1)<r`（最终调用待接签名 `BinaryOneOddExponentEndpoint`）；
`a=1,b≥2` 子情形见下一条。 -/
theorem branch_binary_large_conclusions {p q r a b f M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 0 < a) (hb : 0 < b)
    (hthr : p ^ (a - 1) * q ^ (b - 1) < r) (hM : 0 < M)
    (h : BranchBinaryLarge p q a b f M) :
    p ^ a * q ^ b < r * M ∧
    (2 ≤ a ∧ 2 ≤ b → p * q < r ∧ p ^ a * q ^ b < r * (r - 1)) ∧
    (b = 1 → 2 ^ (a - 1) < r) := by
  refine ⟨r_mul_gt_K_of_branch hp hq hpq ha hb hthr hM (Or.inr (Or.inr h)),
    fun hab => ⟨ThresholdArith.pq_lt_r_of_two_le hp.two_le hq.two_le hab.1 hab.2 hthr,
      ThresholdArith.K_lt_r_mul_r_sub_one hp.two_le hq.two_le hab.1 hab.2 hthr⟩,
    fun hb1 => ?_⟩
  have hp2 : p = 2 := h.2.1
  subst hp2; subst hb1
  simpa using hthr

/-- (v) `a=1,b≥2` 子情形：记 `v=v_q(M)`。纯算术只有三歧
`v<b ∨ v=b ∨ b<v`（`b<v` 算术上可能，如 `M=27,q=3,b=2`）；
谱侧纤维 cap `M≤2*q^min(v,b)` 一旦供给，算术
（`ThresholdArith.binary_fibre_cap_eq`）给出 `v≤b ∧ M=q^v`，排除
`b<v`；此时 `v<b` 蕴含 `M≤q^(b-1)<r`（active 的 `M<r` 判据），
`v=b` 蕴含 `M=q^b`（图形分支：奇坐标投影双射后用已有终端
`GraphTiling.crt_tiles_of_bijective_odd`，双射的谱侧供给待接；
注意裁剪后 `r` 轴指数为 `f`，该终端以 `c:=f` 实例化）。 -/
theorem branch_binary_large_a_eq_one {p q r a b f M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (_hqr : q < r)
    (hb : 2 ≤ b)
    (hthr : p ^ (a - 1) * q ^ (b - 1) < r)
    (h : BranchBinaryLarge p q a b f M) (ha : a = 1) :
    (padicValNat q M < b ∨ padicValNat q M = b ∨ b < padicValNat q M) ∧
    (M ≤ 2 * q ^ min (padicValNat q M) b →
      padicValNat q M ≤ b ∧ M = q ^ padicValNat q M ∧
      (padicValNat q M < b → M < r) ∧
      (padicValNat q M = b → M = q ^ b)) := by
  obtain ⟨-, hp2, hModd, hqM, -, -⟩ := h
  refine ⟨by omega, fun hcap => ?_⟩
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨hvb, hMeq⟩ := ThresholdArith.binary_fibre_cap_eq
    (by omega) hqodd hModd pow_padicValNat_dvd hcap
  refine ⟨hvb, hMeq, fun hvb' => ?_, fun hvb' => by rw [hMeq, hvb']⟩
  have hthr' : q ^ (b - 1) < r := by
    subst hp2; subst ha
    simpa using hthr
  calc M = q ^ padicValNat q M := hMeq
    _ ≤ q ^ (b - 1) := pow_le_pow_right' hq.one_le (by omega)
    _ < r := hthr'

/-! ## 接口验证：公开接口的可编译调用 -/

/-- 数值实例 `p=2,q=3,r=7,a=b=2`（门槛 `2*3=6<7`）、`c` 一般：
顶层声明（若证）在此参数下的调用形式。 -/
theorem threshold_example_2_3_7_2_2 (h : ThresholdSpectralTiling)
    (c : ℕ) (hc : 0 < c)
    (X Y : Finset (CRTBox.Crt 2 3 7 2 2 c))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hs : IsSpectralPair X Y) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y := by
  haveI : NeZero (2 : ℕ) := ⟨two_ne_zero⟩
  haveI : NeZero (3 : ℕ) := ⟨by norm_num⟩
  haveI : NeZero (7 : ℕ) := ⟨by norm_num⟩
  exact h 2 3 7 2 2 c Nat.prime_two (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
    (by norm_num) X Y hX hY hs

/-- `a=1` 一般调用（经 `ThresholdSpectralTiling.a_eq_one`，门槛化为
`q^(b-1)<r`）。 -/
theorem threshold_call_a_eq_one (h : ThresholdSpectralTiling)
    (p q r b c : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hb : 0 < b) (hc : 0 < c) (hthr : q ^ (b - 1) < r)
    (X Y : Finset (CRTBox.Crt p q r 1 b c))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hs : IsSpectralPair X Y) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y :=
  h.a_eq_one p q r b c hp hq hr hpq hqr hb hc hthr X Y hX hY hs

/-- `b=1` 一般调用（经 `ThresholdSpectralTiling.b_eq_one`，门槛化为
`p^(a-1)<r`）。 -/
theorem threshold_call_b_eq_one (h : ThresholdSpectralTiling)
    (p q r a c : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (ha : 0 < a) (hc : 0 < c) (hthr : p ^ (a - 1) < r)
    (X Y : Finset (CRTBox.Crt p q r a 1 c))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hs : IsSpectralPair X Y) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y :=
  h.b_eq_one p q r a c hp hq hr hpq hqr ha hc hthr X Y hX hY hs

/-- `a=b=1` 一般调用（经 `ThresholdSpectralTiling.a_b_eq_one`，门槛
`1<r` 自动成立）。 -/
theorem threshold_call_a_b_eq_one (h : ThresholdSpectralTiling)
    (p q r c : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hc : 0 < c)
    (X Y : Finset (CRTBox.Crt p q r 1 1 c))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hs : IsSpectralPair X Y) :
    CRTBox.Tiles X ∧ CRTBox.Tiles Y :=
  h.a_b_eq_one p q r c hp hq hr hpq hqr hc X Y hX hY hs

/-- 分支谓词的数值实例：`p=2,q=3,a=b=2,f=1,M=6` 落 (ii)；
`a=1,b=2,f=1,M=9` 落 (v) 的 `a=1` 子情形（`M=9≥3q`）。 -/
theorem branch_examples :
    BranchPqActive 2 3 2 2 1 6 ∧ BranchBinaryLarge 2 3 1 2 1 9 := by
  constructor <;> norm_num [BranchPqActive, BranchBinaryLarge, BranchSpectator]

/-! ## 两素数端点核查（Song–Wang arXiv:2611.38476）

核查结论：项目现有模块**没有**两素数谱⇒铺砌接口。
`SupportNoSize.tiles_of_support_no_size` 是三轴「支撑⇒铺砌」终端
（输入是纯阶支撑，不是谱对）；`SpectralPair.IsSpectralPair`、
`CRTBox.Crt/Tiles/Support` 皆三轴；`CRTBridge` 有两轴字符
`productChar₂` 与两轴 CRT 搬运（`isCyclicSpectralPair_crt_iff`、
`tiles_crt_iff`），但无 `ZMod (p^a*q^b)` 上的谱⇒铺砌定理。
故 Song–Wang 需作为待实现端点接入，精确签名如下（`Prop` 定义，
**未证明**，不冒充已证）。可达子结论已证：CRT 乘积形式与字面循环群
形式等价（实现任一即可）；纯阶支撑⇒铺砌的终端步在两轴形式下成立
（经三轴支撑终端 + 平凡第三轴搬运）。谱对⇒纯阶支撑正是 Song–Wang
的数学内容，不在本模块内。 -/

/-- 两轴谱对：`ZMod (p^a) × ZMod (q^b)` 上以 `CRTBridge.productChar₂`
为核的谱表（与三轴 `IsSpectralPair` 同型）。 -/
abbrev IsSpectralPair₂ {p q a b : ℕ} [NeZero p] [NeZero q]
    (X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  IsSpectralTable CRTBridge.productChar₂ X Y

/-- 两轴平移铺砌（唯一表示），即 `ReflectDigit.Tiles` 在两轴群上的实例。 -/
abbrev Tiles₂ {p q a b : ℕ}
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  ReflectDigit.Tiles X

/-- **Song–Wang 两素数端点（待实现，未证明）。** CRT 乘积形式：
不同素数 `p≠q`、正指数，任意非空真实谱对两边都平移铺砌。
依赖标注：arXiv:2611.38476（`Z_{p^a q^b}` 上的 Fuglede 猜想，
谱⇒铺砌方向）；项目内无此定理，Mathlib 亦无。接入时须与原文逐项
核对指数范围（此处取 `a,b≥1`，与 §4 用法一致）与谱对定义
（此处为等势+特征列正交，非空显式给出）。 -/
def SongWangTwoPrime : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q],
    p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ∀ X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → Y.Nonempty → IsSpectralPair₂ X Y →
      Tiles₂ X ∧ Tiles₂ Y

/-- **Song–Wang 端点的字面循环群形式（待实现，未证明）**：
`ZMod (p^a*q^b)` 上以 `stdAddChar (x*y)` 为核的谱对
（`CRTBridge.IsCyclicSpectralPair`）两边都平移铺砌。 -/
def SongWangCyclic : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q] [NeZero (p ^ a * q ^ b)],
    p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ∀ X Y : Finset (ZMod (p ^ a * q ^ b)),
      X.Nonempty → Y.Nonempty → CRTBridge.IsCyclicSpectralPair X Y →
      ReflectDigit.Tiles X ∧ ReflectDigit.Tiles Y

/-- 两形式等价（已证）：经 `CRTBridge` 两轴桥搬运，点侧用 `crtPhi`、
频率侧用单位缩放的 `crtPsi`。实现 Song–Wang 时证任一形式即可，
另一形式由此免费得到。 -/
theorem songWangTwoPrime_iff_cyclic :
    SongWangTwoPrime ↔ SongWangCyclic := by
  constructor
  · intro h p q a b _ _ _ hp hq hpq ha hb X Y hX hY hs
    have hcop : (p ^ a).Coprime (q ^ b) :=
      ((Nat.coprime_primes hp hq).mpr hpq).pow a b
    have hs2 : IsSpectralPair₂ (X.image (CRTBridge.crtPhi hcop))
        (Y.image (CRTBridge.crtPsi hcop)) :=
      (CRTBridge.isCyclicSpectralPair_crt_iff hcop).mp hs
    obtain ⟨hTX, hTY⟩ := h p q a b hp hq hpq ha hb _ _
      (hX.image _) (hY.image _) hs2
    exact ⟨(CRTBridge.tiles_crt_iff hcop).mpr hTX,
      (CRTBridge.tiles_image_addEquiv_iff (CRTBridge.crtPsi hcop)).mpr hTY⟩
  · intro h p q a b _ _ hp hq hpq ha hb X Y hX hY hs
    have hcop : (p ^ a).Coprime (q ^ b) :=
      ((Nat.coprime_primes hp hq).mpr hpq).pow a b
    haveI : NeZero (p ^ a * q ^ b) :=
      ⟨mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)⟩
    -- 拉回字面循环群：点侧 `crtPhi.symm`、频率侧 `crtPsi.symm`。
    set X' := X.image (CRTBridge.crtPhi hcop).symm with hX'
    set Y' := Y.image (CRTBridge.crtPsi hcop).symm with hY'
    have hXX : X'.image (CRTBridge.crtPhi hcop) = X := by
      rw [hX', Finset.image_image]
      have : (CRTBridge.crtPhi hcop) ∘ (CRTBridge.crtPhi hcop).symm = id :=
        funext fun x => by simp
      rw [this, Finset.image_id]
    have hYY : Y'.image (CRTBridge.crtPsi hcop) = Y := by
      rw [hY', Finset.image_image]
      have : (CRTBridge.crtPsi hcop) ∘ (CRTBridge.crtPsi hcop).symm = id :=
        funext fun x => by simp
      rw [this, Finset.image_id]
    have hs' : CRTBridge.IsCyclicSpectralPair X' Y' := by
      rw [CRTBridge.isCyclicSpectralPair_crt_iff hcop, hXX, hYY]
      exact hs
    obtain ⟨hTX, hTY⟩ := h p q a b hp hq hpq ha hb X' Y'
      (hX.image _) (hY.image _) hs'
    constructor
    · have := (CRTBridge.tiles_crt_iff hcop).mp hTX
      rwa [hXX] at this
    · have := (CRTBridge.tiles_image_addEquiv_iff (CRTBridge.crtPsi hcop)).mp hTY
      rwa [hYY] at this

/-- 两轴纯阶支撑：经平凡第三轴 `ZMod (r^0)` 嵌入三轴
`CRTBox.Support`（`r` 为任一与 `p,q` 不同的素数，支撑内容只涉及
`p,q` 两轴的纯阶零点）。 -/
def Support₂ {p q a b : ℕ} (r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  CRTBox.Support
    (X.image (fun x => ((x.1, x.2, 0) : CRTBox.Crt p q r a b 0)))
    (Y.image (fun x => ((x.1, x.2, 0) : CRTBox.Crt p q r a b 0)))

/-- `![p,q,r]` 在两两不同时单射（`tiles_of_support_no_size` 的输入）。 -/
theorem axes_injective_of_ne {p q r : ℕ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Function.Injective (CRTBox.axes p q r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [CRTBox.axes]

/-- **纯阶表满⇒铺砌的终端步（两轴形式，已证）。** 两轴纯阶支撑
`Support₂ X Y` + 非空 + 等势 ⇒ `X` 平移铺砌。路线：三轴终端
`CRTBox.tiles_of_support_no_size`（无点数形状假设）+ 沿
`(x,y)↦(x,y,0)` 加法同构搬运回两轴。Song–Wang 剩下要供的正是
「谱对⇒`Support₂`（双向）」这一段。 -/
theorem tiles₂_of_support₂ {p q r a b : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hX : X.Nonempty) (hcard : X.card = Y.card)
    (hs : Support₂ r X Y) : Tiles₂ X := by
  classical
  let e : (ZMod (p ^ a) × ZMod (q ^ b)) ≃+ CRTBox.Crt p q r a b 0 :=
    { toFun := fun x => (x.1, x.2, 0)
      invFun := fun x => (x.1, x.2.1)
      left_inv := fun x => rfl
      right_inv := fun x => by
        haveI : Subsingleton (ZMod (r ^ 0)) := by
          rw [pow_zero]; infer_instance
        obtain ⟨x1, x2, x3⟩ := x
        rw [show x3 = 0 from Subsingleton.elim _ _]
      map_add' := fun x y => by
        apply Prod.ext rfl
        apply Prod.ext rfl
        exact (add_zero (0 : ZMod (r ^ 0))).symm }
  have hinj : Function.Injective
      (fun x : ZMod (p ^ a) × ZMod (q ^ b) =>
        ((x.1, x.2, 0) : CRTBox.Crt p q r a b 0)) := by
    intro x y h
    change (x.1, x.2, (0 : ZMod (r ^ 0))) = (y.1, y.2, (0 : ZMod (r ^ 0))) at h
    injection h with h1 h2
    injection h2 with h2' _
    exact Prod.ext h1 h2'
  have hprime : ∀ i, Nat.Prime (CRTBox.axes p q r i) := by
    intro i
    fin_cases i
    · simpa [CRTBox.axes] using hp
    · simpa [CRTBox.axes] using hq
    · simpa [CRTBox.axes] using hr
  have hTiles : CRTBox.Tiles
      (X.image (fun x => ((x.1, x.2, 0) : CRTBox.Crt p q r a b 0))) :=
    CRTBox.tiles_of_support_no_size hprime (axes_injective_of_ne hpq hpr hqr)
      (hX.image _)
      (by rw [Finset.card_image_of_injective _ hinj,
        Finset.card_image_of_injective _ hinj]; exact hcard)
      hs
  have hTiles' : ReflectDigit.Tiles (X.image e) := hTiles
  exact (CRTBridge.tiles_image_addEquiv_iff e).mpr hTiles'

/-- 双岸版终端步：双向支撑 ⇒ 两边都铺砌。 -/
theorem tiles₂_both_of_support₂ {p q r a b : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hcard : X.card = Y.card)
    (hsXY : Support₂ r X Y) (hsYX : Support₂ r Y X) :
    Tiles₂ X ∧ Tiles₂ Y :=
  ⟨tiles₂_of_support₂ hp hq hr hpq hpr hqr hX hcard hsXY,
    tiles₂_of_support₂ hp hq hr hpq hpr hqr hY hcard.symm hsYX⟩

/-! ## (iv)/(v) 二元端点的待接签名（未证明） -/

/-- **(B1) 二元奇点数端点（待实现，未证明）**，note-172 §3：
`C_(2^a)×C_(q^b)×C_(r^c)`（`q<r` 奇素数）中点数 `q*r^f` 的任意
非空真实谱对两边都平移铺砌，无 `r` 大小条件。(iv) 分支
（`M=q`，`N=q*r^f`）的最终调用即此签名。注意纸稿 §3 的强形式还含
规范补集与固定 mate 的公共补集（carry 内部要用），本签名只取
(iv) 终端所需的铺砌结论；接入强形式时另设签名。 -/
def BinaryOddQrEndpoint : Prop :=
  ∀ (q r a b c f : ℕ) [NeZero q] [NeZero r],
    q.Prime → r.Prime → q < r → 0 < a → 0 < b → 0 < c →
    ∀ X Y : Finset (CRTBox.Crt 2 q r a b c),
      X.Nonempty → Y.Nonempty → IsSpectralPair X Y →
      X.card = q * r ^ f →
      CRTBox.Tiles X ∧ CRTBox.Tiles Y

/-- **(B2) 一奇轴指数 1 端点（待实现，未证明）**，note-121：
`C_(2^a)×C_q×C_(r^c)`（`q<r` 奇素数）中任意奇点数非空真实谱对
两边都平移铺砌，无点数/素数大小门槛。(v) 分支 `b=1` 子情形
（`M` 奇、`f` 任意使 `N=r^f*M` 奇）的最终调用即此签名
（裁剪前后皆可调用）。规范补集强形式同上注。 -/
def BinaryOneOddExponentEndpoint : Prop :=
  ∀ (q r a c : ℕ) [NeZero q] [NeZero r],
    q.Prime → r.Prime → q < r → 0 < a → 0 < c →
    ∀ X Y : Finset (CRTBox.Crt 2 q r a 1 c),
      X.Nonempty → Y.Nonempty → IsSpectralPair X Y →
      Odd X.card →
      CRTBox.Tiles X ∧ CRTBox.Tiles Y

/-! ## 已有最终调用点的签名核对（编译期引用） -/

#check @DeleteSupply.delete_spectral_pair_of_not_dvd
#check @PureListReflection.reflected_of_mul_gt
#check @GraphTiling.crt_tiles_of_bijective_odd
#check @CRTBox.tiles_of_support_no_size
#check @CRTBridge.crt_bridge
#check @ThresholdArith.fibre_cap_eq
#check @ThresholdArith.binary_fibre_cap_eq

#check @branch_cover
#check @branch_pairwise_disjoint
#check @branch_exactly_one
#check @r_mul_gt_K_of_branch
#check @branch_spectator_not_dvd
#check @branch_pq_active_conclusions
#check @branch_pq_fibre_a_eq_one
#check @branch_pq_fibre_b_eq_one
#check @branch_binary_q_card
#check @branch_binary_large_conclusions
#check @branch_binary_large_a_eq_one
#check @threshold_example_2_3_7_2_2
#check @threshold_call_a_eq_one
#check @threshold_call_b_eq_one
#check @threshold_call_a_b_eq_one
#check @SongWangTwoPrime
#check @SongWangCyclic
#check @songWangTwoPrime_iff_cyclic
#check @tiles₂_of_support₂
#check @tiles₂_both_of_support₂
#check @BinaryOddQrEndpoint
#check @BinaryOneOddExponentEndpoint

#print axioms branch_cover
#print axioms branch_pairwise_disjoint
#print axioms branch_exactly_one
#print axioms r_mul_gt_K_of_pq_le
#print axioms r_mul_gt_K_of_branch
#print axioms branch_spectator_rM_not_guaranteed
#print axioms branch_binary_q_rM_not_guaranteed
#print axioms not_dvd_N_of_not_dvd_M
#print axioms not_dvd_N_iff
#print axioms branch_spectator_not_dvd
#print axioms branch_pq_active_conclusions
#print axioms branch_pq_fibre_a_eq_one
#print axioms branch_pq_fibre_b_eq_one
#print axioms branch_binary_q_card
#print axioms branch_binary_large_conclusions
#print axioms branch_binary_large_a_eq_one
#print axioms threshold_example_2_3_7_2_2
#print axioms threshold_call_a_eq_one
#print axioms threshold_call_b_eq_one
#print axioms threshold_call_a_b_eq_one
#print axioms branch_examples
#print axioms songWangTwoPrime_iff_cyclic
#print axioms axes_injective_of_ne
#print axioms tiles₂_of_support₂
#print axioms tiles₂_both_of_support₂

end PaqBRC.BranchCover
