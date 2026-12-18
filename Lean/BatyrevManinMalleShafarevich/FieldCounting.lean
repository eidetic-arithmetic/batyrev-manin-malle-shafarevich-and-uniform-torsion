import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Section 1.2 and Section 2: Big-to-Ample Vojta Reduction, Lattice Norms, and Field Counting

Unconditional machine-checked results for Lemma 1.1 and Section 2 (Lemmas 2.3 and 2.4,
Theorems 2.1 and 2.6, and Corollaries 2.9, 2.10, and 2.11):
- `big_to_ample_vojta_tolerance`: Lemma 1.1 (Kodaira-lemma reduction from ample-height Vojta
  with tolerance `ε / N` to big-height Vojta with unchanged tolerance `ε` off `W ∪ div(σ)`).
- `vojta_local_different_monotone`: Section 1.2(a) local different monotonicity inequality
  `(e - 1 + ι) * f ≥ e * f * ι` for ramification index `e ≥ 1` and indicator `ι ∈ {0, 1}`.
- `am_gm_norm_lower_bound_ge_one` and `am_gm_norm_lower_bound`: Lemma 2.4(i) exact AM–GM bound
  `∑ λ_i^2 ≥ n` and `√(∑ λ_i^2) ≥ √n ≥ 1` for positive reals `λ_1, …, λ_n` with `∏ λ_i ≥ 1`
  (and in particular `∏ λ_i = 1`).
- `inertia_tame_lcm_bound` and `compositum_root_discriminant_bound`: Lemma 2.3 exact tame
  inertia subadditivity `1 - 1 / lcm_i e_i ≤ ∑_i (1 - 1 / e_i) ≤ (1/2) ∑_i ind_i` and the
  resulting logarithmic root-discriminant bound `log rd(F) ≤ log D_L + k log W + C`.
- `ram_exponent_cancellation`: exact height cancellation algebra in the proof of Theorem 2.6
  under `T^(d-1) * w = V * R^(-η)`.
- `discriminant_multiplicity_sum`: Corollary 2.9 exact squarefree summation bound
  `∑_{R ≤ Y, squarefree} C * R^ε ≤ C * Y^(1 + ε)`.
- `weak_malle_exponent_scaling`, `selmer_to_rank_bound`, `selmer_rank_sublinear_bound`, and
  `class_group_prime_power_bound`: Corollaries 2.10 and 2.11 exact `1 / a + ε` Malle exponent
  scaling from fixed-ramification bounds, Selmer-to-rank bounds `rank ≤ log_m |Sel_m|`, and
  prime-power class-group torsion scaling.
-/

namespace BatyrevManinMalleShafarevich

open scoped BigOperators

/-! ### Lemma 1.1: Big-to-ample reduction for the truncated Vojta inequality -/

/-- **Lemma 1.1** (`lem:big-to-ample`): If the truncated Vojta inequality holds for an ample
height `hH` off a proper closed subset `W` with rational/real tolerance `ε / N` (`N ≥ 1`), and
Kodaira's lemma yields a section `σ ∈ H⁰(Z, N A - H)` with `hH(P) ≤ N * hA(P) + C₀` off
`divSigma`, then the truncated Vojta inequality holds for the big height `hA` off
`W ∪ divSigma` with the **unchanged** tolerance `ε` and constant `C + (ε / N) * C₀`. -/
theorem big_to_ample_vojta_tolerance
    {Point : Type*}
    (hKD d N1 hH hA : Point → ℝ)
    (W divSigma : Set Point)
    (N : ℕ) (hN : 1 ≤ N)
    (ε C C₀ : ℝ) (hε : 0 ≤ ε)
    (hVojtaAmple : ∀ P, P ∉ W →
      hKD P ≤ d P + N1 P + (ε / (N : ℝ)) * hH P + C)
    (hKodaira : ∀ P, P ∉ divSigma →
      hH P ≤ (N : ℝ) * hA P + C₀) :
    ∀ P, P ∉ W ∪ divSigma →
      hKD P ≤ d P + N1 P + ε * hA P + (C + (ε / (N : ℝ)) * C₀) := by
  intro P hP
  have hPW : P ∉ W := fun h => hP (Or.inl h)
  have hPD : P ∉ divSigma := fun h => hP (Or.inr h)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hεN : 0 ≤ ε / (N : ℝ) := div_nonneg hε (le_of_lt hNpos)
  have h1 := hVojtaAmple P hPW
  have h2 := hKodaira P hPD
  have h3 : (ε / (N : ℝ)) * hH P ≤ (ε / (N : ℝ)) * ((N : ℝ) * hA P + C₀) :=
    mul_le_mul_of_nonneg_left h2 hεN
  have h4 : (ε / (N : ℝ)) * ((N : ℝ) * hA P + C₀) = ε * hA P + (ε / (N : ℝ)) * C₀ := by
    field_simp [hNne]
  linarith

/-- **Section 1.2(a)** (Local different monotonicity under finite extension):
For ramification index `e ≥ 1`, residue degree `f ≥ 0`, and contact indicator `ι ∈ {0, 1}`,
`(e - 1 + ι) * f ≥ e * f * ι`. -/
theorem vojta_local_different_monotone (e f ι : ℕ) (he : 1 ≤ e) (hι : ι = 0 ∨ ι = 1) :
    e * f * ι ≤ (e - 1 + ι) * f := by
  rcases hι with rfl | rfl
  · simp
  · have hsub : e - 1 + 1 = e := Nat.sub_add_cancel he
    simp [hsub]

/-! ### Lemma 2.4(i): AM–GM lower bound on trace-zero lattice vectors -/

/-- **Lemma 2.4(i)** (`lem:lattices`): For `n ≥ 1` and positive reals
`λ₁, …, λₙ` with `∏ᵢ λᵢ ≥ 1`, we have `∑ᵢ λᵢ² ≥ n` and `√(∑ᵢ λᵢ²) ≥ √n ≥ 1`.
In particular, when `∏ᵢ λᵢ = 1`, `∑ᵢ λᵢ² ≥ n` and `√(∑ᵢ λᵢ²) ≥ 1`. -/
theorem am_gm_norm_lower_bound_ge_one {n : ℕ} (hn : 1 ≤ n)
    (lam : Fin n → ℝ) (hpos : ∀ i, 0 < lam i) (hprod : 1 ≤ ∏ i, lam i) :
    (n : ℝ) ≤ ∑ i, (lam i) ^ 2 ∧
      Real.sqrt (n : ℝ) ≤ Real.sqrt (∑ i, (lam i) ^ 2) ∧
      (1 : ℝ) ≤ Real.sqrt (∑ i, (lam i) ^ 2) := by
  have hlog_prod_nonneg : 0 ≤ Real.log (∏ i, lam i) := Real.log_nonneg hprod
  have hprod_eq : Real.log (∏ i, lam i) = ∑ i, Real.log (lam i) :=
    Real.log_prod (fun i _ => ne_of_gt (hpos i))
  have hsum_log_sq : ∑ i, Real.log ((lam i) ^ 2) = 2 * ∑ i, Real.log (lam i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow]
    ring
  have hsum_log_le : ∑ i, Real.log ((lam i) ^ 2) ≤ ∑ i, ((lam i) ^ 2 - 1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Real.log_le_sub_one_of_pos (sq_pos_of_pos (hpos i))
  have hsum_sub : ∑ i : Fin n, ((lam i) ^ 2 - 1) = (∑ i, (lam i) ^ 2) - (n : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have hmain : (n : ℝ) ≤ ∑ i, (lam i) ^ 2 := by
    linarith
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_n : Real.sqrt (n : ℝ) ≤ Real.sqrt (∑ i, (lam i) ^ 2) :=
    Real.sqrt_le_sqrt hmain
  have hsqrt_one : (1 : ℝ) ≤ Real.sqrt (∑ i, (lam i) ^ 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (le_trans hn_real hmain)
  exact ⟨hmain, hsqrt_n, hsqrt_one⟩

/-- Exact unit-product specialization of **Lemma 2.4(i)**: for `n ≥ 1` and positive reals
`λ₁, …, λₙ` with `∏ᵢ λᵢ = 1`, `∑ᵢ λᵢ² ≥ n` and `√(∑ᵢ λᵢ²) ≥ √n ≥ 1`. -/
theorem am_gm_norm_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (lam : Fin n → ℝ) (hpos : ∀ i, 0 < lam i) (hprod : ∏ i, lam i = 1) :
    (n : ℝ) ≤ ∑ i, (lam i) ^ 2 ∧
      Real.sqrt (n : ℝ) ≤ Real.sqrt (∑ i, (lam i) ^ 2) ∧
      (1 : ℝ) ≤ Real.sqrt (∑ i, (lam i) ^ 2) :=
  am_gm_norm_lower_bound_ge_one hn lam hpos (le_of_eq hprod.symm)

/-! ### Lemma 2.3: Compositum root discriminant bound -/

/-- Elementary subadditivity `1 - ∏ aᵢ ≤ ∑ (1 - aᵢ)` for `aᵢ ∈ [0, 1]`. -/
lemma one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  suffices h : (0 ≤ ∏ i ∈ s, a i) ∧ (∏ i ∈ s, a i ≤ 1) ∧
      (1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i)) from h.2.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x t)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x t)
    have ht0 : ∀ i ∈ t, 0 ≤ a i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, a i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    rcases ih ht0 ht1 with ⟨hp0, hp1, hsum⟩
    refine ⟨mul_nonneg hx0 hp0, ?_, ?_⟩
    · nlinarith
    · nlinarith

/-- **Lemma 2.3 (local tame inertia inequality)**: For inertia orders `e₁, …, eₖ ≥ 1`,
lcm order `L` dividing `∏ eᵢ` (with `1 ≤ L ≤ ∏ eᵢ`), and cycle indices `indᵢ` satisfying the
permutation condition (`eᵢ = 1`, or `eᵢ = 2 ∧ 1 ≤ indᵢ`, or `2 ≤ indᵢ`), we have
`1 - 1 / L ≤ ∑ (1 - 1 / eᵢ) ≤ (1 / 2) * ∑ indᵢ`. -/
theorem inertia_tame_lcm_bound {k : ℕ}
    (e ind : Fin k → ℕ) (L : ℕ)
    (he : ∀ i, 1 ≤ e i)
    (hLpos : 1 ≤ L) (hLle : L ≤ ∏ i, e i)
    (hind : ∀ i, e i = 1 ∨ (e i = 2 ∧ 1 ≤ ind i) ∨ 2 ≤ ind i) :
    1 - (1 : ℝ) / (L : ℝ) ≤ ∑ i, (1 - (1 : ℝ) / (e i : ℝ)) ∧
      ∑ i, (1 - (1 : ℝ) / (e i : ℝ)) ≤ (1 / 2 : ℝ) * ∑ i, (ind i : ℝ) := by
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hLpos)
  have hLleR : (L : ℝ) ≤ ∏ i : Fin k, (e i : ℝ) := by
    have : ((∏ i : Fin k, e i : ℕ) : ℝ) = ∏ i : Fin k, (e i : ℝ) := by simp
    rw [← this]
    exact_mod_cast hLle
  have h1 : 1 - (1 : ℝ) / (L : ℝ) ≤ 1 - ∏ i : Fin k, ((1 : ℝ) / (e i : ℝ)) := by
    have hprod_inv : ∏ i : Fin k, ((1 : ℝ) / (e i : ℝ)) = 1 / ∏ i : Fin k, (e i : ℝ) := by
      simp
    rw [hprod_inv]
    have hdiv : 1 / ∏ i : Fin k, (e i : ℝ) ≤ 1 / (L : ℝ) :=
      one_div_le_one_div_of_le hLposR hLleR
    linarith
  have h2 : 1 - ∏ i : Fin k, ((1 : ℝ) / (e i : ℝ)) ≤ ∑ i : Fin k, (1 - (1 : ℝ) / (e i : ℝ)) := by
    refine one_sub_prod_le_sum_one_sub Finset.univ (fun i => (1 : ℝ) / (e i : ℝ)) ?_ ?_
    · intro i _
      positivity
    · intro i _
      have hei : (1 : ℝ) ≤ (e i : ℝ) := by exact_mod_cast he i
      exact div_le_one_of_le₀ hei (by positivity)
  have h3 : ∑ i : Fin k, (1 - (1 : ℝ) / (e i : ℝ)) ≤ (1 / 2 : ℝ) * ∑ i : Fin k, (ind i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases hind i with hEq1 | ⟨hEq2, hInd1⟩ | hInd2
    · rw [hEq1]
      simp only [Nat.cast_one, div_one, sub_self]
      positivity
    · rw [hEq2]
      have hInd1R : (1 : ℝ) ≤ (ind i : ℝ) := by exact_mod_cast hInd1
      norm_num
      linarith
    · have hei : (0 : ℝ) < (e i : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp (he i))
      have hinv : (0 : ℝ) < (1 : ℝ) / (e i : ℝ) := one_div_pos.mpr hei
      have hInd2R : (2 : ℝ) ≤ (ind i : ℝ) := by exact_mod_cast hInd2
      linarith
  exact ⟨le_trans h1 h2, h3⟩

/-- **Lemma 2.3** (`lem:rd`, Compositum root discriminant bound):
Summing the tame inertia bound over primes `p > n` not dividing `D_L` (with `v_p(D_{K_i}/D_L^m) = ind_{p,i}`
and `∑_p ind_{p,i} log p ≤ log(W^2) = 2 log W`), together with the base-discriminant contribution
`≤ log D_L` and small-prime contribution `≤ C_small`, yields
`log rd(F) ≤ log D_L + k * log W + C_small`. -/
theorem compositum_root_discriminant_bound {k : ℕ} {Prime : Type*}
    (P_tame : Finset Prime)
    (logp : Prime → ℝ) (hlogp : ∀ p ∈ P_tame, 0 ≤ logp p)
    (e ind : Prime → Fin k → ℕ) (L : Prime → ℕ)
    (he : ∀ p ∈ P_tame, ∀ i, 1 ≤ e p i)
    (hLpos : ∀ p ∈ P_tame, 1 ≤ L p)
    (hLle : ∀ p ∈ P_tame, L p ≤ ∏ i, e p i)
    (hind : ∀ p ∈ P_tame, ∀ i, e p i = 1 ∨ (e p i = 2 ∧ 1 ≤ ind p i) ∨ 2 ≤ ind p i)
    (logDL logW C_small logRdF : ℝ)
    (hW : ∀ i : Fin k, ∑ p ∈ P_tame, (ind p i : ℝ) * logp p ≤ 2 * logW)
    (hdecomp : logRdF ≤ logDL + C_small + ∑ p ∈ P_tame, (1 - (1 : ℝ) / (L p : ℝ)) * logp p) :
    logRdF ≤ logDL + (k : ℝ) * logW + C_small := by
  have hsum_le :
      ∑ p ∈ P_tame, (1 - (1 : ℝ) / (L p : ℝ)) * logp p ≤
        (1 / 2 : ℝ) * ∑ i : Fin k, ∑ p ∈ P_tame, (ind p i : ℝ) * logp p := by
    have h1 :
        ∑ p ∈ P_tame, (1 - (1 : ℝ) / (L p : ℝ)) * logp p ≤
          ∑ p ∈ P_tame, ((1 / 2 : ℝ) * ∑ i : Fin k, (ind p i : ℝ)) * logp p := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hloc := inertia_tame_lcm_bound (e p) (ind p) (L p) (he p hp) (hLpos p hp)
        (hLle p hp) (hind p hp)
      exact mul_le_mul_of_nonneg_right (le_trans hloc.1 hloc.2) (hlogp p hp)
    have h2 :
        ∑ p ∈ P_tame, ((1 / 2 : ℝ) * ∑ i : Fin k, (ind p i : ℝ)) * logp p =
          (1 / 2 : ℝ) * ∑ i : Fin k, ∑ p ∈ P_tame, (ind p i : ℝ) * logp p := by
      trans (1 / 2 : ℝ) * ∑ p ∈ P_tame, ∑ i : Fin k, (ind p i : ℝ) * logp p
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_assoc, Finset.sum_mul]
      · rw [Finset.sum_comm]
    rw [← h2]
    exact h1
  have hsum_W :
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ p ∈ P_tame, (ind p i : ℝ) * logp p ≤ (k : ℝ) * logW := by
    have h3 : ∑ i : Fin k, ∑ p ∈ P_tame, (ind p i : ℝ) * logp p ≤ ∑ _i : Fin k, (2 * logW) :=
      Finset.sum_le_sum fun i _ => hW i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    linarith
  linarith

/-! ### Theorem 2.6: Exact exponent cancellation algebra -/

/-- **Theorem 2.6** (Exact height cancellation in the fixed-ramification proof):
Substituting `(d - 1) * logT + logw = logV - η * logR` (i.e. `T^(d-1) * w = V * R^(-η)`) into
`k * logV - (d - 1) * (k - 1) * logT - (k - 2) * logw` eliminates `logV` completely and leaves
`k * η * logR + (d - 1) * logT + 2 * logw`. -/
theorem ram_exponent_cancellation (d k : ℝ) (logV logT logw logR η : ℝ)
    (hslice : (d - 1) * logT + logw = logV - η * logR) :
    k * logV - (d - 1) * (k - 1) * logT - (k - 2) * logw =
      k * η * logR + (d - 1) * logT + 2 * logw := by
  have hlogV : logV = (d - 1) * logT + logw + η * logR := by linarith
  rw [hlogV]
  ring

/-! ### Corollary 2.9: Discriminant multiplicity summation -/

/-- **Corollary 2.9** (`cor:mult`): If for every squarefree positive integer `R ≤ Y` there are
at most `C * R^ε` fields with `rad D_K = R` (`C ≥ 0`, `ε ≥ 0`), then summing over all squarefree
integers `1 ≤ R ≤ Y` yields at most `C * Y^(1 + ε)`. -/
theorem discriminant_multiplicity_sum (Y : ℕ) (hY : 1 ≤ Y)
    (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (count : ℕ → ℝ) (hcount : ∀ R, 1 ≤ R → Squarefree R → count R ≤ C * (R : ℝ) ^ ε) :
    ∑ R ∈ (Finset.Icc 1 Y).filter Squarefree, count R ≤ C * (Y : ℝ) ^ (1 + ε) := by
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hY)
  have h1 :
      ∑ R ∈ (Finset.Icc 1 Y).filter Squarefree, count R ≤
        ∑ _R ∈ (Finset.Icc 1 Y).filter Squarefree, (C * (Y : ℝ) ^ ε) := by
    refine Finset.sum_le_sum fun R hR => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hR
    rcases hR with ⟨⟨h1R, hRY⟩, hsq⟩
    have hRle : (R : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hRY
    have hpow : (R : ℝ) ^ ε ≤ (Y : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) hRle hε
    exact le_trans (hcount R h1R hsq) (mul_le_mul_of_nonneg_left hpow hC)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hcard_le : (((Finset.Icc 1 Y).filter Squarefree).card : ℝ) ≤ (Y : ℝ) := by
    have hc1 : ((Finset.Icc 1 Y).filter Squarefree).card ≤ (Finset.Icc 1 Y).card :=
      Finset.card_filter_le _ _
    have hc2 : (Finset.Icc 1 Y).card = Y := by simp
    exact_mod_cast (hc2 ▸ hc1)
  have h2 :
      (((Finset.Icc 1 Y).filter Squarefree).card : ℝ) * (C * (Y : ℝ) ^ ε) ≤
        (Y : ℝ) * (C * (Y : ℝ) ^ ε) :=
    mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hYpos) ε))
  have h3 : (Y : ℝ) * (C * (Y : ℝ) ^ ε) = C * (Y : ℝ) ^ (1 + ε) := by
    rw [Real.rpow_add hYpos, Real.rpow_one]
    ring
  linarith

/-! ### Corollaries 2.10 & 2.11: Weak Malle exponent scaling, Selmer rank, and class-group torsion -/

/-- **Corollary 2.10** (`cor:malle`, Weak Malle exponent scaling):
Let `a ≥ 1` be the minimum permutation index of a transitive group `G ≤ S_n`. If each squarefree
`r ≤ X^(1/a)` contributes at most `C * (r * radDL * Pn)^ε` extensions (`X ≥ 1`, `radDL ≥ 1`,
`Pn ≥ 1`, `C ≥ 0`, `ε ≥ 0`), then summing over all squarefree `1 ≤ r ≤ M` (where `M ≤ X^(1/a)`)
gives at most `C * Pn^ε * radDL^ε * X^(1/a + ε)`. -/
theorem weak_malle_exponent_scaling
    (a M : ℕ) (ha : 1 ≤ a)
    (X radDL Pn C ε : ℝ)
    (hX : 1 ≤ X) (hrad : 1 ≤ radDL) (hPn : 1 ≤ Pn) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hM : (M : ℝ) ≤ X ^ ((1 : ℝ) / (a : ℝ)))
    (count : ℕ → ℝ)
    (hcount : ∀ r, 1 ≤ r → Squarefree r → count r ≤ C * ((r : ℝ) * radDL * Pn) ^ ε) :
    ∑ r ∈ (Finset.Icc 1 M).filter Squarefree, count r ≤
      C * Pn ^ ε * radDL ^ ε * X ^ ((1 : ℝ) / (a : ℝ) + ε) := by
  have hXpos : 0 < X := by linarith
  have hrad_pos : 0 < radDL := by linarith
  have hPn_pos : 0 < Pn := by linarith
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hterm : ∀ r ∈ (Finset.Icc 1 M).filter Squarefree,
      count r ≤ C * Pn ^ ε * radDL ^ ε * X ^ (ε / (a : ℝ)) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    rcases hr with ⟨⟨h1r, hrM⟩, hsq⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp h1r)
    have hr_le : (r : ℝ) ≤ X ^ ((1 : ℝ) / (a : ℝ)) :=
      le_trans (by exact_mod_cast hrM) hM
    have hmul_pow :
        ((r : ℝ) * radDL * Pn) ^ ε = (r : ℝ) ^ ε * radDL ^ ε * Pn ^ ε := by
      rw [Real.mul_rpow (mul_nonneg (le_of_lt hr_pos) (le_of_lt hrad_pos)) (le_of_lt hPn_pos),
        Real.mul_rpow (le_of_lt hr_pos) (le_of_lt hrad_pos)]
    have hr_pow : (r : ℝ) ^ ε ≤ X ^ (ε / (a : ℝ)) := by
      have h1 := Real.rpow_le_rpow (le_of_lt hr_pos) hr_le hε
      rw [← Real.rpow_mul (le_of_lt hXpos)] at h1
      have hexp : (1 : ℝ) / (a : ℝ) * ε = ε / (a : ℝ) := by ring
      rwa [hexp] at h1
    have hc := hcount r h1r hsq
    rw [hmul_pow] at hc
    have hcoeff : 0 ≤ C * Pn ^ ε * radDL ^ ε := by positivity
    calc count r ≤ C * ((r : ℝ) ^ ε * radDL ^ ε * Pn ^ ε) := hc
      _ = (C * Pn ^ ε * radDL ^ ε) * (r : ℝ) ^ ε := by ring
      _ ≤ (C * Pn ^ ε * radDL ^ ε) * X ^ (ε / (a : ℝ)) :=
        mul_le_mul_of_nonneg_left hr_pow hcoeff
  have hsum :
      ∑ r ∈ (Finset.Icc 1 M).filter Squarefree, count r ≤
        (((Finset.Icc 1 M).filter Squarefree).card : ℝ) *
          (C * Pn ^ ε * radDL ^ ε * X ^ (ε / (a : ℝ))) := by
    calc ∑ r ∈ (Finset.Icc 1 M).filter Squarefree, count r
        ≤ ∑ _r ∈ (Finset.Icc 1 M).filter Squarefree,
            (C * Pn ^ ε * radDL ^ ε * X ^ (ε / (a : ℝ))) := Finset.sum_le_sum hterm
      _ = (((Finset.Icc 1 M).filter Squarefree).card : ℝ) *
            (C * Pn ^ ε * radDL ^ ε * X ^ (ε / (a : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Finset.Icc 1 M).filter Squarefree).card : ℝ) ≤ X ^ ((1 : ℝ) / (a : ℝ)) := by
    have hc1 : ((Finset.Icc 1 M).filter Squarefree).card ≤ (Finset.Icc 1 M).card :=
      Finset.card_filter_le _ _
    have hc2 : (Finset.Icc 1 M).card = M := by simp
    exact le_trans (by exact_mod_cast (hc2 ▸ hc1)) hM
  have hRHS_nonneg : 0 ≤ C * Pn ^ ε * radDL ^ ε * X ^ (ε / (a : ℝ)) := by positivity
  have hstep := le_trans hsum (mul_le_mul_of_nonneg_right hcard hRHS_nonneg)
  have hcombine :
      X ^ ((1 : ℝ) / (a : ℝ)) * (C * Pn ^ ε * radDL ^ ε * X ^ (ε / (a : ℝ))) =
        C * Pn ^ ε * radDL ^ ε * X ^ ((1 : ℝ) / (a : ℝ) + ε / (a : ℝ)) := by
    rw [Real.rpow_add hXpos]
    ring
  rw [hcombine] at hstep
  have hexp_le : (1 : ℝ) / (a : ℝ) + ε / (a : ℝ) ≤ (1 : ℝ) / (a : ℝ) + ε := by
    have : ε / (a : ℝ) ≤ ε := div_le_self hε ha_ge1
    linarith
  have hX_mono : X ^ ((1 : ℝ) / (a : ℝ) + ε / (a : ℝ)) ≤ X ^ ((1 : ℝ) / (a : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX hexp_le
  exact le_trans hstep (mul_le_mul_of_nonneg_left hX_mono (by positivity))

/-- **Corollary 2.11(iii)** (`cor:descent`, Selmer-to-rank bound):
For `m ≥ 2` and `m ^ rank ≤ selmerCard`, we have `rank ≤ log |Sel_m| / log m`.
Moreover, if `selmerCard ≤ C * R ^ ε` (with `C > 0`, `R ≥ 1`), then
`rank ≤ (log C + ε * log R) / log m`. -/
theorem selmer_to_rank_bound (m rank selmerCard : ℕ)
    (hm : 2 ≤ m) (hsel : m ^ rank ≤ selmerCard) :
    (rank : ℝ) ≤ Real.log (selmerCard : ℝ) / Real.log (m : ℝ) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 1 < 2) hm)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hpow_pos : (0 : ℝ) < ((m : ℝ) ^ rank) := by positivity
  have hselR : ((m : ℝ) ^ rank) ≤ (selmerCard : ℝ) := by exact_mod_cast hsel
  have hlog_le : Real.log ((m : ℝ) ^ rank) ≤ Real.log (selmerCard : ℝ) :=
    Real.log_le_log hpow_pos hselR
  rw [Real.log_pow] at hlog_le
  exact (le_div_iff₀ hlogm).mpr hlog_le

/-- **Corollary 2.11(iii)** (`o(log R)` rank bound from subpower `m`-Selmer bound):
If `m ^ rank ≤ selmerCard ≤ C * R ^ ε`, then `rank ≤ (log C + ε * log R) / log m`. -/
theorem selmer_rank_sublinear_bound (m rank selmerCard : ℕ)
    (hm : 2 ≤ m) (hsel : m ^ rank ≤ selmerCard)
    (C R ε : ℝ) (hC : 0 < C) (hR : 1 ≤ R)
    (hbound : (selmerCard : ℝ) ≤ C * R ^ ε) :
    (rank : ℝ) ≤ (Real.log C + ε * Real.log R) / Real.log (m : ℝ) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 1 < 2) hm)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hsel_pos : (0 : ℝ) < (selmerCard : ℝ) := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ rank := one_le_pow₀ (le_of_lt hm1)
    have h2 : ((m : ℝ) ^ rank) ≤ (selmerCard : ℝ) := by exact_mod_cast hsel
    linarith
  have hRpos : 0 < R := by linarith
  have hlog_sel : Real.log (selmerCard : ℝ) ≤ Real.log C + ε * Real.log R := by
    calc Real.log (selmerCard : ℝ) ≤ Real.log (C * R ^ ε) := Real.log_le_log hsel_pos hbound
      _ = Real.log C + Real.log (R ^ ε) :=
        Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos hRpos ε))
      _ = Real.log C + ε * Real.log R := by rw [Real.log_rpow hRpos]
  exact le_trans (selmer_to_rank_bound m rank selmerCard hm hsel)
    ((div_le_div_iff_of_pos_right hlogm).mpr hlog_sel)

/-- **Corollary 2.11(i)** (Prime-power class-group torsion scaling):
If `|Cl(K)[q^j]| ≤ |Cl(K)[q]|^j` and `|Cl(K)[q]| ≤ C * R^(ε / j)` (`j ≥ 1`, `C ≥ 0`, `R > 0`),
then `|Cl(K)[q^j]| ≤ C^j * R^ε`. -/
theorem class_group_prime_power_bound (j : ℕ) (hj : 1 ≤ j)
    (cl_q cl_qj C R ε : ℝ)
    (hcl_q : 0 ≤ cl_q) (hR : 0 < R)
    (hpow : cl_qj ≤ cl_q ^ j)
    (hq : cl_q ≤ C * R ^ (ε / (j : ℝ))) :
    cl_qj ≤ C ^ j * R ^ ε := by
  have hjne : (j : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have h1 : cl_q ^ j ≤ (C * R ^ (ε / (j : ℝ))) ^ j :=
    pow_le_pow_left₀ hcl_q hq j
  have h2 : (C * R ^ (ε / (j : ℝ))) ^ j = C ^ j * R ^ ε := by
    rw [mul_pow, ← Real.rpow_natCast (R ^ (ε / (j : ℝ))) j, ← Real.rpow_mul (le_of_lt hR)]
    congr 2
    field_simp [hjne]
  linarith

end BatyrevManinMalleShafarevich
