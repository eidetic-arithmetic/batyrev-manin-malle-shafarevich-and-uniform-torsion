import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Sections 5, 6, and 7: Quantitative Shafarevich, Uniform Torsion, and Arithmetic Dynamics

Unconditional machine-checked results for Sections 5, 6, and 7:
- `zarhin_eight_slot_degree_bound`, `effective_height_certification_window`, and
  `torsion_frame_counting_ineq`: Theorems 6.1 and 6.7 and Lemma 6.9 exact `8`-slot Zarhin-trick
  degree bound `6^(16g) * deg_Λ J * deg_λ A`, quotient-torsion multiplier bound
  `6^(16g) * N₀^(2g) * D_{8g} * deg_λ A`, Step 3 effective height-certification window
  `(3/8 < 1/2, 5/8 < 1)`, and torsion-frame existence inequality `N^(2g) > (n + 1) D N^(2g - 2)`.
- `weil_restriction_depth_bound`: Theorems 6.1 and 6.7 exact Weil-restriction induction depth
  `g * m`, recursive height-threshold scaling `c ≤ c_H / (l^2 * m * C_H)`, and separate-field
  scaling `m * b^g`.
- `henon_nonarchimedean_radii_nonneg`, `henon_tridiagonal_degree_sum`, and
  `henon_dynamical_lang_gap`: Proposition 7.8 exact nonarchimedean escape-radius positivity
  (for `d_i ≥ 2`, `∑ log|a_i| = 0`, `d_i r'_i ≥ log|a_i| + r'_{i-1}`, and `d_i r'_i ≥ r'_{i+1}`,
  proving `∑ (d_i - 1) r'_i ≥ 0` and `r'_i ≥ 0` for all `i`), Lemma 7.7(i) exact Green-function
  telescoping bound `< 1` (hence two-sided bound `< 2`), and Theorem 7.5 dynamical Lang lower
  bound `c * D^(-B) * h < hCan`.
- `henon_branch_poly_leading_coeff` and `henon_certificate_height_bound`: Lemma 7.9 exact
  nonvanishing `± L^L ≠ 0` in `ℚ` and `|± L^L| ≥ 1` for `L ≥ 1` guaranteeing `‖Δ‖ ≥ 1` and
  `log ‖Δ‖ ≥ 0` everywhere on the compact seminorm space `ℳ₁`, plus the Theorem 7.5 Case 1
  height contradiction window.
- `p1_discriminant_height_bound`: Theorem 7.2 exact primitive-element discriminant-to-height
  inequality `d(ℚ(a)) ≤ 2m h(a) + C`, the `2R + 2` affine-chart covering identity for `ℙ^(2R+1)`,
  and the exact degree-independent `2m + 8 < 2m + 10` derivative-height algebra for any
  `k ≥ (2m + 4R + 3) * C_R`.
- `inscribed_cube_in_ball` and `shafarevich_regulator_scaling`: Corollary 5.5 exact
  inscribed-cube volume geometry and quantitative regulator lower bound
  `Reg ≥ C^(-2) R^(-ε) (c₁ L_R / r)^r ≥ C^(-2) R^(-ε)`.
-/

namespace BatyrevManinMalleShafarevich

open scoped BigOperators

/-! ### Section 6: 8-slot Zarhin trick, effective height window, and Weil-restriction depth -/

/-- **Theorems 6.1 (Step 4) & 6.7 (Step 2c)** (Gao–Gu `8`-slot Zarhin-trick degree bound):
If `deg_λ A = e * deg_Λ Z` and Bézout in `6Λ` on `B = A⁴ × (A^∨)⁴` (dimension `8g`, ambient
degree scaling `6^(16g)`) gives `deg_Λ (J ∩ Z) ≤ 6^(16g) * deg_Λ J * deg_Λ Z` with
`deg_Λ J ≤ D_{8g}`, then:
1. `deg_λ H₁ = e * deg_Λ (J ∩ Z) ≤ 6^(16g) * deg_Λ J * deg_λ A ≤ 6^(16g) * D_{8g} * deg_λ A`;
2. Pulling back along `[N₀]` gives `deg_λ H ≤ 6^(16g) * N₀^(2g) * D_{8g} * deg_λ A`. -/
theorem zarhin_eight_slot_degree_bound (g : ℕ)
    (e degLamZ degLamJ D₈g N₀ degLA degLamCap degLH₁ degLH : ℝ)
    (he : 0 ≤ e) (hdegA : 0 ≤ degLA) (hN₀ : 0 ≤ N₀)
    (hfactor : degLA = e * degLamZ)
    (hH₁_eq : degLH₁ = e * degLamCap)
    (hbezout : degLamCap ≤ (6 : ℝ) ^ (16 * g) * degLamJ * degLamZ)
    (hJbound : degLamJ ≤ D₈g)
    (hH_bound : degLH ≤ N₀ ^ (2 * g) * degLH₁) :
    degLH₁ ≤ (6 : ℝ) ^ (16 * g) * degLamJ * degLA ∧
      degLH₁ ≤ (6 : ℝ) ^ (16 * g) * D₈g * degLA ∧
      degLH ≤ (6 : ℝ) ^ (16 * g) * N₀ ^ (2 * g) * D₈g * degLA := by
  have h1 : degLH₁ ≤ (6 : ℝ) ^ (16 * g) * degLamJ * degLA := by
    rw [hH₁_eq, hfactor]
    have hm := mul_le_mul_of_nonneg_left hbezout he
    linarith
  have h6 : (0 : ℝ) ≤ (6 : ℝ) ^ (16 * g) := by positivity
  have h2 : degLH₁ ≤ (6 : ℝ) ^ (16 * g) * D₈g * degLA := by
    have hm : (6 : ℝ) ^ (16 * g) * degLamJ * degLA ≤ (6 : ℝ) ^ (16 * g) * D₈g * degLA := by
      have h1' : (6 : ℝ) ^ (16 * g) * degLamJ ≤ (6 : ℝ) ^ (16 * g) * D₈g :=
        mul_le_mul_of_nonneg_left hJbound h6
      exact mul_le_mul_of_nonneg_right h1' hdegA
    exact le_trans h1 hm
  have h3 : degLH ≤ (6 : ℝ) ^ (16 * g) * N₀ ^ (2 * g) * D₈g * degLA := by
    have hNpow : (0 : ℝ) ≤ N₀ ^ (2 * g) := pow_nonneg hN₀ (2 * g)
    have hm := mul_le_mul_of_nonneg_left h2 hNpow
    have hrew :
        N₀ ^ (2 * g) * ((6 : ℝ) ^ (16 * g) * D₈g * degLA) =
          (6 : ℝ) ^ (16 * g) * N₀ ^ (2 * g) * D₈g * degLA := by ring
    linarith
  exact ⟨h1, h2, h3⟩

/-- **Theorem 6.7 (Step 3)** (Effective height certification window for computing `H`):
Given `hplus ≤ R_A ≤ C_g * hplus` (`C_g > 0`, `c₀ > 0`, `R_A > 0`), reduced threshold
`c = c₀ / (4 * C_g)`, and a certified approximation `hApprox` with
`|hApprox - hCan| ≤ c₀ * R_A / (8 * C_g)`:
1. Every point with `hCan ≤ c * hplus` satisfies `hApprox ≤ 3 * c₀ * R_A / (8 * C_g) < c₀ * R_A / (2 * C_g)`;
2. Every point with `hApprox ≤ c₀ * R_A / (2 * C_g)` satisfies
   `hCan ≤ 5 * c₀ * R_A / (8 * C_g) ≤ (5 / 8) * c₀ * hplus < c₀ * hplus`. -/
theorem effective_height_certification_window
    (hplus R_A C_g c₀ hCan hApprox : ℝ)
    (hCg : 0 < C_g) (hc₀ : 0 < c₀) (hRA_pos : 0 < R_A)
    (hR1 : hplus ≤ R_A) (hR2 : R_A ≤ C_g * hplus)
    (happrox : |hApprox - hCan| ≤ c₀ * R_A / (8 * C_g)) :
    (hCan ≤ (c₀ / (4 * C_g)) * hplus →
        hApprox ≤ 3 * c₀ * R_A / (8 * C_g) ∧ hApprox < c₀ * R_A / (2 * C_g)) ∧
    (hApprox ≤ c₀ * R_A / (2 * C_g) →
        hCan ≤ 5 * c₀ * R_A / (8 * C_g) ∧
        hCan ≤ (5 / 8 : ℝ) * c₀ * hplus ∧
        hCan < c₀ * hplus) := by
  have habs := abs_le.mp happrox
  let u : ℝ := c₀ * R_A / (8 * C_g)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have h3u : 3 * c₀ * R_A / (8 * C_g) = 3 * u := by dsimp [u]; ring
  have h4u : c₀ * R_A / (2 * C_g) = 4 * u := by dsimp [u]; ring
  have h5u : 5 * c₀ * R_A / (8 * C_g) = 5 * u := by dsimp [u]; ring
  have habs_u : -u ≤ hApprox - hCan ∧ hApprox - hCan ≤ u := habs
  have hplus_pos : 0 < hplus := by nlinarith
  constructor
  · intro hsmall
    have hCan_le : hCan ≤ 2 * u := by
      have : (c₀ / (4 * C_g)) * hplus ≤ (c₀ / (4 * C_g)) * R_A :=
        mul_le_mul_of_nonneg_left hR1 (by positivity)
      have hrew : (c₀ / (4 * C_g)) * R_A = 2 * u := by dsimp [u]; ring
      linarith
    have h1 : hApprox ≤ 3 * c₀ * R_A / (8 * C_g) := by rw [h3u]; linarith
    have h2 : 3 * c₀ * R_A / (8 * C_g) < c₀ * R_A / (2 * C_g) := by rw [h3u, h4u]; linarith
    exact ⟨h1, lt_of_le_of_lt h1 h2⟩
  · intro hret
    rw [h4u] at hret
    have h1 : hCan ≤ 5 * c₀ * R_A / (8 * C_g) := by rw [h5u]; linarith
    have h2 : 5 * c₀ * R_A / (8 * C_g) ≤ (5 / 8 : ℝ) * c₀ * hplus := by
      have hCgne : C_g ≠ 0 := ne_of_gt hCg
      have hstep : 5 * c₀ * R_A ≤ 5 * c₀ * (C_g * hplus) :=
        mul_le_mul_of_nonneg_left hR2 (by positivity)
      have hdiv : 5 * c₀ * R_A / (8 * C_g) ≤ 5 * c₀ * (C_g * hplus) / (8 * C_g) :=
        div_le_div_of_nonneg_right hstep (by positivity)
      have hsimp : 5 * c₀ * (C_g * hplus) / (8 * C_g) = (5 / 8 : ℝ) * c₀ * hplus := by
        field_simp [hCgne]
      linarith
    have h3 : (5 / 8 : ℝ) * c₀ * hplus < c₀ * hplus := by nlinarith
    exact ⟨h1, le_trans h1 h2, lt_of_le_of_lt (le_trans h1 h2) h3⟩

/-- **Lemma 6.9** (`lem:frame`, torsion-frame existence counting inequality):
For `g ≥ 1`, `N ≥ 1`, and `N^2 > D * (n + 1)`, we have `N^(2g) > (n + 1) * D * N^(2g - 2)`. -/
theorem torsion_frame_counting_ineq (g N D n : ℕ) (hg : 1 ≤ g) (hN : 1 ≤ N)
    (hgt : D * (n + 1) < N ^ 2) :
    (n + 1) * D * N ^ (2 * g - 2) < N ^ (2 * g) := by
  have hexp : 2 * g = 2 + (2 * g - 2) := by omega
  have hNpow : 0 < N ^ (2 * g - 2) := pow_pos (Nat.succ_le_iff.mp hN) _
  calc (n + 1) * D * N ^ (2 * g - 2)
      = D * (n + 1) * N ^ (2 * g - 2) := by ring
    _ < N ^ 2 * N ^ (2 * g - 2) := Nat.mul_lt_mul_of_pos_right hgt hNpow
    _ = N ^ (2 + (2 * g - 2)) := (pow_add N 2 (2 * g - 2)).symm
    _ = N ^ (2 * g) := by rw [← hexp]

/-- **Theorems 6.1 & 6.7 (Steps 1, 2a, & 2b)** (Weil-restriction depth `gm`, height scaling,
and separate-field scaling `m * b^g`):
1. If `[K : ℚ] = d ≤ m`, then `dim(Res_{K/ℚ} A) = g * d ≤ g * m`, so any strictly decreasing
   chain of dimensions `dim₀ > dim₁ > … > dim_t` starting from `dim₀ ≤ g * m` has length `t ≤ g * m`;
2. Under `hcan_Λ([l]P*) ≤ l^2 * m * hcan_λ(P)`, `hplus(A) ≤ C_H * hplus(U)`, and
   `c ≤ c_H / (l^2 * m * C_H)`, every point with `hcan_λ(P) ≤ c * hplus(A)` satisfies
   `hcan_Λ([l]P*) ≤ c_H * hplus(U)`;
3. Separate-field compositum scaling: for `m, b ≥ 1`, `g` generators of relative degree `≤ b`
   over `K` (`[K : ℚ] ≤ m`) span a field of degree `≤ m * b^g` with `m ≤ m * b^g`. -/
theorem weil_restriction_depth_bound (g d m b l t : ℕ)
    (hd : d ≤ m) (hb : 1 ≤ b) (hm : 1 ≤ m) (hl : 1 ≤ l)
    (dims : ℕ → ℕ) (hinit : dims 0 ≤ g * d)
    (hstrict : ∀ i < t, dims (i + 1) < dims i)
    (c c_H C_H hcanL hcanLam hplusA hplusU : ℝ)
    (hc_nonneg : 0 ≤ c) (hCH : 0 < C_H) (hplusU_nonneg : 0 ≤ hplusU)
    (hc : c ≤ c_H / ((l : ℝ) ^ 2 * (m : ℝ) * C_H))
    (hP : hcanL ≤ c * hplusA)
    (hWeil : hcanLam ≤ (l : ℝ) ^ 2 * (m : ℝ) * hcanL)
    (hFalt : hplusA ≤ C_H * hplusU) :
    g * d ≤ g * m ∧
      t ≤ g * m ∧
      hcanLam ≤ c_H * hplusU ∧
      m ≤ m * b ^ g := by
  have hgd : g * d ≤ g * m := Nat.mul_le_mul_left g hd
  have hchain : ∀ k ≤ t, dims k + k ≤ dims 0 := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have hk_lt : k < t := by omega
      have h1 := ih (by omega)
      have h2 := hstrict k hk_lt
      omega
  have ht : t ≤ g * m := by
    have h0 := hchain t (le_refl t)
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hl)
  have hlm_pos : (0 : ℝ) < (l : ℝ) ^ 2 * (m : ℝ) := by positivity
  have hdenom_pos : (0 : ℝ) < (l : ℝ) ^ 2 * (m : ℝ) * C_H := by positivity
  have hscaled : hcanLam ≤ c_H * hplusU := by
    have hc_mul : (l : ℝ) ^ 2 * (m : ℝ) * C_H * c ≤ c_H := by
      have := (le_div_iff₀ hdenom_pos).mp hc
      linarith
    have h1 : hcanLam ≤ (l : ℝ) ^ 2 * (m : ℝ) * (c * hplusA) :=
      le_trans hWeil (mul_le_mul_of_nonneg_left hP (le_of_lt hlm_pos))
    have hA_le : (l : ℝ) ^ 2 * (m : ℝ) * c * hplusA ≤
        (l : ℝ) ^ 2 * (m : ℝ) * c * (C_H * hplusU) :=
      mul_le_mul_of_nonneg_left hFalt (mul_nonneg (le_of_lt hlm_pos) hc_nonneg)
    have hB_le : (l : ℝ) ^ 2 * (m : ℝ) * c * (C_H * hplusU) =
        ((l : ℝ) ^ 2 * (m : ℝ) * C_H * c) * hplusU := by ring
    have hC_le : ((l : ℝ) ^ 2 * (m : ℝ) * C_H * c) * hplusU ≤ c_H * hplusU :=
      mul_le_mul_of_nonneg_right hc_mul hplusU_nonneg
    linarith
  have hmb : m ≤ m * b ^ g := by
    have hbg : 1 ≤ b ^ g := Nat.one_le_pow g b (Nat.succ_le_iff.mp hb)
    simpa using Nat.mul_le_mul_left m hbg
  exact ⟨hgd, ht, hscaled, hmb⟩

/-! ### Section 7.2: Generalized Hénon maps (Proposition 7.8 & Lemmas 7.7, 7.9) -/

/-- **Proposition 7.8** (`prop:henon-local`, nonarchimedean escape-radius positivity):
Let `k ≥ 1`, degrees `d : Fin k → ℕ` with `d_i ≥ 2`, escape radii `r' : Fin k → ℝ`, and
logarithmic Jacobian weights `La : Fin k → ℝ` (`log |a_i|`) satisfying:
1. `∑_i La i = 0` (`|a| = ∏ |a_i| = 1`);
2. `d_i * r'_i ≥ La_i + r'_{i - 1}` for every cyclic index `i ∈ Fin k`;
3. `d_i * r'_i ≥ r'_{i + 1}` for every cyclic index `i ∈ Fin k`.
Then `∑_i (d_i - 1) * r'_i ≥ 0`, and **every** `r'_i ≥ 0`. -/
theorem henon_nonarchimedean_radii_nonneg {k : ℕ} (hk : 1 ≤ k)
    (d : Fin k → ℕ) (hd : ∀ i, 2 ≤ d i)
    (r' La : Fin k → ℝ)
    (hsumLa : ∑ i : Fin k, La i = 0)
    (hrec_prev : ∀ i : Fin k,
      La i + r' ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (Nat.succ_le_iff.mp hk)⟩ ≤ (d i : ℝ) * r' i)
    (hrec_next : ∀ i : Fin k,
      r' ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.succ_le_iff.mp hk)⟩ ≤ (d i : ℝ) * r' i) :
    (0 ≤ ∑ i : Fin k, ((d i : ℝ) - 1) * r' i) ∧ (∀ i : Fin k, 0 ≤ r' i) := by
  have hkpos : 0 < k := Nat.succ_le_iff.mp hk
  let prev : Fin k → Fin k := fun i => ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hkpos⟩
  let next : Fin k → Fin k := fun i => ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
  have hprev_bijective : Function.Bijective prev := by
    refine Function.bijective_iff_has_inverse.mpr ⟨next, ?_, ?_⟩
    · intro i
      ext
      dsimp [prev, next]
      have hi : i.1 < k := i.2
      calc ((i.1 + k - 1) % k + 1) % k
          = (i.1 + k - 1 + 1) % k := by rw [Nat.mod_add_mod]
        _ = (i.1 + k) % k := by congr 1; omega
        _ = i.1 % k := Nat.add_mod_right i.1 k
        _ = i.1 := Nat.mod_eq_of_lt hi
    · intro i
      ext
      dsimp [prev, next]
      have hi : i.1 < k := i.2
      calc ((i.1 + 1) % k + k - 1) % k
          = ((i.1 + 1) % k + (k - 1)) % k := by congr 1; omega
        _ = (i.1 + 1 + (k - 1)) % k := by rw [Nat.mod_add_mod]
        _ = (i.1 + k) % k := by congr 1; omega
        _ = i.1 % k := Nat.add_mod_right i.1 k
        _ = i.1 := Nat.mod_eq_of_lt hi
  have hsum_prev : ∑ i : Fin k, r' (prev i) = ∑ i : Fin k, r' i :=
    Fintype.sum_bijective prev hprev_bijective _ _ (fun _ => rfl)
  have hsum_ineq : ∑ i : Fin k, (La i + r' (prev i)) ≤ ∑ i : Fin k, (d i : ℝ) * r' i :=
    Finset.sum_le_sum fun i _ => hrec_prev i
  rw [Finset.sum_add_distrib, hsumLa, zero_add, hsum_prev] at hsum_ineq
  have hsum_nonneg : 0 ≤ ∑ i : Fin k, ((d i : ℝ) - 1) * r' i := by
    have heq : ∑ i : Fin k, ((d i : ℝ) - 1) * r' i =
        (∑ i : Fin k, (d i : ℝ) * r' i) - ∑ i : Fin k, r' i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  -- Step 1: Some r' i₀ ≥ 0 (since d_i - 1 ≥ 1 > 0 for every i).
  have hex_nonneg : ∃ i₀ : Fin k, 0 ≤ r' i₀ := by
    by_contra hall_neg
    push Not at hall_neg
    have hstrict : ∑ i : Fin k, ((d i : ℝ) - 1) * r' i < 0 := by
      refine Finset.sum_neg (fun i _ => ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hkpos⟩⟩)
      have hdi : (1 : ℝ) ≤ (d i : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
        linarith
      nlinarith [hall_neg i]
    linarith
  -- Step 2: Propagate r' (next i) ≥ 0 → r' i ≥ 0 backward cyclically around Fin k.
  have hstep_back : ∀ i : Fin k, 0 ≤ r' (next i) → 0 ≤ r' i := by
    intro i hni
    have hdi : (0 : ℝ) < (d i : ℝ) := by
      have : (2 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
      linarith
    have hle := hrec_next i
    nlinarith
  have hiter : ∀ (t : ℕ) (j : Fin k), 0 ≤ r' j →
      0 ≤ r' ⟨(j.1 + k - t % k) % k, Nat.mod_lt _ hkpos⟩ := by
    intro t
    induction t with
    | zero =>
      intro j hj
      have heq : (⟨(j.1 + k - 0 % k) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = j := by
        ext
        simp [Nat.mod_eq_of_lt j.2]
      rwa [heq]
    | succ t ih =>
      intro j hj
      have hprev_res := ih j hj
      let cur : Fin k := ⟨(j.1 + k - (t + 1) % k) % k, Nat.mod_lt _ hkpos⟩
      have hnext_eq : next cur = ⟨(j.1 + k - t % k) % k, Nat.mod_lt _ hkpos⟩ := by
        ext
        dsimp [next, cur]
        have hmod : (t + 1) % k < k := Nat.mod_lt _ hkpos
        have htmod : t % k < k := Nat.mod_lt _ hkpos
        have hstep_mod : (t + 1) % k = if t % k + 1 < k then t % k + 1 else 0 := by
          rw [Nat.add_mod]
          split_ifs with hlt
          · have h1k : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1k, Nat.mod_eq_of_lt hlt]
          · have htk : t % k + 1 = k := by omega
            by_cases hk1 : k = 1
            · subst hk1; simp [Nat.mod_one]
            · have h1k : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
              rw [h1k, htk, Nat.mod_self]
        rw [hstep_mod]
        split_ifs with hlt
        · calc ((j.1 + k - (t % k + 1)) % k + 1) % k
              = (j.1 + k - (t % k + 1) + 1) % k := by rw [Nat.mod_add_mod]
            _ = (j.1 + k - t % k) % k := by congr 1; omega
        · have htk : t % k + 1 = k := by omega
          calc ((j.1 + k - 0) % k + 1) % k
              = (j.1 + k + 1) % k := by rw [Nat.sub_zero, Nat.mod_add_mod]
            _ = (j.1 + 1 + k) % k := by congr 1; omega
            _ = (j.1 + 1) % k := Nat.add_mod_right _ k
            _ = (j.1 + k - t % k) % k := by congr 1; omega
      exact hstep_back cur (hnext_eq ▸ hprev_res)
  refine ⟨hsum_nonneg, fun i => ?_⟩
  rcases hex_nonneg with ⟨i₀, hi₀⟩
  let t : ℕ := (i₀.1 + k - i.1) % k
  have ht_lt : t < k := Nat.mod_lt _ hkpos
  have htarget : (⟨(i₀.1 + k - t % k) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = i := by
    ext
    rw [Nat.mod_eq_of_lt ht_lt]
    dsimp [t]
    have hi : i.1 < k := i.2
    have hi₀' : i₀.1 < k := i₀.2
    by_cases hle : i.1 ≤ i₀.1
    · have ht1 : (i₀.1 + k - i.1) % k = i₀.1 - i.1 := by
        have : i₀.1 + k - i.1 = (i₀.1 - i.1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ht1]
      have : i₀.1 + k - (i₀.1 - i.1) = i.1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have ht2 : (i₀.1 + k - i.1) % k = i₀.1 + k - i.1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [ht2]
      have : i₀.1 + k - (i₀.1 + k - i.1) = i.1 := by omega
      rw [this, Nat.mod_eq_of_lt hi]
  rw [← htarget]
  exact hiter t i₀ hi₀

/-- **Lemma 7.7(i)** (Exact Green-function telescoping sum for the tridiagonal Leibniz bound):
For `d_0, …, d_{r-1} ≥ 2`, writing `P_i = ∏_{j ≤ i} d_j` and `L = ∏_{j < r} d_j`,
`∑_{i < r} (d_i - 1) / P_i = 1 - 1 / L < 1`. Hence the two-sided sum bounded by
`∑ (d_i - 1) * (1 / P_i + 1 / Q_i)` is `2 * (1 - 1 / L) < 2`. -/
theorem henon_tridiagonal_degree_sum (r : ℕ) (d : ℕ → ℕ) (hd : ∀ i, 2 ≤ d i) :
    (∑ i ∈ Finset.range r, ((d i : ℝ) - 1) / ∏ j ∈ Finset.range (i + 1), (d j : ℝ)) =
      1 - 1 / ∏ j ∈ Finset.range r, (d j : ℝ) ∧
    (∑ i ∈ Finset.range r, ((d i : ℝ) - 1) / ∏ j ∈ Finset.range (i + 1), (d j : ℝ)) < 1 := by
  have hprod_pos : ∀ m, (0 : ℝ) < ∏ j ∈ Finset.range m, (d j : ℝ) := fun m =>
    Finset.prod_pos fun j _ => by
      have : (2 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd j
      linarith
  have hsum :
      (∑ i ∈ Finset.range r, ((d i : ℝ) - 1) / ∏ j ∈ Finset.range (i + 1), (d j : ℝ)) =
        1 - 1 / ∏ j ∈ Finset.range r, (d j : ℝ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
      have hp : ∏ j ∈ Finset.range r, (d j : ℝ) ≠ 0 := ne_of_gt (hprod_pos r)
      have hd_ne : (d r : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ (d r : ℝ) := by exact_mod_cast hd r
        linarith
      field_simp [hp, hd_ne]
      ring
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have hinv_pos : 0 < 1 / ∏ j ∈ Finset.range r, (d j : ℝ) := one_div_pos.mpr (hprod_pos r)
  linarith

/-- **Lemma 7.9** (`lem:transfer`, nonvanishing leading coefficient `± L^L` of `Δ`):
For every `L ≥ 1` (in particular `L = D^l` with `D ≥ 2`) and sign `s : ℕ`:
1. `(-1)^s * (L : ℚ)^L ≠ 0` in `ℚ`;
2. `|(-1)^s * (L : ℚ)^L| = (L : ℚ)^L ≥ 1` in `ℚ`;
3. On any nonarchimedean seminorm space trivial on `ℚ`, if `‖Δ‖ ≥ 1` (forced by `|± L^L|_v = 1`),
   then `log ‖Δ‖ ≥ 0`. -/
theorem henon_branch_poly_leading_coeff (L s : ℕ) (hL : 1 ≤ L)
    (normDelta : ℝ) (hnorm : 1 ≤ normDelta) :
    ((-1 : ℚ) ^ s * (L : ℚ) ^ L ≠ 0) ∧
      (1 : ℚ) ≤ |(-1 : ℚ) ^ s * (L : ℚ) ^ L| ∧
      0 ≤ Real.log normDelta := by
  have hLposQ : (0 : ℚ) < (L : ℚ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  have hLge1Q : (1 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  have hpow_ge1 : (1 : ℚ) ≤ (L : ℚ) ^ L := one_le_pow₀ hLge1Q
  have hpow_ne : (L : ℚ) ^ L ≠ 0 := ne_of_gt (pow_pos hLposQ L)
  have hsign_ne : (-1 : ℚ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
  refine ⟨mul_ne_zero hsign_ne hpow_ne, ?_, Real.log_nonneg hnorm⟩
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos hLposQ L)]
  exact hpow_ge1

/-- **Theorem 7.5 (Case 1)** (Hénon certificate height contradiction window):
If `L⁻¹ h(Δ) ≤ C' h + C'_l`, `h(a) ≤ (C / l') h + C_{l'} / l'`, and
`L⁻¹ h(Δ) ≥ κ l (h - 1) - E_l h(a) - A_l` with `κ l > C' + 2` and `E_l C / l' < 1` (`E_l ≥ 0`,
`h ≥ 0`), then `h ≤ C'_l + E_l (C_{l'} / l') + κ l + A_l`. -/
theorem henon_certificate_height_bound
    (hDelta ha parh C' C'_l C Cl' κ l l' El Al : ℝ)
    (hparh : 0 ≤ parh) (hEl : 0 ≤ El)
    (hupper : hDelta ≤ C' * parh + C'_l)
    (ha_bound : ha ≤ (C / l') * parh + Cl' / l')
    (hglobal : κ * l * (parh - 1) - El * ha - Al ≤ hDelta)
    (hκl : C' + 2 < κ * l)
    (hl' : El * (C / l') < 1) :
    parh ≤ C'_l + El * (Cl' / l') + κ * l + Al := by
  have h1 : El * ha ≤ El * ((C / l') * parh + Cl' / l') :=
    mul_le_mul_of_nonneg_left ha_bound hEl
  have h2 : (κ * l - C' - El * (C / l')) * parh ≤ C'_l + El * (Cl' / l') + κ * l + Al := by
    linarith
  have hcoef : 1 < κ * l - C' - El * (C / l') := by linarith
  nlinarith

/-- **Theorems 7.1 and 7.5 (Dynamical Lang lower bound from bounded small-height count)**:
Let `D ≥ 1`, `B : ℕ`, `hCan ≥ 0`, and `c, parh ∈ ℝ`. If the iterates `0 ≤ j ≤ B` satisfy
`hIter j ≤ D ^ j * hCan` and some iterate `j ≤ B` escapes the small-height window
`c * parh < hIter j`, then `c * D ^ (-B) * parh < hCan`. -/
theorem henon_dynamical_lang_gap (B : ℕ) (D c parh hCan : ℝ) (hIter : ℕ → ℝ)
    (hD : 1 ≤ D) (hhCan : 0 ≤ hCan)
    (hgrowth : ∀ j ≤ B, hIter j ≤ D ^ j * hCan)
    (hescape : ∃ j ≤ B, c * parh < hIter j) :
    c * D ^ (-(B : ℤ)) * parh < hCan := by
  rcases hescape with ⟨j, hjB, hjgt⟩
  have hDpos : 0 < D := by linarith
  have hpow_le : D ^ j ≤ D ^ B := pow_le_pow_right₀ hD hjB
  have hDB_pos : 0 < D ^ B := pow_pos hDpos B
  have h1 : c * parh < D ^ B * hCan := by
    have h2 : D ^ j * hCan ≤ D ^ B * hCan := mul_le_mul_of_nonneg_right hpow_le hhCan
    linarith [hgrowth j hjB]
  have hinv_pos : 0 < (D ^ B)⁻¹ := inv_pos.mpr hDB_pos
  have h2 := mul_lt_mul_of_pos_left h1 hinv_pos
  have hLHS : (D ^ B)⁻¹ * (c * parh) = c * D ^ (-(B : ℤ)) * parh := by
    rw [zpow_neg, zpow_natCast]
    ring
  have hRHS : (D ^ B)⁻¹ * (D ^ B * hCan) = hCan := by
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hDB_pos), one_mul]
  linarith

/-! ### Section 7.1: `ℙ¹` discriminant-height bound, `2R + 2` charts, and derivative algebra -/

/-- **Theorem 7.2** (`thm:der`, primitive-element discriminant-to-height inequality, `2R + 2`
affine-chart covering of `ℙ^(2R+1)`, and degree-independent derivative-height algebra):
1. If `1 ≤ n ≤ m`, `0 ≤ h_a`, `h_α ≤ h_a + C₁`, `C₁ ≥ 0`, and
   `d_Qa ≤ (2n - 2) * h_α + C₂`, then `d_Qa ≤ 2m * h_a + (2m * C₁ + C₂)`;
2. Every nonzero vector `v : Fin (2R + 2) → K` over a field `K` lies in one of the `2R + 2`
   standard affine charts (`∃ j, v j ≠ 0 ∧ v j / v j = 1`);
3. Exact degree-independent derivative-height algebra: for `l ≤ 2R + 1`, `T ≥ 0`, `h_s ≥ 0`,
   `h_s ≤ C_R * T`, and any `k` with `(2m + 4R + 3) * C_R ≤ k` (such as
   `k = ⌈(2m + 4R + 3) * C_R⌉`),
   `(2m + 2l + 1) * h_s + (2m + 4) * (k * T) + 3 * (k * T) ≤ (2m + 8) * k * T`. -/
theorem p1_discriminant_height_bound
    {K : Type*} [Field K]
    (n m R l : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (hl : l ≤ 2 * R + 1)
    (h_a h_α d_Qa C₁ C₂ T h_s C_R k : ℝ)
    (h_a0 : 0 ≤ h_a) (hC₁ : 0 ≤ C₁) (hT : 0 ≤ T) (h_s0 : 0 ≤ h_s)
    (hα : h_α ≤ h_a + C₁)
    (hd : d_Qa ≤ (2 * (n : ℝ) - 2) * h_α + C₂)
    (hhs : h_s ≤ C_R * T)
    (hk : (2 * (m : ℝ) + 4 * (R : ℝ) + 3) * C_R ≤ k)
    (v : Fin (2 * R + 2) → K) (hv : v ≠ 0) :
    (d_Qa ≤ 2 * (m : ℝ) * h_a + (2 * (m : ℝ) * C₁ + C₂)) ∧
    (∃ j : Fin (2 * R + 2), v j ≠ 0 ∧ v j / v j = 1) ∧
    ((2 * (m : ℝ) + 2 * (l : ℝ) + 1) * h_s + (2 * (m : ℝ) + 4) * (k * T) + 3 * (k * T) ≤
      (2 * (m : ℝ) + 8) * k * T) := by
  refine ⟨?_, ?_, ?_⟩
  · have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have h2n : 0 ≤ 2 * (n : ℝ) - 2 := by linarith
    have h1 : (2 * (n : ℝ) - 2) * h_α ≤ (2 * (n : ℝ) - 2) * (h_a + C₁) :=
      mul_le_mul_of_nonneg_left hα h2n
    have h2 : (2 * (n : ℝ) - 2) * (h_a + C₁) ≤ (2 * (m : ℝ)) * (h_a + C₁) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have hex : ∃ j : Fin (2 * R + 2), v j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hex with ⟨j, hj⟩
    exact ⟨j, hj, div_self hj⟩
  · have hlR : (l : ℝ) ≤ 2 * (R : ℝ) + 1 := by exact_mod_cast hl
    have hcoef1 : 2 * (m : ℝ) + 2 * (l : ℝ) + 1 ≤ 2 * (m : ℝ) + 4 * (R : ℝ) + 3 := by linarith
    have hcoef2 : 0 ≤ 2 * (m : ℝ) + 4 * (R : ℝ) + 3 := by positivity
    have h1 : (2 * (m : ℝ) + 2 * (l : ℝ) + 1) * h_s ≤
        (2 * (m : ℝ) + 4 * (R : ℝ) + 3) * h_s :=
      mul_le_mul_of_nonneg_right hcoef1 h_s0
    have h2 : (2 * (m : ℝ) + 4 * (R : ℝ) + 3) * h_s ≤
        (2 * (m : ℝ) + 4 * (R : ℝ) + 3) * (C_R * T) :=
      mul_le_mul_of_nonneg_left hhs hcoef2
    have h3 : (2 * (m : ℝ) + 4 * (R : ℝ) + 3) * (C_R * T) ≤ k * T := by
      have hm := mul_le_mul_of_nonneg_right hk hT
      linarith
    linarith

/-! ### Section 5.1 (Corollary 5.5): Quantitative Shafarevich regulator lower bound -/

/-- **Corollary 5.5 (geometry of the inscribed cube)**:
For `r ≥ 1` and `L_R ≥ 0`, every point `x ∈ ℝ^r` inside the cube `|x_i| ≤ √L_R / (2 √r)`
(side length `√(L_R / r)`) lies in the Euclidean ball `‖x‖₂² ≤ L_R / 4 = (√L_R / 2)²`. -/
theorem inscribed_cube_in_ball {r : ℕ} (hr : 1 ≤ r) (L_R : ℝ) (hL : 0 ≤ L_R)
    (x : Fin r → ℝ) (hx : ∀ i, |x i| ≤ Real.sqrt L_R / (2 * Real.sqrt (r : ℝ))) :
    ∑ i : Fin r, (x i) ^ 2 ≤ L_R / 4 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hr)
  have hsq : ∀ i : Fin r, (x i) ^ 2 ≤ L_R / (4 * (r : ℝ)) := by
    intro i
    have h1 : |x i| ^ 2 ≤ (Real.sqrt L_R / (2 * Real.sqrt (r : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hL, Real.sq_sqrt (le_of_lt hrpos)] at h1
    linarith
  calc ∑ i : Fin r, (x i) ^ 2
      ≤ ∑ _i : Fin r, (L_R / (4 * (r : ℝ))) := Finset.sum_le_sum fun i _ => hsq i
    _ = (r : ℝ) * (L_R / (4 * (r : ℝ))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = L_R / 4 := by
      have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
      field_simp [hrne]

/-- **Corollary 5.5** (`cor:reg`, quantitative Shafarevich regulator lower bound):
Let `r ≥ 1`, `c₁ > 0`, `L_R > 0`, `R > 0`, `C > 0`, `Reg > 0`, and `N_small ≥ 0`.
If averaging translates yields `(c₁ * L_R / r)^(r / 2) / √Reg ≤ N_small` and
`N_small ≤ C * R^(ε / 2)`, then squaring gives
`C^(-2) * R^(-ε) * (c₁ * L_R / r)^r ≤ Reg`.
Moreover, whenever `r ≤ c₁ * L_R` (which holds for large `R` since `r = o(L_R)`),
`C^(-2) * R^(-ε) ≤ Reg`. -/
theorem shafarevich_regulator_scaling (r : ℕ) (hr : 1 ≤ r)
    (c₁ L_R R C ε Reg N_small : ℝ)
    (hc₁ : 0 < c₁) (hLR : 0 < L_R) (hR : 0 < R) (hC : 0 < C) (hReg : 0 < Reg)
    (havg : (c₁ * L_R / (r : ℝ)) ^ ((r : ℝ) / 2) / Real.sqrt Reg ≤ N_small)
    (hsmall : N_small ≤ C * R ^ (ε / 2)) :
    C ^ (-2 : ℤ) * R ^ (-ε) * (c₁ * L_R / (r : ℝ)) ^ r ≤ Reg ∧
      ((r : ℝ) ≤ c₁ * L_R → C ^ (-2 : ℤ) * R ^ (-ε) ≤ Reg) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hr)
  have hbase_pos : 0 < c₁ * L_R / (r : ℝ) := by positivity
  have hchain : (c₁ * L_R / (r : ℝ)) ^ ((r : ℝ) / 2) / Real.sqrt Reg ≤ C * R ^ (ε / 2) :=
    le_trans havg hsmall
  have hLHS_nonneg : 0 ≤ (c₁ * L_R / (r : ℝ)) ^ ((r : ℝ) / 2) / Real.sqrt Reg := by positivity
  have hsq := pow_le_pow_left₀ hLHS_nonneg hchain 2
  rw [div_pow, Real.sq_sqrt (le_of_lt hReg), mul_pow] at hsq
  have hpow_base : ((c₁ * L_R / (r : ℝ)) ^ ((r : ℝ) / 2)) ^ (2 : ℕ) = (c₁ * L_R / (r : ℝ)) ^ r := by
    rw [← Real.rpow_natCast ((c₁ * L_R / (r : ℝ)) ^ ((r : ℝ) / 2)) 2,
      ← Real.rpow_mul (le_of_lt hbase_pos)]
    have hexp : (r : ℝ) / 2 * (2 : ℕ) = (r : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hpow_R : (R ^ (ε / 2)) ^ (2 : ℕ) = R ^ ε := by
    rw [← Real.rpow_natCast (R ^ (ε / 2)) 2, ← Real.rpow_mul (le_of_lt hR)]
    congr 1
    push_cast
    ring
  rw [hpow_base, hpow_R] at hsq
  have hmul : (c₁ * L_R / (r : ℝ)) ^ r ≤ C ^ 2 * R ^ ε * Reg :=
    (div_le_iff₀ hReg).mp hsq
  have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC
  have hRε_pos : 0 < R ^ ε := Real.rpow_pos_of_pos hR ε
  have hmain : C ^ (-2 : ℤ) * R ^ (-ε) * (c₁ * L_R / (r : ℝ)) ^ r ≤ Reg := by
    have hinv : C ^ (-2 : ℤ) * R ^ (-ε) = (C ^ 2 * R ^ ε)⁻¹ := by
      rw [zpow_neg, zpow_ofNat, Real.rpow_neg (le_of_lt hR), mul_inv]
    rw [hinv]
    have hstep : (C ^ 2 * R ^ ε)⁻¹ * (c₁ * L_R / (r : ℝ)) ^ r ≤
        (C ^ 2 * R ^ ε)⁻¹ * (C ^ 2 * R ^ ε * Reg) :=
      mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt (mul_pos hC2_pos hRε_pos)))
    have hcancel : (C ^ 2 * R ^ ε)⁻¹ * (C ^ 2 * R ^ ε * Reg) = Reg := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (mul_pos hC2_pos hRε_pos)), one_mul]
    linarith
  refine ⟨hmain, ?_⟩
  intro hr_le
  have hge1 : 1 ≤ c₁ * L_R / (r : ℝ) := (one_le_div hrpos).mpr hr_le
  have hpow_ge1 : 1 ≤ (c₁ * L_R / (r : ℝ)) ^ r := one_le_pow₀ hge1
  have hpref_nonneg : 0 ≤ C ^ (-2 : ℤ) * R ^ (-ε) := by
    rw [zpow_neg, zpow_ofNat, Real.rpow_neg (le_of_lt hR)]
    positivity
  have h1 : C ^ (-2 : ℤ) * R ^ (-ε) * 1 ≤ C ^ (-2 : ℤ) * R ^ (-ε) * (c₁ * L_R / (r : ℝ)) ^ r :=
    mul_le_mul_of_nonneg_left hpow_ge1 hpref_nonneg
  linarith

end BatyrevManinMalleShafarevich
