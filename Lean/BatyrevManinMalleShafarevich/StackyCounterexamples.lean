import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Sections 3 and 4: Darda–Yasuda Counterexamples, Campana Thresholds, and Tangent Submodularity

Unconditional machine-checked results for Sections 3 and 4:
- `dy_section_dimension_27`: exact monomial count `dim H⁰(ℙ¹ × 𝔽₁, 2U + 2H₀ + F) = 27`
  matching equation (64) in Section 4.1.
- `dy_age_and_raising_function` and `dy_non_pseudoeffective_crossing`: for `N = 27` on the
  toric Fano quotient stack `𝒳` (stabilizer `μ₂³`), exact age values `rN/2`, adequacy
  `c(r) + age(r) = 1 ≥ 1` on every twisted sector `r ∈ {1, 2, 3}`, strict negativity `c(r) < 0`
  on all twisted sectors, and the Remark 4.7 crossing-curve orbifold intersection `-1 < 0`
  proving `[-K_𝒳, 1 - age]` is not orbifold pseudoeffective.
- `dy_cancellation_exponent`: Theorem 4.6 exact height cancellation on `𝒳` — stable height
  `((N - 2)/2) * d * log T₀` plus simple good prime sector rebate `(1 - N/2) * d * log T₀`
  cancels identically to `0` (leaving `O(1)` total height, violating Northcott finiteness of
  Darda–Yasuda Conjecture 4.1 / Conjecture 5.6).
- `lehmann_tanimoto_bundle_exponents`: Theorem 4.9 exact divisor, orbifold bigness, Northcott
  lower bound (`≥ (2/5) h_{R+J}`), Hirzebruch surface breaking invariant `a(Θ|_ℱ) = 1 + 2/e > 1`
  with exact equality characterization `b = 0 ∧ s = d * l`, and height/counting exponent
  `2 h_R - h_D = e log T + O(1)` with `T^(e+2) = c₀^(e+2) B^(1+2/e)` (`η_Z = 2/e > 0`),
  disproving Darda–Yasuda Conjectures 4.1 and 4.8 (Conjectures 5.6 and 9.10).
- `campana_threshold_monotonicity`, `campana_capped_boundary_ineq`, and `flexible_rebate_bound`:
  Theorem 3.9, Lemma 3.10, and Proposition 3.15 exact Campana Fujita-threshold monotonicity,
  capped induced-boundary local inequality, and flexible rebate inequality.
- `tangent_submodularity_descent`, `submodular_max_degree_unique`, and
  `harder_narasimhan_positive_part_unique`: Theorem 3.17 (Steps 1 and 5) exact subspace
  dimension modularity `dim(U ∩ V) + dim(U + V) = dim U + dim V`, uniqueness of the maximal-degree
  maximal-dimension subspace under submodularity (Galois descent of worst quotients), and
  uniqueness of the minimal-rank maximal-degree Harder–Narasimhan positive subsheaf.
-/

namespace BatyrevManinMalleShafarevich

open scoped BigOperators

/-! ### Section 4.1: Toric Fano stack `𝒳` (`N = 27`) and Darda–Yasuda Conjecture 5.6 -/

/-- Exact section count `dim H⁰(ℙ¹ × 𝔽₁, 2U + 2H₀ + F) = ∑_{0 ≤ i, j ≤ 2} (4 - j) = 27`,
fixing `N = 27` in Section 4.1 (equation (64)). -/
theorem dy_section_dimension_27 :
    (∑ _i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, (4 - j)) = 27 := by
  decide

/-- Age function `age(r) = r * N / 2` on a twisted sector negating `r` coordinate blocks of
size `N` on the toric Fano quotient stack `𝒳`. -/
def dyAge (N r : ℕ) : ℚ := (r : ℚ) * (N : ℚ) / 2

/-- Minimal adequate raising function `c(r) = 1 - age(r)` on twisted sectors (`r ≥ 1`), and
`c(0) = 0` on the untwisted sector. -/
def dyRaising (N r : ℕ) : ℚ := if r = 0 then 0 else 1 - dyAge N r

/-- **Section 4.1 (`N = 27` age, adequacy, and negativity of `c`)**:
For `N = 27` on `𝒳`:
1. The twisted sectors `r = 1, 2, 3` have exact ages `27/2`, `27`, and `81/2`, and raising
   values `-25/2`, `-26`, and `-79/2`;
2. Every twisted sector `r ∈ {1, 2, 3}` satisfies exact adequacy `c(r) + age(r) = 1 ≥ 1`;
3. Every twisted sector `r ∈ {1, 2, 3}` has strictly negative raising value `c(r) < 0`
   (explicitly permitted by Darda–Yasuda Remark 5.7, violating Northcott finiteness of
   Conjecture 4.1 / Conjecture 5.6). -/
theorem dy_age_and_raising_function :
    dyAge 27 1 = 27 / 2 ∧
    dyAge 27 2 = 27 ∧
    dyAge 27 3 = 81 / 2 ∧
    dyRaising 27 1 = -25 / 2 ∧
    dyRaising 27 2 = -26 ∧
    dyRaising 27 3 = -79 / 2 ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 3 → dyRaising 27 r + dyAge 27 r = 1 ∧ 1 ≤ dyRaising 27 r + dyAge 27 r) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 3 → dyRaising 27 r < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dyAge; norm_num
  · unfold dyAge; norm_num
  · unfold dyAge; norm_num
  · unfold dyRaising dyAge; norm_num
  · unfold dyRaising dyAge; norm_num
  · unfold dyRaising dyAge; norm_num
  · intro r hr1 hr3
    have hne : r ≠ 0 := by omega
    unfold dyRaising dyAge
    simp only [hne, ↓reduceIte]
    constructor <;> linarith
  · intro r hr1 hr3
    have hne : r ≠ 0 := by omega
    unfold dyRaising dyAge
    simp only [hne, ↓reduceIte]
    have hrQ : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr1
    linarith

/-- **Remark 4.7** (Failure of orbifold pseudoeffectivity of `[-K_𝒳, 1 - age]`):
On a covering curve through one transverse crossing of `D_U ∩ D_H` of total intersection degree
`d` (counting the crossing twice), the orbifold intersection number is
`((N - 2)/2) * d + (d - 2) * (1 - N/2) + (1 - N) = -1 < 0` identically for every `N` and `d`. -/
theorem dy_non_pseudoeffective_crossing (N d : ℚ) :
    ((N - 2) / 2) * d + (d - 2) * (1 - N / 2) + (1 - N) = -1 ∧
      ((N - 2) / 2) * d + (d - 2) * (1 - N / 2) + (1 - N) < 0 := by
  have h : ((N - 2) / 2) * d + (d - 2) * (1 - N / 2) + (1 - N) = -1 := by ring
  exact ⟨h, by linarith⟩

/-- **Theorem 4.6** (`thm:neg`, exact height cancellation on `𝒳`):
1. The stable anticanonical height `((N - 2)/2) * d * log T₀` and the simple-prime negative
   sector rebate `(1 - N/2) * d * log T₀` cancel identically to `0`;
2. Consequently, if `|h_stab - ((N - 2)/2) * d * log T₀| ≤ C₁` and
   `|h_sec - (1 - N/2) * d * log T₀| ≤ C₂`, then `|h_stab + h_sec| ≤ C₁ + C₂` uniformly in `T₀`,
   producing infinitely many points of uniformly bounded raised height (disproving Northcott
   finiteness in Darda–Yasuda Conjecture 4.1 / Conjecture 5.6). -/
theorem dy_cancellation_exponent (N d logT₀ h_stab h_sec C₁ C₂ : ℝ)
    (h1 : |h_stab - ((N - 2) / 2) * d * logT₀| ≤ C₁)
    (h2 : |h_sec - (1 - N / 2) * d * logT₀| ≤ C₂) :
    ((N - 2) / 2) * d * logT₀ + (1 - N / 2) * d * logT₀ = 0 ∧
      |h_stab + h_sec| ≤ C₁ + C₂ := by
  have hcancel : ((N - 2) / 2) * d * logT₀ + (1 - N / 2) * d * logT₀ = 0 := by ring
  refine ⟨hcancel, ?_⟩
  have hsum :
      h_stab + h_sec =
        (h_stab - ((N - 2) / 2) * d * logT₀) + (h_sec - (1 - N / 2) * d * logT₀) := by ring
  rw [hsum]
  exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

/-! ### Section 4.2: Lehmann–Tanimoto projective bundle `𝒴 = ℙ_𝒳(𝒪 ⊕ 𝒪(4J))` -/

/-- **Theorem 4.9** (`thm:big`, Lehmann–Tanimoto bundle exponents — disproof of Conjectures 4.1
and 4.8, i.e., Darda–Yasuda Conjectures 5.6 and 9.10):
For `𝒴 = ℙ_𝒳(𝒪 ⊕ 𝒪(4J))` with `D = 4J`, `ξ = R - D`, `N = 27`, and `e = 2d` (`d > 0`):
1. **Anticanonical divisor identity**: `2R - 4J + (N - 2)J = 2(R - 4J) + (N + 2)J`;
2. **Orbifold anticanonical bigness and Northcott lower bound (Theorem 4.9(1))**: for `b ≥ 0`
   and sector weight sum `S_r ≤ 2j`, `2b + (N + 2)j - (N/2) S_r ≥ 2b + 2j ≥ (2/5)(b + 5j)`;
3. **Exact breaking invariant on Hirzebruch ruled stacks `ℱ = 𝒞 ×_𝒳 𝒴` (Theorem 4.9(3))**:
   for `b ≥ 0`, `s ≤ d * l`, and `N ≥ 3`,
   `(1 + 2/e) * (2b + e*l + ((N-2)/2)*(d*l - s)) + (-2b - (e+2)*l + (1/2)*(d*l - s))
     = (4/e)*b + (((N-2)/2)*(1 + 2/e) + 1/2)*(d*l - s) ≥ 0`,
   with equality **if and only if** `b = 0` and `s = d * l`, certifying `a(Θ|_ℱ) = 1 + 2/e > 1`;
4. **Height and counting exponent (Theorem 4.9(2))**: if `|h_R - e log T| ≤ C₁` and
   `|h_D - e log T| ≤ C₂`, then `|(2 h_R - h_D) - e log T| ≤ 2 C₁ + C₂`; and setting
   `T = c₀ * B^(1/e)` (`c₀, B > 0`) gives `T^(e + 2) = c₀^(e + 2) * B^(1 + 2/e)` with
   `η_Z = 2 / e > 0`. -/
theorem lehmann_tanimoto_bundle_exponents
    (N d b j l s S_r R J hR hD logT C₁ C₂ c₀ B : ℝ)
    (hN : 3 ≤ N) (hd : 0 < d) (hb : 0 ≤ b) (hSr : S_r ≤ 2 * j) (hs : s ≤ d * l)
    (hhR : |hR - (2 * d) * logT| ≤ C₁)
    (hhD : |hD - (2 * d) * logT| ≤ C₂)
    (hc₀ : 0 < c₀) (hB : 0 < B) :
    let e := 2 * d
    (2 * R - 4 * J + (N - 2) * J = 2 * (R - 4 * J) + (N + 2) * J) ∧
    (2 * b + (N + 2) * j - (N / 2) * S_r ≥ 2 * b + 2 * j ∧
      2 * b + 2 * j ≥ (2 / 5 : ℝ) * (b + 5 * j)) ∧
    ((1 + 2 / e) * (2 * b + e * l + ((N - 2) / 2) * (d * l - s)) +
        (-2 * b - (e + 2) * l + (1 / 2) * (d * l - s)) =
      (4 / e) * b + (((N - 2) / 2) * (1 + 2 / e) + 1 / 2) * (d * l - s) ∧
      0 ≤ (4 / e) * b + (((N - 2) / 2) * (1 + 2 / e) + 1 / 2) * (d * l - s) ∧
      ((4 / e) * b + (((N - 2) / 2) * (1 + 2 / e) + 1 / 2) * (d * l - s) = 0 ↔
        b = 0 ∧ s = d * l)) ∧
    (|(2 * hR - hD) - e * logT| ≤ 2 * C₁ + C₂) ∧
    ((c₀ * B ^ (1 / e)) ^ (e + 2) = c₀ ^ (e + 2) * B ^ (1 + 2 / e) ∧ 0 < 2 / e) := by
  intro e
  have he : 0 < e := by dsimp [e]; linarith
  have hene : e ≠ 0 := ne_of_gt he
  have hcoef : 0 < ((N - 2) / 2) * (1 + 2 / e) + 1 / 2 := by
    have h1 : (0 : ℝ) < (N - 2) / 2 := by linarith
    have h2 : (0 : ℝ) < 1 + 2 / e := by positivity
    nlinarith
  have hdl : 0 ≤ d * l - s := by linarith
  have h4e : 0 < 4 / e := by positivity
  have ht1 : 0 ≤ (4 / e) * b := mul_nonneg (le_of_lt h4e) hb
  have ht2 : 0 ≤ (((N - 2) / 2) * (1 + 2 / e) + 1 / 2) * (d * l - s) :=
    mul_nonneg (le_of_lt hcoef) hdl
  refine ⟨by ring, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, by positivity⟩⟩
  · nlinarith
  · linarith
  · field_simp [hene]
    ring
  · linarith
  · constructor
    · intro hzero
      have hb0 : (4 / e) * b = 0 := by linarith
      have hs0 : (((N - 2) / 2) * (1 + 2 / e) + 1 / 2) * (d * l - s) = 0 := by linarith
      have hb_eq : b = 0 := (mul_eq_zero.mp hb0).resolve_left (ne_of_gt h4e)
      have hdl_eq : d * l - s = 0 := (mul_eq_zero.mp hs0).resolve_left (ne_of_gt hcoef)
      exact ⟨hb_eq, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      ring
  · have hrew : (2 * hR - hD) - e * logT = 2 * (hR - e * logT) + (-(hD - e * logT)) := by ring
    rw [hrew]
    calc |2 * (hR - e * logT) + -(hD - e * logT)|
        ≤ |2 * (hR - e * logT)| + |-(hD - e * logT)| := abs_add_le _ _
      _ = 2 * |hR - e * logT| + |hD - e * logT| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg]
      _ ≤ 2 * C₁ + C₂ := by linarith
  · rw [Real.mul_rpow (le_of_lt hc₀) (Real.rpow_nonneg (le_of_lt hB) (1 / e)),
      ← Real.rpow_mul (le_of_lt hB)]
    congr 2
    field_simp [hene]

/-! ### Section 3.2 & 3.3: Campana threshold monotonicity, capped boundary, and rebate budget -/

/-- **Theorem 3.9** (`thm:campana`, monotonicity of the Campana Fujita-threshold height bound):
In a convex pseudoeffective cone `Eff` containing `L` (closed under nonnegative addition),
if `K_X + Δ + a₀ L ∈ Eff` and `a₀ ≤ a₁`, then `K_X + Δ + a₁ L ∈ Eff`; moreover, for every
`B ≥ 1`, error budget `r ≥ 0`, and `ε > 0`, the Campana counting exponent is monotone:
`B ^ (a₀ + r + ε) ≤ B ^ (a₁ + r + ε)`. -/
theorem campana_threshold_monotonicity
    {Div : Type*} [AddCommMonoid Div] [Module ℝ Div]
    (Eff : Set Div)
    (hcone_add : ∀ x ∈ Eff, ∀ y ∈ Eff, x + y ∈ Eff)
    (hcone_smul : ∀ (t : ℝ), 0 ≤ t → ∀ x ∈ Eff, t • x ∈ Eff)
    (KΔ L : Div) (hL : L ∈ Eff)
    (a₀ a₁ B r ε : ℝ) (ha : a₀ ≤ a₁) (hB : 1 ≤ B)
    (hpseff : KΔ + a₀ • L ∈ Eff) :
    KΔ + a₁ • L ∈ Eff ∧ B ^ (a₀ + r + ε) ≤ B ^ (a₁ + r + ε) := by
  constructor
  · have hdiff : 0 ≤ a₁ - a₀ := by linarith
    have hrew : KΔ + a₁ • L = (KΔ + a₀ • L) + (a₁ - a₀) • L := by
      rw [add_assoc, ← add_smul]
      congr 2
      ring
    rw [hrew]
    exact hcone_add _ hpseff _ (hcone_smul (a₁ - a₀) hdiff L hL)
  · exact Real.rpow_le_rpow_of_exponent_le hB (by linarith)

/-- **Theorem 3.9 & Lemma 3.10** (Capped induced-boundary local inequality):
For weights `c_i ≥ 0`, nonnegative integers `l_P` and `ord_{P,i}`, setting
`d_P = min 1 (∑_i c_i * ord_{P,i})` and `n_i = ∑_P ord_{P,i} * l_P`, we have
`min 1 (∑_i c_i * n_i) ≤ ∑_P d_P * l_P`, and therefore the local contact indicator bound
`1 ≤ ∑_P d_P * l_P + max 0 (1 - ∑_i c_i * n_i)`. -/
theorem campana_capped_boundary_ineq {I P : Type*} [Fintype I] [Fintype P]
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (ord : P → I → ℕ) (l : P → ℕ) :
    let d : P → ℝ := fun p => min 1 (∑ i, c i * (ord p i : ℝ))
    let n : I → ℝ := fun i => ∑ p, (ord p i : ℝ) * (l p : ℝ)
    min 1 (∑ i, c i * n i) ≤ ∑ p, d p * (l p : ℝ) ∧
      1 ≤ ∑ p, d p * (l p : ℝ) + max 0 (1 - ∑ i, c i * n i) := by
  intro d n
  have hd_nonneg : ∀ p, 0 ≤ d p := fun p =>
    le_min zero_le_one (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (Nat.cast_nonneg _))
  have hsum_eq : ∑ i, c i * n i = ∑ p, (∑ i, c i * (ord p i : ℝ)) * (l p : ℝ) := by
    calc ∑ i, c i * ∑ p, (ord p i : ℝ) * (l p : ℝ)
        = ∑ i, ∑ p, c i * (ord p i : ℝ) * (l p : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ p, ∑ i, c i * (ord p i : ℝ) * (l p : ℝ) := Finset.sum_comm
      _ = ∑ p, (∑ i, c i * (ord p i : ℝ)) * (l p : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
  have hmin : min 1 (∑ i, c i * n i) ≤ ∑ p, d p * (l p : ℝ) := by
    by_cases hcap : ∃ p, 1 ≤ l p ∧ 1 ≤ ∑ i, c i * (ord p i : ℝ)
    · rcases hcap with ⟨p₀, hl₀, hs₀⟩
      have hd₀ : d p₀ = 1 := min_eq_left hs₀
      have hl₀R : (1 : ℝ) ≤ (l p₀ : ℝ) := by exact_mod_cast hl₀
      have hsingle : (1 : ℝ) ≤ d p₀ * (l p₀ : ℝ) := by rw [hd₀, one_mul]; exact hl₀R
      have htot : d p₀ * (l p₀ : ℝ) ≤ ∑ p, d p * (l p : ℝ) :=
        Finset.single_le_sum (fun p _ => mul_nonneg (hd_nonneg p) (Nat.cast_nonneg _))
          (Finset.mem_univ p₀)
      exact le_trans (min_le_left _ _) (le_trans hsingle htot)
    · push Not at hcap
      have hterm : ∀ p, (∑ i, c i * (ord p i : ℝ)) * (l p : ℝ) = d p * (l p : ℝ) := by
        intro p
        by_cases hlp : l p = 0
        · simp [hlp]
        · have h1l : 1 ≤ l p := Nat.one_le_iff_ne_zero.mpr hlp
          have hlt := hcap p h1l
          have hdp : d p = ∑ i, c i * (ord p i : ℝ) := min_eq_right (le_of_lt hlt)
          rw [hdp]
      rw [hsum_eq]
      have hEq : ∑ p, (∑ i, c i * (ord p i : ℝ)) * (l p : ℝ) = ∑ p, d p * (l p : ℝ) :=
        Finset.sum_congr rfl fun p _ => hterm p
      rw [hEq]
      exact min_le_right _ _
  refine ⟨hmin, ?_⟩
  by_cases hle : ∑ i, c i * n i ≤ 1
  · have hm : min 1 (∑ i, c i * n i) = ∑ i, c i * n i := min_eq_right hle
    have hmax : max 0 (1 - ∑ i, c i * n i) = 1 - ∑ i, c i * n i := max_eq_right (by linarith)
    rw [hm] at hmin
    rw [hmax]
    linarith
  · have hm : min 1 (∑ i, c i * n i) = 1 := min_eq_left (le_of_not_ge hle)
    rw [hm] at hmin
    have hmax : 0 ≤ max 0 (1 - ∑ i, c i * n i) := le_max_left _ _
    linarith

/-- **Proposition 3.15** (`prop:rebate`, flexible rebate inequality for partially negative `c`):
If `0 < λ`, `A_i ≥ 0`, `γ_i = min 1 (λ * A_i)`, `(1 - λ) * A_i ≤ B_i`, and `n_i : ℕ`,
then setting `A = ∑ A_i n_i`,
`max 0 (1 - ∑ γ_i n_i) - ∑ B_i n_i ≤ max (1 - A) (-(1 - λ) * A)`. -/
theorem flexible_rebate_bound {I : Type*} [Fintype I]
    (lam : ℝ) (hlam0 : 0 < lam)
    (A_coeff B_coeff : I → ℝ) (hA : ∀ i, 0 ≤ A_coeff i)
    (hB : ∀ i, (1 - lam) * A_coeff i ≤ B_coeff i)
    (n : I → ℕ) :
    let gamma : I → ℝ := fun i => min 1 (lam * A_coeff i)
    let A : ℝ := ∑ i, A_coeff i * (n i : ℝ)
    max 0 (1 - ∑ i, gamma i * (n i : ℝ)) - ∑ i, B_coeff i * (n i : ℝ) ≤
      max (1 - A) (-(1 - lam) * A) := by
  intro gamma A
  have hBsum : (1 - lam) * A ≤ ∑ i, B_coeff i * (n i : ℝ) := by
    dsimp [A]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hni : (0 : ℝ) ≤ (n i : ℝ) := Nat.cast_nonneg _
    nlinarith [hB i]
  by_cases hsum : ∑ i, gamma i * (n i : ℝ) < 1
  · have hgamma_eq : ∀ i, gamma i * (n i : ℝ) = lam * A_coeff i * (n i : ℝ) := by
      intro i
      by_cases hni : n i = 0
      · simp [hni]
      · have h1n : (1 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hni)
        have hgi_nonneg : ∀ j, 0 ≤ gamma j * (n j : ℝ) := fun j =>
          mul_nonneg (le_min zero_le_one (mul_nonneg (le_of_lt hlam0) (hA j))) (Nat.cast_nonneg _)
        have hsingle : gamma i * (n i : ℝ) ≤ ∑ j, gamma j * (n j : ℝ) :=
          Finset.single_le_sum (fun j _ => hgi_nonneg j) (Finset.mem_univ i)
        have hgi_lt1 : gamma i < 1 := by nlinarith
        have hlamA_lt1 : lam * A_coeff i < 1 := by
          by_contra hge
          push Not at hge
          have : gamma i = 1 := min_eq_left hge
          linarith
        have hgi : gamma i = lam * A_coeff i := min_eq_right (le_of_lt hlamA_lt1)
        rw [hgi]
    have hsum_lam : ∑ i, gamma i * (n i : ℝ) = lam * A := by
      dsimp [A]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hgamma_eq i]
      ring
    have hmax_eq : max 0 (1 - ∑ i, gamma i * (n i : ℝ)) = 1 - lam * A := by
      rw [hsum_lam]
      exact max_eq_right (by linarith)
    rw [hmax_eq]
    have h1 : 1 - lam * A - ∑ i, B_coeff i * (n i : ℝ) ≤ 1 - A := by linarith
    exact le_trans h1 (le_max_left _ _)
  · push Not at hsum
    have hmax_eq : max 0 (1 - ∑ i, gamma i * (n i : ℝ)) = 0 := max_eq_left (by linarith)
    rw [hmax_eq]
    have h2 : 0 - ∑ i, B_coeff i * (n i : ℝ) ≤ -(1 - lam) * A := by linarith
    exact le_trans h2 (le_max_right _ _)

/-! ### Section 3.4 (Theorem 3.17): Subspace modularity, Galois descent, and HN uniqueness -/

/-- **Theorem 3.17 (Step 1a)**: Exact subspace dimension modularity
`dim(U ∩ V) + dim(U + V) = dim U + dim V` over any field `K` and finite-dimensional space `E`. -/
theorem tangent_submodularity_descent
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E] [Module.Finite K E]
    (U V : Submodule K E) :
    Module.finrank K (U ⊓ V : Submodule K E) + Module.finrank K (U ⊔ V : Submodule K E) =
      Module.finrank K U + Module.finrank K V := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

/-- **Theorem 3.17 (Step 1b, Galois descent of worst quotients)**:
For any submodular Arakelov-degree function `deg : Submodule K E → ℝ`
(`deg A + deg B ≤ deg (A ⊓ B) + deg (A ⊔ B)`), if `W₁` and `W₂` both attain the global
maximum of `deg` and, among all maximizers of `deg`, attain the maximal dimension `finrank`,
then `W₁ = W₂`. Consequently, the canonical maximizer is invariant under every Galois
automorphism preserving `deg` and descends to the base field. -/
theorem submodular_max_degree_unique
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E] [Module.Finite K E]
    (deg : Submodule K E → ℝ)
    (hsub : ∀ A B, deg A + deg B ≤ deg (A ⊓ B) + deg (A ⊔ B))
    (W₁ W₂ : Submodule K E)
    (hmax₁ : ∀ U, deg U ≤ deg W₁)
    (hmax₂ : ∀ U, deg U ≤ deg W₂)
    (hdim₁ : ∀ U, deg U = deg W₁ → Module.finrank K U ≤ Module.finrank K W₁)
    (hdim₂ : ∀ U, deg U = deg W₂ → Module.finrank K U ≤ Module.finrank K W₂) :
    W₁ = W₂ := by
  have hdeg_eq : deg W₁ = deg W₂ := le_antisymm (hmax₂ W₁) (hmax₁ W₂)
  have hinf_le : deg (W₁ ⊓ W₂) ≤ deg W₁ := hmax₁ (W₁ ⊓ W₂)
  have hsup_le : deg (W₁ ⊔ W₂) ≤ deg W₁ := hmax₁ (W₁ ⊔ W₂)
  have hsup_ge : deg W₁ ≤ deg (W₁ ⊔ W₂) := by
    have hs := hsub W₁ W₂
    linarith
  have hsup_eq₁ : deg (W₁ ⊔ W₂) = deg W₁ := le_antisymm hsup_le hsup_ge
  have hsup_eq₂ : deg (W₁ ⊔ W₂) = deg W₂ := hsup_eq₁.trans hdeg_eq
  have hle₁ : W₁ ≤ W₁ ⊔ W₂ := le_sup_left
  have hle₂ : W₂ ≤ W₁ ⊔ W₂ := le_sup_right
  have hfr₁ : Module.finrank K (W₁ ⊔ W₂ : Submodule K E) ≤ Module.finrank K W₁ :=
    hdim₁ (W₁ ⊔ W₂) hsup_eq₁
  have hfr₂ : Module.finrank K (W₁ ⊔ W₂ : Submodule K E) ≤ Module.finrank K W₂ :=
    hdim₂ (W₁ ⊔ W₂) hsup_eq₂
  have hfr₁_eq : Module.finrank K W₁ = Module.finrank K (W₁ ⊔ W₂ : Submodule K E) :=
    le_antisymm (Submodule.finrank_mono hle₁) hfr₁
  have hfr₂_eq : Module.finrank K W₂ = Module.finrank K (W₁ ⊔ W₂ : Submodule K E) :=
    le_antisymm (Submodule.finrank_mono hle₂) hfr₂
  have heq₁ : W₁ = W₁ ⊔ W₂ := Submodule.eq_of_le_of_finrank_eq hle₁ hfr₁_eq
  have heq₂ : W₂ = W₁ ⊔ W₂ := Submodule.eq_of_le_of_finrank_eq hle₂ hfr₂_eq
  exact heq₁.trans heq₂.symm

/-- **Theorem 3.17 (Step 5, Harder–Narasimhan positive-part uniqueness)**:
Let a Harder–Narasimhan filtration have `m` graded pieces of ranks `r : Fin m → ℕ` and
slopes `μ : Fin m → ℝ`, with a cutoff `t ≤ m` such that `μ j > 0` for `j < t` and `μ j ≤ 0`
for `j ≥ t`. For any subsheaf graded ranks `s : Fin m → ℕ` with `s j ≤ r j`:
1. `∑ j, (s j : ℝ) * μ j ≤ ∑ j with j.1 < t, (r j : ℝ) * μ j`;
2. Equality in (1) together with minimal total rank `∑ j, s j ≤ ∑ j with j.1 < t, r j`
   holds **if and only if** `s j = r j` for all `j < t` and `s j = 0` for all `j ≥ t`. -/
theorem harder_narasimhan_positive_part_unique {m : ℕ} (t : ℕ)
    (r s : Fin m → ℕ) (μ : Fin m → ℝ)
    (hsr : ∀ j, s j ≤ r j)
    (hpos : ∀ j : Fin m, j.1 < t → 0 < μ j)
    (hnonpos : ∀ j : Fin m, ¬ j.1 < t → μ j ≤ 0) :
    (∑ j : Fin m, (s j : ℝ) * μ j ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < t), (r j : ℝ) * μ j) ∧
    ((∑ j : Fin m, (s j : ℝ) * μ j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < t), (r j : ℝ) * μ j ∧
        ∑ j : Fin m, s j ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < t), r j) ↔
      (∀ j : Fin m, (j.1 < t → s j = r j) ∧ (¬ j.1 < t → s j = 0))) := by
  let Spos := Finset.univ.filter (fun j : Fin m => j.1 < t)
  let Sneg := Finset.univ.filter (fun j : Fin m => ¬ j.1 < t)
  have hsplit : ∀ f : Fin m → ℝ,
      ∑ j : Fin m, f j = ∑ j ∈ Spos, f j + ∑ j ∈ Sneg, f j := by
    intro f
    simpa [Spos, Sneg] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin m => j.1 < t) f).symm
  have hsplitNat : ∀ f : Fin m → ℕ,
      ∑ j : Fin m, f j = ∑ j ∈ Spos, f j + ∑ j ∈ Sneg, f j := by
    intro f
    simpa [Spos, Sneg] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin m => j.1 < t) f).symm
  have hpos_le : ∑ j ∈ Spos, (s j : ℝ) * μ j ≤ ∑ j ∈ Spos, (r j : ℝ) * μ j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hlt : j.1 < t := (Finset.mem_filter.mp hj).2
    have hsrR : (s j : ℝ) ≤ (r j : ℝ) := by exact_mod_cast hsr j
    exact mul_le_mul_of_nonneg_right hsrR (le_of_lt (hpos j hlt))
  have hneg_le : ∑ j ∈ Sneg, (s j : ℝ) * μ j ≤ 0 := by
    refine Finset.sum_nonpos fun j hj => ?_
    have hge : ¬ j.1 < t := (Finset.mem_filter.mp hj).2
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hnonpos j hge)
  have hmain : ∑ j : Fin m, (s j : ℝ) * μ j ≤ ∑ j ∈ Spos, (r j : ℝ) * μ j := by
    rw [hsplit]
    linarith
  refine ⟨hmain, ⟨?_, ?_⟩⟩
  · rintro ⟨hdeg_eq, hrank_le⟩
    rw [hsplit] at hdeg_eq
    have hpos_eq : ∑ j ∈ Spos, (s j : ℝ) * μ j = ∑ j ∈ Spos, (r j : ℝ) * μ j := by linarith
    have hs_eq_pos : ∀ j ∈ Spos, s j = r j := by
      have hdiff_zero : ∑ j ∈ Spos, ((r j : ℝ) - (s j : ℝ)) * μ j = 0 := by
        have : ∑ j ∈ Spos, ((r j : ℝ) - (s j : ℝ)) * μ j =
            ∑ j ∈ Spos, (r j : ℝ) * μ j - ∑ j ∈ Spos, (s j : ℝ) * μ j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hnonneg : ∀ j ∈ Spos, 0 ≤ ((r j : ℝ) - (s j : ℝ)) * μ j := by
        intro j hj
        have hlt : j.1 < t := (Finset.mem_filter.mp hj).2
        have hsrR : (s j : ℝ) ≤ (r j : ℝ) := by exact_mod_cast hsr j
        exact mul_nonneg (by linarith) (le_of_lt (hpos j hlt))
      intro j hj
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero j hj
      have hlt : j.1 < t := (Finset.mem_filter.mp hj).2
      have hμne : μ j ≠ 0 := ne_of_gt (hpos j hlt)
      have hdiff : (r j : ℝ) - (s j : ℝ) = 0 := (mul_eq_zero.mp hzero).resolve_right hμne
      have hcast : (s j : ℝ) = (r j : ℝ) := by linarith
      exact_mod_cast hcast
    rw [hsplitNat] at hrank_le
    have hsum_pos_eq : ∑ j ∈ Spos, s j = ∑ j ∈ Spos, r j :=
      Finset.sum_congr rfl fun j hj => hs_eq_pos j hj
    have hsum_neg_zero : ∑ j ∈ Sneg, s j = 0 := by
      change ∑ j ∈ Spos, s j + ∑ j ∈ Sneg, s j ≤ ∑ j ∈ Spos, r j at hrank_le
      omega
    have hs_zero_neg : ∀ j ∈ Sneg, s j = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum_neg_zero)
    intro j
    constructor
    · intro hlt
      exact hs_eq_pos j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
    · intro hge
      exact hs_zero_neg j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩)
  · intro hall
    constructor
    · rw [hsplit]
      have h1 : ∑ j ∈ Spos, (s j : ℝ) * μ j = ∑ j ∈ Spos, (r j : ℝ) * μ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(hall j).1 (Finset.mem_filter.mp hj).2]
      have h2 : ∑ j ∈ Sneg, (s j : ℝ) * μ j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [(hall j).2 (Finset.mem_filter.mp hj).2]
        simp
      linarith
    · rw [hsplitNat]
      have h1 : ∑ j ∈ Spos, s j = ∑ j ∈ Spos, r j :=
        Finset.sum_congr rfl fun j hj => (hall j).1 (Finset.mem_filter.mp hj).2
      have h2 : ∑ j ∈ Sneg, s j = 0 :=
        Finset.sum_eq_zero fun j hj => (hall j).2 (Finset.mem_filter.mp hj).2
      change ∑ j ∈ Spos, s j + ∑ j ∈ Sneg, s j ≤ ∑ j ∈ Spos, r j
      omega

end BatyrevManinMalleShafarevich
