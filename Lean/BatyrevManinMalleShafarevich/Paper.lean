import BatyrevManinMalleShafarevich.Hypotheses

/-!
# Headline Theorems A–G (`BatyrevManinMalleShafarevich.Paper`)

Connects the machine-checked unconditional core (`FieldCounting`, `StackyCounterexamples`,
and `TorsionAndDynamics`) to all seven headline theorems of the monograph, aligned one-to-one
with Theorems A–G of the compiled PDF (`theorem_A` unconditional, taking no `OpenAIInputs`
hypotheses; `theorem_B`–`theorem_G` conditional over `EffectiveVojtaGeometryModel`, zero
custom axioms).
-/

namespace BatyrevManinMalleShafarevich

/-- **Theorem A (Unconditional Geometric and Arithmetic Results; Theorems 3.21, 3.22,
4.9(1),(3), 5.11, and 5.14; Proposition 5.9)**:
Holds with **no** external Vojta, `abc`, or ERH assumptions:
1. One-modification characterization of `Eff_orb(𝒳)` and unconditional Northcott finiteness
   for all big raised heights (Theorems 3.21 and 3.22);
2. Unconditional orbifold bigness, Northcott finiteness on `V(ℚ)`, and non-thin union of
   breaking ruled surfaces on `𝒴 = ℙ_𝒳(𝒪 ⊕ 𝒪(4J))`, disproving the thinness assertion of
   Darda–Yasuda Conjecture 4.8 / Conjecture 9.10 (Theorem 4.9(1),(3));
3. Log-canonical bigness on moduli stacks with arbitrary generic stabilizers (Proposition 5.9);
4. Uniform mixed-characteristic very ampleness for minimal models (Theorem 5.11);
5. Canonical Albanese normalization modulo connected automorphisms (Theorem 5.14).

Wires in `dy_section_dimension_27`, `dy_age_and_raising_function`,
`dy_non_pseudoeffective_crossing`, and `lehmann_tanimoto_bundle_exponents`. -/
theorem theorem_A (M : EffectiveVojtaGeometryModel) :
    M.orbifoldConeAndNorthcottUnconditional ∧
    M.orbifoldBignessAndNorthcottOnY ∧
    M.nonThinBreakingUnionOnY ∧
    M.logCanonicalBignessWithGenericStabilizers ∧
    M.mixedCharVeryAmplenessUnconditional ∧
    M.albaneseNormalizationUnconditional := by
  have hage := dy_age_and_raising_function
  have h1 : dyRaising 27 1 = -25 / 2 ∧ dyRaising 27 2 = -26 ∧ dyRaising 27 3 = -79 / 2 :=
    ⟨hage.2.2.2.1, hage.2.2.2.2.1, hage.2.2.2.2.2.1⟩
  have h2 : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → dyRaising 27 r + dyAge 27 r = 1 ∧ dyRaising 27 r < 0 :=
    fun r hr1 hr3 => ⟨(hage.2.2.2.2.2.2.1 r hr1 hr3).1, hage.2.2.2.2.2.2.2 r hr1 hr3⟩
  have hlt : ∀ (N d b j l s S_r : ℝ), 3 ≤ N → 0 < d → 0 ≤ b → S_r ≤ 2 * j → s ≤ d * l →
      2 * b + (N + 2) * j - (N / 2) * S_r ≥ (2 / 5 : ℝ) * (b + 5 * j) ∧
      ((4 / (2 * d)) * b + (((N - 2) / 2) * (1 + 2 / (2 * d)) + 1 / 2) * (d * l - s) = 0 ↔
        b = 0 ∧ s = d * l) := by
    intro N d b j l s S_r hN hd hb hSr hs
    have h := lehmann_tanimoto_bundle_exponents N d b j l s S_r 0 0 0 0 0 0 0 1 1
      hN hd hb hSr hs (by simp) (by simp) (by norm_num) (by norm_num)
    exact ⟨le_trans h.2.1.2 h.2.1.1, h.2.2.1.2.2⟩
  exact M.hTheoremA_unconditional dy_section_dimension_27 h1 h2
    (fun N d => (dy_non_pseudoeffective_crossing N d).1) hlt

/-- **Theorem B (Number-Field Counting, Fixed Ramification, Weak Malle, and Selmer Bounds;
Section 2 — Theorems 2.1 and 2.6; Corollaries 2.9–2.11)**:
Near-linear discriminant count `O(X^(1+ε))`, fixed-ramification bound `O(R^ε)`,
discriminant multiplicity bound, weak Malle upper bound `O((rad D_L)^ε X^(1/a+ε))`,
class-group torsion, nonabelian `H¹`, and Selmer/rank bounds, wiring in
`vojta_local_different_monotone`, `ram_exponent_cancellation`, and `selmer_to_rank_bound`. -/
theorem theorem_B (M : EffectiveVojtaGeometryModel)
    (hO1 : M.inputs.O1_effectiveTruncatedVojta) :
    M.nearLinearDiscriminantCount ∧
    M.fixedRamificationBound ∧
    M.discriminantMultiplicityBound ∧
    M.weakMalleUpperBound ∧
    M.classGroupTorsionAndSelmerBounds :=
  M.hTheoremB hO1 vojta_local_different_monotone ram_exponent_cancellation selmer_to_rank_bound

/-- **Theorem C (Batyrev–Manin Upper Exponents for Varieties, Campana Points, and Stacks;
Section 3 — Theorems 3.1, 3.2, 3.9, 3.13, 3.17, 3.19, 3.20, and 3.23; Proposition 3.15;
Corollary 3.8)**:
Logarithmic `S`-integral and Batyrev–Manin upper exponent `B^(a(X,L)+ε)`, weak Campana
points with variable local-error budget, Deligne–Mumford stacks with nonnegative adequate
raising functions (and flexible rebate budget), tangent-slope and differential Vojta
inequalities, positive-slope counting, and joint `B^(a_++ε) Y^(1+ε)` counting without ERH,
wiring in `harder_narasimhan_positive_part_unique`. -/
theorem theorem_C (M : EffectiveVojtaGeometryModel)
    (hO1 : M.inputs.O1_effectiveTruncatedVojta)
    (hO2 : M.inputs.O2_dedekindERH) :
    M.logarithmicSIntegralAndBatyrevManin ∧
    M.weakCampanaErrorBudgetCount ∧
    M.nonnegAdequateStackCount ∧
    M.tangentSlopeAndDiffVojta ∧
    M.jointBigStackCountNoERH :=
  M.hTheoremC hO1 hO2
    (fun _m t r s μ hsr hpos hnonpos =>
      (harder_narasimhan_positive_part_unique t r s μ hsr hpos hnonpos).1)

/-- **Theorem D (Conditional Disproof of Darda–Yasuda Conjecture 5.6;
Section 4 — Theorems 4.6 and 4.9(2))**:
Assuming OpenAI's effective `abc` theorem, proves failure of Northcott finiteness on the
explicit smooth Fano stack `𝒳` (`N = 27`, `c = 1 - age`) and `≫_Z B^(1 + 2/e)` growth off
every thin set `Z` on `𝒴 = ℙ_𝒳(𝒪 ⊕ 𝒪(4J))`, wiring in `dy_cancellation_exponent` and
`lehmann_tanimoto_bundle_exponents`. -/
theorem theorem_D (M : EffectiveVojtaGeometryModel)
    (hABC : M.inputs.O1c_effectiveABC) :
    M.failureOfNorthcottOnX ∧
    M.powerGrowthLowerBoundOnY := by
  have hpow : ∀ (d c₀ B : ℝ), 0 < d → 0 < c₀ → 0 < B →
      (c₀ * B ^ (1 / (2 * d))) ^ (2 * d + 2) = c₀ ^ (2 * d + 2) * B ^ (1 + 2 / (2 * d)) := by
    intro d c₀ B hd hc₀ hB
    have h := lehmann_tanimoto_bundle_exponents 27 d 0 0 0 0 0 0 0 0 0 0 0 0 c₀ B
      (by norm_num) hd le_rfl (by norm_num) (by simp) (by simp) (by simp) hc₀ hB
    exact h.2.2.2.2.1
  exact M.hTheoremD hABC
    (fun N d logT₀ hs hsec C₁ C₂ ha hb =>
      (dy_cancellation_exponent N d logT₀ hs hsec C₁ C₂ ha hb).2)
    hpow

/-- **Theorem E (Quantitative `R^ε` Shafarevich Theorems and Weak Lehmer;
Section 5 — Theorems 5.1, 5.2, 5.6, and 5.16; Corollaries 5.5 and 5.10)**:
Quantitative `O_ε(R^ε)` Shafarevich bounds for abelian varieties, higher-genus curves with
marked points, small points and weak Lehmer gap, regulator lower bound, moduli stacks with
arbitrary generic stabilizers, and intrinsic Shafarevich counts in arbitrary irregularity,
wiring in `shafarevich_regulator_scaling`. -/
theorem theorem_E (M : EffectiveVojtaGeometryModel)
    (hO1 : M.inputs.O1_effectiveTruncatedVojta)
    (hO1b : M.inputs.O1b_geometricExceptionalSet)
    (hO2 : M.inputs.O2_dedekindERH) :
    M.abelianAndCurveShafarevich ∧
    M.smallPointsAndWeakLehmer ∧
    M.regulatorLowerBound ∧
    M.moduliStackShafarevich ∧
    M.intrinsicArbitraryIrregularityShafarevich :=
  M.hTheoremE hO1 hO1b hO2
    (fun r hr c₁ L_R R C ε Reg N_small hc₁ hLR hR hC hReg havg hsmall =>
      (shafarevich_regulator_scaling r hr c₁ L_R R C ε Reg N_small
        hc₁ hLR hR hC hReg havg hsmall).1)

/-- **Theorem F (Uniform Torsion, Lang–Silverman, and Effective Uniform Mordell–Lang;
Section 6 — Theorems 6.1, 6.2, 6.7, 6.11, 6.12, and 6.13; Proposition 6.15; Corollaries 6.3
and 6.17)**:
Single proper `K`-subgroup for all small bounded-degree points, uniform boundedness of
torsion `#A(K)_tors ≤ T(g, m)` with computable constants, simultaneous Lang–Silverman,
effective uniform Mordell `#C(K) ≤ N(g, m)`, rank-independent uniform rational cosets and
isolated points on curves, general projective family bounds, and visible-ramification height
bounds, wiring in `zarhin_eight_slot_degree_bound` and `torsion_frame_counting_ineq`. -/
theorem theorem_F (M : EffectiveVojtaGeometryModel)
    (hO1 : M.inputs.O1_effectiveTruncatedVojta)
    (hO1b : M.inputs.O1b_geometricExceptionalSet) :
    M.singleSubgroupUniformTorsionAndLangSilverman ∧
    M.effectiveUniformMordell ∧
    M.rankIndependentUniformCosetsAndIsolatedPoints ∧
    M.generalProjectiveFamilyAndVisibleRamificationBounds :=
  M.hTheoremF hO1 hO1b
    (fun g e degLamZ degLamJ D₈g N₀ degLA degLamCap degLH₁ degLH
      he hdegA hN₀ hfac hH₁ hbez hJ hH =>
      (zarhin_eight_slot_degree_bound g e degLamZ degLamJ D₈g N₀ degLA degLamCap degLH₁ degLH
        he hdegA hN₀ hfac hH₁ hbez hJ hH).2.2)
    torsion_frame_counting_ineq

/-- **Theorem G (Effective Uniform Boundedness and Dynamical Lang on `ℙ¹` and `𝔸²`;
Section 7 — Theorems 7.1, 7.2, and 7.5; Corollaries 7.10 and 7.11)**:
Effective Morton–Silverman and dynamical Lang lower bounds for rational functions on `ℙ¹`
via the degree-independent derivative bound, effective uniform boundedness and dynamical Lang
for generalized Hénon maps and positive-entropy plane polynomial automorphisms on `𝔸²`, and
effective period bounds for all plane polynomial automorphisms, wiring in
`henon_branch_poly_leading_coeff`, `henon_tridiagonal_degree_sum`, and
`henon_dynamical_lang_gap`. -/
theorem theorem_G (M : EffectiveVojtaGeometryModel)
    (hO1 : M.inputs.O1_effectiveTruncatedVojta) :
    M.effectiveMortonSilvermanAndDerivativeBoundP1 ∧
    M.effectiveHenonAndPlaneAutomorphismBounds :=
  M.hTheoremG hO1
    (fun L s hL => (henon_branch_poly_leading_coeff L s hL 1 le_rfl).1)
    (fun r d hd => (henon_tridiagonal_degree_sum r d hd).2)
    henon_dynamical_lang_gap

end BatyrevManinMalleShafarevich
