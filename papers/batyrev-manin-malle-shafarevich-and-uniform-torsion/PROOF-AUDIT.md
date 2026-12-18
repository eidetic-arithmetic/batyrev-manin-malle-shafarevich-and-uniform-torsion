# Proof Audit: Batyrev–Manin, Malle, Quantitative Shafarevich, Uniform Torsion, and Dynamical Boundedness from Effective Truncated Vojta

All section, theorem, proposition, lemma, corollary, conjecture, and remark numbers below refer to the compiled standalone manuscript `Batyrev-Manin-Malle-Shafarevich-and-Uniform-Torsion.pdf` (98 pages).

- **[C]** Cited external result: OpenAI's two public preprints of December 11, 2026 — **(V1)** *Vojta's conjecture and strong Bombieri–Lang* (`[OpenAIVojta2026]`: Theorem A, Theorems B and 14.1, and Corollary 1.1) and **(V2)** *The extended Riemann hypothesis for Dedekind zeta functions* (`[OpenAIERH2026]`) — together with the published and public classical references cited in the bibliography (`[AbrU]`–`[Vojta1987]`). The manuscript cites no internal or unreleased repository material; beyond the cited results, including the preprints `[OpenAIVojta2026]`, `[OpenAIERH2026]`, `[CMZ]`, `[Rydh]`, `[Bir]` and `[GG]`, every step is proved in the paper.
- **[W]** Complete written proof in the paper.
- **[L] Companion Lean 4.36.0 library (`Lean/BatyrevManinMalleShafarevich/`):** Verified **42-declaration** Lean 4.36.0 + Mathlib v4.36.0 library (35 unconditional algebraic, combinatorial, exponent-cancellation, stacky-age, submodularity, and nonarchimedean inequality theorems in `FieldCounting.lean`, `StackyCounterexamples.lean`, and `TorsionAndDynamics.lean` plus 7 headline interface theorems `theorem_A`–`theorem_G` in `Paper.lean`, one for each of Theorems A–G, whose statements are `Prop` fields of `EffectiveVojtaGeometryModel` in `Hypotheses.lean` and whose proofs return fields of that structure, so they record the headline theorems as assumptions rather than formalize them; zero `sorry`, zero custom axioms, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only, verified by `Lean/Audit.lean` and recorded in `Lean/AXIOM-AUDIT.txt`). The full arithmetic-geometric, Hodge-theoretic, and birational proofs remain on paper (`[W]`).

## External Inputs (Section 1.2)

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Effective Truncated Vojta Inequality (eq. (1)) | [C] | External input: OpenAI, December 11, 2026, Theorem A (`[OpenAIVojta2026]`). |
| Geometric Exceptional-Set Theorem | [C] | External input: OpenAI, December 11, 2026, Theorems B and 14.1 (`[OpenAIVojta2026]`). |
| Effective $abc$ Theorem | [C] | External input: OpenAI, December 11, 2026, Corollary 1.1 (`[OpenAIVojta2026]`). |
| Extended Riemann Hypothesis for Dedekind Zeta Functions (eq. (2)) | [C] | External input: OpenAI, December 11, 2026 (`[OpenAIERH2026]`), invoked via Lagarias–Odlyzko (`[LO]`) solely for varying-field congruence sieves in Sections 3.1–3.3 and 5. |

## Headline Main Theorems and Reduction Lemma (Section 1)

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem A (Unconditional Geometric and Arithmetic Results, p. 4) | [W] | **Unconditional**; summarizes Theorems 3.21 and 3.22, Theorem 4.9(1),(3), Proposition 5.9, Theorem 5.11, and Theorem 5.14; headline interface `theorem_A` in `Paper.lean` (no `OpenAIInputs` hypotheses). |
| Theorem B (Number-Field Counting, Fixed Ramification, Weak Malle, and Selmer Bounds, p. 5) | [W] | Conditional on `[OpenAIVojta2026]` Theorem A (empty boundary suffices for parts (2)–(5)); summarizes Theorems 2.1 and 2.6 and Corollaries 2.9–2.11; headline interface `theorem_B` in `Paper.lean`. |
| Theorem C (Batyrev–Manin Upper Exponents for Varieties, Campana Points, and Stacks, p. 6) | [W] | Conditional on `[OpenAIVojta2026]` Theorem A (and `[OpenAIERH2026]` solely when $K$ varies in parts (1)–(3); part (4) uses no ERH); summarizes Theorems 3.1, 3.2, 3.9, 3.13, 3.17, 3.19, 3.20, and 3.23, Proposition 3.15, and Corollary 3.8; headline interface `theorem_C` in `Paper.lean`. |
| Theorem D (Conditional Disproof of Darda–Yasuda Conjecture 5.6, p. 6) | [W] | Conditional on `[OpenAIVojta2026]` Corollary 1.1 ($abc$); summarizes Theorem 4.6 and Theorem 4.9(2); headline interface `theorem_D` in `Paper.lean`. |
| Theorem E (Quantitative $R^\epsilon$ Shafarevich Theorems and Weak Lehmer, p. 7) | [W] | Conditional on `[OpenAIVojta2026]` Theorem A (plus Theorem B for parts (1)–(2), and `[OpenAIERH2026]` for varying $K$); summarizes Theorems 5.1, 5.2, 5.6, and 5.16 and Corollaries 5.5 and 5.10; headline interface `theorem_E` in `Paper.lean`. |
| Theorem F (Uniform Torsion, Lang–Silverman, and Effective Uniform Mordell–Lang, p. 7) | [W] | Conditional on `[OpenAIVojta2026]` Theorem A, with empty boundary except in Proposition 6.15, which uses it with boundary through Theorem 3.19 (effective algorithm for computable constants, plus Theorems B and 14.1 for non-Mordellic fibers of Theorem 6.13; no ERH); summarizes Theorems 6.1, 6.2, 6.7, 6.11, 6.12, and 6.13, Proposition 6.15, and Corollaries 6.3 and 6.17; headline interface `theorem_F` in `Paper.lean`. |
| Theorem G (Effective Uniform Boundedness and Dynamical Lang on $\mathbb{P}^1$ and $\mathbb{A}^2$, p. 8) | [W] | Conditional on the effective algorithm of `[OpenAIVojta2026]` Theorem A (no ERH); summarizes Theorems 7.1, 7.2, and 7.5 and Corollaries 7.10 and 7.11; headline interface `theorem_G` in `Paper.lean`. |
| Lemma 1.1 (Big-to-ample reduction for (1), p. 9) | [W] | Unconditional reduction via Kodaira's lemma; tolerance-scaling arithmetic shadow in `FieldCounting.lean` (`big_to_ample_vojta_tolerance`). |

## Section 2: Number-Field Counting, Fixed Ramification, and Malle's Upper Bound

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 2.1 (Near-linear discriminant count, p. 14) | [W] | Conditional on (1); uses Lemmas 2.2–2.5 and induction on field degree $n$. |
| Lemma 2.2 (Moving diagonals, p. 15) | [W] | Conditional on (1); simultaneous log resolution of projective linear subspaces and local height dominance. |
| Lemma 2.3 (Compositum root discriminant, p. 16) | [W] | Unconditional; tame inertia index bound $1 - 1/\operatorname{lcm}_i e_i \le \frac{1}{2}\sum_i \operatorname{ind}(\tau_i)$; algebraic core shadowed in `FieldCounting.lean` (`inertia_tame_lcm_bound`, `compositum_root_discriminant_bound`). |
| Lemma 2.4 (Trace-zero lattices and dual separation, p. 17) | [W] | Unconditional; Gram determinant, trace duality, and algebraic-integer norm lower bound; AM–GM norm lower bound shadowed in `FieldCounting.lean` (`am_gm_norm_lower_bound_ge_one`, `am_gm_norm_lower_bound`). |
| Lemma 2.5 (Pairwise Fourier equidistribution and mesh avoidance, p. 17) | [W] | Unconditional; formulated uniformly for any fixed isomorphism $A : \mathbb{R}^d \xrightarrow{\sim} V_{\mathbb{R}}$ via $\Lambda_K^A = A^{-1}\Lambda_K$ and $\sqrt{D_K/D_L} \le 2V$, Poisson summation, Lemma 2.4, multivariate interpolation grid, and Chebyshev's inequality. |
| Theorem 2.6 (Fixed-ramification bound, p. 19) | [W] | Conditional on (1) (empty boundary); uses Lemmas 2.5, 2.7, and 2.8 (with $\Lambda_K^A$ for a fixed $\mathbb{Q}(i)$-isomorphism $A$ and $X = R^n$) and Hermite finiteness; exponent-cancellation step shadowed in `FieldCounting.lean` (`ram_exponent_cancellation`). |
| Lemma 2.7 (Thin slice with a moving rational normal, p. 19) | [W] | Unconditional; Minkowski's second theorem, Voronoi covering, and rational-grid averaging on $\Lambda_K^A$. |
| Lemma 2.8 (One Jacobian for all pairs and flags, p. 20) | [W] | Unconditional; regular-system parameter valuation bound on a common resolution. |
| Corollary 2.9 (Discriminant multiplicity, p. 22) | [W] | Conditional on (1); direct consequence of Theorem 2.6; summation shadow in `FieldCounting.lean` (`discriminant_multiplicity_sum`). |
| Corollary 2.10 (Weak Malle upper bound, p. 22) | [W] | Conditional on (1); tame relative inertia index bound and Theorem 2.6 (`[Malle]`); exponent scaling shadowed in `FieldCounting.lean` (`weak_malle_exponent_scaling`). |
| Corollary 2.11 (Class-group torsion, nonabelian $H^1$, and Selmer groups, p. 23) | [W] | Conditional on (1); Hilbert class field theory, cocycle fixed fields, Kummer theory, and Theorem 2.6; prime-power and Selmer-to-rank inequalities shadowed in `FieldCounting.lean` (`class_group_prime_power_bound`, `selmer_to_rank_bound`, `selmer_rank_sublinear_bound`). |

## Section 3: Batyrev–Manin Upper Exponents for Varieties, Campana Points, and Stacks

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 3.1 (Logarithmic $S$-integral counting, p. 23) | [W] | Conditional on (1) (plus (2) when $K$ varies); uses Lemmas 3.3–3.7 and Chinese remainder lifting. |
| Theorem 3.2 (Batyrev–Manin upper exponent, p. 24) | [W] | Conditional on (1) (plus (2) for varying-field uniformity); deduced from Theorem 3.1 via `[BDPP]`, `[HJ]`, and `[LT18]`. |
| Lemma 3.3 (Relative pseudoeffectivity, p. 24) | [W] | Unconditional; Berndtsson–Păun subadjunction (`[BP]`). |
| Lemma 3.4 (Minimal nonconcentrating family, p. 25) | [W] | Unconditional; Noetherian fiber-dimension minimization and determinant-minor slicing. |
| Lemma 3.5 (Diffuseness in dimension $d \ge 2$, p. 26) | [W] | Unconditional (given (2) for prime density when $K$ varies); auxiliary polynomial pigeonhole and product formula. |
| Lemma 3.6 (Finite list of small envelopes, p. 27) | [W] | Unconditional; VC hyperplane-arrangement shatter bound and double-sample symmetrization. |
| Lemma 3.7 (Single-congruence selection, p. 27) | [W] | Unconditional (given (2) when $K$ varies); uses Lemmas 3.5 and 3.6, Chebyshev's inequality, and Bézout's theorem. |
| Corollary 3.8 (Subpower count on the log-general-type open, p. 28) | [W] | Conditional on (1), `[OpenAIVojta2026]` Theorems B and 14.1, and (2); combines Theorems 2.6 and 3.1. |
| Theorem 3.9 (Weak Campana points with local errors, p. 29) | [W] | Conditional on (1) (plus (2) for varying $K$); uses Lemmas 3.3, 3.4, 3.7, and 3.10–3.11 and Proposition 3.12; capped-boundary inequality shadowed in `StackyCounterexamples.lean` (`campana_threshold_monotonicity`, `campana_capped_boundary_ineq`). |
| Lemma 3.10 (Birational compatibility of capped boundaries, p. 29) | [W] | Unconditional; pullback of logarithmic forms and subadditivity of $\min(1, \cdot)$. |
| Lemma 3.11 (Boundedness of bad Mori fibers, p. 29) | [W] | Unconditional; `[BCHM]` MMP with scaling, Birkar BAB (`[BirBAB]`), and Khovanskii–Teissier inequality. |
| Proposition 3.12 (Single exceptional locus for weak Campana points, p. 30) | [W] | Unconditional; Chow-variety parametrization, Lemma 3.11, and upper semicontinuity of $h^0$. |
| Theorem 3.13 (Stacks with nonnegative adequate raising function, p. 32) | [W] | Conditional on (1) (plus (2) for varying $K$); specialization of Proposition 3.15 using Theorem 3.9 and Lemmas 3.14 and 3.16. |
| Lemma 3.14 (Local age inequality on Kummer charts, p. 32) | [W] | Unconditional; tame Abhyankar, purity of the branch locus, and logarithmic Jacobian valuation on Kummer charts (`[AOV]`, `[DY]`). |
| Proposition 3.15 (Flexible rebate budget for partially negative $c$, p. 33) | [W] | Conditional on (1) (plus (2) for varying $K$); uses Theorem 3.9 and Lemmas 3.14 and 3.16; rebate inequality shadowed in `StackyCounterexamples.lean` (`flexible_rebate_bound`). |
| Lemma 3.16 (Stacky twist multiplicity over a coarse point, p. 33) | [W] | Conditional on (1); finite étale $\operatorname{Isom}$-scheme closure over DVRs and Theorem 2.6. |
| Theorem 3.17 (Vojta's inequality in all tangent directions, p. 34) | [W] | Conditional on (1) (no ERH); Galois descent via Arakelov submodularity, `[BDPP]` duality, Campana–Păun orbifold algebraicity (`[CP]`), and weak toroidalization (`[ADK]`); submodularity and Harder–Narasimhan uniqueness shadowed in `StackyCounterexamples.lean` (`tangent_submodularity_descent`, `submodular_max_degree_unique`, `harder_narasimhan_positive_part_unique`). |
| Lemma 3.18 (Lifting through a branched cover, p. 41) | [W] | Unconditional; tame Abhyankar on Kummer charts and faithful flatness. |
| Theorem 3.19 (Vojta with the image of the differential, p. 41) | [W] | Conditional on (1) (no ERH); Galois orbits in $\operatorname{Sym}^n X$, Lemma 3.18, and Theorem 3.17 over the fixed field $k$. |
| Theorem 3.20 (Counting law for positive tangent slopes, p. 42) | [W] | Conditional on (1) (no ERH); fixed-field congruence sieve (classical prime ideal theorem), `pos` additivity, and Lemma 3.18. |
| Theorem 3.21 (Orbifold effective cone on one modification, p. 42) | [W] | **Unconditional**; moving curves with simple contacts (`[LX]`, `[BFJ]`, `[ELMNP]`), profinite surface-group curve lifting (`[SGA1]`), König's-lemma comparability-class finiteness, and `[KKMS]`. |
| Theorem 3.22 (Northcott finiteness for all big raised heights, p. 43) | [W] | **Unconditional**; deduced from Theorem 3.21, Kodaira's lemma, and Schmidt's bound (`[Schmidt]`), resolving `[DY]` Remark 5.7. |
| Theorem 3.23 (Joint Batyrev–Manin bound for arbitrary big raised heights, p. 49) | [W] | Conditional on (1) (no ERH); combines Theorems 2.6, 3.19, 3.20, and 3.22 and Lemmas 3.14 and 3.16. |

## Section 4: Counterexamples to Stacky Manin Conjectures of Darda and Yasuda

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Conjecture 4.1 (Darda–Yasuda Conjecture 5.6, p. 50) | [C] | Statement recalled from `[DY]` Conjecture 5.6. |
| Lemma 4.2 (Transversality of the orbit $G C_0$, p. 52) | [W] | Unconditional; $\operatorname{PGL}_2 \times \operatorname{Stab}_o(\operatorname{PGL}_3)$-equivariance and generic transversality. |
| Lemma 4.3 (Moving branch curves horizontally, p. 52) | [W] | Unconditional; infinite-order K3 fibration translation $\tau$ and finiteness of $(p, q)$. |
| Proposition 4.4 (Thin-set avoidance on $\mathcal{X}$, p. 52) | [W] | **Unconditional**; Lemmas 4.2 and 4.3, Riemann–Hurwitz, Faltings's theorem over $K(z)$ (`[Faltings]`), and Hilbert irreducibility. |
| Lemma 4.5 (One-variable squarefree sieve avoiding a thin set, p. 53) | [W] | Conditional on `[OpenAIVojta2026]` Corollary 1.1 ($abc$); Hilbert irreducibility, Chebotarev derangements, and Granville–Poonen (`[Poonen]` Theorem 3.2). |
| Theorem 4.6 (Failure of Northcott finiteness on a Fano stack, p. 53) | [W] | Conditional on `[OpenAIVojta2026]` Corollary 1.1 ($abc$); Proposition 4.4, Lemma 4.5, and exact stable-height/sector cancellation; dimension-$27$, age, and cancellation algebra shadowed in `StackyCounterexamples.lean` (`dy_section_dimension_27`, `dy_age_and_raising_function`, `dy_cancellation_exponent`). |
| Remark 4.7 (Failure of orbifold pseudoeffectivity and `[DY]` Lemma 8.16, p. 54) | [W] | Unconditional crossing-curve calculation showing $[-K_{\mathcal{X}}, 1-\operatorname{age}] \notin \overline{\operatorname{Eff}}_{\mathrm{orb}}(\mathcal{X})$; arithmetic identity shadowed in `StackyCounterexamples.lean` (`dy_non_pseudoeffective_crossing`). |
| Conjecture 4.8 (Darda–Yasuda Conjecture 9.10, p. 53) | [C] | Statement recalled from `[DY]` Conjecture 9.10. |
| Theorem 4.9 (Disproof of Conjectures 4.1 and 4.8, p. 54) | [W] | Parts (1) and (3) are **unconditional** (Proposition 4.4, Lehmann–Tanimoto projective bundle `[LT26]`, and Hilbert property of $F_e$); part (2) is conditional on `[OpenAIVojta2026]` Corollary 1.1 ($abc$) via Poonen `[Poonen]` Theorem 3.2; bundle exponent and exact equality characterization shadowed in `StackyCounterexamples.lean` (`lehmann_tanimoto_bundle_exponents`). |
| Remark 4.10 (Scope with respect to `[DY]` Conjecture 9.16, p. 55) | [W] | Unconditional observation that, by Theorem 4.9(3), no cothin subset of $\mathcal{Y}\langle\mathbb{Q}\rangle$ avoids all breaking thin subsets; no counterexample to `[DY]` Conjecture 9.16 is claimed. |

## Section 5: Quantitative $R^\epsilon$ Shafarevich Theorems

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 5.1 (Subpower Shafarevich and Mordell, p. 57) | [W] | Conditional on (1), `[OpenAIVojta2026]` Theorem B, and (2); uses Theorem 2.6, Theorem 3.1, Lemmas 5.3 and 5.4, Zarhin's trick, `[BC]`, `[Pazuki]`, and `[GR]`. |
| Theorem 5.2 (Small points and weak Lehmer, p. 57) | [W] | Conditional on (1), `[OpenAIVojta2026]` Theorem B, and (2); uses Theorem 5.1, Theorem 3.1, Lemma 5.4, uniform canonical-height comparison, and Zarhin's trick. |
| Lemma 5.3 (Level lifting and descent, p. 57) | [W] | Conditional on (1), `[OpenAIVojta2026]` Theorem B, and (2); uses Corollary 3.8 and Theorem 2.6. |
| Lemma 5.4 (Logarithmic Kodaira dimension on universal families, p. 57) | [W] | Unconditional; Stein factorization, `[BC]` Theorem 1.1, and Fujino's logarithmic addition formula (`[Fujino]`). |
| Corollary 5.5 (Regulator lower bound, p. 59) | [W] | Conditional on (1), `[OpenAIVojta2026]` Theorem B, and (2); uses Theorem 5.2, Corollary 2.11(iii), and Euclidean lattice covering; volume/scaling inequalities shadowed in `TorsionAndDynamics.lean` (`inscribed_cube_in_ball`, `shafarevich_regulator_scaling`). |
| Theorem 5.6 (Quantitative Shafarevich for moduli stacks, p. 59) | [W] | Conditional on (1) (plus (2) for varying $K$); uses Rydh compactification (`[Rydh]`), Lemmas 3.4, 3.7, and 5.7, Propositions 5.8 and 5.9, auxiliary Legendre genus-$2$ families, and Theorem 2.6. |
| Lemma 5.7 (Trace-duality Jacobian bound for ramified lifts, p. 60) | [W] | Unconditional; formal power-series factorization and trace duality over totally ramified complete DVRs. |
| Proposition 5.8 (Stacky Vojta inequality, p. 60) | [W] | Conditional on (1); combines (1) with Lemma 5.7. |
| Proposition 5.9 (Bigness with arbitrary generic stabilizers, p. 60) | [W] | **Unconditional**; rigidification (`[AOV]`), terminal high diagonal quotients $V^b/\mathcal{I}$ (Reid–Shepherd-Barron–Tai), Lemma 5.15, and Casalaina-Martin–Zhjeqi (`[CMZ]` Theorem A). |
| Corollary 5.10 (Polarized moduli applications, p. 65) | [W] | Conditional on (1) (plus (2) for varying $K$); hard Lefschetz on cyclic covers, `[JSZ]`, and Theorem 5.6. |
| Theorem 5.11 (Uniform very ampleness in mixed characteristic, p. 64) | [W] | **Unconditional**; Kollár–Matsusaka (`[KM]`), Birkar moduli of stable minimal models (`[Bir]`), Patakfalvi (`[Pat]`), Hacon–Xu (`[HX]`), Abramovich–Karu weak semistable reduction (`[AK]`), `[KKMS]`, and relative-differential lattice equality over arbitrarily ramified traits. |
| Remark 5.12 (Intrinsic Shafarevich for $H^1(\mathcal{O})=0$ and canonically polarized / $K$-trivial varieties, p. 68) | [W] | Combines Theorem 5.11 and Corollary 5.10 directly. |
| Lemma 5.13 (Albanese derivative formula, p. 69) | [W] | Unconditional; rigidity of abelian varieties and weak Lefschetz. |
| Theorem 5.14 (Canonical normalization modulo connected automorphisms, p. 69) | [W] | **Unconditional**; Lemma 5.13, Iitaka contraction, hard Lefschetz on the generic fiber, and negativity lemma. |
| Lemma 5.15 (Countability of product factors, p. 70) | [W] | Unconditional; Hilbert scheme normal-bundle tangent dimension calculation. |
| Theorem 5.16 (Intrinsic Shafarevich in arbitrary irregularity, p. 70) | [W] | Conditional on (1) (plus (2) for varying $K$); combines Theorems 2.6, 5.6, 5.11, and 5.14, Proposition 5.9(b), Lemmas 5.13 and 5.15, and Corollary 2.11(iii). |

## Section 6: Uniform Torsion, Lang–Silverman, and Effective Uniform Mordell–Lang

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 6.1 (One proper subgroup for all small points, p. 74) | [W] | Conditional on (1) (empty boundary); uses Proposition 6.6, Weil restriction, Theorem 6.2, and Gao–Gu's $8$-slot Zarhin trick (`[GG]`); $8$-slot degree bound shadowed in `TorsionAndDynamics.lean` (`zarhin_eight_slot_degree_bound`). |
| Theorem 6.2 (Uniform boundedness of torsion, p. 74) | [W] | Conditional on (1) (empty boundary); induction on $\dim A$ via Weil restriction and Proposition 6.6, plus Zarhin's trick. |
| Corollary 6.3 (Simultaneous Lang–Silverman, p. 74) | [W] | Conditional on (1) (empty boundary); immediate corollary of Theorem 6.1. |
| Lemma 6.4 (Canonical forms on fiber powers, p. 74) | [W] | Unconditional; Schmid's nilpotent orbit theorem (`[Schmid]`), Griffiths-bundle positivity (`[Brunebarbe]`), and $L^2$ logarithmic-pole extension. |
| Lemma 6.5 (Bounded-sum escape and rigidifying tuples, p. 75) | [W] | Unconditional; Bézout cutting tree, König's lemma, and $\operatorname{Aut}(A,\lambda) \hookrightarrow \operatorname{GL}_{2g}(\mathbb{F}_3)$. |
| Proposition 6.6 (Fixed-field single subgroup for bounded polarization degree, p. 75) | [W] | Conditional on (1) (empty boundary); uses Lemmas 6.4 and 6.5, `[MFK]`, `[MB]`, and `[Pazuki]`. |
| Theorem 6.7 (Effective uniform boundedness and Lang–Silverman, p. 77) | [W] | Conditional on the effective algorithm of `[OpenAIVojta2026]` Theorem A (empty boundary); uses Lemmas 6.4, 6.5, 6.8, and 6.9, Proposition 6.10, `[Pazuki]`, and `[GG]`; certification window and Weil-restriction recursion depth shadowed in `TorsionAndDynamics.lean` (`effective_height_certification_window`, `weil_restriction_depth_bound`). |
| Lemma 6.8 (Constructible witness heights and effective height comparisons, p. 77) | [W] | Unconditional; quantifier elimination over $\overline{\mathbb{Q}}$ and Serre vanishing. |
| Lemma 6.9 (Existence of a torsion projective frame, p. 78) | [W] | Unconditional; hyperplane intersection counting on $A[N]$; counting inequality shadowed in `TorsionAndDynamics.lean` (`torsion_frame_counting_ineq`). |
| Proposition 6.10 (Effective torsion-frame atlas and height comparisons, p. 78) | [W] | Unconditional; projective Nullstellensatz, Lemma 6.8, and level-$2$ theta-group normalization (`[Pazuki]`). |
| Theorem 6.11 (Effective uniform Mordell, p. 82) | [W] | Conditional on the effective algorithm of `[OpenAIVojta2026]` Theorem A (empty boundary); specialization of Theorem 6.13 to tricanonically embedded smooth genus-$g$ curves. |
| Theorem 6.12 (Rank-independent uniform rational cosets, p. 82) | [W] | Conditional on the effective algorithm of `[OpenAIVojta2026]` Theorem A (empty boundary); uses Lemmas 6.14 and 6.16, Ueno's theorem (`[Ueno]`), and Weil restriction. |
| Theorem 6.13 (General projective families, p. 83) | [W] | Conditional on (1) and `[OpenAIVojta2026]` Theorems B and 14.1 (Theorem A only, effectively, when all fibers are geometrically Mordellic); uses Lemma 6.14, Siu's invariance of plurigenera (`[Siu]`), Viehweg subadditivity (`[Viehweg]`), and Weil restriction. |
| Lemma 6.14 (Effective fiber stratification, correlation, and slicing, p. 83) | [W] | Parts (i) and (iii) unconditional; part (ii) conditional on `[OpenAIVojta2026]` Theorem A via Abramovich's fibered-power theorem (`[AbrF]`). |
| Proposition 6.15 (Visible-ramification height bound on families of curves, p. 84) | [W] | Conditional on (1); applies Theorem 3.19 with $D = \varnothing$ (whose proof uses (1) with boundary on auxiliary pairs) on a smooth compactification of the curve family. |
| Lemma 6.16 (Bounded abelian presentations and generated subvarieties, p. 85) | [W] | Unconditional; theorem of the square, Bézout cutting, and Lagrange's identity on signed sums. |
| Corollary 6.17 (Isolated, sporadic, and high-gonality closed points on curves, p. 86) | [W] | Conditional on the effective algorithm of `[OpenAIVojta2026]` Theorem A; combines Theorems 6.7 and 6.12 via Abel–Jacobi images $W_e \subset \operatorname{Jac}(C)$ (`[BELOV]`). |

## Section 7: Effective Uniform Boundedness in Arithmetic Dynamics

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 7.1 (Effective Morton–Silverman and dynamical Lang on $\mathbb{P}^1$, p. 87) | [W] | Conditional on the effective algorithm of `[OpenAIVojta2026]` Theorem A; uses Theorem 7.2, Lemmas 7.3 and 7.4, Silverman's Faltings-height formula (`[Silverman]`), and Theorem 6.7 (elliptic case for flexible Lattès maps); dynamical Lang escape gap shadowed in `TorsionAndDynamics.lean` (`henon_dynamical_lang_gap`). |
| Theorem 7.2 (Derivatives from input and output, p. 87) | [W] | Conditional on the effective algorithm of `[OpenAIVojta2026]` Theorem A; $2^k$ logarithmic-differential wedges on graph compactifications of $\operatorname{Rat}_R$ and Mahler-measure discriminant bound; discriminant-height, chart-cover, and derivative-height algebra shadowed in `TorsionAndDynamics.lean` (`p1_discriminant_height_bound`). |
| Lemma 7.3 (Graph interpolation and iterated critical height, p. 88) | [W] | Unconditional; Grassmannian-duality complementary minors, Jensen's inequality, and Tate height comparison. |
| Lemma 7.4 (Effective critical-height lower bound outside flexible Lattès, p. 89) | [W] | Unconditional; McMullen rigidity (`[McMullen]`), Ji–Xie (`[JX]`), Milnor (`[Milnor]`), Lemma 6.8, and Ingram (`[Ingram18]` Lemma 12). |
| Theorem 7.5 (Effective uniform boundedness and dynamical Lang for Hénon maps, p. 90) | [W] | Conditional on the effective algorithm of `[OpenAIVojta2026]` Theorem A; combines Lemmas 7.6, 7.7, and 7.9, Proposition 7.8, and Bézout stabilization; Case 1 height window and dynamical Lang escape gap shadowed in `TorsionAndDynamics.lean` (`henon_certificate_height_bound`, `henon_dynamical_lang_gap`). |
| Lemma 7.6 (Two-end observation Vojta bound, p. 90) | [W] | Conditional on the effective algorithm of `[OpenAIVojta2026]` Theorem A; logarithmic-differential ratio for $U(x,y) = (x, G(x,y))$ and $F^l$ with Lemma 1.1. |
| Lemma 7.7 (Degree bound and hypersurface interpolation for $\Delta$, p. 91) | [W] | Unconditional; total-degree valuation weights on the Hénon recurrence, tridiagonal determinant, and Grassmannian complementary minors; tridiagonal degree sum shadowed in `TorsionAndDynamics.lean` (`henon_tridiagonal_degree_sum`). |
| Proposition 7.8 (Nonarchimedean local expansion of the branch polynomial, p. 91) | [W] | Unconditional; fixed-point escape radii, Wronskian disk-splitting lower bound, and branch-expectation telescoping; fixed-point radii nonnegativity shadowed in `TorsionAndDynamics.lean` (`henon_nonarchimedean_radii_nonneg`). |
| Lemma 7.9 (Seminorm compactness and effective certificate transfer, p. 92) | [W] | Unconditional; Tychonoff compactness on $\mathbb{Q}$-trivial multiplicative seminorms and effective Gröbner elimination of $F(0) = 1$; leading-coefficient nonvanishing shadowed in `TorsionAndDynamics.lean` (`henon_branch_poly_leading_coeff`). |
| Corollary 7.10 (Positive-entropy plane polynomial automorphisms, p. 93) | [W] | Conditional on the effective algorithm of `[OpenAIVojta2026]` Theorem A; Jung–van der Kulk / Friedland–Milnor conjugation (`[FM]`) and Theorem 7.5. |
| Corollary 7.11 (Effective period bounds for all plane polynomial automorphisms, p. 94) | [W] | Conditional on the effective algorithm of `[OpenAIVojta2026]` Theorem A; Corollary 7.10 for $\lambda > 1$ and affine/elementary cyclotomic order bounds via `[FM]` for $\lambda = 1$. |

## Paper-to-Lean Map (All 42 Audited Declarations)

Every declaration below is audited by `Lean/Audit.lean` and recorded in `Lean/AXIOM-AUDIT.txt` using only standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`).

| # | Lean declaration (`BatyrevManinMalleShafarevich.*`) | Module | Paper reference | Scope / Fidelity |
| --- | --- | --- | --- | --- |
| 1 | `big_to_ample_vojta_tolerance` | `FieldCounting.lean` | Lemma 1.1 (p. 9) | Unconditional exact tolerance-scaling reduction. |
| 2 | `vojta_local_different_monotone` | `FieldCounting.lean` | Section 1.2(a) (p. 9) | Unconditional exact local different monotonicity. |
| 3 | `am_gm_norm_lower_bound_ge_one` | `FieldCounting.lean` | Lemma 2.4(i) (p. 17) | Unconditional exact AM–GM norm lower bound ($\prod \lambda_i \ge 1$). |
| 4 | `am_gm_norm_lower_bound` | `FieldCounting.lean` | Lemma 2.4(i) (p. 17) | Unconditional exact AM–GM norm lower bound ($\prod \lambda_i = 1$). |
| 5 | `inertia_tame_lcm_bound` | `FieldCounting.lean` | Lemma 2.3 (p. 16) | Unconditional exact local tame inertia index bound. |
| 6 | `compositum_root_discriminant_bound` | `FieldCounting.lean` | Lemma 2.3 (p. 16) | Unconditional exact compositum root-discriminant sum bound. |
| 7 | `ram_exponent_cancellation` | `FieldCounting.lean` | Theorem 2.6 (p. 19) | Unconditional exact fixed-ramification height cancellation. |
| 8 | `discriminant_multiplicity_sum` | `FieldCounting.lean` | Corollary 2.9 (p. 22) | Unconditional exact squarefree summation bound. |
| 9 | `weak_malle_exponent_scaling` | `FieldCounting.lean` | Corollary 2.10 (p. 22) | Unconditional exact $1/a + \epsilon$ Malle exponent scaling. |
| 10 | `selmer_to_rank_bound` | `FieldCounting.lean` | Corollary 2.11(iii) (p. 23) | Unconditional exact $\operatorname{rank} \le \log_m |\operatorname{Sel}_m|$ bound. |
| 11 | `selmer_rank_sublinear_bound` | `FieldCounting.lean` | Corollary 2.11(iii) (p. 23) | Unconditional exact $o(\log R)$ rank bound from $O(R^\epsilon)$ Selmer. |
| 12 | `class_group_prime_power_bound` | `FieldCounting.lean` | Corollary 2.11(i) (p. 23) | Unconditional exact prime-power class-group torsion scaling. |
| 13 | `dy_section_dimension_27` | `StackyCounterexamples.lean` | Section 4.1, eq. (64) (p. 50) | Unconditional exact monomial count $N = 27$. |
| 14 | `dy_age_and_raising_function` | `StackyCounterexamples.lean` | Section 4.1 (p. 51) | Unconditional exact ages, adequacy, and negativity of $c = 1 - \operatorname{age}$. |
| 15 | `dy_non_pseudoeffective_crossing` | `StackyCounterexamples.lean` | Remark 4.7 (p. 54) | Unconditional exact crossing-curve orbifold intersection $-1 < 0$. |
| 16 | `dy_cancellation_exponent` | `StackyCounterexamples.lean` | Theorem 4.6 (p. 53) | Unconditional exact stable-height/sector-rebate cancellation on $\mathcal{X}$. |
| 17 | `lehmann_tanimoto_bundle_exponents` | `StackyCounterexamples.lean` | Theorem 4.9 (p. 55) | Unconditional exact divisor, Northcott, Hirzebruch breaking equality iff, and $B^{1+2/e}$ exponent identities. |
| 18 | `campana_threshold_monotonicity` | `StackyCounterexamples.lean` | Theorem 3.9 (p. 29) | Unconditional exact Campana Fujita-threshold monotonicity. |
| 19 | `campana_capped_boundary_ineq` | `StackyCounterexamples.lean` | Theorem 3.9 & Lemma 3.10 (p. 29) | Unconditional exact capped induced-boundary contact inequality. |
| 20 | `flexible_rebate_bound` | `StackyCounterexamples.lean` | Proposition 3.15 (p. 33) | Unconditional exact flexible rebate inequality for partially negative $c$. |
| 21 | `tangent_submodularity_descent` | `StackyCounterexamples.lean` | Theorem 3.17, Step 1 (p. 34) | Unconditional exact subspace dimension modularity. |
| 22 | `submodular_max_degree_unique` | `StackyCounterexamples.lean` | Theorem 3.17, Step 1 (p. 34) | Unconditional exact Galois-descent uniqueness of worst quotient. |
| 23 | `harder_narasimhan_positive_part_unique` | `StackyCounterexamples.lean` | Theorem 3.17, Step 5 (proof from p. 34) | Unconditional exact uniqueness of minimal-rank HN positive part. |
| 24 | `zarhin_eight_slot_degree_bound` | `TorsionAndDynamics.lean` | Theorems 6.1 & 6.7 (pp. 74, 77) | Unconditional exact $8$-slot Zarhin-trick degree bound $6^{16g} N_0^{2g} D_{8g} \deg_\lambda A$. |
| 25 | `effective_height_certification_window` | `TorsionAndDynamics.lean` | Theorem 6.7, Step 3 (proof from p. 77) | Unconditional exact $(3/8 < 1/2,\ 5/8 < 1)$ certification window. |
| 26 | `torsion_frame_counting_ineq` | `TorsionAndDynamics.lean` | Lemma 6.9 (p. 78) | Unconditional exact torsion-frame spanning inequality. |
| 27 | `weil_restriction_depth_bound` | `TorsionAndDynamics.lean` | Theorems 6.1 & 6.7 (pp. 74, 77) | Unconditional exact Weil-restriction depth $gm$ and height/field scaling. |
| 28 | `henon_nonarchimedean_radii_nonneg` | `TorsionAndDynamics.lean` | Proposition 7.8 (p. 91) | Unconditional exact cyclic escape-radius nonnegativity $r'_i \ge 0$. |
| 29 | `henon_tridiagonal_degree_sum` | `TorsionAndDynamics.lean` | Lemma 7.7(i) (p. 91) | Unconditional exact tridiagonal Green-function telescoping sum $< 1$. |
| 30 | `henon_branch_poly_leading_coeff` | `TorsionAndDynamics.lean` | Lemma 7.9 (p. 92) | Unconditional exact nonvanishing $\pm L^L \ne 0$ and $\log\|\Delta\| \ge 0$. |
| 31 | `henon_certificate_height_bound` | `TorsionAndDynamics.lean` | Theorem 7.5, Case 1 (proof from p. 90) | Unconditional exact Hénon Case 1 height contradiction window. |
| 32 | `henon_dynamical_lang_gap` | `TorsionAndDynamics.lean` | Theorems 7.1 & 7.5 (pp. 87, 90) | Unconditional exact dynamical Lang gap $c D^{-B}\mathfrak{h} < \widehat{h}$. |
| 33 | `p1_discriminant_height_bound` | `TorsionAndDynamics.lean` | Theorem 7.2 (p. 87) | Unconditional exact primitive-element discriminant bound, $2R+2$ chart cover, and $2m+8 < 2m+10$ algebra. |
| 34 | `inscribed_cube_in_ball` | `TorsionAndDynamics.lean` | Corollary 5.5 (p. 59) | Unconditional exact inscribed-cube Euclidean ball inclusion. |
| 35 | `shafarevich_regulator_scaling` | `TorsionAndDynamics.lean` | Corollary 5.5 (p. 59) | Unconditional exact quantitative regulator lower bound scaling. |
| 36 | `theorem_A` | `Paper.lean` | Theorem A (p. 4) | **Unconditional** headline interface (zero `OpenAIInputs` hypotheses; wires #13–#15, #17). |
| 37 | `theorem_B` | `Paper.lean` | Theorem B (p. 5) | Typed conditional headline interface over `O1` (wires #2, #7, #10). |
| 38 | `theorem_C` | `Paper.lean` | Theorem C (p. 6) | Typed conditional headline interface over `O1`, `O2` (wires #23). |
| 39 | `theorem_D` | `Paper.lean` | Theorem D (p. 6) | Typed conditional headline interface over `O1c` (wires #16, #17). |
| 40 | `theorem_E` | `Paper.lean` | Theorem E (p. 7) | Typed conditional headline interface over `O1`, `O1b`, `O2` (wires #35). |
| 41 | `theorem_F` | `Paper.lean` | Theorem F (p. 7) | Typed conditional headline interface over `O1`, `O1b` (wires #24, #26). |
| 42 | `theorem_G` | `Paper.lean` | Theorem G (p. 8) | Typed conditional headline interface over `O1` (wires #29, #30, #32). |
