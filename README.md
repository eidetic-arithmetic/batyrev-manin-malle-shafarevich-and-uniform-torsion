# Batyrev–Manin, Malle, Quantitative Shafarevich, Uniform Torsion, and Dynamical Boundedness from Effective Truncated Vojta

A 98-page Diophantine-geometry monograph and companion Lean 4.36.0 + Mathlib v4.36.0 library establishing both **unconditional** geometric and arithmetic theorems—including a disproof of the thinness assertion in Darda–Yasuda Conjecture 9.10, orbifold effective-cone Northcott finiteness, log-canonical bigness on moduli stacks with generic stabilizers, uniform mixed-characteristic very ampleness, and canonical Albanese normalization—and a unified conditional suite from OpenAI's December 11, 2026 effective truncated Vojta inequality (and ERH solely for varying-field congruence sieves): near-linear number-field counting, $O(R^\epsilon)$ fixed-ramification and weak Malle upper bounds, $R^\epsilon$ class-group and Selmer bounds, Batyrev–Manin upper exponents for varieties, Campana points, and stacks, a conditional disproof of Darda–Yasuda Conjecture 5.6, quantitative $R^\epsilon$ Shafarevich theorems across abelian varieties, curves, moduli stacks, and minimal models, effective uniform boundedness of torsion and uniform Mordell–Lang, and effective uniform boundedness and dynamical Lang bounds for rational maps on $\mathbb{P}^1$ and Hénon maps on $\mathbb{A}^2$.

Nick Etz and Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF, 98 pp.)](papers/batyrev-manin-malle-shafarevich-and-uniform-torsion/Batyrev-Manin-Malle-Shafarevich-and-Uniform-Torsion.pdf) · [LaTeX source](papers/batyrev-manin-malle-shafarevich-and-uniform-torsion/Batyrev-Manin-Malle-Shafarevich-and-Uniform-Torsion.tex) · [Proof audit](papers/batyrev-manin-malle-shafarevich-and-uniform-torsion/PROOF-AUDIT.md) · [Lean 4.36.0 library](Lean/BatyrevManinMalleShafarevich.lean) · [Axiom audit](Lean/AXIOM-AUDIT.txt)

## The results

Unconditional results lead in Theorem A, followed by conditional Theorems B–G:

- **Theorem A (Unconditional geometric and arithmetic theorems; Theorems 3.21, 3.22, 4.9(1),(3), 5.11, and 5.14; Proposition 5.9).** Proves unconditionally: (1) the one-modification reduction of $\operatorname{Eff}_{\mathrm{orb}}(\mathcal{X})$ and Northcott finiteness for all big raised heights; (2) an explicit smooth projective bundle $\mathcal{Y} = \mathbb{P}_{\mathcal{X}}(\mathcal{O} \oplus \mathcal{O}(4J))$ whose big anticanonical raised height satisfies Northcott finiteness while the union of all breaking thin subsets is **not thin**, disproving Darda–Yasuda Conjecture 9.10; (3) log-canonical bigness on moduli stacks with generic stabilizers; (4) uniform mixed-characteristic very ampleness for canonically polarized minimal models; and (5) canonical Albanese normalization modulo $\operatorname{Aut}^0$.
- **Theorem B (Number-field counting, fixed ramification, weak Malle, and Selmer bounds; Theorems 2.1 and 2.6; Corollaries 2.9–2.11).** Proves $O_{n,\epsilon}(X^{1+\epsilon})$ degree-$n$ number fields of discriminant $\le X$, $O_{n,\epsilon}(R^\epsilon)$ fields ramified only at primes dividing $R$, the weak Malle upper bound $O_{L,n,\epsilon}((\operatorname{rad} D_L)^\epsilon X^{1/a+\epsilon})$ for every transitive group, $|\operatorname{Cl}(K)[\ell]| \ll (\operatorname{rad} D_K)^\epsilon$, and $|H^1(G_{K,S}, M)|, |\operatorname{Sel}_m(B/K)| \ll R^\epsilon$ with $\operatorname{rank} B(K) = o(\log R)$ where $R = \operatorname{rad}(D_K \prod_{\mathfrak{p} \in S} \operatorname{N}\mathfrak{p})$.
- **Theorem C (Batyrev–Manin upper exponents for varieties, Campana points, and stacks; Theorems 3.1, 3.2, 3.9, 3.13, 3.17, 3.19, 3.20, and 3.23; Proposition 3.15; Corollary 3.8).** Proves the Batyrev–Manin upper bound $O_\epsilon(B^{a(X,L)+\epsilon})$ outside a thin set for uniruled varieties, $S$-integral points, weak Campana points, Deligne–Mumford stacks with adequate raising functions, and arbitrary big raised heights summed across bounded-degree fields (via tangent-slope and differential-image Vojta inequalities).
- **Theorem D (Conditional disproof of Darda–Yasuda Conjecture 5.6 and $B^{1+2/e}$ lower bound; Theorems 4.6 and 4.9(2)).** Assuming OpenAI's effective $abc$ theorem, proves failure of Northcott finiteness on the explicit smooth Fano Deligne–Mumford stack $\mathcal{X}$ ($N = 27, c = 1 - \operatorname{age}$), disproving Darda–Yasuda Conjecture 5.6, and establishes $\gg_Z B^{1+2/e}$ points off every thin set $Z$ on $\mathcal{Y}$.
- **Theorem E (Quantitative $R^\epsilon$ Shafarevich theorems and weak Lehmer; Theorems 5.1, 5.2, 5.6, and 5.16; Corollaries 5.5 and 5.10).** Proves $O(R^\epsilon)$ counts for abelian $g$-folds, higher-genus curves with marked points, moduli stacks with generic stabilizers, and canonically polarized minimal models in arbitrary irregularity, together with a weak Lehmer regulator lower bound.
- **Theorem F (Uniform torsion, Lang–Silverman, and effective uniform Mordell–Lang; Theorems 6.1, 6.2, 6.7, 6.11, 6.12, and 6.13; Proposition 6.15; Corollaries 6.3 and 6.17).** Building on Gao and Gu's August 2026 Zarhin-trick reduction and Caporaso–Harris–Mazur / Abramovich uniformity, proves effective uniform boundedness of torsion $\#A(K)_{\mathrm{tors}} \le T(g,m)$, Lang–Silverman, effective uniform Mordell $\#C(K) \le N(g,m)$, and effective rank-independent Mordell–Lang coset covers.
- **Theorem G (Effective uniform boundedness and dynamical Lang on $\mathbb{P}^1$ and $\mathbb{A}^2$; Theorems 7.1, 7.2, and 7.5; Corollaries 7.10 and 7.11).** Proves effective uniform boundedness of periodic points and dynamical Lang lower bounds for rational maps on $\mathbb{P}^1$ and generalized Hénon maps / plane polynomial automorphisms on $\mathbb{A}^2$.

## External hypotheses and formalization status

**Lean status.** The Lean does not yet prove Theorems A–G. Their statements enter as `Prop` fields of `EffectiveVojtaGeometryModel` in `Hypotheses.lean`, so the Lean assumes them and checks only the supporting results listed below. A full Lean formalization of Theorems A–G is forthcoming.

The Lean 4.36.0 + Mathlib v4.36.0 library (`Lean/BatyrevManinMalleShafarevich/`) verifies **42 audited declarations** using only standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`; see [AXIOM-AUDIT.txt](Lean/AXIOM-AUDIT.txt)):
- **35 unconditional theorems** covering Lemma 1.1 (big-to-ample tolerance scaling), Section 1.2(a) (local different monotonicity), Lemma 2.3 (tame inertia and compositum root-discriminant bounds), Lemma 2.4 (AM–GM norm bounds), Theorem 2.6 exponent cancellation, Corollaries 2.9–2.11 (discriminant multiplicity, weak Malle scaling, prime-power class-group torsion, and Selmer-to-rank bounds), Section 4 Darda–Yasuda age, raising, crossing, cancellation, and Lehmann–Tanimoto bundle exponent and breaking-ray iff theorems, Campana threshold monotonicity, capped boundary, and flexible rebate inequalities, Theorem 3.17 subspace submodularity and Harder–Narasimhan uniqueness, Theorems 6.1 and 6.7 $8$-slot Zarhin degree bound $6^{16g}$, effective certification window, torsion-frame counting, and Weil-restriction depth bounds, Corollary 5.5 inscribed-cube and regulator scaling, and Section 7 Hénon nonarchimedean radii positivity, tridiagonal telescoping, branch-polynomial leading coefficient $\pm L^L$, certificate height window, dynamical Lang escape gap, and $\mathbb{P}^1$ discriminant-height bounds.
- **7 headline interface theorems** (`theorem_A`–`theorem_G` in `Paper.lean`), one for each of Theorems A–G. These are not formalizations of the headline theorems: each statement is a list of `Prop` fields of the structure `EffectiveVojtaGeometryModel` (`Hypotheses.lean`), and each proof returns fields of that structure that record the paper's results as assumptions. `theorem_A` takes no `OpenAIInputs` hypothesis and `theorem_B`–`theorem_G` take the relevant ones; there are no custom axioms.

The full arithmetic-geometric, birational, and Hodge-theoretic proofs remain on paper (`[W]`). See [PROOF-AUDIT.md](papers/batyrev-manin-malle-shafarevich-and-uniform-torsion/PROOF-AUDIT.md) for the claim-by-claim status and complete 42-declaration Paper-to-Lean map across all 98 pages.

The two non-classical external inputs are:
- **(V1)** OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorems A, B, and 14.1, and Corollary 1.1 (December 11, 2026).
- **(V2)** OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions* (December 11, 2026; used solely for varying-field congruence sieves in Sections 3.1–3.3 and 5).

## Build and verify

Verify checksums, Lean 4.36.0 build, and axiom audit from a clean standalone clone:

```sh
bash scripts/verify.sh
```

Inside the monorepo with the shared Mathlib cache:

```sh
bash scripts/verify.sh --shared-packages ../../tools/lean/.lake/packages
```

Rebuild the 98-page PDF (three passes):

```sh
cd papers/batyrev-manin-malle-shafarevich-and-uniform-torsion
pdflatex -interaction=nonstopmode -halt-on-error Batyrev-Manin-Malle-Shafarevich-and-Uniform-Torsion.tex
pdflatex -interaction=nonstopmode -halt-on-error Batyrev-Manin-Malle-Shafarevich-and-Uniform-Torsion.tex
pdflatex -interaction=nonstopmode -halt-on-error Batyrev-Manin-Malle-Shafarevich-and-Uniform-Torsion.tex
```

## License

Code and Lean formalization are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.
