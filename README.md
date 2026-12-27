# `ECDlogPalomar` — Lean 4 (`v4.37.0`, `module` System) Formalization of Subexponential ECDLP/HCDLP, Parameter-Free Security Barriers, Unified CM Collapse, ATG Defense, & Factoring Obstructions

A **100% self-contained, Mathlib-only, 70-module Lean 4 (`v4.37.0`, `module` system)** repository formatted for mechanical verification and registration on [Palomar](https://palomar-registry.org/) via [`https://submit.palomar-registry.org/`](https://submit.palomar-registry.org/).

Every module in `ECDlogPalomar/` and `Solution.lean` compiles with `-DwarningAsError=true`, **zero `sorry`**, **zero custom global `axiom`**, **zero `unsafe`**, **zero `implemented_by`**, and **zero `native_decide`**, depends strictly on `[propext, Classical.choice, Quot.sound]`, and passes independent kernel replay via `leanchecker --verbose --fresh` and `lake comparator`.

## What Is Formalized (70 Modules + `Challenge.lean` / `Solution.lean`)

1. **`ECDlogPalomar/CMCollapse/` (5 modules, NEW):** Unified 2-parameter imaginary quadratic order `QuadOrder (t n : ℤ)` covering **all 9 Heegner class-number-1 discriminants** ($D \in \{-3, -4, -7, -8, -11, -19, -43, -67, -163\}$) and **higher class-number $h(D) \ge 1$ CM curves**, proving exact unit-group classification, scale-$c$ ideal-class normalization ($\tilde{A}^2 + 4 N(\tilde{B}) = \ell^2$), automatic denominator non-degeneracy, zero-ambiguity discrete-log recovery $x = -\tilde{A}/(2\varphi_\lambda(\overline{\tilde{B}}))$, and the exact $|D| = L_\ell[1/2, o(1)]$ crossover preserving `ECSolve.Specification.rate ... 2` with zero 4D abelian schemes. Verified live on 9 real $\mathbb{F}_p$ curves (including $h = 2$ non-principal $D = -15, -20$) in `prototype/cm_unify_test.py`.
2. **`ECDlogPalomar/BridgeClosure/` (7 modules, NEW):**
   - Unconditional complex odd-theta zero-locus characterization $\theta_1(\tau, y) = 0 \iff y \in \mathbb{Z} + \tau\mathbb{Z}$ via Jacobi infinite product, removable singularities, Liouville's theorem, and Fourier nonvanishing (`OddThetaZeroLocus.lean`),
   - **100% blind, zero-bridge complex ECDLP recovery** (`complex_blind_probe_recovers_x` in `ComplexProbeUnconditional.lean`),
   - Unconditional smooth integral and complex Weierstrass lifting over $\mathbb{F}_p$ and finite extensions $\mathbb{F}_p[T]/(f)$ (`WeierstrassLift.lean`),
   - Deterministic isotropic plane finder (`ℓ ≡ 3 mod 4` norm-one halving + `ℓ ≡ 1 mod 4` sum-of-two-squares) and 9-point univariate Lagrange recovery (`PlaneFinder.lean`).
3. **`ECDlogPalomar/Genus2HCDLP/` (7 modules):** Deterministic $L_\ell[1/2, 2]$ breakthrough on genus-2 Real Multiplication (RM) / Humbert-surface curves for inert primes $\ell$:
   - Exact all-genera $4g$-dimensional Riemann theta factorization across all $2^{2g}$ characteristics with universal sign $(\mathrm{signM}\,M)^{\alpha\cdot\beta}$ plus the exact $\ell^2$-coset single-point obstruction (`GenusGTheta_P1/P2a/P2.lean`),
   - Zero-Raynaud 6-odd-theta Pigeonhole Principle separating hyperplanes via deterministic ray probes (`OddThetaPigeonhole.lean`),
   - Exact Rosati biextension 9-root cancellation (`a^(1) · b^(2) + a^(2) · b^(1) = 0` identically over $\mathbb{Z}$) and inert-prime norm-square divisibility (`RMFourFactorCancel.lean`),
   - $2g$-sequential $L_\ell[1/2, 2]$ and $L_q[1/2, 2\sqrt{g}]$ rate scaling (`Main.lean`), numerically verified to $10^{-15}$ in `prototype/genus2_rm_theta_test.py`,
   - Mixed-plane cross-Gram no-go (`MixedPlaneObstruction.lean`): equality of the mixed and collapsed off-diagonal quadratic forms first yields $M_xM_0^{\mathsf T}=\ell I$ by coordinate-vector evaluation, then forces $M_0=M_x$. The proof works over any characteristic-zero field, including $\mathbb C$. Thus a fixed public auxiliary plane cannot replace the secret plane when $\Omega$ has nonzero off-diagonal coupling. This does not affect the same-plane RM construction. `prototype/genus2_mixed_plane_obstruction.py` retains the failing non-diagonal witness and the diagonal/common-plane positive controls.
4. **`ECDlogPalomar/FactoringBarriers/` (4 modules, NEW):** Three unconditional structural barriers explaining why degree-2 quadratic-exponent summation engines cannot yield deterministic $L_N[1/2, c]$ integer factoring:
   - Incomplete geometric non-cancellation, Kummer–Chebyshev LCM bit-length lower bound $4^m \le (2m+1)\,\mathrm{lcm}(1..2m)$, and exact reflection triviality of symmetric Jacobi truncations (`UnknownOrderBarrier.lean`),
   - Elementary $\Omega(N^{1/3})$ integer hyperbola polytope facet lower bound $M + 1 \le 10 K$ (`HyperbolaWall.lean`),
   - Multivariate total-degree walls (`deg(t i k) = 3`, `deg((i k - N)^2) = 4`) and indefiniteness (`DegreeWalls.lean`).
5. **Full Lean `v4.37.0` Port of `LHalf2/`, `CompactV1/`–`V4/`, and `ATGDefense/` (47 modules):** Standalone Mathlib-only `ECSolve/Specification.lean`, `ECIdentity/Rate.lean`, core Kiltz `LHalf2/` theorems, Compact Theorems A–Q (16-coord Level-2 WHT, Eisenstein $A_2$, parameter-free 256-bit & NIST P-384 barriers, Noether cusp bound, Paley/Galois CRT optimality, Game 2 Weyl & indefinite barriers), and OpenAI ATG ECC defense Theorems R–T (`ClassicalABC` $\implies$ Szpiro & Xedni, wire-perimeter bounds, period irrationality resilience).
6. **`ECDlogPalomar/TorusSemaev/` (1 module, NEW):** An explicit counterexample to direct coordinatewise cyclotomic-torus symmetry in a Chebyshev–Semaev relation system. Over $\mathbb F_{1291}$, with $N=17=\Phi_4(4)$ and $E:y^2=x^3+x+1$, the triple $(50,233,1161)$ satisfies all $C_{17}$ membership equations and the degree-four Semaev resultant at $x_R=4$, while its $C_4$ image $(227,520,133)$ has resultant $375\ne0$. Exact secant certificates also verify the underlying actual curve-point decomposition. The zero-dependency regression `prototype/torus_semaev_test.py` reproduces this witness and tests order-3, order-4, and order-7 cyclotomic analogues against a generic control. This falsifies only direct coordinatewise closure, not specially compatible or redesigned equivariant constructions.

## Advertised Comparator Surface (`Challenge.lean` & `Solution.lean`)

`Challenge.lean` states 4 self-contained, unconditional headline theorems (with all supporting definitions defined concretely in `Challenge.lean`, `definition_names: []` in `comparator.json`) purely over Mathlib `v4.37.0`, verified against `Solution.lean` by Palomar Comparator (`con-ron` / `NanoDa`):

1. `ECDlogPalomar.riemann_level2_wht_identities` — exact 16-coordinate Level-2 WHT differential-addition (ID-1) and 3-way triple-sum (ID-2) bilinear theta identities plus even-weight nullwerte symmetry over arbitrary complex $4 \times 4$ matrices.
2. `ECDlogPalomar.genusG_plane_sum_theta4_factor` — exact $4g$-dimensional Riemann theta plane-sum factorization across all genera $g \ge 1$ and all $2^{2g}$ half-integer characteristics $(\alpha, \beta)$ with universal sign $(\mathrm{signM}\,M)^{\alpha \cdot \beta}$.
3. `ECDlogPalomar.complex_blind_probe_recovers_x` — unconditional zero-bridge blind recovery of $x \in \mathbb{Z}/\ell\mathbb{Z}$ from `complexBlindProbe` across primes $\prod r > 2(1 + 4\ell)^4$.
4. `ECDlogPalomar.integer_hyperbola_polytope_facet_lb` — unconditional $\Omega(N^{1/3})$ integer hyperbola polytope facet lower bound ($M + 1 \le 10 K$ for $10 \le M$, $M^3 \le N$).

## Companion Repository & Papers
- Earlier Lean `v4.30.0-rc2` repository (including the concrete single-tape `TM0` `ExactSumTM` machine linked to `kzoacn/math#7`, Papers 1 & 2 PDFs, and the 10-script Python prototype suite): [`jacobalansussman/ec-dlog-lhalf2-lean`](https://github.com/jacobalansussman/ec-dlog-lhalf2-lean).

## License
Apache License 2.0 (`LICENSE`).
