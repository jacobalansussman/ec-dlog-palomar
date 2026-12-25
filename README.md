# `ECDlogPalomar` — Lean 4 (`v4.37.0`, `module` System) Formalization of Subexponential ECDLP/HCDLP, Parameter-Free Security Barriers, Unified CM Collapse, ATG Defense, & Factoring Obstructions

A **100% self-contained, Mathlib-only, 70-module Lean 4 (`v4.37.0`, `module` system)** repository formatted for mechanical verification and registration on [Palomar](https://palomar-registry.org/) via [`https://submit.palomar-registry.org/`](https://submit.palomar-registry.org/).

Every module in `ECDlogPalomar/` and `Solution.lean` compiles with `-DwarningAsError=true`, **zero `sorry`**, **zero custom global `axiom`**, **zero `unsafe`**, **zero `implemented_by`**, and **zero `native_decide`**, depends strictly on `[propext, Classical.choice, Quot.sound]`, and passes independent kernel replay via `leanchecker --verbose --fresh` and `lake comparator`.

## What Is Formalized (70 Modules + `Challenge.lean` / `Solution.lean`)

1. **`ECDlogPalomar/CMCollapse/` (5 modules, NEW):** Unified 2-parameter imaginary quadratic order `QuadOrder (t n : ℤ)` covering **all 9 Heegner class-number-1 discriminants** ($D \in \{-3,-4,-7,-8,-11,-19,-43,-67,-163\}$) and **higher class numbers $h(D) \ge 1$ CM curves**, proving exact unit-group classification, scale-$c$ ideal-class normalization $(\tilde A,\tilde B) \in \mathbb{Z} \times O_D$, and the exact $|D| = L_\ell[1/2, o(1)]$ crossover preserving `ECSolve.Specification.rate ... 2` with zero 4D abelian schemes. Verified live on 9 real $\mathbb{F}_p$ curves (including $h = 2$ non-principal $D = -15, -20$) in `prototype/cm_unify_test.py`.
