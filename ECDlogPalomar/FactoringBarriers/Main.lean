module

public import ECDlogPalomar.FactoringBarriers.UnknownOrderBarrier
public import ECDlogPalomar.FactoringBarriers.HyperbolaWall
public import ECDlogPalomar.FactoringBarriers.DegreeWalls

@[expose] public section

/-!
# Unconditional Structural Barriers Against Deterministic `L_N[1/2, c]` Factoring (`FactoringBarriers.Main`)

Re-exports all headline unconditional barrier theorems (Theorems F1a–F3c) against embedding
deterministic integer factoring into degree-2 quadratic-exponent summation engines:

- **Barrier 1 (`UnknownOrderBarrier`):**
  - `incomplete_geom_sum_eq_zero_iff` (Theorem F1a)
  - `central_binom_dvd_lcm` & `lcm_annihilator_exp_lb` (Theorem F1b)
  - `symmetric_jacobi_truncation_vanishes` (Theorem F1c)
- **Barrier 2 (`HyperbolaWall`):**
  - `hyperbola_convexity_gap` (Theorem F2a)
  - `single_halfspace_hyperbola_card_le_ten` (Theorem F2b)
  - `hyperbola_polytope_facet_lb` (Theorem F2c)
- **Barrier 3 (`DegreeWalls`):**
  - `divisor_fourier_cubic_deg` (Theorem F3a)
  - `divisor_gaussian_quartic_deg` (Theorem F3b)
  - `hyperbola_form_indefinite` (Theorem F3c)
-/

namespace ECDlogPalomar.FactoringBarriers.Main

open ECDlogPalomar.FactoringBarriers MvPolynomial

/-- **Headline Bundle F1 (Unknown-Order & Period-Free Jacobi Barriers, Theorems F1a–F1c).** -/
theorem barrier_F1_unknown_order :
    (∀ (K : Type) [Field K] (z : K) (L : ℕ), z ≠ 1 →
      ((∑ j ∈ Finset.range L, z ^ j) = 0 ↔ z ^ L = 1)) ∧
    (∀ m : ℕ, (2 * m).choose m ∣ (Finset.Icc 1 (2 * m)).lcm id) ∧
    (∀ m : ℕ, 4 ^ m ≤ (2 * m + 1) * (Finset.Icc 1 (2 * m)).lcm id) ∧
    (∀ (R : Type) [CommRing R] (a : R) (B : ℕ),
      ∑ k ∈ Finset.Ico (-(B : ℤ)) (B : ℤ),
        (-1 : R) ^ (k + (B : ℤ)).toNat * a ^ (k * (k + 1) / 2).toNat = 0) :=
  ⟨fun _ _ z L hz => incomplete_geom_sum_eq_zero_iff z L hz,
   central_binom_dvd_lcm,
   lcm_annihilator_exp_lb,
   fun _ _ a B => symmetric_jacobi_truncation_vanishes a B⟩

/-- **Headline Bundle F2 (Hyperbola Convexity & Polytope Facet Barriers, Theorems F2a–F2c).** -/
theorem barrier_F2_hyperbola_wall :
    (∀ {N M i_m h : ℕ}, 10 ≤ M → M ^ 3 ≤ N → M + h ≤ i_m → i_m + h ≤ 2 * M → 5 ≤ h →
      ((N : ℝ) / ((i_m : ℝ) - (h : ℝ)) + (N : ℝ) / ((i_m : ℝ) + (h : ℝ))) / 2 -
        (N : ℝ) / (i_m : ℝ) > 2) ∧
    (∀ {N M : ℕ}, 10 ≤ M → M ^ 3 ≤ N → ∀ (α β : ℝ),
      (∀ i ∈ Finset.Icc M (2 * M), α * (i : ℝ) + β ≤ (⌈(N : ℝ) / (i : ℝ)⌉ : ℝ)) →
      ((Finset.Icc M (2 * M)).filter
        (fun i : ℕ => (⌈(N : ℝ) / (i : ℝ)⌉ : ℝ) - 1 < α * (i : ℝ) + β)).card ≤ 10) ∧
    (∀ {N M K : ℕ}, 10 ≤ M → M ^ 3 ≤ N → ∀ (a b c : Fin K → ℝ),
      (∀ i ∈ Finset.Icc M (2 * M), ∀ k : ℤ, (N : ℤ) ≤ (i : ℤ) * k →
        ∀ j : Fin K, 0 ≤ a j * (i : ℝ) + b j * (k : ℝ) + c j) →
      (∀ i ∈ Finset.Icc M (2 * M), ∀ k : ℤ, (i : ℤ) * k ≤ (N : ℤ) - 1 →
        ∃ j : Fin K, a j * (i : ℝ) + b j * (k : ℝ) + c j < 0) →
      M + 1 ≤ 10 * K) :=
  ⟨fun hM hN hlo hhi hh => hyperbola_convexity_gap hM hN hlo hhi hh,
   fun hM hN α β hle => single_halfspace_hyperbola_card_le_ten hM hN α β hle,
   fun hM hN a b c hin hout => hyperbola_polytope_facet_lb hM hN a b c hin hout⟩

/-- **Headline Bundle F3 (Cubic/Quartic Degree Walls & Indefinite Hyperbola Form, Theorems F3a–F3c).** -/
theorem barrier_F3_degree_walls :
    ((X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) ℤ).totalDegree = 3 ∧
      2 < (X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) ℤ).totalDegree) ∧
    (∀ N : ℤ, ((X (0 : Fin 2) * X 1 - C N) ^ 2 : MvPolynomial (Fin 2) ℤ).totalDegree = 4 ∧
      2 < ((X (0 : Fin 2) * X 1 - C N) ^ 2 : MvPolynomial (Fin 2) ℤ).totalDegree) ∧
    (hyperbolaForm 1 1 = 1 ∧ 0 < hyperbolaForm 1 1 ∧
      hyperbolaForm 1 (-1) = -1 ∧ hyperbolaForm 1 (-1) < 0) :=
  ⟨divisor_fourier_cubic_deg,
   divisor_gaussian_quartic_deg,
   ⟨hyperbola_form_indefinite.1, hyperbola_form_indefinite.2.1,
    hyperbola_form_indefinite.2.2.1, hyperbola_form_indefinite.2.2.2.1⟩⟩

end ECDlogPalomar.FactoringBarriers.Main
end
