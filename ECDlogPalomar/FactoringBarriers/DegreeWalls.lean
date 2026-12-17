module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Barrier 3: Algebraic Degree Walls & Indefinite Hyperbola Quadratic Form

Establishes three structural degree/signature barriers preventing the divisor equation
`i * k = N` from being embedded directly into a positive-definite degree-2 quadratic-exponent
summation engine:

1. **`divisor_fourier_cubic_deg` (Theorem F3a):** The Fourier-orthogonality phase polynomial
   `t * i * k` (`X 0 * X 1 * X 2` in `MvPolynomial (Fin 3) ℤ`) has `totalDegree = 3 > 2`.
2. **`divisor_gaussian_quartic_deg` (Theorem F3b):** For every `N : ℤ`, the Gaussian penalty
   polynomial `(i * k - N)^2` (`(X 0 * X 1 - C N) ^ 2` in `MvPolynomial (Fin 2) ℤ`) has
   `totalDegree = 4 > 2`.
3. **`hyperbola_form_indefinite` (Theorem F3c):** The degree-2 hyperbola quadratic form
   `Q(i, k) = i * k` is indefinite (`Q 1 1 = 1 > 0` and `Q 1 (-1) = -1 < 0`), placing it
   outside the positive-definite theta-uniformization regime and directly triggering
   indefinite-form aliasing.
-/

namespace ECDlogPalomar.FactoringBarriers

open MvPolynomial

/-- **Theorem F3a (Fourier Divisor Phase is Cubic, Degree `3 > 2`):**
In `MvPolynomial (Fin 3) ℤ`, the multiplicative Fourier phase `t * i * k`
(`X 0 * X 1 * X 2`) has exact total degree `3` (strictly exceeding `2`). -/
theorem divisor_fourier_cubic_deg :
    (X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) ℤ).totalDegree = 3 ∧
      2 < (X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) ℤ).totalDegree := by
  let s : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  have hmon : (X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) = monomial s 1 := by
    simp only [X, monomial_mul_monomial, mul_one, s]
  have hsum : s.sum (fun _ e => e) = 3 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
    simp [s]
  have hdeg : (X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) ℤ).totalDegree = 3 := by
    rw [hmon, totalDegree_monomial _ (one_ne_zero : (1 : ℤ) ≠ 0), hsum]
  exact ⟨hdeg, by omega⟩

/-- **Theorem F3b (Gaussian Divisor Penalty is Quartic, Degree `4 > 2`):**
In `MvPolynomial (Fin 2) ℤ`, for every integer `N : ℤ`, the Gaussian penalty polynomial
`(X 0 * X 1 - C N) ^ 2` has exact total degree `4` (strictly exceeding `2`). -/
theorem divisor_gaussian_quartic_deg (N : ℤ) :
    ((X (0 : Fin 2) * X 1 - C N) ^ 2 : MvPolynomial (Fin 2) ℤ).totalDegree = 4 ∧
      2 < ((X (0 : Fin 2) * X 1 - C N) ^ 2 : MvPolynomial (Fin 2) ℤ).totalDegree := by
  let p : MvPolynomial (Fin 2) ℤ := (X 0 * X 1 - C N) ^ 2
  have hle_inner : (X (0 : Fin 2) * X 1 - C N : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 2 := by
    have hrew : (X (0 : Fin 2) * X 1 - C N : MvPolynomial (Fin 2) ℤ) = X 0 * X 1 + C (-N) := by
      rw [map_neg, sub_eq_add_neg]
    rw [hrew]
    calc
      (X (0 : Fin 2) * X 1 + C (-N) : MvPolynomial (Fin 2) ℤ).totalDegree
          ≤ max (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℤ).totalDegree
              (C (-N) : MvPolynomial (Fin 2) ℤ).totalDegree := totalDegree_add _ _
      _ ≤ max ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).totalDegree +
              (X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).totalDegree) 0 := by
        rw [totalDegree_C]
        exact max_le_max_right 0 (totalDegree_mul _ _)
      _ = 2 := by simp [totalDegree_X]
  have hle : p.totalDegree ≤ 4 := by
    calc
      p.totalDegree ≤ 2 * (X (0 : Fin 2) * X 1 - C N : MvPolynomial (Fin 2) ℤ).totalDegree :=
        totalDegree_pow _ 2
      _ ≤ 2 * 2 := Nat.mul_le_mul_left 2 hle_inner
      _ = 4 := rfl
  let s₂ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2
  let s₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hp_expand :
      p = monomial s₂ 1 + monomial s₁ (-2 * N) + monomial 0 (N ^ 2) := by
    have hmul1 : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℤ) = monomial s₁ 1 := by
      simp only [X, monomial_mul_monomial, mul_one, s₁]
    have hs : s₁ + s₁ = s₂ := by
      ext i
      fin_cases i <;> simp [s₁, s₂]
    have hmul2 :
        (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℤ) ^ 2 = monomial s₂ 1 := by
      rw [sq, hmul1, monomial_mul_monomial, mul_one, hs]
    have hmid :
        C (2 * N) * (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℤ) = monomial s₁ (2 * N) := by
      rw [hmul1, C_mul_monomial, mul_one]
    have hneg :
        -(monomial s₁ (2 * N) : MvPolynomial (Fin 2) ℤ) = monomial s₁ (-2 * N) := by
      rw [← map_neg]
      congr 1
      ring
    have hconst : (C N : MvPolynomial (Fin 2) ℤ) ^ 2 = monomial 0 (N ^ 2) := by
      rw [← map_pow, C_apply]
    have hsub : p = (X 0 * X 1) ^ 2 + -(C (2 * N) * (X 0 * X 1)) + (C N) ^ 2 := by
      simp only [p, map_mul, map_ofNat]
      ring
    rw [hsub, hmul2, hmid, hneg, hconst]
  have hs₂_ne_s₁ : s₁ ≠ s₂ := by
    intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp [s₁, s₂] at h0
  have hs₂_ne_0 : (0 : Fin 2 →₀ ℕ) ≠ s₂ := by
    intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp [s₂] at h0
  have hcoeff : p.coeff s₂ = 1 := by
    have hadd : ∀ q r : MvPolynomial (Fin 2) ℤ, (q + r).coeff s₂ = q.coeff s₂ + r.coeff s₂ :=
      fun q r => map_add (coeffAddMonoidHom s₂) q r
    rw [hp_expand, hadd, hadd, coeff_monomial, coeff_monomial, coeff_monomial]
    simp [hs₂_ne_s₁.symm, hs₂_ne_0.symm]
  have hmem : s₂ ∈ p.support := by
    rw [mem_support_iff, hcoeff]
    exact one_ne_zero
  have hsum₂ : s₂.sum (fun _ e => e) = 4 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    simp [s₂]
  have hge : 4 ≤ p.totalDegree := hsum₂ ▸ le_totalDegree hmem
  have hdeg : ((X (0 : Fin 2) * X 1 - C N) ^ 2 : MvPolynomial (Fin 2) ℤ).totalDegree = 4 :=
    le_antisymm hle hge
  exact ⟨hdeg, by omega⟩

/-- The divisor hyperbola quadratic form `Q(i, k) = i * k`. -/
def hyperbolaForm (i k : ℤ) : ℤ := i * k

/-- **Theorem F3c (Indefiniteness of the Hyperbola Quadratic Form `Q(i, k) = i * k`):**
The quadratic form `Q(i, k) = i * k` takes strictly positive and strictly negative values
(`Q 1 1 = 1 > 0`, `Q 1 (-1) = -1 < 0`), vanishes along an infinite isotropic cone
(`Q t 0 = Q 0 t = 0`), and is unbounded both above and below. -/
theorem hyperbola_form_indefinite :
    hyperbolaForm 1 1 = 1 ∧
      0 < hyperbolaForm 1 1 ∧
      hyperbolaForm 1 (-1) = -1 ∧
      hyperbolaForm 1 (-1) < 0 ∧
      (∀ t : ℤ, hyperbolaForm t 0 = 0 ∧ hyperbolaForm 0 t = 0) ∧
      (∀ B : ℤ, (∃ i k : ℤ, B < hyperbolaForm i k) ∧ (∃ i k : ℤ, hyperbolaForm i k < -B)) := by
  refine ⟨by norm_num [hyperbolaForm], by norm_num [hyperbolaForm],
    by norm_num [hyperbolaForm], by norm_num [hyperbolaForm],
    fun t => ⟨by simp [hyperbolaForm], by simp [hyperbolaForm]⟩,
    fun B => ⟨⟨1, B + 1, by dsimp [hyperbolaForm]; omega⟩,
      ⟨1, -(B + 1), by dsimp [hyperbolaForm]; omega⟩⟩⟩

end ECDlogPalomar.FactoringBarriers
end
