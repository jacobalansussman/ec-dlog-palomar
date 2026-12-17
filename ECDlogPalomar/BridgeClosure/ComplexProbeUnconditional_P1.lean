module

public import ECDlogPalomar.LHalf2.HyperplaneRecovery_P2
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# Multivariate Invariant Polynomial `invPolyFMv` & Coefficient Bound `(1 + 4ℓ)^4`

Defines the multivariate invariant polynomial `F(Y, Z) = ∏_i (Y - (m_i · Z)^2)` in
`R[Z_0, Z_1, Z_2, Z_3][Y]` and proves that whenever `M * Mᵀ = ℓ • 1`, every integer
monomial coefficient of `invPolyFMv M` has absolute value `≤ (1 + 4ℓ)^4`.
-/

noncomputable section
namespace BridgeClosure
open LHalf2
open scoped Matrix

/-- Multivariate invariant polynomial `F(Y, Z) = ∏_i (Y - (m_i · Z)^2) ∈ R[Z_0..Z_3][Y]`. -/
def invPolyFMv {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) ℤ) :
    Polynomial (MvPolynomial (Fin 4) R) :=
  ∏ i : Fin 4,
    (Polynomial.X - Polynomial.C ((∑ j : Fin 4, MvPolynomial.C (M i j : R) * MvPolynomial.X j) ^ 2))

private def mvL1 (q : MvPolynomial (Fin 4) ℤ) : ℤ := ∑ α ∈ q.support, |q.coeff α|

private lemma mvL1_nonneg (q : MvPolynomial (Fin 4) ℤ) : 0 ≤ mvL1 q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma coeff_abs_le_mvL1 (q : MvPolynomial (Fin 4) ℤ) (α : Fin 4 →₀ ℕ) :
    |q.coeff α| ≤ mvL1 q := by
  by_cases h : α ∈ q.support
  · exact Finset.single_le_sum (f := fun β => |q.coeff β|) (fun _ _ => abs_nonneg _) h
  · rw [MvPolynomial.notMem_support_iff.mp h, abs_zero]; exact mvL1_nonneg q

private lemma mvL1_add_le (p q : MvPolynomial (Fin 4) ℤ) : mvL1 (p + q) ≤ mvL1 p + mvL1 q := by
  classical
  calc mvL1 (p + q)
      ≤ ∑ α ∈ p.support ∪ q.support, |(p + q).coeff α| :=
        Finset.sum_le_sum_of_subset_of_nonneg MvPolynomial.support_add fun _ _ _ => abs_nonneg _
    _ ≤ ∑ α ∈ p.support ∪ q.support, (|p.coeff α| + |q.coeff α|) :=
        Finset.sum_le_sum fun α _ => by
          rw [show (p + q).coeff α = p.coeff α + q.coeff α from by simp]; exact abs_add_le _ _
    _ = (∑ α ∈ p.support ∪ q.support, |p.coeff α|) + (∑ α ∈ p.support ∪ q.support, |q.coeff α|) :=
        Finset.sum_add_distrib
    _ = mvL1 p + mvL1 q := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun α _ hα => by
            rw [MvPolynomial.notMem_support_iff.mp hα, abs_zero]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun α _ hα => by
            rw [MvPolynomial.notMem_support_iff.mp hα, abs_zero]).symm

private lemma mvL1_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 4) ℤ) :
    mvL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvL1]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mvL1_add_le _ _).trans (add_le_add le_rfl ih)

private lemma mvL1_monomial (α : Fin 4 →₀ ℕ) (c : ℤ) : mvL1 (MvPolynomial.monomial α c) = |c| := by
  by_cases hc : c = 0
  · subst hc; simp [mvL1]
  · simp [mvL1, MvPolynomial.support_monomial, hc]

private lemma mvL1_mul_le (p q : MvPolynomial (Fin 4) ℤ) : mvL1 (p * q) ≤ mvL1 p * mvL1 q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  calc mvL1 (∑ α ∈ p.support, MvPolynomial.monomial α (p.coeff α) * ∑ β ∈ q.support, MvPolynomial.monomial β (q.coeff β))
      ≤ ∑ α ∈ p.support, mvL1 (MvPolynomial.monomial α (p.coeff α) * ∑ β ∈ q.support, MvPolynomial.monomial β (q.coeff β)) :=
        mvL1_sum_le _ _
    _ ≤ ∑ α ∈ p.support, ∑ β ∈ q.support, |p.coeff α| * |q.coeff β| := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [Finset.mul_sum]
        refine (mvL1_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
        rw [MvPolynomial.monomial_mul_monomial, mvL1_monomial, abs_mul]
    _ = mvL1 p * mvL1 q := by simp only [mvL1, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm

private def polyMvL1 (P : Polynomial (MvPolynomial (Fin 4) ℤ)) : ℤ := ∑ k ∈ P.support, mvL1 (P.coeff k)

private lemma polyMvL1_add_le (P Q : Polynomial (MvPolynomial (Fin 4) ℤ)) :
    polyMvL1 (P + Q) ≤ polyMvL1 P + polyMvL1 Q := by
  classical
  calc polyMvL1 (P + Q)
      ≤ ∑ k ∈ P.support ∪ Q.support, mvL1 ((P + Q).coeff k) :=
        Finset.sum_le_sum_of_subset_of_nonneg Polynomial.support_add fun _ _ _ => mvL1_nonneg _
    _ ≤ ∑ k ∈ P.support ∪ Q.support, (mvL1 (P.coeff k) + mvL1 (Q.coeff k)) :=
        Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact mvL1_add_le _ _
    _ = polyMvL1 P + polyMvL1 Q := by
        rw [Finset.sum_add_distrib]; congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun k _ hk => by
            simp [Polynomial.notMem_support_iff.mp hk, mvL1]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun k _ hk => by
            simp [Polynomial.notMem_support_iff.mp hk, mvL1]).symm

private lemma polyMvL1_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial (MvPolynomial (Fin 4) ℤ)) :
    polyMvL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyMvL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyMvL1]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyMvL1_add_le _ _).trans (add_le_add le_rfl ih)

private lemma polyMvL1_monomial (k : ℕ) (q : MvPolynomial (Fin 4) ℤ) :
    polyMvL1 (Polynomial.monomial k q) = mvL1 q := by
  by_cases hq : q = 0
  · subst hq; simp [polyMvL1, mvL1]
  · simp [polyMvL1, Polynomial.support_monomial, hq]

private lemma polyMvL1_mul_le (P Q : Polynomial (MvPolynomial (Fin 4) ℤ)) :
    polyMvL1 (P * Q) ≤ polyMvL1 P * polyMvL1 Q := by
  conv_lhs => rw [P.as_sum_support, Q.as_sum_support, Finset.sum_mul]
  calc polyMvL1 (∑ a ∈ P.support, Polynomial.monomial a (P.coeff a) * ∑ b ∈ Q.support, Polynomial.monomial b (Q.coeff b))
      ≤ ∑ a ∈ P.support, polyMvL1 (Polynomial.monomial a (P.coeff a) * ∑ b ∈ Q.support, Polynomial.monomial b (Q.coeff b)) :=
        polyMvL1_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, mvL1 (P.coeff a) * mvL1 (Q.coeff b) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        refine (polyMvL1_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [Polynomial.monomial_mul_monomial, polyMvL1_monomial]; exact mvL1_mul_le _ _
    _ = polyMvL1 P * polyMvL1 Q := by simp only [polyMvL1, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm

/-- Every integer coefficient of `invPolyFMv M` has absolute value `≤ (1 + 4ℓ)^4`. -/
theorem invPolyFMv_coeff_abs_le {ℓ : ℕ} {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMMt : M * Mᵀ = (ℓ : ℤ) • 1) (k : ℕ) (α : Fin 4 →₀ ℕ) :
    |((invPolyFMv (R := ℤ) M).coeff k).coeff α| ≤ (1 + 4 * (ℓ : ℤ)) ^ 4 := by
  let lin : Fin 4 → MvPolynomial (Fin 4) ℤ := fun i => ∑ j : Fin 4, MvPolynomial.C (M i j) * MvPolynomial.X j
  have hfac : ∀ i : Fin 4, polyMvL1 (Polynomial.X - Polynomial.C (lin i ^ 2)) ≤ 1 + 4 * (ℓ : ℤ) := fun i => by
    have hlin : mvL1 (lin i) ≤ ∑ j : Fin 4, |M i j| := by
      refine (mvL1_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [show MvPolynomial.C (M i j) * MvPolynomial.X j = MvPolynomial.monomial (Finsupp.single j 1) (M i j) by
        rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one], mvL1_monomial]
    have hsq : mvL1 (lin i ^ 2) ≤ 4 * (ℓ : ℤ) := by
      rw [sq]; refine (mvL1_mul_le _ _).trans ?_
      exact (mul_le_mul hlin hlin (mvL1_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans
        (by rw [← sq]; exact row_l1_sq_le hMMt i)
    have hneg : mvL1 (-(lin i ^ 2)) = mvL1 (lin i ^ 2) := by simp [mvL1, MvPolynomial.support_neg]
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    refine (polyMvL1_add_le _ _).trans ?_
    have hX : polyMvL1 (Polynomial.X : Polynomial (MvPolynomial (Fin 4) ℤ)) = 1 := by
      rw [show (Polynomial.X : Polynomial (MvPolynomial (Fin 4) ℤ)) = Polynomial.monomial 1 1 from
          Polynomial.monomial_one_one_eq_X.symm,
        polyMvL1_monomial, show (1 : MvPolynomial (Fin 4) ℤ) = MvPolynomial.monomial 0 1 by
          rw [MvPolynomial.monomial_zero', map_one], mvL1_monomial]
      norm_num
    have hC : polyMvL1 (Polynomial.C (-(lin i ^ 2))) = mvL1 (lin i ^ 2) := by
      rw [← Polynomial.monomial_zero_left, polyMvL1_monomial, hneg]
    rw [hX, hC]; linarith only [hsq]
  have hprod : polyMvL1 (invPolyFMv (R := ℤ) M) ≤ (1 + 4 * (ℓ : ℤ)) ^ 4 := by
    let f : Fin 4 → Polynomial (MvPolynomial (Fin 4) ℤ) := fun i => Polynomial.X - Polynomial.C (lin i ^ 2)
    have hnn : ∀ P : Polynomial (MvPolynomial (Fin 4) ℤ), 0 ≤ polyMvL1 P :=
      fun P => Finset.sum_nonneg fun _ _ => mvL1_nonneg _
    have h12 : polyMvL1 (f 0 * f 1) ≤ (1 + 4 * (ℓ : ℤ)) ^ 2 :=
      (polyMvL1_mul_le _ _).trans (by rw [sq]; exact mul_le_mul (hfac 0) (hfac 1) (hnn _) (by positivity))
    have h34 : polyMvL1 (f 2 * f 3) ≤ (1 + 4 * (ℓ : ℤ)) ^ 2 :=
      (polyMvL1_mul_le _ _).trans (by rw [sq]; exact mul_le_mul (hfac 2) (hfac 3) (hnn _) (by positivity))
    change polyMvL1 (∏ i : Fin 4, f i) ≤ _
    rw [Fin.prod_univ_four, mul_assoc (f 0 * f 1)]
    refine (polyMvL1_mul_le _ _).trans ?_
    have hmul := mul_le_mul h12 h34 (hnn _) (by positivity)
    linarith only [hmul, show ((1 + 4 * (ℓ : ℤ)) ^ 2) * ((1 + 4 * (ℓ : ℤ)) ^ 2) = (1 + 4 * (ℓ : ℤ)) ^ 4 by ring]
  refine (coeff_abs_le_mvL1 _ α).trans ?_
  by_cases hk : k ∈ (invPolyFMv (R := ℤ) M).support
  · exact (Finset.single_le_sum (f := fun m => mvL1 ((invPolyFMv (R := ℤ) M).coeff m))
      (fun _ _ => mvL1_nonneg _) hk).trans hprod
  · rw [Polynomial.notMem_support_iff.mp hk, show mvL1 0 = 0 by simp [mvL1]]; positivity

end BridgeClosure

end
