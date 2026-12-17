module

public import ECDlogPalomar.LHalf2.FourFactorNet
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Genus-2 Real Multiplication Four-Factor Root-Free Cancellation & Inert Norm Divisibility

Formalizes the algebraic root-cancellation and inert-prime torsion identities for genus-2
Jacobians with Real Multiplication (`η† = η`):
- **Theorem G3a (`rm_cross_exponent_cancel_int`)**: Exact integer identity
  `a^(1) ⬝ᵥ b^(2) + a^(2) ⬝ᵥ b^(1) = 0` for Kiltz's integral lifts `e1Vec, e2Vec, d1Vec, d2Vec`.
- **Theorem G3b (`genus2_rm_fourFactor_rootFree`)**: Full 9-root cancellation in `Rˣ` when
  `δ_{P₁Q₂} = δ_{P₂Q₁}` (Rosati self-adjointness `η† = η`), eliminating all unknown `ℓ`-th roots.
- **Theorem G3c (`inert_prime_divides_norm_sq`)**: For `D` non-square modulo an odd prime `ℓ`,
  `ℓ ∣ (u^2 - D v^2) → ℓ^2 ∣ (u^2 - D v^2)`, forcing rank-2 `ℓ`-torsion divisibility.
-/

namespace Genus2HCDLP

open LHalf2.FourFactorNet
open scoped BigOperators

section CrossExponentCancellation

private lemma dotProduct_fin4 (u v : Fin 4 → ℤ) :
    dotProduct u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp [dotProduct, Fin.sum_univ_four]

/-- Exact formula for `a^(1) ⬝ᵥ a^(2)` on Kiltz's integral lifts. -/
theorem dotProduct_aVec_aVec_cross (a₀ b₀ j₁ k₁ j₂ k₂ : ℤ) :
    dotProduct (aVec a₀ b₀ j₁ k₁) (aVec a₀ b₀ j₂ k₂) =
      (j₁ * j₂ + k₁ * k₂) * (a₀ ^ 2 + b₀ ^ 2 + 1) := by
  rw [dotProduct_fin4]; simp [aVec, e1Vec, e2Vec]; ring

/-- Exact formula for `b^(1) ⬝ᵥ b^(2)` on Kiltz's integral lifts. -/
theorem dotProduct_bVec_bVec_cross (a₀ b₀ inv2 j₁ k₁ j₂ k₂ : ℤ) :
    dotProduct (bVec a₀ b₀ inv2 j₁ k₁) (bVec a₀ b₀ inv2 j₂ k₂) =
      (j₁ * j₂ + k₁ * k₂) * inv2 ^ 2 * (a₀ ^ 2 + b₀ ^ 2 + 1) := by
  rw [dotProduct_fin4]; simp [bVec, d1Vec, d2Vec]; ring

/-- Exact formula for `a^(1) ⬝ᵥ b^(2)` on Kiltz's integral lifts. -/
theorem dotProduct_aVec_bVec_cross (a₀ b₀ inv2 j₁ k₁ j₂ k₂ : ℤ) :
    dotProduct (aVec a₀ b₀ j₁ k₁) (bVec a₀ b₀ inv2 j₂ k₂) =
      (k₁ * j₂ - j₁ * k₂) * inv2 * (1 - a₀ ^ 2 - b₀ ^ 2) := by
  rw [dotProduct_fin4]; simp [aVec, bVec, e1Vec, e2Vec, d1Vec, d2Vec]; ring

/-- **Theorem G3a (`rm_cross_exponent_cancel_int`)**:
    Exact integer cancellation `a^(1) ⬝ᵥ b^(2) + a^(2) ⬝ᵥ b^(1) = 0` for Kiltz's integral lifts
    `e1Vec, e2Vec, d1Vec, d2Vec`. -/
theorem rm_cross_exponent_cancel_int (a₀ b₀ inv2 j₁ k₁ j₂ k₂ : ℤ) :
    dotProduct (aVec a₀ b₀ j₁ k₁) (bVec a₀ b₀ inv2 j₂ k₂) +
    dotProduct (aVec a₀ b₀ j₂ k₂) (bVec a₀ b₀ inv2 j₁ k₁) = 0 := by
  rw [dotProduct_aVec_bVec_cross, dotProduct_aVec_bVec_cross]; ring

/-- Divisibility of all 8 non-cancelling quadratic dot products by `ℓ` when `a₀² + b₀² ≡ -1 [ZMOD ℓ]`. -/
theorem rm_all_dotProducts_dvd {ℓ : ℕ} {a₀ b₀ inv2 j₁ k₁ j₂ k₂ : ℤ}
    (hab : a₀ ^ 2 + b₀ ^ 2 ≡ -1 [ZMOD (ℓ : ℤ)]) :
    let a1 := aVec a₀ b₀ j₁ k₁
    let a2 := aVec a₀ b₀ j₂ k₂
    let b1 := bVec a₀ b₀ inv2 j₁ k₁
    let b2 := bVec a₀ b₀ inv2 j₂ k₂
    ((ℓ : ℤ) ∣ dotProduct a1 a1) ∧ ((ℓ : ℤ) ∣ dotProduct a2 a2) ∧
    ((ℓ : ℤ) ∣ dotProduct b1 b1) ∧ ((ℓ : ℤ) ∣ dotProduct b2 b2) ∧
    ((ℓ : ℤ) ∣ dotProduct a1 a2) ∧ ((ℓ : ℤ) ∣ dotProduct b1 b2) ∧
    ((ℓ : ℤ) ∣ dotProduct a1 b1) ∧ ((ℓ : ℤ) ∣ dotProduct a2 b2) ∧
    (dotProduct a1 b2 + dotProduct a2 b1 = 0) := by
  have h0 : (ℓ : ℤ) ∣ a₀ ^ 2 + b₀ ^ 2 + 1 := by
    have h := hab.symm.dvd
    rwa [show a₀ ^ 2 + b₀ ^ 2 + 1 = a₀ ^ 2 + b₀ ^ 2 - (-1) by ring]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rm_cross_exponent_cancel_int a₀ b₀ inv2 j₁ k₁ j₂ k₂⟩
  · rw [dotProduct_aVec_aVec_eq]; exact dvd_mul_of_dvd_right h0 _
  · rw [dotProduct_aVec_aVec_eq]; exact dvd_mul_of_dvd_right h0 _
  · rw [dotProduct_bVec_bVec_eq]; exact dvd_mul_of_dvd_right h0 _
  · rw [dotProduct_bVec_bVec_eq]; exact dvd_mul_of_dvd_right h0 _
  · rw [dotProduct_aVec_aVec_cross]; exact dvd_mul_of_dvd_right h0 _
  · rw [dotProduct_bVec_bVec_cross]; exact dvd_mul_of_dvd_right h0 _
  · rw [dotProduct_aVec_bVec_eq]; exact dvd_zero _
  · rw [dotProduct_aVec_bVec_eq]; exact dvd_zero _

end CrossExponentCancellation

section NineRootCancellation

private lemma prod_fin4_zpow {G : Type*} [CommGroup G] (g : G) (f : Fin 4 → ℤ) :
    (∏ i : Fin 4, g ^ f i) = g ^ (∑ i : Fin 4, f i) := by
  simp [Fin.prod_univ_four, Fin.sum_univ_four, zpow_add]

private lemma zpow_eq_pow_ediv {G : Type*} [CommGroup G] {ℓ : ℕ} {g Γ : G} {z : ℤ}
    (hΓ : Γ = g ^ ℓ) (hdvd : (ℓ : ℤ) ∣ z) : g ^ z = Γ ^ (z / (ℓ : ℤ)) := by
  rw [hΓ, ← zpow_natCast g ℓ, ← zpow_mul, Int.mul_ediv_cancel' hdvd]

/-- **Theorem G3b (`genus2_rm_fourFactor_rootFree`)**:
    Full 9-root cancellation in `Rˣ` for the 4-factor genus-2 RM theta net.
    When `δP₁Q₂ = δP₂Q₁` (Rosati self-adjointness `η† = η`) and `a1 ⬝ᵥ b2 + a2 ⬝ᵥ b1 = 0`,
    all 9 unknown `ℓ`-th roots (`γP₁, γP₂, γQ₁, γQ₂, δP₁P₂, δQ₁Q₂, δP₁Q₁, δP₂Q₂, δP₁Q₂`)
    cancel identically in `Rˣ`, leaving only integer powers of the known `ℓ`-th powers `Γ, Δ`. -/
theorem genus2_rm_fourFactor_rootFree {R : Type*} [CommRing R] {ℓ : ℕ}
    (a1 a2 b1 b2 : Fin 4 → ℤ)
    (ha1 : (ℓ : ℤ) ∣ dotProduct a1 a1) (ha2 : (ℓ : ℤ) ∣ dotProduct a2 a2)
    (hb1 : (ℓ : ℤ) ∣ dotProduct b1 b1) (hb2 : (ℓ : ℤ) ∣ dotProduct b2 b2)
    (ha12 : (ℓ : ℤ) ∣ dotProduct a1 a2) (hb12 : (ℓ : ℤ) ∣ dotProduct b1 b2)
    (h11 : (ℓ : ℤ) ∣ dotProduct a1 b1) (h22 : (ℓ : ℤ) ∣ dotProduct a2 b2)
    (hcross : dotProduct a1 b2 + dotProduct a2 b1 = 0)
    (γP₁ γP₂ γQ₁ γQ₂ δP₁P₂ δQ₁Q₂ δP₁Q₁ δP₂Q₂ δP₁Q₂ δP₂Q₁ : Rˣ)
    (ΓP₁ ΓP₂ ΓQ₁ ΓQ₂ ΔP₁P₂ ΔQ₁Q₂ ΔP₁Q₁ ΔP₂Q₂ : Rˣ)
    (hP₁ : ΓP₁ = γP₁ ^ ℓ) (hP₂ : ΓP₂ = γP₂ ^ ℓ)
    (hQ₁ : ΓQ₁ = γQ₁ ^ ℓ) (hQ₂ : ΓQ₂ = γQ₂ ^ ℓ)
    (hP₁P₂ : ΔP₁P₂ = δP₁P₂ ^ ℓ) (hQ₁Q₂ : ΔQ₁Q₂ = δQ₁Q₂ ^ ℓ)
    (hP₁Q₁ : ΔP₁Q₁ = δP₁Q₁ ^ ℓ) (hP₂Q₂ : ΔP₂Q₂ = δP₂Q₂ ^ ℓ)
    (hrosati : δP₁Q₂ = δP₂Q₁) :
    (∏ i : Fin 4,
      (γP₁ ^ (a1 i) ^ 2 * γP₂ ^ (a2 i) ^ 2 * γQ₁ ^ (b1 i) ^ 2 * γQ₂ ^ (b2 i) ^ 2 *
       δP₁P₂ ^ (a1 i * a2 i) * δQ₁Q₂ ^ (b1 i * b2 i) *
       δP₁Q₁ ^ (a1 i * b1 i) * δP₂Q₂ ^ (a2 i * b2 i) *
       δP₁Q₂ ^ (a1 i * b2 i) * δP₂Q₁ ^ (a2 i * b1 i))) =
      ΓP₁ ^ (dotProduct a1 a1 / (ℓ : ℤ)) * ΓP₂ ^ (dotProduct a2 a2 / (ℓ : ℤ)) *
      ΓQ₁ ^ (dotProduct b1 b1 / (ℓ : ℤ)) * ΓQ₂ ^ (dotProduct b2 b2 / (ℓ : ℤ)) *
      ΔP₁P₂ ^ (dotProduct a1 a2 / (ℓ : ℤ)) * ΔQ₁Q₂ ^ (dotProduct b1 b2 / (ℓ : ℤ)) *
      ΔP₁Q₁ ^ (dotProduct a1 b1 / (ℓ : ℤ)) * ΔP₂Q₂ ^ (dotProduct a2 b2 / (ℓ : ℤ)) := by
  simp only [Finset.prod_mul_distrib, prod_fin4_zpow]
  have hsa1 : (∑ i : Fin 4, (a1 i) ^ 2) = dotProduct a1 a1 := by simp [dotProduct, sq]
  have hsa2 : (∑ i : Fin 4, (a2 i) ^ 2) = dotProduct a2 a2 := by simp [dotProduct, sq]
  have hsb1 : (∑ i : Fin 4, (b1 i) ^ 2) = dotProduct b1 b1 := by simp [dotProduct, sq]
  have hsb2 : (∑ i : Fin 4, (b2 i) ^ 2) = dotProduct b2 b2 := by simp [dotProduct, sq]
  have hc : δP₁Q₂ ^ (∑ i : Fin 4, a1 i * b2 i) * δP₂Q₁ ^ (∑ i : Fin 4, a2 i * b1 i) = 1 := by
    rw [← hrosati, ← zpow_add]
    change δP₁Q₂ ^ (dotProduct a1 b2 + dotProduct a2 b1) = 1
    rw [hcross, zpow_zero]
  rw [mul_assoc _ (δP₁Q₂ ^ _) (δP₂Q₁ ^ _), hc, mul_one]
  rw [hsa1, hsa2, hsb1, hsb2]
  change γP₁ ^ dotProduct a1 a1 * γP₂ ^ dotProduct a2 a2 *
      γQ₁ ^ dotProduct b1 b1 * γQ₂ ^ dotProduct b2 b2 *
      δP₁P₂ ^ dotProduct a1 a2 * δQ₁Q₂ ^ dotProduct b1 b2 *
      δP₁Q₁ ^ dotProduct a1 b1 * δP₂Q₂ ^ dotProduct a2 b2 = _
  rw [zpow_eq_pow_ediv hP₁ ha1, zpow_eq_pow_ediv hP₂ ha2,
      zpow_eq_pow_ediv hQ₁ hb1, zpow_eq_pow_ediv hQ₂ hb2,
      zpow_eq_pow_ediv hP₁P₂ ha12, zpow_eq_pow_ediv hQ₁Q₂ hb12,
      zpow_eq_pow_ediv hP₁Q₁ h11, zpow_eq_pow_ediv hP₂Q₂ h22]

/-- Explicit instantiation of Theorem G3b on Kiltz's integral lifts `aVec, bVec`. -/
theorem genus2_rm_fourFactor_rootFree_explicit {R : Type*} [CommRing R] {ℓ : ℕ}
    {a₀ b₀ inv2 j₁ k₁ j₂ k₂ : ℤ} (hab : a₀ ^ 2 + b₀ ^ 2 ≡ -1 [ZMOD (ℓ : ℤ)])
    (γP₁ γP₂ γQ₁ γQ₂ δP₁P₂ δQ₁Q₂ δP₁Q₁ δP₂Q₂ δP₁Q₂ δP₂Q₁ : Rˣ)
    (ΓP₁ ΓP₂ ΓQ₁ ΓQ₂ ΔP₁P₂ ΔQ₁Q₂ ΔP₁Q₁ ΔP₂Q₂ : Rˣ)
    (hP₁ : ΓP₁ = γP₁ ^ ℓ) (hP₂ : ΓP₂ = γP₂ ^ ℓ)
    (hQ₁ : ΓQ₁ = γQ₁ ^ ℓ) (hQ₂ : ΓQ₂ = γQ₂ ^ ℓ)
    (hP₁P₂ : ΔP₁P₂ = δP₁P₂ ^ ℓ) (hQ₁Q₂ : ΔQ₁Q₂ = δQ₁Q₂ ^ ℓ)
    (hP₁Q₁ : ΔP₁Q₁ = δP₁Q₁ ^ ℓ) (hP₂Q₂ : ΔP₂Q₂ = δP₂Q₂ ^ ℓ)
    (hrosati : δP₁Q₂ = δP₂Q₁) :
    let a1 := aVec a₀ b₀ j₁ k₁
    let a2 := aVec a₀ b₀ j₂ k₂
    let b1 := bVec a₀ b₀ inv2 j₁ k₁
    let b2 := bVec a₀ b₀ inv2 j₂ k₂
    (∏ i : Fin 4,
      (γP₁ ^ (a1 i) ^ 2 * γP₂ ^ (a2 i) ^ 2 * γQ₁ ^ (b1 i) ^ 2 * γQ₂ ^ (b2 i) ^ 2 *
       δP₁P₂ ^ (a1 i * a2 i) * δQ₁Q₂ ^ (b1 i * b2 i) *
       δP₁Q₁ ^ (a1 i * b1 i) * δP₂Q₂ ^ (a2 i * b2 i) *
       δP₁Q₂ ^ (a1 i * b2 i) * δP₂Q₁ ^ (a2 i * b1 i))) =
      ΓP₁ ^ (dotProduct a1 a1 / (ℓ : ℤ)) * ΓP₂ ^ (dotProduct a2 a2 / (ℓ : ℤ)) *
      ΓQ₁ ^ (dotProduct b1 b1 / (ℓ : ℤ)) * ΓQ₂ ^ (dotProduct b2 b2 / (ℓ : ℤ)) *
      ΔP₁P₂ ^ (dotProduct a1 a2 / (ℓ : ℤ)) * ΔQ₁Q₂ ^ (dotProduct b1 b2 / (ℓ : ℤ)) *
      ΔP₁Q₁ ^ (dotProduct a1 b1 / (ℓ : ℤ)) * ΔP₂Q₂ ^ (dotProduct a2 b2 / (ℓ : ℤ)) := by
  obtain ⟨ha1, ha2, hb1, hb2, ha12, hb12, h11, h22, hcross⟩ :=
    rm_all_dotProducts_dvd (ℓ := ℓ) (inv2 := inv2) (j₁ := j₁) (k₁ := k₁) (j₂ := j₂) (k₂ := k₂) hab
  exact genus2_rm_fourFactor_rootFree _ _ _ _ ha1 ha2 hb1 hb2 ha12 hb12 h11 h22 hcross
    γP₁ γP₂ γQ₁ γQ₂ δP₁P₂ δQ₁Q₂ δP₁Q₁ δP₂Q₂ δP₁Q₂ δP₂Q₁
    ΓP₁ ΓP₂ ΓQ₁ ΓQ₂ ΔP₁P₂ ΔQ₁Q₂ ΔP₁Q₁ ΔP₂Q₂
    hP₁ hP₂ hQ₁ hQ₂ hP₁P₂ hQ₁Q₂ hP₁Q₁ hP₂Q₂ hrosati

end NineRootCancellation

section InertNormDivisibility

/-- If `D` is a non-square modulo a prime `ℓ`, then `ℓ ∣ (u^2 - D v^2)` forces `ℓ ∣ u ∧ ℓ ∣ v`. -/
theorem inert_prime_divides_coords {ℓ : ℕ} [Fact ℓ.Prime] {D u v : ℤ}
    (hns : ∀ x : ZMod ℓ, x ^ 2 ≠ (D : ZMod ℓ))
    (hdvd : (ℓ : ℤ) ∣ u ^ 2 - D * v ^ 2) :
    (ℓ : ℤ) ∣ u ∧ (ℓ : ℤ) ∣ v := by
  have hz : ((u ^ 2 - D * v ^ 2 : ℤ) : ZMod ℓ) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  have heq : (u : ZMod ℓ) ^ 2 = (D : ZMod ℓ) * (v : ZMod ℓ) ^ 2 := by
    push_cast at hz; exact sub_eq_zero.mp hz
  have hv0 : (v : ZMod ℓ) = 0 := by
    by_contra hv
    apply hns ((u : ZMod ℓ) * (v : ZMod ℓ)⁻¹)
    rw [mul_pow, heq, mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, mul_one]
  have hu0 : (u : ZMod ℓ) = 0 := by
    rw [hv0, zero_pow (by decide), mul_zero] at heq
    exact sq_eq_zero_iff.mp heq
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu0,
         (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hv0⟩

/-- **Theorem G3c (`inert_prime_divides_norm_sq`)**:
    For any odd prime `ℓ` and `D` non-square modulo `ℓ`, divisibility of the quadratic norm
    `u^2 - D v^2` by `ℓ` automatically upgrades to divisibility by `ℓ^2`
    (inert primes force `ℓ^2 ∣ #J(C)(𝔽_q)` on RM genus-2 Jacobians). -/
theorem inert_prime_divides_norm_sq {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {D u v : ℤ}
    (hns : ∀ x : ZMod ℓ, x ^ 2 ≠ (D : ZMod ℓ))
    (hdvd : (ℓ : ℤ) ∣ u ^ 2 - D * v ^ 2) :
    ((ℓ : ℤ) ^ 2) ∣ u ^ 2 - D * v ^ 2 := by
  have _ := hodd
  obtain ⟨⟨u', rfl⟩, ⟨v', rfl⟩⟩ := inert_prime_divides_coords hns hdvd
  exact ⟨u' ^ 2 - D * v' ^ 2, by ring⟩

end InertNormDivisibility

end Genus2HCDLP

end
