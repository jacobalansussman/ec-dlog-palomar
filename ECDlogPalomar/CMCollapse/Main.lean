module

public import ECDlogPalomar.CMCollapse.QuadOrder
public import ECDlogPalomar.CMCollapse.HeegnerUnits
public import ECDlogPalomar.CMCollapse.HermitianRecovery
public import ECDlogPalomar.CMCollapse.RateCollapse

@[expose] public section

/-!
# Unified Class-Number-1 (All 9 Heegner) & Small-`h(D)` CM 2D Single-Sum Collapse (`Main`)

Thin summary and re-export of all headline `CMCollapse` theorems: quadratic orders, all 9 Heegner
unit groups, 2D Hermitian recovery (`h(D) = 1` & higher `h(D) ≥ 1`), and `L_q[1/2, 2]` rate collapse.
-/

namespace CMCollapse

open QuadOrder HeegnerDisc

/-- Headline certification of all nine Heegner class-number-1 discriminants and their unit groups. -/
theorem all_nine_heegner_units_certified (h : HeegnerDisc) :
    disc h.tParam h.nParam = h.discVal ∧
    disc h.tParam h.nParam < 0 ∧
    h.unitFinset.card = h.unitOrder ∧
    (∀ ζ : h.Order, IsUnit ζ ↔ ζ ∈ h.unitFinset) :=
  ⟨heegner_disc_eq h, heegner_disc_neg h, heegner_unitFinset_card h,
    heegner_isUnit_iff_mem_unitFinset h⟩

/-- Unified headline theorem for class-number-1 (`c = 1`) 2D CM single-sum collapse at `L_q[1/2, 2]`. -/
theorem unified_cm_2d_collapse {t n : ℤ} {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    (hD : disc t n < 0) (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0)
    (hsplit : lam ≠ (t : ZMod ℓ) - lam)
    (u v : QuadOrder t n) (x : ZMod ℓ) (hx : x ≠ 0)
    (hnorm : u.norm + v.norm = (ℓ : ℤ))
    (h1 : evalLam lam hlam u + x * evalLam lam hlam v = 0)
    (h2 : -x * evalLam lam hlam (conj u) + evalLam lam hlam (conj v) = 0)
    {baseClock : ℕ → ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hbase : ECSolve.Specification.rate baseClock 2) :
    hermAdj (hermMat u v) * hermMat u v =
        (⟨(ℓ : ℤ), 0⟩ : QuadOrder t n) • (1 : Matrix (Fin 2) (Fin 2) (QuadOrder t n)) ∧
    (invA u v) ^ 2 + 4 * (invB u v).norm = (ℓ : ℤ) ^ 2 ∧
    2 * evalLam lam hlam (conj (invB u v)) ≠ 0 ∧
    x = -(invA u v : ZMod ℓ) * (2 * evalLam lam hlam (conj (invB u v)))⁻¹ ∧
    ECSolve.Specification.rate (cmClock baseClock (fun _ => C)) 2 := by
  have hnd := cm_nondegenerate_of_prime hodd hD lam hlam hsplit u v x hx hnorm h1 h2
  exact ⟨hermAdj_mul_hermMat hnorm, invPair_identity hnorm, hnd,
    cm_recover_x lam hlam u v x h1 h2 hnd,
    heegner_and_fixed_cm_single_sum_rate_two hC hbase⟩

/-- Unified headline theorem for higher class-number `h(D) ≥ 1` scale-`c` normalized collapse
with growing discriminant crossover `|D(q)| = exp(o(√(log q · log log q)))`. -/
theorem unified_higher_class_number_collapse {t n : ℤ} {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    (hD : disc t n < 0) (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0)
    (hsplit : lam ≠ (t : ZMod ℓ) - lam)
    (u v tB : QuadOrder t n) (x : ZMod ℓ) (hx : x ≠ 0) {c tA : ℤ}
    (hc : (c : ZMod ℓ) ≠ 0) (hL : u.norm + v.norm = c * (ℓ : ℤ))
    (h1 : evalLam lam hlam u + x * evalLam lam hlam v = 0)
    (h2 : -x * evalLam lam hlam (conj u) + evalLam lam hlam (conj v) = 0)
    (hA : invA u v = c * tA) (hB : invB u v = ⟨c, 0⟩ * tB)
    {baseClock : ℕ → ℕ} {D : ℕ → ℝ} {C α : ℝ} (hC : 1 ≤ C) (hα : 0 ≤ α)
    (hbase : ECSolve.Specification.rate baseClock 2)
    (hD_ge : ∀ᶠ q in Filter.atTop, 1 ≤ D q)
    (hD_sub : Filter.Tendsto (fun q => Real.log (D q) / cmLScale q) Filter.atTop (nhds 0)) :
    tA ^ 2 + 4 * tB.norm = (ℓ : ℤ) ^ 2 ∧
    2 * evalLam lam hlam (conj tB) ≠ 0 ∧
    x = -(tA : ZMod ℓ) * (2 * evalLam lam hlam (conj tB))⁻¹ ∧
    ECSolve.Specification.rate (cmClock baseClock (fun q => C * (D q) ^ α)) 2 := by
  have hc0 : c ≠ 0 := fun h => hc (by simp [h])
  have hnd := normalized_cm_nondegenerate_of_prime hodd hD lam hlam hsplit u v tB x hx
    hc hL h1 h2 hA hB
  exact ⟨normalized_disc_identity hc0 hL hA hB, hnd,
    normalized_cm_recover_x lam hlam u v tB x hc h1 h2 hA hB hnd,
    cm_disc_growth_crossover hC hα hbase hD_ge hD_sub⟩

end CMCollapse

end
