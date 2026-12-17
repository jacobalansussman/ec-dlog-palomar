module

public import ECDlogPalomar.BridgeClosure.OddThetaZeroLocus
public import ECDlogPalomar.BridgeClosure.ComplexProbeUnconditional
public import ECDlogPalomar.BridgeClosure.WeierstrassLift
public import ECDlogPalomar.BridgeClosure.PlaneFinder

@[expose] public section

/-!
# BridgeClosure Headline Exports

Re-exports the four unconditional closure modules for the complex and algebraic-lifting
layers of the fourfold odd-theta ECDLP bridge (zero `sorry`, zero custom axioms):

1. `BridgeClosure.oddTheta1_eq_zero_iff` (`OddThetaZeroLocus`): exact complex odd-theta
   zero locus `oddTheta1 τ y = 0 ↔ y ∈ ℤ + τℤ` for `0 < τ.im`.
2. `BridgeClosure.complexBlindProbe_eq_zero_iff` and
   `BridgeClosure.complex_blind_probe_recovers_x` (`ComplexProbeUnconditional`):
   100% blind complex 4-fold odd-theta probe zero-locus theorem and unconditional
   zero-bridge ECDLP recovery over primes `R` with `∏ r > 2(1 + 4ℓ)^4`.
3. `BridgeClosure.lift_weierstrass_prime` and `BridgeClosure.lift_weierstrass_extension`
   (`WeierstrassLift`): unconditional integral and smooth complex lifting of any smooth
   Weierstrass curve over `𝔽_p` or `𝔽_p[T]/(f)`.
4. `BridgeClosure.deterministic_halving_step_mod3`, `BridgeClosure.plane_from_sum_two_squares`,
   `BridgeClosure.exists_plane_mod1`, and `BridgeClosure.lagrange_nine_point_recovers_F_u`
   (`PlaneFinder`): deterministic isotropic plane finder (Section 23.1) and 9-point
   univariate Lagrange recovery of `F(Y, u(X))`.
-/

namespace BridgeClosure.Main

export BridgeClosure (
  oddTheta1_eq_zero_iff
  complexBlindProbe
  complexBlindProbe_eq_zero_iff
  invPolyFMv
  invPolyFMv_coeff_abs_le
  isBlindHyperplane
  blindMvPolyMod
  complex_blind_probe_recovers_x
  liftWeierstrassPrime
  lift_weierstrass_prime
  liftPolyInt
  lift_weierstrass_extension
  norm_one_halving_c_eq
  doublingC_ne_zero_of_ne_neg_one
  deterministic_halving_step_mod3
  gI_satisfies_halving_invariant
  plane_from_sum_two_squares
  exists_plane_mod1
  F_u_coeff_natDegree_le_eight
  eval_F_u_coeff_eq_invPolyF
  lagrange_nine_point_recovers_F_u
)

end BridgeClosure.Main

end
