module

public import ECDlogPalomar

public section

/-!
# Proved Solutions (`ECDlogPalomar`)

Connects all twelve advertised headline statements in `Challenge.lean` to the full 69-module
verified Lean 4 (`v4.37.0`) proof development in `ECDlogPalomar/`.
-/

theorem ECDlogPalomar.parameter_free_256bit_barrier {d : ℕ} (hd : 1 ≤ d) :
    128 < 2 * ((256 : ℝ) / (d : ℝ)) +
      (d : ℝ) * Real.logb 2 (8 + 2 * ((256 : ℝ) / (d : ℝ))) + 18 :=
  LHalf2CompactV2.ParameterFreeBarrier.secp256k1_zero_lat_gt_128 hd

theorem ECDlogPalomar.parameter_free_p384_barrier {d : ℕ} (hd : 1 ≤ d) :
    192 < 2 * ((384 : ℝ) / (d : ℝ)) +
      (d : ℝ) * Real.logb 2 (8 + 2 * ((384 : ℝ) / (d : ℝ))) + 18 +
      3 * (d : ℝ) + Real.logb 2 (3 * (d : ℝ)) :=
  LHalf2CompactV2.ParameterFreeBarrier.p384_fwht_gt_192 hd

theorem ECDlogPalomar.lattice_determinant_rank_bound {k B m N₀ : ℕ} (hB : 1 ≤ B) (hN : 1 ≤ N₀)
    (G H : Matrix (Fin k) (Fin k) ℤ)
    (hGH : G * H = (N₀ : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ))
    (hdet : (B : ℤ) ^ (2 * m) ≤ G.det) (hdvd : B ∣ N₀) :
    B ≤ N₀ ∧ B ^ (2 * m) ≤ N₀ ^ k :=
  LHalf2CompactV2.ParameterFreeBarrier.lattice_level_determinant_lb hB hN G H hGH hdet hdvd

theorem ECDlogPalomar.indefinite_hyperbola_aliasing_barrier {B L : ℕ} (hB : 2 ≤ B)
    (hL : 8 * L < (B - 1) ^ 2) {v w : ℤ}
    (hres : ((v - w : ℤ) : ZMod B) = ((B / 2 : ℕ) : ZMod B))
    (hvw : 1 ≤ v * w) {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-ε * ((v : ℝ) ^ 2 + (w : ℝ) ^ 2)) < Real.exp (-ε * (2 * (L : ℝ))) :=
  LHalf2CompactV4.KappaIndefiniteBarriers.indefinite_damping_suppresses_signal hB hL hres hvw hε

theorem ECDlogPalomar.abc_implies_szpiro_weierstrass
    (hABC : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    {ε : ℝ} (hε : 0 < ε) (hε5 : ε < 1 / 5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B Δ₀ : ℕ), 0 < A → 0 < B → 0 < Δ₀ →
        ({4 * A ^ 3, 27 * B ^ 2, Δ₀} : Set ℕ).Pairwise Nat.Coprime →
        4 * A ^ 3 + 27 * B ^ 2 = Δ₀ →
        (Δ₀ : ℝ) ^ (1 - 5 * ε) < C * ((Δ₀.primeFactors.prod id : ℕ) : ℝ) ^ (6 * (1 + ε)) :=
  ATGDefense.ABCToSzpiroAndXedni.abc_implies_szpiro_weierstrass ⟨hABC⟩ hε hε5

theorem ECDlogPalomar.odd_theta_zero_locus (τ : ℂ) (hτ : 0 < τ.im) (y : ℂ) :
    (∑' k : ℤ, ((-1 : ℂ) ^ k) * Complex.exp
      (Complex.I * Real.pi * τ * ((2 * (k : ℂ) + 1) ^ 2 / 4) +
       Complex.I * Real.pi * (2 * (k : ℂ) + 1) * y)) = 0 ↔
    ∃ m n : ℤ, y = (m : ℂ) + (n : ℂ) * τ :=
  BridgeClosure.oddTheta1_eq_zero_iff τ hτ y

theorem ECDlogPalomar.weierstrass_prime_lift_to_complex {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    ∃ W_lift : WeierstrassCurve ℤ,
      W_lift.map (Int.castRingHom (ZMod p)) = W ∧
      (Int.castRingHom (ZMod p)) W_lift.Δ = W.Δ ∧
      (W_lift.map (Int.castRingHom ℂ)).Δ ≠ 0 :=
  ⟨BridgeClosure.liftWeierstrassPrime W, BridgeClosure.lift_weierstrass_prime W hΔ⟩

theorem ECDlogPalomar.unified_cm_normalized_recovery {t n : ℤ} {ℓ : ℕ} [Fact ℓ.Prime]
    (hodd : ℓ ≠ 2) (hD : t ^ 2 - 4 * n < 0) (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0)
    (hsplit : lam ≠ (t : ZMod ℓ) - lam)
    (ua ub va vb tBa tBb c tA : ℤ) (x : ZMod ℓ) (hx : x ≠ 0) (hc : (c : ZMod ℓ) ≠ 0)
    (hL : (ua ^ 2 + t * ua * ub + n * ub ^ 2) + (va ^ 2 + t * va * vb + n * vb ^ 2) = c * (ℓ : ℤ))
    (h1 : ((ua : ZMod ℓ) + (ub : ZMod ℓ) * lam) + x * ((va : ZMod ℓ) + (vb : ZMod ℓ) * lam) = 0)
    (h2 : -x * (((ua + t * ub : ℤ) : ZMod ℓ) + ((-ub : ℤ) : ZMod ℓ) * lam) +
      (((va + t * vb : ℤ) : ZMod ℓ) + ((-vb : ℤ) : ZMod ℓ) * lam) = 0)
    (hA : (ua ^ 2 + t * ua * ub + n * ub ^ 2) - (va ^ 2 + t * va * vb + n * vb ^ 2) = c * tA)
    (hBa : ua * (va + t * vb) + n * ub * vb = c * tBa)
    (hBb : ub * va - ua * vb = c * tBb) :
    tA ^ 2 + 4 * (tBa ^ 2 + t * tBa * tBb + n * tBb ^ 2) = (ℓ : ℤ) ^ 2 ∧
    2 * (((tBa + t * tBb : ℤ) : ZMod ℓ) + ((-tBb : ℤ) : ZMod ℓ) * lam) ≠ 0 ∧
    x = -(tA : ZMod ℓ) * (2 * (((tBa + t * tBb : ℤ) : ZMod ℓ) + ((-tBb : ℤ) : ZMod ℓ) * lam))⁻¹ := by
  let u : CMCollapse.QuadOrder t n := ⟨ua, ub⟩
  let v : CMCollapse.QuadOrder t n := ⟨va, vb⟩
  let tB : CMCollapse.QuadOrder t n := ⟨tBa, tBb⟩
  have hB : CMCollapse.invB u v = ⟨c, 0⟩ * tB := by
    apply CMCollapse.QuadOrder.ext
    · simp only [CMCollapse.invB, CMCollapse.QuadOrder.conj, CMCollapse.QuadOrder.mul_a, u, v, tB]
      linarith
    · simp only [CMCollapse.invB, CMCollapse.QuadOrder.conj, CMCollapse.QuadOrder.mul_b, u, v, tB]
      linarith
  have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc
  have hL' : u.norm + v.norm = c * (ℓ : ℤ) := hL
  have hA' : CMCollapse.invA u v = c * tA := hA
  have hdisc := CMCollapse.normalized_disc_identity (u := u) (v := v) (tB := tB) hc0 hL' hA' hB
  have hne := CMCollapse.normalized_cm_nondegenerate_of_prime hodd hD lam hlam hsplit u v tB x hx
    hc hL' h1 h2 hA' hB
  have hrec := CMCollapse.normalized_cm_recover_x lam hlam u v tB x hc h1 h2 hA' hB hne
  exact ⟨hdisc, hne, hrec⟩

theorem ECDlogPalomar.genus2_six_odd_theta_pigeonhole {r : ℕ} [Fact r.Prime] (hr3 : 3 ≤ r)
    (B : Fin 6 → Finset (ZMod r)ˣ) (hdisj : Pairwise (fun a b => Disjoint (B a) (B b))) :
    (∃ a : Fin 6, 4 * (B a).card < r - 1) ∧
    (r = 5 → ∃ a : Fin 6, B a = ∅) :=
  ⟨Genus2HCDLP.six_odd_theta_pigeonhole hr3 B hdisj,
   fun hr5 => by subst hr5; exact Genus2HCDLP.six_odd_theta_empty_five B hdisj⟩

theorem ECDlogPalomar.genus2_inert_prime_norm_sq {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {D u v : ℤ} (hns : ∀ x : ZMod ℓ, x ^ 2 ≠ (D : ZMod ℓ))
    (hdvd : (ℓ : ℤ) ∣ u ^ 2 - D * v ^ 2) :
    ((ℓ : ℤ) ^ 2) ∣ u ^ 2 - D * v ^ 2 :=
  Genus2HCDLP.inert_prime_divides_norm_sq hodd hns hdvd

theorem ECDlogPalomar.factoring_kummer_lcm_lb (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * (Finset.Icc 1 (2 * m)).lcm id :=
  ECDlogPalomar.FactoringBarriers.lcm_annihilator_exp_lb m

theorem ECDlogPalomar.factoring_hyperbola_and_degree_walls
    {N M K : ℕ} (hM : 10 ≤ M) (hN : M ^ 3 ≤ N)
    (a b c : Fin K → ℝ)
    (h_in : ∀ i ∈ Finset.Icc M (2 * M), ∀ k : ℤ, (N : ℤ) ≤ (i : ℤ) * k →
      ∀ j : Fin K, 0 ≤ a j * (i : ℝ) + b j * (k : ℝ) + c j)
    (h_out : ∀ i ∈ Finset.Icc M (2 * M), ∀ k : ℤ, (i : ℤ) * k ≤ (N : ℤ) - 1 →
      ∃ j : Fin K, a j * (i : ℝ) + b j * (k : ℝ) + c j < 0) :
    M + 1 ≤ 10 * K ∧
    (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℤ).totalDegree = 3 ∧
    ∀ N₀ : ℤ, ((MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C N₀) ^ 2 :
      MvPolynomial (Fin 2) ℤ).totalDegree = 4 :=
  ⟨ECDlogPalomar.FactoringBarriers.hyperbola_polytope_facet_lb hM hN a b c h_in h_out,
   (ECDlogPalomar.FactoringBarriers.divisor_fourier_cubic_deg).1,
   fun N₀ => (ECDlogPalomar.FactoringBarriers.divisor_gaussian_quartic_deg N₀).1⟩

end
