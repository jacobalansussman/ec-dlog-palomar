module

public import ECDlogPalomar.ECSolve.Specification
public import ECDlogPalomar.Genus2HCDLP.GenusGTheta_P1
public import ECDlogPalomar.Genus2HCDLP.GenusGTheta_P2
public import ECDlogPalomar.Genus2HCDLP.OddThetaPigeonhole
public import ECDlogPalomar.Genus2HCDLP.RMFourFactorCancel
public import ECDlogPalomar.Genus2HCDLP.MixedPlaneObstruction

@[expose] public section

/-!
# Genus-`g` Sequential Rate-2 Scaling & Genus-2 HCDLP Main Bundle (Theorem G4)

Proves:
- **Theorem G4a (`genusG_sequential_rate_two`)**: For any base clock `t` satisfying
  `ECSolve.Specification.rate t 2` and any `g ≥ 1`, the `2g`-round sequential clock
  `fun q => 2 * g * t q` still achieves `ECSolve.Specification.rate ... 2` (`L[1/2, 2]`).
- **Theorem G4b (`genusG_field_rate_scaling`)**: Under field-size parameterization `ℓ ≈ q^g`,
  `ECSolve.Specification.rate (fun q => t (q ^ g)) (2 * √(g : ℝ))` (`L_q[1/2, 2√g]`).
- Bundles Theorems G1–G4 (`genus2_hcdlp_theorem_bundle`) cleanly.
-/

namespace Genus2HCDLP
open Filter Real

noncomputable section

private def lScale (q : ℕ) : ℝ := √(log q * log (log q))

private lemma lScale_atTop : Tendsto lScale atTop atTop := by
  have hx : Tendsto (fun q : ℕ => log q) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_sqrt_atTop.comp (hx.atTop_mul_atTop₀ (tendsto_log_atTop.comp hx))

private lemma rate_of_tendsto {t : ℕ → ℕ} {c : ℝ}
    (ht : Tendsto (fun q => log (t q) / lScale q) atTop (nhds c)) :
    ECSolve.Specification.rate t c := by
  refine ⟨ht, fun ε hε => ?_⟩
  have hlt := ht.eventually (Iio_mem_nhds (by linarith only [hε] : c < c + ε))
  have hpos := lScale_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hlt, hpos] with q hq hs
  by_cases ht0 : t q = 0
  · rw [ht0, Nat.cast_zero]; exact (exp_pos _).le
  · have htp : (0 : ℝ) < t q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
    have hlog : log (t q) ≤ (c + ε) * lScale q := ((div_lt_iff₀ hs).mp hq).le
    exact (log_le_iff_le_exp htp).mp hlog

/-- **Theorem G4a (`genusG_sequential_rate_two`)**:
    For any base clock `t` satisfying `ECSolve.Specification.rate t 2` and any genus `g ≥ 1`,
    running `2 * g` sequential rounds preserves the exact `L[1/2, 2]` asymptotic rate. -/
theorem genusG_sequential_rate_two {t : ℕ → ℕ} (ht : ECSolve.Specification.rate t 2)
    {g : ℕ} (hg : 1 ≤ g) :
    ECSolve.Specification.rate (fun q => 2 * g * t q) 2 := by
  apply rate_of_tendsto
  have h0 : Tendsto (fun q => log ((2 * g : ℕ) : ℝ) / lScale q) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop lScale_atTop
  have hsum : Tendsto (fun q => log ((2 * g : ℕ) : ℝ) / lScale q + log (t q) / lScale q)
      atTop (nhds 2) := by simpa [lScale] using h0.add ht.1
  have hpos_ratio := ht.1.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hpos_scale := lScale_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  refine hsum.congr' ?_
  filter_upwards [hpos_ratio, hpos_scale] with q hq hs
  have hlogpos : 0 < log (t q) := by
    have h1 := (lt_div_iff₀ hs).mp hq; linarith only [h1, hs]
  have htne : (t q : ℝ) ≠ 0 := by
    intro h0; rw [h0, log_zero] at hlogpos; exact lt_irrefl 0 hlogpos
  have h2gne : ((2 * g : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← add_div, ← log_mul h2gne htne, ← Nat.cast_mul]

/-- **Theorem G4b (`genusG_field_rate_scaling`)**:
    Under the Jacobian group-size parameterization `ℓ ≈ q^g`, a base `L_ℓ[1/2, 2]` clock `t`
    evaluated at `q ^ g` achieves exact `L_q[1/2, 2 * √g]` rate. -/
theorem genusG_field_rate_scaling {t : ℕ → ℕ} (ht : ECSolve.Specification.rate t 2)
    {g : ℕ} (hg : 1 ≤ g) :
    ECSolve.Specification.rate (fun q => t (q ^ g)) (2 * √(g : ℝ)) := by
  apply rate_of_tendsto
  have hpow : Tendsto (fun q : ℕ => q ^ g) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun q hq => hq.trans (Nat.le_self_pow (by omega) q)⟩
  have h1 : Tendsto (fun q : ℕ => log (t (q ^ g)) / lScale (q ^ g)) atTop (nhds 2) :=
    ht.1.comp hpow
  have hll : Tendsto (fun q : ℕ => log (log (q : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hratio_sq : Tendsto (fun q : ℕ => (g : ℝ) * (1 + log (g : ℝ) / log (log (q : ℝ))))
      atTop (nhds (g : ℝ)) := by
    have hdiv : Tendsto (fun q : ℕ => log (g : ℝ) / log (log (q : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hll
    simpa using (tendsto_const_nhds (x := (g : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv)
  have hratio : Tendsto (fun q : ℕ => lScale (q ^ g) / lScale q) atTop (nhds (√(g : ℝ))) := by
    refine (hratio_sq.sqrt).congr' ?_
    have hloggt : ∀ᶠ q : ℕ in atTop, 1 < log (q : ℝ) :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1)
    filter_upwards [hloggt] with q hlogq
    have hloglog : 0 < log (log (q : ℝ)) := log_pos hlogq
    have hgpos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
    have hlogqg : log ((q ^ g : ℕ) : ℝ) = (g : ℝ) * log (q : ℝ) := by rw [Nat.cast_pow, log_pow]
    have hllqg : log (log ((q ^ g : ℕ) : ℝ)) = log (g : ℝ) + log (log (q : ℝ)) := by
      rw [hlogqg, log_mul hgpos.ne' (by linarith only [hlogq])]
    have hnum_nn : 0 ≤ (g : ℝ) * log (q : ℝ) * (log (g : ℝ) + log (log (q : ℝ))) :=
      mul_nonneg (mul_nonneg hgpos.le (by linarith only [hlogq]))
        (add_nonneg (log_nonneg (by exact_mod_cast hg)) hloglog.le)
    rw [lScale, lScale, hllqg, hlogqg, ← Real.sqrt_div hnum_nn]
    congr 1; field_simp [(by linarith only [hlogq] : log (q : ℝ) ≠ 0), hloglog.ne']; ring
  have hprod : Tendsto (fun q : ℕ => (log (t (q ^ g)) / lScale (q ^ g)) * (lScale (q ^ g) / lScale q))
      atTop (nhds (2 * √(g : ℝ))) := h1.mul hratio
  refine hprod.congr' ?_
  have hpos := (lScale_atTop.comp hpow).eventually (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hpos] with q hq
  exact div_mul_div_cancel₀ hq.ne'

/-- Summary bundle witnessing Theorems G1–G4 for Genus-2 RM HCDLP and general genus `g ≥ 1`. -/
theorem genus2_hcdlp_theorem_bundle {t : ℕ → ℕ} (ht : ECSolve.Specification.rate t 2)
    {g : ℕ} (hg : 1 ≤ g) :
    ECSolve.Specification.rate (fun q => 2 * g * t q) 2 ∧
    ECSolve.Specification.rate (fun q => t (q ^ g)) (2 * √(g : ℝ)) ∧
    (∀ (B : Fin 6 → Finset (ZMod 5)ˣ), Pairwise (fun a b => Disjoint (B a) (B b)) →
      ∃ a : Fin 6, B a = ∅) ∧
    (∀ (a₀ b₀ inv2 j₁ k₁ j₂ k₂ : ℤ),
      LHalf2.FourFactorNet.aVec a₀ b₀ j₁ k₁ ⬝ᵥ LHalf2.FourFactorNet.bVec a₀ b₀ inv2 j₂ k₂ +
      LHalf2.FourFactorNet.aVec a₀ b₀ j₂ k₂ ⬝ᵥ LHalf2.FourFactorNet.bVec a₀ b₀ inv2 j₁ k₁ = 0) :=
  ⟨genusG_sequential_rate_two ht hg,
   genusG_field_rate_scaling ht hg,
   six_odd_theta_empty_five,
   rm_cross_exponent_cancel_int⟩

end

end Genus2HCDLP

end
