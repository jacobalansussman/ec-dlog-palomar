module

public import ECDlogPalomar.BridgeClosure.OddThetaZeroLocus_P1
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Exact Zero Locus of the 1D Odd Theta Function

Proves the unconditional zero-locus characterization for `0 < τ.im`:
`oddTheta1_eq_zero_iff : oddTheta1 τ y = 0 ↔ ∃ m n : ℤ, y = (m : ℂ) + (n : ℂ) * τ`.

Combines the entire Jacobi product (`OddThetaZeroLocus_P1`) with removable singularities,
Liouville's theorem for doubly periodic entire functions, and the `k = 0` Fourier integral.
-/

noncomputable section
namespace BridgeClosure
open Complex Real Filter Topology MeasureTheory LHalf2.ThetaUniformization

private lemma ratio_const_exists {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ C : ℂ, ∀ y : ℂ, oddTheta1 τ y = C * jacobiTheta τ y := by
  classical
  let L : ℂ := deriv (oddTheta1 τ) 0 / deriv (jacobiTheta τ) 0
  let F : ℂ → ℂ := fun y => if jacobiTheta τ y = 0 then L else oddTheta1 τ y / jacobiTheta τ y
  have hF_add1 : ∀ y : ℂ, F (y + 1) = F y := fun y => by
    simp only [F, jacobiTheta_add_one, oddTheta1_add_one, neg_eq_zero, neg_div_neg_eq]
  have hF_addτ : ∀ y : ℂ, F (y + τ) = F y := fun y => by
    have hne : -Complex.exp (-Complex.I * Real.pi * τ - 2 * Complex.I * Real.pi * y) ≠ 0 :=
      neg_ne_zero.mpr (Complex.exp_ne_zero _)
    simp only [F, jacobiTheta_add_tau hτ, oddTheta1_add_tau, mul_eq_zero, or_iff_right hne, mul_div_mul_left _ _ hne]
  have hF_shift : ∀ (m n : ℤ) (y : ℂ), F (y + (m : ℂ) + (n : ℂ) * τ) = F y := fun m n y => by
    have hm : ∀ (m : ℤ) (w : ℂ), F (w + (m : ℂ)) = F w := fun m => Int.induction_on m (fun w => by simp)
      (fun k ih w => by rw [show w + ((k + 1 : ℤ) : ℂ) = (w + ((k : ℤ) : ℂ)) + 1 by push_cast; ring, hF_add1, ih])
      (fun k ih w => by rw [show w + ((-k - 1 : ℤ) : ℂ) = (w - 1) + ((-k : ℤ) : ℂ) by push_cast; ring, ih]; simpa using (hF_add1 (w - 1)).symm)
    have hn : ∀ (n : ℤ) (w : ℂ), F (w + (n : ℂ) * τ) = F w := fun n => Int.induction_on n (fun w => by simp)
      (fun k ih w => by rw [show w + ((k + 1 : ℤ) : ℂ) * τ = (w + ((k : ℤ) : ℂ) * τ) + τ by push_cast; ring, hF_addτ, ih])
      (fun k ih w => by rw [show w + ((-k - 1 : ℤ) : ℂ) * τ = (w - τ) + ((-k : ℤ) : ℂ) * τ by push_cast; ring, ih]; simpa using (hF_addτ (w - τ)).symm)
    rw [hn, hm]
  have hlat_ball : ∀ y : ℂ, y ≠ 0 → ‖y‖ < min 1 τ.im → jacobiTheta τ y ≠ 0 := fun y hy hlt h0 => by
    obtain ⟨m, n, rfl⟩ := (jacobiTheta_eq_zero_iff hτ y).mp h0
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Int.cast_zero, zero_mul, add_zero] at hy hlt
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs (by exact_mod_cast hy)
      have hnorm : ‖(m : ℂ)‖ = |(m : ℝ)| := by simp
      linarith only [hm1, hnorm, (lt_min_iff.mp hlt).1]
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have him : |((m : ℂ) + (n : ℂ) * τ).im| = |(n : ℝ)| * τ.im := by simp [abs_mul, abs_of_pos hτ]
      have hle := Complex.abs_im_le_norm ((m : ℂ) + (n : ℂ) * τ); nlinarith [(lt_min_iff.mp hlt).2]
  have hcont0 : ContinuousAt F 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt,
      show F 0 = L from ite_eq_left ((jacobiTheta_eq_zero_iff hτ 0).mpr ⟨0, 0, by simp⟩)]
    refine (((differentiable_oddTheta1 hτ 0).hasDerivAt.tendsto_slope_zero).div
      ((differentiable_jacobiTheta hτ 0).hasDerivAt.tendsto_slope_zero) (deriv_jacobiTheta_zero_ne_zero hτ)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (lt_min one_pos hτ)), self_mem_nhdsWithin] with y hy hne
    have hne' : y ≠ 0 := hne
    have hjne := hlat_ball y hne' (by simpa [Metric.mem_ball] using hy)
    have hj0 : jacobiTheta τ 0 = 0 := (jacobiTheta_eq_zero_iff hτ 0).mpr ⟨0, 0, by simp⟩
    simp only [Pi.div_apply, F, ite_eq_right hjne, smul_eq_mul, zero_add, oddTheta1_zero, hj0, sub_zero]
    field_simp [hne']
  have hdiffF : Differentiable ℂ F := fun y => by
    have hopen : IsOpen {z : ℂ | jacobiTheta τ z ≠ 0} := isOpen_ne.preimage (differentiable_jacobiTheta hτ).continuous
    by_cases hy : jacobiTheta τ y = 0
    · obtain ⟨m, n, rfl⟩ := (jacobiTheta_eq_zero_iff hτ y).mp hy
      let y₀ : ℂ := (m : ℂ) + (n : ℂ) * τ
      have hU : Metric.ball y₀ (min 1 τ.im) ∈ 𝓝 y₀ := Metric.ball_mem_nhds _ (lt_min one_pos hτ)
      have hdiffU : DifferentiableOn ℂ F (Metric.ball y₀ (min 1 τ.im) \ {y₀}) := fun w ⟨hwU, hwne⟩ => by
        have hwne0 : jacobiTheta τ w ≠ 0 := fun hw0 => by
          obtain ⟨m', n', hmn'⟩ := (jacobiTheta_eq_zero_iff hτ w).mp hw0
          exact hlat_ball (w - y₀) (sub_ne_zero.mpr hwne) (by simpa [Metric.mem_ball, dist_eq_norm] using hwU)
            ((jacobiTheta_eq_zero_iff hτ _).mpr ⟨m' - m, n' - n, by rw [hmn']; push_cast; simp [y₀]; ring⟩)
        exact (((differentiable_oddTheta1 hτ w).div (differentiable_jacobiTheta hτ w) hwne0).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds hwne0) fun z hz => ite_eq_right hz)).differentiableWithinAt
      have hconty : ContinuousAt F y₀ := by
        have hshift : (fun w => F (w - y₀)) = F := funext fun w => by
          simpa [y₀, sub_eq_add_neg, add_assoc] using (hF_shift m n (w - y₀)).symm
        rw [← hshift]
        exact ContinuousAt.comp (g := F) (f := fun w => w - y₀) (by simpa using hcont0) (by fun_prop)
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU).mp ⟨hdiffU, hconty⟩).differentiableAt hU
    · exact ((differentiable_oddTheta1 hτ y).div (differentiable_jacobiTheta hτ y) hy).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => ite_eq_right hz)
  have hbdd : Bornology.IsBounded (Set.range F) := by
    let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * τ
    have hK : IsCompact (φ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
      (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    refine (hK.image hdiffF.continuous).isBounded.subset ?_
    rintro _ ⟨y, rfl⟩
    let n : ℤ := ⌊y.im / τ.im⌋; let b : ℝ := y.im / τ.im - (n : ℝ)
    let m : ℤ := ⌊(y - ((n : ℂ) + (b : ℂ)) * τ).re⌋; let a : ℝ := (y - ((n : ℂ) + (b : ℂ)) * τ).re - (m : ℝ)
    have hφ : φ (a, b) = y - (m : ℂ) - (n : ℂ) * τ := by
      apply Complex.ext
      · simp [φ, a, b]; ring
      · simp only [φ, a, b, add_im, ofReal_im, zero_add, mul_im, ofReal_re, zero_mul, sub_im, intCast_im, sub_zero, intCast_re]
        field_simp [hτ.ne']; ring
    refine ⟨φ (a, b), ⟨(a, b), ⟨⟨sub_nonneg.mpr (Int.floor_le _), by linarith only [Int.lt_floor_add_one (y - ((n : ℂ) + (b : ℂ)) * τ).re]⟩,
      ⟨sub_nonneg.mpr (Int.floor_le _), by linarith only [Int.lt_floor_add_one (y.im / τ.im)]⟩⟩, rfl⟩, ?_⟩
    rw [hφ]; simpa [sub_eq_add_neg, add_assoc] using (hF_shift m n (y - (m : ℂ) - (n : ℂ) * τ)).symm
  refine ⟨F 0, fun y => ?_⟩
  by_cases hy : jacobiTheta τ y = 0
  · obtain ⟨m, n, rfl⟩ := (jacobiTheta_eq_zero_iff hτ y).mp hy; rw [hy, mul_zero, oddTheta1_eq_zero_of_lattice]
  · have heq := hdiffF.apply_eq_apply_of_bounded hbdd y 0; simp only [F, ite_eq_right hy] at heq; exact (div_eq_iff hy).mp heq

private lemma oddTheta1_exists_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : ∃ y : ℂ, oddTheta1 τ y ≠ 0 := by
  by_contra hall; push Not at hall
  let F : ℤ → ℝ → ℂ := fun k t => oddTheta1Term τ (t : ℂ) k * Complex.exp (-Complex.I * Real.pi * (t : ℂ))
  have hnorm : ∀ k (t : ℝ), ‖F k t‖ = ‖oddTheta1Term τ 0 k‖ := fun k t => by
    have hre : (-Complex.I * (Real.pi : ℂ) * (t : ℂ)).re = 0 := by
      rw [show -Complex.I * (Real.pi : ℂ) * (t : ℂ) = (((-Real.pi * t : ℝ) : ℂ)) * Complex.I by push_cast; ring]; simp
    simp only [F, norm_mul, norm_oddTheta1Term, Complex.norm_exp, hre, Real.exp_zero, mul_one, ofReal_im, zero_im]
  have hhs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => oddTheta1 τ (t : ℂ) * Complex.exp (-Complex.I * Real.pi * (t : ℂ)))
    (fun k _ => ‖oddTheta1Term τ 0 k‖) (fun k => (by unfold F oddTheta1Term; fun_prop : Continuous (F k)).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun t _ => (hnorm k t).le) (Eventually.of_forall fun _ _ => summable_norm_oddTheta1Term hτ 0)
    intervalIntegrable_const (Eventually.of_forall fun t _ => (summable_oddTheta1Term hτ (t : ℂ)).hasSum.mul_right _)
  have hterm : ∀ k : ℤ, (∫ t in (0 : ℝ)..1, F k t) = if k = 0 then Complex.exp (Complex.I * Real.pi * τ / 4) else 0 := fun k => by
    let c : ℂ := (-1 : ℂ) ^ k * Complex.exp (Complex.I * Real.pi * τ * ((2 * (k : ℂ) + 1) ^ 2 / 4))
    have hFeq : ∀ t : ℝ, F k t = c * Complex.exp (2 * Complex.I * Real.pi * (k : ℂ) * (t : ℂ)) := fun t => by
      simp only [F, c, oddTheta1Term, mul_assoc, ← Complex.exp_add]; congr 2; ring
    simp_rw [hFeq, intervalIntegral.integral_const_mul]
    by_cases hk : k = 0
    · subst hk; simp [c, div_eq_mul_inv]
    · rw [ite_eq_right hk]; set α : ℂ := 2 * Complex.I * Real.pi * (k : ℂ)
      have hα : α ≠ 0 := by simp [α, Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hk]
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ)) / α) (Complex.exp (α * (t : ℂ))) t :=
        fun t _ => by simpa [mul_div_cancel_right₀ _ hα] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α).cexp.div_const α
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun x : ℝ => Complex.exp (α * (x : ℂ)))).intervalIntegrable 0 1)
      have h1 : Complex.exp (α * ((1 : ℝ) : ℂ)) = 1 := by
        simp only [α, ofReal_one, mul_one, show 2 * Complex.I * Real.pi * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [hint, h1, ofReal_zero, mul_zero, Complex.exp_zero, sub_self, mul_zero]
  rw [show (∫ t in (0 : ℝ)..1, oddTheta1 τ (t : ℂ) * Complex.exp (-Complex.I * Real.pi * (t : ℂ))) = 0 by simp [hall]] at hhs
  have hsum : (∑' k : ℤ, ∫ t in (0 : ℝ)..1, F k t) = Complex.exp (Complex.I * Real.pi * τ / 4) := by simp_rw [hterm]; simp
  exact Complex.exp_ne_zero _ (hsum.symm.trans hhs.tsum_eq)

/-- **Exact Zero Locus of `oddTheta1`**: for `0 < τ.im`, `oddTheta1 τ y = 0` iff `y ∈ ℤ + τℤ`. -/
theorem oddTheta1_eq_zero_iff (τ : ℂ) (hτ : 0 < τ.im) (y : ℂ) :
    oddTheta1 τ y = 0 ↔ ∃ m n : ℤ, y = (m : ℂ) + (n : ℂ) * τ := by
  obtain ⟨C, hC⟩ := ratio_const_exists hτ
  have hCne : C ≠ 0 := fun h0 => by
    obtain ⟨y₀, hy₀⟩ := oddTheta1_exists_ne_zero hτ; exact hy₀ (by rw [hC y₀, h0, zero_mul])
  rw [hC y, mul_eq_zero, or_iff_right hCne, jacobiTheta_eq_zero_iff hτ]

end BridgeClosure

end
