module

public import ECDlogPalomar.LHalf2.ThetaUniformization_P1
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

@[expose] public section

/-!
# Jacobi Infinite Product for the Odd Theta Zero Locus (Part 1)

Constructs the entire Jacobi product `jacobiTheta τ y`, proves its exact zero locus `ℤ + τℤ`,
its `+1` and `+τ` automorphy factors matching `oddTheta1`, its nonzero derivative at `0`,
and holomorphicity of `oddTheta1 τ`.
-/

noncomputable section
namespace BridgeClosure
open Complex Real Filter Topology LHalf2.ThetaUniformization

def qNom (τ : ℂ) : ℂ := Complex.exp (2 * Complex.I * Real.pi * τ)

lemma norm_qNom_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖qNom τ‖ < 1 := by
  have h : (2 * Complex.I * (Real.pi : ℂ) * τ).re = -2 * Real.pi * τ.im := by
    rw [show 2 * Complex.I * (Real.pi : ℂ) * τ = ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * τ) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.I_mul_re]; ring
  rw [qNom, Complex.norm_exp, h, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

def prodErr (τ y : ℂ) (n : ℕ) : ℂ :=
  -(qNom τ ^ (n + 1) * (Complex.exp (2 * Complex.I * Real.pi * y) +
    Complex.exp (-2 * Complex.I * Real.pi * y))) + (qNom τ ^ (n + 1)) ^ 2

lemma one_add_prodErr (τ y : ℂ) (n : ℕ) :
    1 + prodErr τ y n =
      (1 - qNom τ ^ (n + 1) * Complex.exp (2 * Complex.I * Real.pi * y)) *
      (1 - qNom τ ^ (n + 1) * Complex.exp (-2 * Complex.I * Real.pi * y)) := by
  have hmul : Complex.exp (2 * Complex.I * Real.pi * y) * Complex.exp (-2 * Complex.I * Real.pi * y) = 1 := by
    rw [← Complex.exp_add, show 2 * Complex.I * Real.pi * y + -2 * Complex.I * Real.pi * y = 0 by ring, Complex.exp_zero]
  unfold prodErr; linear_combination -(qNom τ ^ (n + 1)) ^ 2 * hmul

private lemma norm_prodErr_le {τ : ℂ} (hτ : 0 < τ.im) (y : ℂ) (n : ℕ) :
    ‖prodErr τ y n‖ ≤ (2 * Real.exp (2 * Real.pi * |y.im|) + 1) * ‖qNom τ‖ ^ (n + 1) := by
  have hqn1 : ‖qNom τ‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_qNom_lt_one hτ).le
  have hexp_bd : ∀ s : ℝ, |s| = 1 →
      ‖Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * (Complex.I * y))‖ ≤ Real.exp (2 * Real.pi * |y.im|) :=
    fun s hs => by
      rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.I_mul_re]
      refine Real.exp_le_exp.mpr ?_
      have hle : -(s * y.im) ≤ |y.im| := (neg_le_abs _).trans (by rw [abs_mul, hs, one_mul])
      nlinarith [Real.pi_pos]
  have he1 : ‖Complex.exp (2 * Complex.I * Real.pi * y)‖ ≤ Real.exp (2 * Real.pi * |y.im|) := by
    rw [show 2 * Complex.I * (Real.pi : ℂ) * y = ((2 * Real.pi * (1 : ℝ) : ℝ) : ℂ) * (Complex.I * y) by push_cast; ring]
    exact hexp_bd 1 (by norm_num)
  have he2 : ‖Complex.exp (-2 * Complex.I * Real.pi * y)‖ ≤ Real.exp (2 * Real.pi * |y.im|) := by
    rw [show -2 * Complex.I * (Real.pi : ℂ) * y = ((2 * Real.pi * (-1 : ℝ) : ℝ) : ℂ) * (Complex.I * y) by push_cast; ring]
    exact hexp_bd (-1) (by norm_num)
  unfold prodErr
  calc ‖-(qNom τ ^ (n + 1) * (Complex.exp (2 * Complex.I * Real.pi * y) +
          Complex.exp (-2 * Complex.I * Real.pi * y))) + (qNom τ ^ (n + 1)) ^ 2‖
      ≤ ‖-(qNom τ ^ (n + 1) * (Complex.exp (2 * Complex.I * Real.pi * y) +
          Complex.exp (-2 * Complex.I * Real.pi * y)))‖ + ‖(qNom τ ^ (n + 1)) ^ 2‖ := norm_add_le _ _
    _ = ‖qNom τ‖ ^ (n + 1) * ‖Complex.exp (2 * Complex.I * Real.pi * y) +
          Complex.exp (-2 * Complex.I * Real.pi * y)‖ + (‖qNom τ‖ ^ (n + 1)) ^ 2 := by
        rw [norm_neg, norm_mul, norm_pow, norm_pow, norm_pow]
    _ ≤ ‖qNom τ‖ ^ (n + 1) * (2 * Real.exp (2 * Real.pi * |y.im|)) + ‖qNom τ‖ ^ (n + 1) * 1 := by
        gcongr
        · exact (norm_add_le _ _).trans (by linarith only [he1, he2])
        · rw [sq]; exact mul_le_mul_of_nonneg_left hqn1 (pow_nonneg (norm_nonneg _) _)
    _ = (2 * Real.exp (2 * Real.pi * |y.im|) + 1) * ‖qNom τ‖ ^ (n + 1) := by ring

private lemma summable_geom_qNom {τ : ℂ} (hτ : 0 < τ.im) (C : ℝ) :
    Summable (fun n : ℕ => C * ‖qNom τ‖ ^ (n + 1)) :=
  ((summable_geometric_of_lt_one (norm_nonneg _) (norm_qNom_lt_one hτ)).mul_left (C * ‖qNom τ‖)).congr
    fun n => by rw [pow_succ]; ring

private lemma summable_norm_prodErr {τ : ℂ} (hτ : 0 < τ.im) (y : ℂ) :
    Summable (fun n : ℕ => ‖prodErr τ y n‖) :=
  (summable_geom_qNom hτ _).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_prodErr_le hτ y)

def jacobiTail (τ y : ℂ) : ℂ := ∏' n : ℕ, (1 + prodErr τ y n)

def jacobiTheta (τ y : ℂ) : ℂ :=
  Complex.exp (-Complex.I * Real.pi * y) * (1 - Complex.exp (2 * Complex.I * Real.pi * y)) * jacobiTail τ y

lemma differentiable_jacobiTail {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (jacobiTail τ) := fun y₀ => by
  let R : ℝ := ‖y₀‖ + 1
  have hbd : ∀ᶠ n in atTop, ∀ y ∈ Metric.ball y₀ 1,
      ‖prodErr τ y n‖ ≤ (2 * Real.exp (2 * Real.pi * R) + 1) * ‖qNom τ‖ ^ (n + 1) :=
    Eventually.of_forall fun n y hy => by
      have him : |y.im| ≤ R := by
        have hd : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        linarith only [Complex.abs_im_le_norm y, norm_sub_norm_le y y₀, hd]
      exact (norm_prodErr_le hτ y n).trans (mul_le_mul_of_nonneg_right (by gcongr) (pow_nonneg (norm_nonneg _) _))
  have hdiff : ∀ n : ℕ, Differentiable ℂ (fun y => prodErr τ y n) := fun n => by unfold prodErr; fun_prop
  have hp := Summable.hasProdLocallyUniformlyOn_nat_one_add Metric.isOpen_ball (summable_geom_qNom hτ _) hbd
    (fun n => (hdiff n).continuous.continuousOn)
  have hfin : ∀ s : Finset ℕ, DifferentiableOn ℂ (fun y => ∏ i ∈ s, (1 + prodErr τ y i)) (Metric.ball y₀ 1) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp [differentiableOn_const]
    | @insert a s ha ih =>
      have h1 : DifferentiableOn ℂ (fun y => 1 + prodErr τ y a) (Metric.ball y₀ 1) :=
        ((differentiable_const (1 : ℂ)).add (hdiff a)).differentiableOn
      simpa [Finset.prod_insert ha] using h1.fun_mul ih
  exact (hp.differentiableOn (Eventually.of_forall hfin) Metric.isOpen_ball).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

lemma differentiable_jacobiTheta {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (jacobiTheta τ) := by
  have ht := differentiable_jacobiTail hτ; unfold jacobiTheta; fun_prop

lemma differentiable_oddTheta1 {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (oddTheta1 τ) := fun y₀ => by
  let R : ℝ := ‖y₀‖ + 1
  have hu : Summable (fun k : ℤ => ‖oddTheta1Term τ (-(R : ℂ) * Complex.I) k‖ +
      ‖oddTheta1Term τ ((R : ℂ) * Complex.I) k‖) :=
    (summable_norm_oddTheta1Term hτ _).add (summable_norm_oddTheta1Term hτ _)
  have hF_le : ∀ (k : ℤ) (y : ℂ), y ∈ Metric.ball y₀ 1 → ‖oddTheta1Term τ y k‖ ≤
      ‖oddTheta1Term τ (-(R : ℂ) * Complex.I) k‖ + ‖oddTheta1Term τ ((R : ℂ) * Complex.I) k‖ := fun k y hy => by
    have ⟨hlo, hhi⟩ := abs_le.mp (show |y.im| ≤ R by
      have hd : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      linarith only [Complex.abs_im_le_norm y, norm_sub_norm_le y y₀, hd])
    rcases le_or_gt 0 (2 * (k : ℝ) + 1) with hk | hk
    · refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _))
      rw [norm_oddTheta1Term, norm_oddTheta1Term, show (-(R : ℂ) * Complex.I).im = -R by simp]
      have hmul := mul_le_mul_of_nonneg_left hlo (mul_nonneg Real.pi_pos.le hk)
      exact Real.exp_le_exp.mpr (by linarith only [hmul])
    · refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
      rw [norm_oddTheta1Term, norm_oddTheta1Term, show ((R : ℂ) * Complex.I).im = R by simp]
      have hmul := mul_le_mul_of_nonneg_left hhi (show 0 ≤ -(Real.pi * (2 * (k : ℝ) + 1)) by nlinarith [Real.pi_pos, hk])
      exact Real.exp_le_exp.mpr (by linarith only [hmul])
  exact (differentiableOn_tsum_of_summable_norm hu (fun k => by unfold oddTheta1Term; fun_prop)
    Metric.isOpen_ball hF_le).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

lemma jacobiTheta_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (y : ℂ) :
    jacobiTheta τ y = 0 ↔ ∃ m n : ℤ, y = (m : ℂ) + (n : ℂ) * τ := by
  have hexp_iff : ∀ w : ℂ, Complex.exp (2 * Complex.I * Real.pi * w) = 1 ↔ ∃ m : ℤ, w = (m : ℂ) := fun w => by
    rw [Complex.exp_eq_one_iff]
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, mul_left_cancel₀ h2pi (by linear_combination hm)⟩,
      fun ⟨m, hm⟩ => ⟨m, by rw [hm]; ring⟩⟩
  have htail_zero : jacobiTail τ y = 0 ↔ ∃ n : ℕ, 1 + prodErr τ y n = 0 := ⟨fun h0 => by
    by_contra hall; push Not at hall
    exact tprod_one_add_ne_zero_of_summable hall (summable_norm_prodErr hτ y) h0,
    fun ⟨n, hn⟩ => tendsto_nhds_unique
      ((multipliable_one_add_of_summable (summable_norm_prodErr hτ y)).hasProd.tendsto_prod_nat)
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n + 1, fun N hN =>
        (Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) hn).symm⟩))⟩
  have hprod_eq : ∀ (s : ℂ) (n : ℕ), qNom τ ^ (n + 1) * Complex.exp (2 * Complex.I * Real.pi * s) =
      Complex.exp (2 * Complex.I * Real.pi * (s + ((n + 1 : ℕ) : ℂ) * τ)) := fun s n => by
    unfold qNom; rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  unfold jacobiTheta
  rw [mul_eq_zero, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), sub_eq_zero, eq_comm, htail_zero]
  constructor
  · rintro (h0 | ⟨n, hn⟩)
    · obtain ⟨m, hm⟩ := (hexp_iff y).mp h0; exact ⟨m, 0, by simp [hm]⟩
    · rw [one_add_prodErr, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hn
      rcases hn with h1 | h2
      · obtain ⟨m, hm⟩ := (hexp_iff _).mp (by rw [← hprod_eq y n]; exact h1.symm)
        exact ⟨m, -((n + 1 : ℕ) : ℤ), by push_cast at hm ⊢; linear_combination hm⟩
      · have h2' : qNom τ ^ (n + 1) * Complex.exp (2 * Complex.I * Real.pi * (-y)) = 1 := by simpa [mul_neg] using h2.symm
        obtain ⟨m, hm⟩ := (hexp_iff _).mp (by rw [← hprod_eq (-y) n]; exact h2')
        exact ⟨-m, ((n + 1 : ℕ) : ℤ), by push_cast at hm ⊢; linear_combination -hm⟩
  · rintro ⟨m, n, rfl⟩
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · right; refine ⟨(-n - 1).toNat, ?_⟩
      rw [one_add_prodErr, mul_eq_zero]; left; rw [sub_eq_zero, hprod_eq]
      have hcast : (((-n - 1).toNat + 1 : ℕ) : ℂ) = -(n : ℂ) := by exact_mod_cast (by omega : ((-n - 1).toNat + 1 : ℤ) = -n)
      rw [show (m : ℂ) + (n : ℂ) * τ + (((-n - 1).toNat + 1 : ℕ) : ℂ) * τ = (m : ℂ) by rw [hcast]; ring]
      exact ((hexp_iff _).mpr ⟨m, rfl⟩).symm
    · left; simpa using (hexp_iff (m : ℂ)).mpr ⟨m, rfl⟩
    · right; refine ⟨(n - 1).toNat, ?_⟩
      rw [one_add_prodErr, mul_eq_zero]; right
      rw [sub_eq_zero, show -2 * Complex.I * Real.pi * ((m : ℂ) + (n : ℂ) * τ) =
        2 * Complex.I * Real.pi * (-((m : ℂ) + (n : ℂ) * τ)) by ring, hprod_eq]
      have hcast : (((n - 1).toNat + 1 : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast (by omega : ((n - 1).toNat + 1 : ℤ) = n)
      rw [show -((m : ℂ) + (n : ℂ) * τ) + (((n - 1).toNat + 1 : ℕ) : ℂ) * τ = ((-m : ℤ) : ℂ) by rw [hcast]; push_cast; ring]
      exact ((hexp_iff _).mpr ⟨-m, rfl⟩).symm

lemma jacobiTheta_add_one (τ y : ℂ) : jacobiTheta τ (y + 1) = -jacobiTheta τ y := by
  have hz : Complex.exp (2 * Complex.I * Real.pi * (y + 1)) = Complex.exp (2 * Complex.I * Real.pi * y) := by
    rw [show 2 * Complex.I * Real.pi * (y + 1) = 2 * Complex.I * Real.pi * y + 2 * Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hzn : Complex.exp (-2 * Complex.I * Real.pi * (y + 1)) = Complex.exp (-2 * Complex.I * Real.pi * y) := by
    rw [show -2 * Complex.I * Real.pi * (y + 1) = -2 * Complex.I * Real.pi * y + (-1 : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hpre : Complex.exp (-Complex.I * Real.pi * (y + 1)) = -Complex.exp (-Complex.I * Real.pi * y) := by
    rw [show -Complex.I * Real.pi * (y + 1) = -Complex.I * Real.pi * y + -(Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  unfold jacobiTheta jacobiTail prodErr; simp only [hz, hzn, hpre]; ring

lemma jacobiTheta_add_tau {τ : ℂ} (hτ : 0 < τ.im) (y : ℂ) :
    jacobiTheta τ (y + τ) = -Complex.exp (-Complex.I * Real.pi * τ - 2 * Complex.I * Real.pi * y) * jacobiTheta τ y := by
  set z : ℂ := Complex.exp (2 * Complex.I * Real.pi * y)
  set z' : ℂ := Complex.exp (-2 * Complex.I * Real.pi * y)
  have hzz' : z * z' = 1 := by
    simp only [z, z', ← Complex.exp_add, show 2 * Complex.I * Real.pi * y + -2 * Complex.I * Real.pi * y = 0 by ring, Complex.exp_zero]
  have hzτ : Complex.exp (2 * Complex.I * Real.pi * (y + τ)) = qNom τ * z := by simp only [qNom, z, ← Complex.exp_add]; congr 1; ring
  have hzτ' : Complex.exp (-2 * Complex.I * Real.pi * (y + τ)) = (qNom τ)⁻¹ * z' := by
    simp only [qNom, z', ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have hqne : qNom τ ≠ 0 := Complex.exp_ne_zero _
  let P : ℕ → ℂ → ℂ := fun N w => (1 - Complex.exp (2 * Complex.I * Real.pi * w)) * ∏ k ∈ Finset.range N, (1 + prodErr τ w k)
  have hfin : ∀ N : ℕ, P (N + 1) (y + τ) * (1 - qNom τ ^ (N + 1) * z') = -z' * (1 - qNom τ ^ (N + 2) * z) * P (N + 1) y := fun N => by
    simp only [P, one_add_prodErr, hzτ, hzτ', Finset.prod_mul_distrib]
    have hA : (1 - qNom τ * z) * ∏ k ∈ Finset.range (N + 1), (1 - qNom τ ^ (k + 1) * (qNom τ * z)) =
        (1 - qNom τ ^ (N + 2) * z) * ∏ k ∈ Finset.range (N + 1), (1 - qNom τ ^ (k + 1) * z) := by
      have hr : ∏ k ∈ Finset.range (N + 1), (1 - qNom τ ^ (k + 1) * (qNom τ * z)) =
          ∏ k ∈ Finset.range (N + 1), (1 - qNom τ ^ (k + 1 + 1) * z) := Finset.prod_congr rfl fun k _ => by rw [pow_succ]; ring
      rw [hr, mul_comm, show 1 - qNom τ * z = 1 - qNom τ ^ (0 + 1) * z by simp,
        ← Finset.prod_range_succ' (fun k => 1 - qNom τ ^ (k + 1) * z) (N + 1), Finset.prod_range_succ]; ring
    have hB : (∏ k ∈ Finset.range (N + 1), (1 - qNom τ ^ (k + 1) * ((qNom τ)⁻¹ * z'))) * (1 - qNom τ ^ (N + 1) * z') =
        (1 - z') * ∏ k ∈ Finset.range (N + 1), (1 - qNom τ ^ (k + 1) * z') := by
      have hr : ∏ k ∈ Finset.range (N + 1), (1 - qNom τ ^ (k + 1) * ((qNom τ)⁻¹ * z')) =
          ∏ k ∈ Finset.range (N + 1), (1 - qNom τ ^ k * z') := Finset.prod_congr rfl fun k _ => by
        rw [pow_succ, mul_assoc, ← mul_assoc (qNom τ), mul_inv_cancel₀ hqne, one_mul]
      rw [hr, ← Finset.prod_range_succ (fun k => 1 - qNom τ ^ k * z') (N + 1), Finset.prod_range_succ', pow_zero, one_mul]; ring
    have h1z : 1 - z' = -z' * (1 - z) := by linear_combination -hzz'
    calc _ = ((1 - qNom τ * z) * ∏ k ∈ Finset.range (N + 1), (1 - qNom τ ^ (k + 1) * (qNom τ * z))) *
          ((∏ k ∈ Finset.range (N + 1), (1 - qNom τ ^ (k + 1) * ((qNom τ)⁻¹ * z'))) * (1 - qNom τ ^ (N + 1) * z')) := by ring
      _ = ((1 - qNom τ ^ (N + 2) * z) * ∏ k ∈ Finset.range (N + 1), (1 - qNom τ ^ (k + 1) * z)) *
          ((1 - z') * ∏ k ∈ Finset.range (N + 1), (1 - qNom τ ^ (k + 1) * z')) := by rw [hA, hB]
      _ = _ := by rw [h1z]; ring
  have hP_lim : ∀ w, Tendsto (fun N => P (N + 1) w) atTop (𝓝 ((1 - Complex.exp (2 * Complex.I * Real.pi * w)) * jacobiTail τ w)) := fun w =>
    (((multipliable_one_add_of_summable (summable_norm_prodErr hτ w)).hasProd.tendsto_prod_nat).comp (tendsto_add_atTop_nat 1)).const_mul _
  have hq0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_qNom_lt_one hτ)
  have h1 : Tendsto (fun N : ℕ => 1 - qNom τ ^ (N + 1) * z') atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((hq0.comp (tendsto_add_atTop_nat 1)).mul_const z')
  have h2 : Tendsto (fun N : ℕ => 1 - qNom τ ^ (N + 2) * z) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((hq0.comp (tendsto_add_atTop_nat 2)).mul_const z)
  have htail_eq : (1 - Complex.exp (2 * Complex.I * Real.pi * (y + τ))) * jacobiTail τ (y + τ) =
      -z' * ((1 - Complex.exp (2 * Complex.I * Real.pi * y)) * jacobiTail τ y) := by
    simpa using tendsto_nhds_unique ((hP_lim (y + τ)).mul h1) (((h2.const_mul (-z')).mul (hP_lim y)).congr fun N => (hfin N).symm)
  have hexp : Complex.exp (-Complex.I * Real.pi * (y + τ)) * (-z') =
      -Complex.exp (-Complex.I * Real.pi * τ - 2 * Complex.I * Real.pi * y) * Complex.exp (-Complex.I * Real.pi * y) := by
    simp only [z', mul_neg, neg_mul, ← Complex.exp_add]; congr 2; ring
  unfold jacobiTheta; rw [mul_assoc, htail_eq, ← mul_assoc, hexp]; ring

lemma deriv_jacobiTheta_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : deriv (jacobiTheta τ) 0 ≠ 0 := by
  have htail0 : jacobiTail τ 0 ≠ 0 := tprod_one_add_ne_zero_of_summable (fun n => by
    rw [one_add_prodErr]; simp only [mul_zero, Complex.exp_zero, mul_one, mul_ne_zero_iff]
    have hne : 1 - qNom τ ^ (n + 1) ≠ 0 := fun h => by
      have hlt : ‖qNom τ ^ (n + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (norm_qNom_lt_one hτ) (Nat.succ_ne_zero n)
      rw [show qNom τ ^ (n + 1) = 1 from (sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
    exact ⟨hne, hne⟩) (summable_norm_prodErr hτ 0)
  have h1 : HasDerivAt (fun y : ℂ => 1 - Complex.exp (2 * Complex.I * Real.pi * y)) (-(2 * Complex.I * Real.pi)) 0 := by
    simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub
      (show HasDerivAt (fun y : ℂ => 2 * Complex.I * Real.pi * y) (2 * Complex.I * Real.pi) 0 by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 * Complex.I * Real.pi)).cexp
  have h2 : DifferentiableAt ℂ (fun y : ℂ => Complex.exp (-Complex.I * Real.pi * y) * jacobiTail τ y) 0 :=
    (by fun_prop : DifferentiableAt ℂ (fun y : ℂ => Complex.exp (-Complex.I * Real.pi * y)) 0).mul (differentiable_jacobiTail hτ 0)
  have hprod : HasDerivAt (fun y : ℂ => (1 - Complex.exp (2 * Complex.I * Real.pi * y)) *
      (Complex.exp (-Complex.I * Real.pi * y) * jacobiTail τ y)) (-(2 * Complex.I * Real.pi) * jacobiTail τ 0) 0 := by
    simpa using h1.fun_mul h2.hasDerivAt
  rw [show jacobiTheta τ = fun y => (1 - Complex.exp (2 * Complex.I * Real.pi * y)) *
      (Complex.exp (-Complex.I * Real.pi * y) * jacobiTail τ y) from funext fun y => by unfold jacobiTheta; ring, hprod.deriv]
  exact mul_ne_zero (neg_ne_zero.mpr (by simp [Real.pi_ne_zero, Complex.I_ne_zero])) htail0

end BridgeClosure

end
