module

public import ECDlogPalomar.ECSolve.Specification
public import ECDlogPalomar.CMCollapse.HeegnerUnits
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Subexponential CM-Overhead Absorption & Discriminant Growth Crossover (`L[1/2, 2]`)

Proves directly against `ECSolve.Specification.rate`:
1. `cm_overhead_preserves_rate` & `cm_subexp_overhead_rate_two`: any multiplicative CM overhead
   `M q ≥ 1` with `log (M q) / √(log q * log (log q)) → 0` preserves `ECSolve.Specification.rate _ 2`;
2. `heegner_and_fixed_cm_single_sum_rate_two`: any constant overhead `C ≥ 1` (covering all 9 Heegner
   discriminants and any fixed small `h(D)` family) preserves `L_q[1/2, 2]`;
3. `cm_disc_growth_crossover` & `cm_disc_sqrt_log_crossover`: growing discriminants
   `|D(q)| = exp(o(√(log q · log log q)))` (in particular `|D(q)| = exp(K √(log q))`) with
   polynomial class-number / CRT overhead `C · |D(q)|^α` still preserve `ECSolve.Specification.rate _ 2`.
-/

namespace CMCollapse

open Filter Real

noncomputable section

/-- The `L_q[1/2, ·]` scaling denominator `√(log q * log (log q))`. -/
def cmLScale (q : ℕ) : ℝ := √(log (q : ℝ) * log (log (q : ℝ)))

/-- Ceiling-adjusted clock applying multiplicative CM overhead `M` to a base clock. -/
def cmClock (baseClock : ℕ → ℕ) (M : ℕ → ℝ) (q : ℕ) : ℕ :=
  ⌈M q * (baseClock q : ℝ)⌉₊

private theorem cmLScale_atTop : Tendsto cmLScale atTop atTop := by
  have hlog : Tendsto (fun q : ℕ => log (q : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_sqrt_atTop.comp (hlog.atTop_mul_atTop₀ (tendsto_log_atTop.comp hlog))

private theorem const_div_cmLScale_zero (a : ℝ) :
    Tendsto (fun q : ℕ => a / cmLScale q) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop cmLScale_atTop

/-- Any positive rate `ECSolve.Specification.rate baseClock c` implies `1 ≤ baseClock q` eventually. -/
private theorem eventually_one_le_of_rate_pos {baseClock : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c) (hrate : ECSolve.Specification.rate baseClock c) :
    ∀ᶠ q in atTop, (1 : ℝ) ≤ (baseClock q : ℝ) := by
  have hscale : ∀ᶠ q in atTop, 0 < cmLScale q :=
    cmLScale_atTop.eventually (eventually_gt_atTop 0)
  have hgt : ∀ᶠ q in atTop, c / 2 < log (baseClock q : ℝ) / cmLScale q :=
    hrate.1.eventually (Ioi_mem_nhds (by linarith only [hc]))
  filter_upwards [hscale, hgt] with q hq hrat
  have hlogpos : 0 < log (baseClock q : ℝ) := by
    have hmul : (c / 2) * cmLScale q < log (baseClock q : ℝ) := (lt_div_iff₀ hq).mp hrat
    have : 0 < (c / 2) * cmLScale q := by positivity
    linarith only [hmul, this]
  by_contra hlt
  have hzero : baseClock q = 0 := by
    have hnat : baseClock q < 1 := by exact_mod_cast lt_of_not_ge hlt
    omega
  simp [hzero] at hlogpos

/-- General subexponential CM-overhead absorption for any positive `L[1/2, c]` rate. -/
theorem cm_overhead_preserves_rate {baseClock : ℕ → ℕ} {c : ℝ} {M : ℕ → ℝ}
    (hc : 0 < c)
    (hbase : ECSolve.Specification.rate baseClock c)
    (hM_ge : ∀ᶠ q in atTop, 1 ≤ M q)
    (hM_sub : Tendsto (fun q => log (M q) / cmLScale q) atTop (nhds 0)) :
    ECSolve.Specification.rate (cmClock baseClock M) c := by
  have hscale : ∀ᶠ q in atTop, 0 < cmLScale q :=
    cmLScale_atTop.eventually (eventually_gt_atTop 0)
  have hb1 : ∀ᶠ q in atTop, (1 : ℝ) ≤ (baseClock q : ℝ) :=
    eventually_one_le_of_rate_pos hc hbase
  have hbase1 : Tendsto (fun q => log (baseClock q : ℝ) / cmLScale q) atTop (nhds c) := hbase.1
  have hlo_lim : Tendsto (fun q => log (baseClock q : ℝ) / cmLScale q + log (M q) / cmLScale q)
      atTop (nhds c) := by
    simpa [add_zero] using hbase1.add hM_sub
  have hhi_lim : Tendsto (fun q =>
      log 2 / cmLScale q + (log (baseClock q : ℝ) / cmLScale q + log (M q) / cmLScale q))
      atTop (nhds c) := by
    simpa [zero_add] using (const_div_cmLScale_zero (log 2)).add hlo_lim
  have htend : Tendsto (fun q => log (cmClock baseClock M q : ℝ) / cmLScale q) atTop (nhds c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [hscale, hM_ge, hb1] with q hq hMq hbq
      have hprod_pos : 0 < M q * (baseClock q : ℝ) := by positivity
      have hceil_ge : M q * (baseClock q : ℝ) ≤ (cmClock baseClock M q : ℝ) :=
        Nat.le_ceil _
      have hlog_le : log (M q * (baseClock q : ℝ)) ≤ log (cmClock baseClock M q : ℝ) :=
        log_le_log hprod_pos hceil_ge
      rw [log_mul (by positivity) (by positivity)] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hq.le
      rw [add_div] at hdiv
      linarith only [hdiv]
    · filter_upwards [hscale, hM_ge, hb1] with q hq hMq hbq
      have hprod_ge1 : 1 ≤ M q * (baseClock q : ℝ) := one_le_mul_of_one_le_of_one_le hMq hbq
      have hceil_pos : (0 : ℝ) < (cmClock baseClock M q : ℝ) :=
        lt_of_lt_of_le (by positivity : (0 : ℝ) < M q * (baseClock q : ℝ)) (Nat.le_ceil _)
      have hceil_le : (cmClock baseClock M q : ℝ) ≤ 2 * (M q * (baseClock q : ℝ)) := by
        have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ M q * (baseClock q : ℝ))
        unfold cmClock
        linarith only [hlt, hprod_ge1]
      have hlog_le : log (cmClock baseClock M q : ℝ) ≤ log (2 * (M q * (baseClock q : ℝ))) :=
        log_le_log hceil_pos hceil_le
      rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity)] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hq.le
      rw [add_div, add_div] at hdiv
      linarith only [hdiv]
  refine ⟨htend, fun ε hε => ?_⟩
  have hlt : ∀ᶠ q in atTop, log (cmClock baseClock M q : ℝ) / cmLScale q < c + ε :=
    htend.eventually (Iio_mem_nhds (by linarith only [hε]))
  filter_upwards [hscale, hM_ge, hb1, hlt] with q hq hMq hbq hrat
  have hceil_pos : (0 : ℝ) < (cmClock baseClock M q : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < M q * (baseClock q : ℝ)) (Nat.le_ceil _)
  have hlog : log (cmClock baseClock M q : ℝ) ≤ (c + ε) * cmLScale q :=
    ((div_lt_iff₀ hq).mp hrat).le
  exact (log_le_iff_le_exp hceil_pos).mp hlog

/-- **Subexponential CM-Overhead Absorption at Rate 2 (`cm_subexp_overhead_rate_two`):** -/
theorem cm_subexp_overhead_rate_two {baseClock : ℕ → ℕ} {M : ℕ → ℝ}
    (hbase : ECSolve.Specification.rate baseClock 2)
    (hM_ge : ∀ᶠ q in atTop, 1 ≤ M q)
    (hM_sub : Tendsto (fun q => log (M q) / cmLScale q) atTop (nhds 0)) :
    ECSolve.Specification.rate (cmClock baseClock M) 2 :=
  cm_overhead_preserves_rate (by norm_num) hbase hM_ge hM_sub

/-- **All 9 Heegner & Fixed Small-`h(D)` Constant-Overhead Rate 2:**
Any constant CM overhead `C ≥ 1` (covering all 9 Heegner discriminants and any fixed small `h(D)`
family) preserves `ECSolve.Specification.rate _ 2`. -/
theorem heegner_and_fixed_cm_single_sum_rate_two {baseClock : ℕ → ℕ} {C : ℝ}
    (hC : 1 ≤ C) (hbase : ECSolve.Specification.rate baseClock 2) :
    ECSolve.Specification.rate (cmClock baseClock (fun _ => C)) 2 :=
  cm_subexp_overhead_rate_two hbase (Eventually.of_forall fun _ => hC)
    (const_div_cmLScale_zero (log C))

/-- Specialization indexing the constant overhead explicitly by any Heegner discriminant `h`. -/
theorem heegner_disc_single_sum_rate_two (h : HeegnerDisc) {baseClock : ℕ → ℕ} {C : ℝ}
    (hC : 1 ≤ C) (hbase : ECSolve.Specification.rate baseClock 2) :
    ECSolve.Specification.rate
      (cmClock baseClock (fun _ => C * (h.unitOrder : ℝ))) 2 := by
  have hu : (1 : ℝ) ≤ (h.unitOrder : ℝ) := by
    cases h <;> norm_num [HeegnerDisc.unitOrder]
  exact heegner_and_fixed_cm_single_sum_rate_two (one_le_mul_of_one_le_of_one_le hC hu) hbase

/-- **Growing Discriminant Crossover (`cm_disc_growth_crossover`):**
If `|D(q)| = exp(o(√(log q · log log q)))`, then any polynomial CM overhead `C · |D(q)|^α`
(`C ≥ 1`, `α ≥ 0`, e.g., class number `h(D) = O(|D|^{1/2} log |D|)` and CRT/splitting overhead)
preserves `ECSolve.Specification.rate _ 2`. -/
theorem cm_disc_growth_crossover {baseClock : ℕ → ℕ} {D : ℕ → ℝ} {C α : ℝ}
    (hC : 1 ≤ C) (hα : 0 ≤ α)
    (hbase : ECSolve.Specification.rate baseClock 2)
    (hD_ge : ∀ᶠ q in atTop, 1 ≤ D q)
    (hD_sub : Tendsto (fun q => log (D q) / cmLScale q) atTop (nhds 0)) :
    ECSolve.Specification.rate (cmClock baseClock (fun q => C * (D q) ^ α)) 2 := by
  refine cm_subexp_overhead_rate_two hbase ?_ ?_
  · filter_upwards [hD_ge] with q hDq
    exact one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hDq hα)
  · have hlim : Tendsto (fun q => log C / cmLScale q + α * (log (D q) / cmLScale q))
        atTop (nhds 0) := by
      simpa [mul_zero, add_zero] using (const_div_cmLScale_zero (log C)).add (hD_sub.const_mul α)
    refine hlim.congr' ?_
    filter_upwards [hD_ge] with q hDq
    have hDpos : 0 < D q := lt_of_lt_of_le zero_lt_one hDq
    rw [log_mul (by linarith only [hC]) (rpow_pos_of_pos hDpos α).ne', log_rpow hDpos,
      add_div, mul_div_assoc]

/-- Concrete crossover family `|D(q)| = exp(K √(log q))` (`0 ≤ K`) automatically satisfies
`log |D(q)| / √(log q · log log q) → 0` and preserves `ECSolve.Specification.rate _ 2`. -/
theorem cm_disc_sqrt_log_crossover {baseClock : ℕ → ℕ} {C α K : ℝ}
    (hC : 1 ≤ C) (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hbase : ECSolve.Specification.rate baseClock 2) :
    ECSolve.Specification.rate
      (cmClock baseClock (fun q => C * (exp (K * √(log (q : ℝ)))) ^ α)) 2 := by
  refine cm_disc_growth_crossover hC hα hbase ?_ ?_
  · exact Eventually.of_forall fun q => Real.one_le_exp (mul_nonneg hK (sqrt_nonneg _))
  · have hll : Tendsto (fun q : ℕ => √(log (log (q : ℝ)))) atTop atTop :=
      tendsto_sqrt_atTop.comp
        (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    have hlim : Tendsto (fun q : ℕ => K / √(log (log (q : ℝ)))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hll
    refine hlim.congr' ?_
    have hlog1 : ∀ᶠ q : ℕ in atTop, 1 < log (q : ℝ) :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1)
    filter_upwards [hlog1] with q hq
    have hq0 : 0 ≤ log (q : ℝ) := by linarith only [hq]
    have hsq_pos : 0 < √(log (q : ℝ)) := sqrt_pos.mpr (by linarith only [hq])
    rw [log_exp, cmLScale, sqrt_mul hq0, mul_comm (√(log (q : ℝ))),
      mul_div_mul_right K _ hsq_pos.ne']

end

end CMCollapse

end
