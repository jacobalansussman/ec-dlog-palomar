module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Barrier 2: Hyperbola Convexity Wall & Polytope Facet Lower Bound

Establishes an unconditional geometric barrier showing that the divisor hyperbola
`{(i, k) ∈ ℤ² : i * k ≥ N}` over the dyadic band `i ∈ [M, 2M]` (with `M^3 ≤ N`) cannot be
carved by fewer than `(M + 1) / 10 = Ω(N^{1/3})` linear half-space inequalities:

1. **`hyperbola_convexity_gap` (Theorem F2a):** Discrete second difference of `N / i` exceeds `2`.
2. **`single_halfspace_hyperbola_card_le_ten` (Theorem F2b):** Any affine minorant
   `ℓ(i) = α * i + β ≤ ⌈N / i⌉` on `[M, 2M]` satisfies `ℓ(i) > ⌈N / i⌉ - 1` at `≤ 10` integers.
3. **`hyperbola_polytope_facet_lb` (Theorem F2c):** Any `K`-facet half-space family separating
   `i * k ≥ N` from `i * k ≤ N - 1` across `i ∈ [M, 2M]` satisfies `M + 1 ≤ 10 * K`.
-/

namespace ECDlogPalomar.FactoringBarriers

/-- **Theorem F2a (Discrete Convexity Gap of the Divisor Hyperbola):**
On the dyadic band `M ≤ i_m - h < i_m + h ≤ 2M` with `10 ≤ M`, `M ^ 3 ≤ N`, and `5 ≤ h`,
the midpoint secant excess of `x ↦ N / x` strictly exceeds `2`. -/
theorem hyperbola_convexity_gap
    {N M i_m h : ℕ} (hM : 10 ≤ M) (hN : M ^ 3 ≤ N)
    (hlo : M + h ≤ i_m) (hhi : i_m + h ≤ 2 * M) (hh : 5 ≤ h) :
    ((N : ℝ) / ((i_m : ℝ) - (h : ℝ)) + (N : ℝ) / ((i_m : ℝ) + (h : ℝ))) / 2 -
      (N : ℝ) / (i_m : ℝ) > 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlo' : (M : ℝ) + (h : ℝ) ≤ (i_m : ℝ) := by exact_mod_cast hlo
  have hsub_pos : (0 : ℝ) < (i_m : ℝ) - (h : ℝ) := by linarith
  have hadd_pos : (0 : ℝ) < (i_m : ℝ) + (h : ℝ) := by
    have : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    linarith
  have him_pos : (0 : ℝ) < (i_m : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < (i_m : ℝ) * (((i_m : ℝ) - (h : ℝ)) * ((i_m : ℝ) + (h : ℝ))) :=
    mul_pos him_pos (mul_pos hsub_pos hadd_pos)
  have halg :
      ((N : ℝ) / ((i_m : ℝ) - (h : ℝ)) + (N : ℝ) / ((i_m : ℝ) + (h : ℝ))) / 2 -
        (N : ℝ) / (i_m : ℝ) =
      (N : ℝ) * (h : ℝ) ^ 2 /
        ((i_m : ℝ) * (((i_m : ℝ) - (h : ℝ)) * ((i_m : ℝ) + (h : ℝ)))) := by
    field_simp; ring
  rw [halg, gt_iff_lt, lt_div_iff₀ hden_pos]
  have him_le : (i_m : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : i_m ≤ 2 * M)
  have hN_ge : (M : ℝ) ^ 3 ≤ (N : ℝ) := by exact_mod_cast hN
  have hh_ge : (5 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hprod_le : ((i_m : ℝ) - (h : ℝ)) * ((i_m : ℝ) + (h : ℝ)) ≤ (i_m : ℝ) ^ 2 := by nlinarith
  have hden_le :
      (i_m : ℝ) * (((i_m : ℝ) - (h : ℝ)) * ((i_m : ℝ) + (h : ℝ))) ≤ 8 * (M : ℝ) ^ 3 := by
    have h1 : (i_m : ℝ) * (((i_m : ℝ) - (h : ℝ)) * ((i_m : ℝ) + (h : ℝ))) ≤ (i_m : ℝ) ^ 3 := by
      nlinarith
    have h2 : (i_m : ℝ) ^ 3 ≤ (2 * (M : ℝ)) ^ 3 := by gcongr
    linarith [show (2 * (M : ℝ)) ^ 3 = 8 * (M : ℝ) ^ 3 by ring]
  have hnum_ge : 25 * (M : ℝ) ^ 3 ≤ (N : ℝ) * (h : ℝ) ^ 2 := by
    have hsq : (25 : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
    have : (0 : ℝ) ≤ (M : ℝ) ^ 3 := by positivity
    nlinarith
  have : (0 : ℝ) < (M : ℝ) ^ 3 := by positivity
  linarith

private lemma same_parity_tight_dist_lt_ten
    {N M : ℕ} (hM : 10 ≤ M) (hN : M ^ 3 ≤ N) (α β : ℝ)
    (h_le : ∀ i ∈ Finset.Icc M (2 * M), α * (i : ℝ) + β ≤ (⌈(N : ℝ) / (i : ℝ)⌉ : ℝ))
    {i₁ i₂ : ℕ} (hi₁ : i₁ ∈ Finset.Icc M (2 * M)) (hi₂ : i₂ ∈ Finset.Icc M (2 * M))
    (ht₁ : (⌈(N : ℝ) / (i₁ : ℝ)⌉ : ℝ) - 1 < α * (i₁ : ℝ) + β)
    (ht₂ : (⌈(N : ℝ) / (i₂ : ℝ)⌉ : ℝ) - 1 < α * (i₂ : ℝ) + β)
    (hpar : i₁ % 2 = i₂ % 2) :
    i₂ < i₁ + 10 := by
  by_contra hge
  push Not at hge
  simp only [Finset.mem_Icc] at hi₁ hi₂
  let h : ℕ := (i₂ - i₁) / 2
  let i_m : ℕ := (i₁ + i₂) / 2
  have him_mem : i_m ∈ Finset.Icc M (2 * M) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsub_cast : (i_m : ℝ) - (h : ℝ) = (i₁ : ℝ) := by
    have : (i_m : ℝ) = (i₁ : ℝ) + (h : ℝ) := by exact_mod_cast (by omega : i_m = i₁ + h)
    linarith
  have hadd_cast : (i_m : ℝ) + (h : ℝ) = (i₂ : ℝ) := by
    exact_mod_cast (by omega : i_m + h = i₂)
  have hmid_lin : α * (i_m : ℝ) + β = ((α * (i₁ : ℝ) + β) + (α * (i₂ : ℝ) + β)) / 2 := by
    have h2 : (2 : ℝ) * (i_m : ℝ) = (i₁ : ℝ) + (i₂ : ℝ) := by
      exact_mod_cast (by omega : 2 * i_m = i₁ + i₂)
    have hdiv : (i_m : ℝ) = ((i₁ : ℝ) + (i₂ : ℝ)) / 2 := by linarith
    rw [hdiv]; ring
  have hc₁ : (N : ℝ) / (i₁ : ℝ) ≤ (⌈(N : ℝ) / (i₁ : ℝ)⌉ : ℝ) := Int.le_ceil _
  have hc₂ : (N : ℝ) / (i₂ : ℝ) ≤ (⌈(N : ℝ) / (i₂ : ℝ)⌉ : ℝ) := Int.le_ceil _
  have hcm : (⌈(N : ℝ) / (i_m : ℝ)⌉ : ℝ) < (N : ℝ) / (i_m : ℝ) + 1 := Int.ceil_lt_add_one _
  have hle_m := h_le i_m him_mem
  have hgap := hyperbola_convexity_gap hM hN (by omega : M + h ≤ i_m)
    (by omega : i_m + h ≤ 2 * M) (by omega : 5 ≤ h)
  rw [hsub_cast, hadd_cast] at hgap
  linarith

private lemma same_parity_subset_card_le_five
    (T : Finset ℕ) (r : ℕ) (hpar : ∀ i ∈ T, i % 2 = r)
    (hdiam : ∀ i₁ ∈ T, ∀ i₂ ∈ T, i₂ < i₁ + 10) : T.card ≤ 5 := by
  by_cases hne : T.Nonempty
  · let a := T.min' hne
    have ha_mem : a ∈ T := Finset.min'_mem T hne
    have hsub : T ⊆ (Finset.range 5).image (fun j => a + 2 * j) := by
      intro x hx
      have hax : a ≤ x := Finset.min'_le T x hx
      have hlt : x < a + 10 := hdiam a ha_mem x hx
      have hmod : x % 2 = a % 2 := (hpar x hx).trans (hpar a ha_mem).symm
      exact Finset.mem_image.mpr ⟨(x - a) / 2, Finset.mem_range.mpr (by omega), by omega⟩
    calc
      T.card ≤ ((Finset.range 5).image (fun j => a + 2 * j)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range 5).card := Finset.card_image_le
      _ = 5 := Finset.card_range 5
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- **Theorem F2b (Single Half-Space Hyperbola Contact Bound `≤ 10`):**
Any affine linear function `ℓ(i) = α * i + β` bounded above by `⌈N / i⌉` on `[M, 2M]`
(with `10 ≤ M`, `M ^ 3 ≤ N`) satisfies `ℓ(i) > ⌈N / i⌉ - 1` at most `10` integers. -/
theorem single_halfspace_hyperbola_card_le_ten
    {N M : ℕ} (hM : 10 ≤ M) (hN : M ^ 3 ≤ N) (α β : ℝ)
    (h_le : ∀ i ∈ Finset.Icc M (2 * M), α * (i : ℝ) + β ≤ (⌈(N : ℝ) / (i : ℝ)⌉ : ℝ)) :
    ((Finset.Icc M (2 * M)).filter
      (fun i : ℕ => (⌈(N : ℝ) / (i : ℝ)⌉ : ℝ) - 1 < α * (i : ℝ) + β)).card ≤ 10 := by
  classical
  let S : Finset ℕ := (Finset.Icc M (2 * M)).filter
    (fun i : ℕ => (⌈(N : ℝ) / (i : ℝ)⌉ : ℝ) - 1 < α * (i : ℝ) + β)
  change S.card ≤ 10
  have hsplit : (S.filter (fun i => i % 2 = 0)).card +
      (S.filter (fun i => ¬ i % 2 = 0)).card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun i => i % 2 = 0)
  have heven : (S.filter (fun i => i % 2 = 0)).card ≤ 5 := by
    refine same_parity_subset_card_le_five _ 0 (fun i hi => (Finset.mem_filter.mp hi).2)
      fun i₁ hi₁ i₂ hi₂ => ?_
    have hm₁ := Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1
    have hm₂ := Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1
    exact same_parity_tight_dist_lt_ten hM hN α β h_le hm₁.1 hm₂.1 hm₁.2 hm₂.2
      ((Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm)
  have hodd : (S.filter (fun i => ¬ i % 2 = 0)).card ≤ 5 := by
    refine same_parity_subset_card_le_five _ 1
      (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega) fun i₁ hi₁ i₂ hi₂ => ?_
    have hm₁ := Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1
    have hm₂ := Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1
    have hp₁ := (Finset.mem_filter.mp hi₁).2; have hp₂ := (Finset.mem_filter.mp hi₂).2
    exact same_parity_tight_dist_lt_ten hM hN α β h_le hm₁.1 hm₂.1 hm₁.2 hm₂.2 (by omega)
  omega

/-- **Theorem F2c (Unconditional Polytope Facet Lower Bound `M + 1 ≤ 10 * K`):**
Any family of `K` linear half-spaces separating `{(i, k) ∈ ℤ² : i * k ≥ N}` from
`{(i, k) ∈ ℤ² : i * k ≤ N - 1}` across all `i ∈ Finset.Icc M (2 * M)` (with `10 ≤ M`,
`M ^ 3 ≤ N`) satisfies `M + 1 ≤ 10 * K`. -/
theorem hyperbola_polytope_facet_lb
    {N M K : ℕ} (hM : 10 ≤ M) (hN : M ^ 3 ≤ N)
    (a b c : Fin K → ℝ)
    (h_in : ∀ i ∈ Finset.Icc M (2 * M), ∀ k : ℤ, (N : ℤ) ≤ (i : ℤ) * k →
      ∀ j : Fin K, 0 ≤ a j * (i : ℝ) + b j * (k : ℝ) + c j)
    (h_out : ∀ i ∈ Finset.Icc M (2 * M), ∀ k : ℤ, (i : ℤ) * k ≤ (N : ℤ) - 1 →
      ∃ j : Fin K, a j * (i : ℝ) + b j * (k : ℝ) + c j < 0) :
    M + 1 ≤ 10 * K := by
  classical
  let A : Fin K → Finset ℕ := fun j =>
    (Finset.Icc M (2 * M)).filter fun i : ℕ =>
      a j * (i : ℝ) + b j * ((⌈(N : ℝ) / (i : ℝ)⌉ : ℝ) - 1) + c j < 0
  have hceil_in : ∀ i ∈ Finset.Icc M (2 * M), (N : ℤ) ≤ (i : ℤ) * ⌈(N : ℝ) / (i : ℝ)⌉ := by
    intro i hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := by
      have := (Finset.mem_Icc.mp hi).1; exact_mod_cast (by omega : 0 < i)
    have h1 : (N : ℝ) ≤ (i : ℝ) * (⌈(N : ℝ) / (i : ℝ)⌉ : ℝ) :=
      (div_le_iff₀' hi_pos).mp (Int.le_ceil _)
    exact_mod_cast h1
  have hceil_out : ∀ i ∈ Finset.Icc M (2 * M),
      (i : ℤ) * (⌈(N : ℝ) / (i : ℝ)⌉ - 1) ≤ (N : ℤ) - 1 := by
    intro i hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := by
      have := (Finset.mem_Icc.mp hi).1; exact_mod_cast (by omega : 0 < i)
    have hlt : (⌈(N : ℝ) / (i : ℝ)⌉ : ℝ) - 1 < (N : ℝ) / (i : ℝ) := by
      linarith [Int.ceil_lt_add_one ((N : ℝ) / (i : ℝ))]
    have hint : (i : ℤ) * (⌈(N : ℝ) / (i : ℝ)⌉ - 1) < (N : ℤ) := by
      exact_mod_cast (lt_div_iff₀' hi_pos).mp hlt
    omega
  have hcover : Finset.Icc M (2 * M) ⊆ Finset.univ.biUnion A := by
    intro i hi
    obtain ⟨j, hj⟩ := h_out i hi (⌈(N : ℝ) / (i : ℝ)⌉ - 1) (hceil_out i hi)
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
    push_cast at hj; exact hj
  have hcard_le : ∀ j : Fin K, (A j).card ≤ 10 := by
    intro j
    by_cases hne : (A j).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_mem := (Finset.mem_filter.mp hi₀).1
      have hi₀_lt := (Finset.mem_filter.mp hi₀).2
      have hi₀_ge := h_in i₀ hi₀_mem ⌈(N : ℝ) / (i₀ : ℝ)⌉ (hceil_in i₀ hi₀_mem) j
      have hb_pos : 0 < b j := by linarith
      have h_le : ∀ i ∈ Finset.Icc M (2 * M),
          (-(a j) / b j) * (i : ℝ) + (-(c j) / b j) ≤ (⌈(N : ℝ) / (i : ℝ)⌉ : ℝ) := by
        intro i hi
        have hge := h_in i hi ⌈(N : ℝ) / (i : ℝ)⌉ (hceil_in i hi) j
        have h2 : (-(a j * (i : ℝ) + c j)) / b j ≤ (⌈(N : ℝ) / (i : ℝ)⌉ : ℝ) :=
          (div_le_iff₀' hb_pos).mpr (by linarith)
        linarith [show (-(a j * (i : ℝ) + c j)) / b j =
          (-(a j) / b j) * (i : ℝ) + (-(c j) / b j) by ring]
      have hsub : A j ⊆ (Finset.Icc M (2 * M)).filter
          (fun i : ℕ => (⌈(N : ℝ) / (i : ℝ)⌉ : ℝ) - 1 <
            (-(a j) / b j) * (i : ℝ) + (-(c j) / b j)) := by
        intro i hi
        have hm := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨hm.1, ?_⟩
        have h2 : (⌈(N : ℝ) / (i : ℝ)⌉ : ℝ) - 1 < (-(a j * (i : ℝ) + c j)) / b j :=
          (lt_div_iff₀' hb_pos).mpr (by linarith [hm.2])
        linarith [show (-(a j * (i : ℝ) + c j)) / b j =
          (-(a j) / b j) * (i : ℝ) + (-(c j) / b j) by ring]
      exact (Finset.card_le_card hsub).trans
        (single_halfspace_hyperbola_card_le_ten hM hN (-(a j) / b j) (-(c j) / b j) h_le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc
    M + 1 = (Finset.Icc M (2 * M)).card := by rw [Nat.card_Icc]; omega
    _ ≤ (Finset.univ.biUnion A).card := Finset.card_le_card hcover
    _ ≤ ∑ j : Fin K, (A j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin K, 10 := Finset.sum_le_sum fun j _ => hcard_le j
    _ = 10 * K := by simp [mul_comm]

end ECDlogPalomar.FactoringBarriers
end
