module

public import ECDlogPalomar.BridgeClosure.OddThetaZeroLocus
public import ECDlogPalomar.BridgeClosure.ComplexProbeUnconditional_P1
public import ECDlogPalomar.LHalf2.ThetaUniformization_P2
public import ECDlogPalomar.LHalf2.HyperplaneRecovery

@[expose] public section

/-!
# Unconditional Complex Blind Probe & Zero-Bridge ECDLP Recovery

Defines the 100% blind complex 4-fold odd-theta probe `complexBlindProbe` taking ONLY
`(τ, ℓ, a₀, b₀, P, Q, r, z)` — never the secret `x` or lattice matrix `M`.

Proves unconditionally (zero `FourfoldSumBridge`, zero axioms):
1. `complexBlindProbe_eq_zero_iff`: for `0 < τ.im`, `P = 1/ℓ`, `Q = x_int/ℓ`,
   `complexBlindProbe τ ℓ a₀ b₀ P Q r z = 0 ↔ z ∈ zeroUnion (M mod r)`.
2. `complex_blind_probe_recovers_x`: enumerating hyperplanes inside
   `{z | complexBlindProbe ... z = 0}` over primes `R` with `∏ r > 2(1 + 4ℓ)^4`
   uniquely recovers the secret discrete logarithm `x ∈ ZMod ℓ`.
-/

noncomputable section
namespace BridgeClosure
open Complex Real LHalf2 LHalf2.ThetaUniformization
open scoped Matrix

/-- Even integer lift of `c : ZMod ℓ`: for odd `ℓ`, `evenLift c` is always even and reduces to `c`. -/
def evenLift {ℓ : ℕ} (c : ZMod ℓ) : ℤ :=
  if c.val % 2 = 0 then (c.val : ℤ) else (c.val : ℤ) + (ℓ : ℤ)

private lemma even_evenLift {ℓ : ℕ} (hℓ : Odd ℓ) (c : ZMod ℓ) : Even (evenLift c) := by
  obtain ⟨t, ht⟩ := hℓ; unfold evenLift; split_ifs with h
  · exact ⟨(c.val / 2 : ℕ), by omega⟩
  · exact ⟨((c.val + ℓ) / 2 : ℕ), by omega⟩

private lemma intCast_evenLift {ℓ : ℕ} [NeZero ℓ] (c : ZMod ℓ) : (evenLift c : ZMod ℓ) = c := by
  unfold evenLift; split_ifs <;> simp

/-- Blind complex generators `u_blind, v_blind` built purely from `(a₀, b₀, P, Q)` without `x`. -/
def uBlind (ℓ : ℕ) (a₀ b₀ : ZMod ℓ) (P Q : ℂ) (i : Fin 4) : ℂ :=
  (evenLift (e₁ a₀ b₀ i) : ℂ) * P + (evenLift (d₂ a₀ b₀ i) : ℂ) * Q

def vBlind (ℓ : ℕ) (a₀ b₀ : ZMod ℓ) (P Q : ℂ) (i : Fin 4) : ℂ :=
  (evenLift (e₂ a₀ b₀ i) : ℂ) * P - (evenLift (d₁ a₀ b₀ i) : ℂ) * Q

/-- **100% Blind Complex 4-Fold Odd-Theta Probe**: takes only `(τ, ℓ, a₀, b₀, P, Q, r, z)`. -/
def complexBlindProbe (τ : ℂ) (ℓ : ℕ) (a₀ b₀ : ZMod ℓ) (P Q : ℂ) (r : ℕ) (z : Fin 4 → ZMod r) : ℂ :=
  ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range ℓ,
    oddTheta4 τ (fun i => ((z i).val : ℂ) / (r : ℂ) + (j : ℂ) * uBlind ℓ a₀ b₀ P Q i + (k : ℂ) * vBlind ℓ a₀ b₀ P Q i)

/-- **Unconditional Complex Blind Probe Zero-Locus Theorem**:
`complexBlindProbe τ ℓ a₀ b₀ P Q r z = 0 ↔ z ∈ zeroUnion (M mod r)`. -/
theorem complexBlindProbe_eq_zero_iff {ℓ r : ℕ} [Fact ℓ.Prime] [Fact r.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) {x : ZMod ℓ} {x_int : ℤ}
    (hx : (x_int : ZMod ℓ) = x) {τ P Q : ℂ} (hτ : 0 < τ.im)
    (hP : P = 1 / (ℓ : ℂ)) (hQ : Q = (x_int : ℂ) / (ℓ : ℂ))
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x)
    (z : Fin 4 → ZMod r) :
    complexBlindProbe τ ℓ a₀ b₀ P Q r z = 0 ↔
      z ∈ zeroUnion (M.map (Int.cast : ℤ → ZMod r)) := by
  have hℓodd : Odd ℓ := (Fact.out : ℓ.Prime).odd_of_ne_two hodd
  have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hrne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero
  let u_int : Fin 4 → ℤ := fun i => evenLift (e₁ a₀ b₀ i) + x_int * evenLift (d₂ a₀ b₀ i)
  let v_int : Fin 4 → ℤ := fun i => evenLift (e₂ a₀ b₀ i) - x_int * evenLift (d₁ a₀ b₀ i)
  have hu : ∀ i, (u_int i : ZMod ℓ) = uVec a₀ b₀ x i := fun i => by simp [u_int, uVec, intCast_evenLift, hx]
  have hv : ∀ i, (v_int i : ZMod ℓ) = vVec a₀ b₀ x i := fun i => by simp [v_int, vVec, intCast_evenLift, hx]
  have hsign : ∀ j k : ℕ, (-1 : ℂ) ^ (∑ i : Fin 4, ((j : ℤ) * u_int i + (k : ℤ) * v_int i)) = 1 :=
    fun j k => by
      have hev : Even (∑ i : Fin 4, ((j : ℤ) * u_int i + (k : ℤ) * v_int i)) := by
        refine Finset.even_sum _ fun i _ => Even.add (Even.mul_left ?_ _) (Even.mul_left ?_ _)
        · exact (even_evenLift hℓodd _).add ((even_evenLift hℓodd _).mul_left _)
        · exact (even_evenLift hℓodd _).sub ((even_evenLift hℓodd _).mul_left _)
      obtain ⟨t, ht⟩ := hev
      rw [ht, ← two_mul, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  let Z : Fin 4 → ℂ := fun i => ((z i).val : ℂ) / ((ℓ : ℂ) * (r : ℂ))
  have hprobe_eq : complexBlindProbe τ ℓ a₀ b₀ P Q r z =
      ((ℓ : ℂ) ^ 2) * signM M *
        ∏ i : Fin 4, oddTheta1 ((ℓ : ℂ) * τ) ((ℓ : ℂ) * ∑ j : Fin 4, (M i j : ℂ) * Z j) := by
    rw [← plane_sum_oddTheta4_factor hodd hab x hu hv hMtM hMMt hrows hker hτ Z]
    unfold complexBlindProbe
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hsign j k, one_mul]; congr 1; funext i
    simp only [Z, uBlind, vBlind, u_int, v_int, hP, hQ]
    push_cast; field_simp [hℓne, hrne]; ring
  have hℓτ : 0 < ((ℓ : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr (Fact.out : ℓ.Prime).pos) hτ
  rw [hprobe_eq, mul_eq_zero, or_iff_right (mul_ne_zero (pow_ne_zero 2 hℓne) (signM_ne_zero M)),
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, zeroUnion, Set.mem_ofPred_eq]
  refine exists_congr fun i => ?_
  rw [oddTheta1_eq_zero_iff _ hℓτ]
  have hval : (ℓ : ℂ) * ∑ j : Fin 4, (M i j : ℂ) * Z j =
      ((∑ j : Fin 4, M i j * ((z j).val : ℤ) : ℤ) : ℂ) / (r : ℂ) := by
    simp only [Z, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by field_simp [hℓne, hrne]
  rw [hval]
  constructor
  · rintro ⟨m, n, hmn⟩
    have him := congrArg Complex.im hmn
    have hlim : (((∑ j : Fin 4, M i j * ((z j).val : ℤ) : ℤ) : ℂ) / (r : ℂ)).im = 0 := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_im]
    rw [hlim, Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero] at him
    have hnZ : n = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp him.symm).resolve_right hℓτ.ne')
    rw [hnZ, Int.cast_zero, zero_mul, add_zero, div_eq_iff hrne] at hmn
    have hdvd : (r : ℤ) ∣ ∑ j : Fin 4, M i j * ((z j).val : ℤ) :=
      ⟨m, Int.cast_injective (α := ℂ) (by simpa [mul_comm] using hmn)⟩
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hdvd
    simpa [dotProduct, Matrix.map_apply, ZMod.natCast_zmod_val] using h0
  · intro hz0
    have h0 : ((∑ j : Fin 4, M i j * ((z j).val : ℤ) : ℤ) : ZMod r) = 0 := by
      simpa [dotProduct, Matrix.map_apply, ZMod.natCast_zmod_val] using hz0
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp h0
    refine ⟨m, 0, ?_⟩; rw [Int.cast_zero, zero_mul, add_zero, div_eq_iff hrne]
    exact_mod_cast (by linear_combination hm : ∑ j : Fin 4, M i j * ((z j).val : ℤ) = m * (r : ℤ))

/-- A hyperplane normal `w ≠ 0` detected blindly inside `{z | complexBlindProbe ... z = 0}`. -/
def isBlindHyperplane (τ : ℂ) (ℓ : ℕ) (a₀ b₀ : ZMod ℓ) (P Q : ℂ) (r : ℕ) (w : Fin 4 → ZMod r) : Prop :=
  w ≠ 0 ∧ ∀ z : Fin 4 → ZMod r, w ⬝ᵥ z = 0 → complexBlindProbe τ ℓ a₀ b₀ P Q r z = 0

/-- Blind mod-`r` invariant polynomial built purely from 4 pairwise non-collinear normals `w`. -/
def blindMvPolyMod (ℓ r : ℕ) (w : Fin 4 → (Fin 4 → ZMod r)) :
    Polynomial (MvPolynomial (Fin 4) (ZMod r)) :=
  ∏ i : Fin 4,
    (Polynomial.X - Polynomial.C
      (MvPolynomial.C ((ℓ : ZMod r) * (w i ⬝ᵥ w i)⁻¹) *
        (∑ j : Fin 4, MvPolynomial.C (w i j) * MvPolynomial.X j) ^ 2))

private lemma blindMvPolyMod_eq_invPolyFMv {ℓ r : ℕ} [Fact ℓ.Prime] [Fact r.Prime]
    (hr4 : 4 < r) (hrℓ : r ≠ ℓ) {M : Matrix (Fin 4) (Fin 4) ℤ} (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    {w : Fin 4 → (Fin 4 → ZMod r)}
    (hw : ∀ i, w i ≠ 0 ∧ {z : Fin 4 → ZMod r | w i ⬝ᵥ z = 0} ⊆ zeroUnion (M.map (Int.cast : ℤ → ZMod r)))
    (hnc : ∀ i j : Fin 4, i ≠ j → ∀ c : ZMod r, w i ≠ c • w j) :
    blindMvPolyMod ℓ r w = (invPolyFMv (R := ℤ) M).map (MvPolynomial.map (Int.castRingHom (ZMod r))) := by
  have hmatch : ∀ i : Fin 4, ∃ σi : Fin 4, ∃ c : ZMod r, c ≠ 0 ∧
      w i = c • (M.map (Int.cast : ℤ → ZMod r)) σi := fun i =>
    hyperplane_in_union_four hr4 hrℓ hMMt (hw i).1 (hw i).2
  choose σ c hc hwc using hmatch
  have hσinj : Function.Injective σ := fun i j hij => by
    by_contra hne
    exact hnc i j hne (c i * (c j)⁻¹) (by rw [hwc i, hwc j, hij, smul_smul, mul_assoc, inv_mul_cancel₀ (hc j), mul_one])
  have hσbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσinj
  unfold blindMvPolyMod invPolyFMv
  rw [Polynomial.map_prod]
  refine Fintype.prod_bijective σ hσbij _ _ fun i => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  congr 2
  have hsq := (projective_normal_sq_form hrℓ hMMt (hc i) (hwc i)).1
  have hℓr : (ℓ : ZMod r) ≠ 0 := natCast_ne_zero_of_ne_prime hrℓ
  have hlin : ∑ j : Fin 4, MvPolynomial.C (w i j) * MvPolynomial.X j =
      MvPolynomial.C (c i) * ∑ j : Fin 4, MvPolynomial.C ((M (σ i) j : ℤ) : ZMod r) * MvPolynomial.X j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    have hj : w i j = c i * ((M (σ i) j : ℤ) : ZMod r) := by simpa [Matrix.map_apply] using congrFun (hwc i) j
    rw [hj, map_mul, mul_assoc]
  rw [hlin, mul_pow, ← mul_assoc, ← map_pow, ← map_mul, hsq]
  have hcancel : (ℓ : ZMod r) * (c i ^ 2 * (ℓ : ZMod r))⁻¹ * c i ^ 2 = 1 := by
    field_simp [hc i, hℓr]
  rw [hcancel, map_one, one_mul, map_pow, map_sum]
  refine congrArg (· ^ 2) (Finset.sum_congr rfl fun j _ => by simp)

/-- **Unconditional Zero-Bridge Complex ECDLP Recovery Theorem**:
Using ONLY the blind probe `complexBlindProbe τ ℓ a₀ b₀ P Q` across primes `R` with
`∏ r ∈ R, r > 2 * (1 + 4ℓ)^4` (with ZERO `FourfoldSumBridge` and ZERO custom axioms):
1. For each `r ∈ R`, there exist 4 pairwise non-collinear blind hyperplane normals `w r`.
2. For ANY such family `w`, there is a unique bounded integer polynomial `F_int` matching
   `blindMvPolyMod ℓ r (w r)` for all `r ∈ R`, and evaluating `F_int` at `Z = uVec a₀ b₀ X₀`
   mod `ℓ` equals `Y^4` if and only if `X₀ = x`. -/
theorem complex_blind_probe_recovers_x {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) {x : ZMod ℓ} {x_int : ℤ}
    (hx : (x_int : ZMod ℓ) = x) {τ P Q : ℂ} (hτ : 0 < τ.im)
    (hP : P = 1 / (ℓ : ℂ)) (hQ : Q = (x_int : ℂ) / (ℓ : ℂ))
    {R : Finset ℕ} (hR : ∀ r ∈ R, r.Prime ∧ 4 < r ∧ r ≠ ℓ)
    (hprod : 2 * (1 + 4 * ℓ) ^ 4 < ∏ r ∈ R, r) :
    (∀ r ∈ R, ∃ w : Fin 4 → (Fin 4 → ZMod r),
      (∀ i, isBlindHyperplane τ ℓ a₀ b₀ P Q r (w i)) ∧
      (∀ i j : Fin 4, i ≠ j → ∀ c : ZMod r, w i ≠ c • w j)) ∧
    (∀ w : ∀ r : ℕ, Fin 4 → (Fin 4 → ZMod r),
      (∀ r ∈ R, (∀ i, isBlindHyperplane τ ℓ a₀ b₀ P Q r (w r i)) ∧
        (∀ i j : Fin 4, i ≠ j → ∀ c : ZMod r, w r i ≠ c • w r j)) →
      ∃! F_int : Polynomial (MvPolynomial (Fin 4) ℤ),
        (∀ k α, |(F_int.coeff k).coeff α| ≤ (1 + 4 * (ℓ : ℤ)) ^ 4) ∧
        (∀ r ∈ R, F_int.map (MvPolynomial.map (Int.castRingHom (ZMod r))) = blindMvPolyMod ℓ r (w r)) ∧
        (∀ X₀ : ZMod ℓ,
          F_int.map (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod ℓ)) (uVec a₀ b₀ X₀)) =
            Polynomial.X ^ 4 ↔ X₀ = x)) := by
  obtain ⟨M, hMtM, hMMt, hrows, hker⟩ := minkowski_orthogonal_basis hodd hab x
  refine ⟨fun r hr => ?_, fun w hw => ?_⟩
  · have : Fact r.Prime := ⟨(hR r hr).1⟩
    refine ⟨fun i => (M.map (Int.cast : ℤ → ZMod r)) i, fun i => ⟨?_, fun z hz => ?_⟩, fun i j hij c heq => ?_⟩
    · intro h0
      dsimp only at h0
      have hdot := row_dot_self_zmod (r := r) hMMt i
      rw [h0, zero_dotProduct] at hdot
      exact natCast_ne_zero_of_ne_prime (hR r hr).2.2 hdot.symm
    · exact (complexBlindProbe_eq_zero_iff hodd hab hx hτ hP hQ hMtM hMMt hrows hker z).mpr ⟨i, hz⟩
    · have hli := rows_linearIndependent_zmod (r := r) (hR r hr).2.2 hMMt
      have h0 : ∑ k : Fin 4, (if k = i then (1 : ZMod r) else if k = j then -c else 0) •
          (M.map (Int.cast : ℤ → ZMod r)) k = 0 := by
        rw [Finset.sum_eq_add i j hij (fun k _ ⟨hki, hkj⟩ => by simp [hki, hkj])
          (fun hi => absurd (Finset.mem_univ i) hi) (fun hj => absurd (Finset.mem_univ j) hj)]
        simp [hij.symm, heq]
      have hci := Fintype.linearIndependent_iff.mp hli _ h0 i
      simp at hci
  · refine ⟨invPolyFMv (R := ℤ) M, ⟨fun k α => invPolyFMv_coeff_abs_le hMMt k α, fun r hr => ?_, fun X₀ => ?_⟩, ?_⟩
    · have : Fact r.Prime := ⟨(hR r hr).1⟩
      refine (blindMvPolyMod_eq_invPolyFMv (hR r hr).2.1 (hR r hr).2.2 hMMt (fun i => ⟨((hw r hr).1 i).1, fun z hz =>
        (complexBlindProbe_eq_zero_iff hodd hab hx hτ hP hQ hMtM hMMt hrows hker z).mp (((hw r hr).1 i).2 z hz)⟩)
        (hw r hr).2).symm
    · have heval : (invPolyFMv (R := ℤ) M).map (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod ℓ)) (uVec a₀ b₀ X₀)) =
          invPolyF M (uVec a₀ b₀ X₀) := by
        unfold invPolyFMv invPolyF
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun i _ => by
          rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          simp [map_pow, map_sum, map_mul]
      rw [heval]; exact invPolyF_uVec_eq_X_pow_four_iff hodd hab x X₀ hker
    · rintro F' ⟨hbd', hmod', _⟩
      ext k α
      refine int_eq_of_mod_primes (B := (1 + 4 * ℓ) ^ 4)
        (by push_cast; exact hbd' k α) (by push_cast; exact invPolyFMv_coeff_abs_le hMMt k α)
        (fun r hr => (hR r hr).1) hprod fun r hr => ?_
      have : Fact r.Prime := ⟨(hR r hr).1⟩
      have heq := (hmod' r hr).trans (blindMvPolyMod_eq_invPolyFMv (hR r hr).2.1 (hR r hr).2.2 hMMt
        (fun i => ⟨((hw r hr).1 i).1, fun z hz =>
          (complexBlindProbe_eq_zero_iff hodd hab hx hτ hP hQ hMtM hMMt hrows hker z).mp (((hw r hr).1 i).2 z hz)⟩)
        (hw r hr).2)
      have hc := congrArg (fun P => (P.coeff k).coeff α) heq
      simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hc

end BridgeClosure

end
