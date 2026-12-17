module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Unconditional Integral & Complex Weierstrass Curve Lifting

Unconditionally lifts any smooth affine Weierstrass curve `W` (`W.Δ ≠ 0`) over:
1. Any prime field `𝔽_p = ZMod p` to an integral Weierstrass curve `W̃` over `ℤ` (`lift_weierstrass_prime`),
2. Any finite extension `𝔽_p[T]/(f)` (`f` monic irreducible) to an integral Weierstrass curve `W̃`
   over `R = ℤ[T]/(f̃)` (`lift_weierstrass_extension`),

equipped with a reduction homomorphism `red : R →+* K` (`W̃.map red = W`, `red W̃.Δ = W.Δ ≠ 0`)
and an injective complex embedding `emb : R →+* ℂ` yielding a smooth complex elliptic curve
`(W̃.map emb).Δ ≠ 0`.
-/

namespace BridgeClosure
open Polynomial

/-! ### Part 1: Lifting over Prime Fields `𝔽_p = ZMod p` -/

/-- Canonical integer lift of a Weierstrass curve over `ZMod p`. -/
def liftWeierstrassPrime {p : ℕ} (W : WeierstrassCurve (ZMod p)) : WeierstrassCurve ℤ :=
  ⟨(W.a₁.val : ℤ), (W.a₂.val : ℤ), (W.a₃.val : ℤ), (W.a₄.val : ℤ), (W.a₆.val : ℤ)⟩

/-- **Prime-Field Weierstrass Lift**: every smooth Weierstrass curve over `ZMod p` lifts to `ℤ`
with reduction recovering `W` and smooth complex base change `(W̃.map emb).Δ ≠ 0`. -/
theorem lift_weierstrass_prime {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))
    (hΔ : W.Δ ≠ 0) :
    let W_lift := liftWeierstrassPrime W
    W_lift.map (Int.castRingHom (ZMod p)) = W ∧
    (Int.castRingHom (ZMod p)) W_lift.Δ = W.Δ ∧
    (W_lift.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
  intro W_lift
  have hmap : W_lift.map (Int.castRingHom (ZMod p)) = W := by
    cases W; simp [W_lift, liftWeierstrassPrime, WeierstrassCurve.map]
  have hredΔ : (Int.castRingHom (ZMod p)) W_lift.Δ = W.Δ := by rw [← WeierstrassCurve.map_Δ, hmap]
  have hΔZ : W_lift.Δ ≠ 0 := fun h0 => hΔ (by rw [← hredΔ, h0, map_zero])
  exact ⟨hmap, hredΔ, by rw [WeierstrassCurve.map_Δ]; exact Int.cast_ne_zero.mpr hΔZ⟩

/-! ### Part 2: Lifting over Finite Extensions `𝔽_p[T]/(f)` -/

/-- Coefficient-wise `ZMod.val` lift of a polynomial `f ∈ (ZMod p)[X]` to `ℤ[X]`. -/
noncomputable def liftPolyInt {p : ℕ} (f : Polynomial (ZMod p)) : Polynomial ℤ :=
  f.sum fun k c => Polynomial.monomial k (c.val : ℤ)

private lemma coeff_liftPolyInt {p : ℕ} (f : Polynomial (ZMod p)) (k : ℕ) :
    (liftPolyInt f).coeff k = ((f.coeff k).val : ℤ) := by
  classical
  unfold liftPolyInt
  rw [Polynomial.sum_def, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hk : k ∈ f.support
  · rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (fun h => absurd hk h)]; simp
  · rw [Finset.sum_eq_zero fun b hb => by have hne : b ≠ k := fun heq => hk (heq ▸ hb); simp [hne],
      Polynomial.notMem_support_iff.mp hk, ZMod.val_zero, Nat.cast_zero]

private lemma map_liftPolyInt {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) :
    (liftPolyInt f).map (Int.castRingHom (ZMod p)) = f := by
  ext k; simp [Polynomial.coeff_map, coeff_liftPolyInt]

private lemma natDegree_liftPolyInt {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) :
    (liftPolyInt f).natDegree = f.natDegree := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [coeff_liftPolyInt, Polynomial.coeff_eq_zero_of_natDegree_lt hn, ZMod.val_zero, Nat.cast_zero]
  · conv_lhs => rw [← map_liftPolyInt f]
    exact Polynomial.natDegree_map_le (f := Int.castRingHom (ZMod p)) (p := liftPolyInt f)

private lemma monic_liftPolyInt {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)} (hf : f.Monic) :
    (liftPolyInt f).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_liftPolyInt, coeff_liftPolyInt,
    hf.coeff_natDegree, ZMod.val_one, Nat.cast_one]

private lemma irreducible_liftPolyInt {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf_monic : f.Monic) (hf_irred : Irreducible f) : Irreducible (liftPolyInt f) := by
  set fZ := liftPolyInt f
  have hfZ_monic : fZ.Monic := monic_liftPolyInt hf_monic
  have hmap : fZ.map (Int.castRingHom (ZMod p)) = f := map_liftPolyInt f
  refine ⟨fun hu => hf_irred.not_isUnit (hmap ▸ hu.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))), ?_⟩
  intro g h hgh
  have hlead : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hgh, hfZ_monic.leadingCoeff]
  have hf_eq : f = g.map (Int.castRingHom (ZMod p)) * h.map (Int.castRingHom (ZMod p)) := by
    rw [← Polynomial.map_mul, ← hgh, hmap]
  have hunit_of_map : ∀ q : Polynomial ℤ, IsUnit q.leadingCoeff →
      IsUnit (q.map (Int.castRingHom (ZMod p))) → IsUnit q := fun q hql hqm => by
    have hqlne : (q.leadingCoeff : ZMod p) ≠ 0 := by
      rcases Int.isUnit_iff.mp hql with h1 | h1 <;> simp [h1]
    have hdeg0 : q.natDegree = 0 := by
      have hnz : (q.map (Int.castRingHom (ZMod p))).coeff q.natDegree ≠ 0 := by rw [Polynomial.coeff_map]; exact hqlne
      have hle := Polynomial.le_natDegree_of_ne_zero hnz; have h2 := Polynomial.natDegree_eq_zero_of_isUnit hqm; omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, show q.coeff 0 = q.leadingCoeff by rw [Polynomial.leadingCoeff, hdeg0]]
    exact hql.map Polynomial.C
  rcases hf_irred.isUnit_or_isUnit hf_eq with hg | hh
  · left; exact hunit_of_map g (isUnit_iff_exists_inv.mpr ⟨h.leadingCoeff, hlead⟩) hg
  · right; exact hunit_of_map h (isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, by linear_combination hlead⟩) hh

private lemma irreducible_liftPolyInt_rat {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf_monic : f.Monic) (hf_irred : Irreducible f) :
    Irreducible ((liftPolyInt f).map (Int.castRingHom ℚ)) := by
  have h1 := ((monic_liftPolyInt hf_monic).isPrimitive.irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)).mp (irreducible_liftPolyInt hf_monic hf_irred)
  have hring : algebraMap ℤ ℚ = Int.castRingHom ℚ := by ext; simp
  rwa [hring] at h1

/-- **Finite-Extension Weierstrass Lift**: for any monic irreducible `f ∈ (ZMod p)[X]` and any
smooth Weierstrass curve `W` over `K = (ZMod p)[X]/(f)`, there is an integral lift `W̃` over
`R = ℤ[X]/(f̃)` with a reduction `red : R →+* K` (`W̃.map red = W`, `red W̃.Δ = W.Δ`) and an
injective complex embedding `emb : R →+* ℂ` such that `(W̃.map emb).Δ ≠ 0`. -/
theorem lift_weierstrass_extension {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf_monic : f.Monic) (hf_irred : Irreducible f)
    (W : WeierstrassCurve (Polynomial (ZMod p) ⧸ Ideal.span {f})) (hΔ : W.Δ ≠ 0) :
    let fZ := liftPolyInt f
    let R := Polynomial ℤ ⧸ Ideal.span {fZ}
    ∃ (W_lift : WeierstrassCurve R) (red : R →+* Polynomial (ZMod p) ⧸ Ideal.span {f})
      (emb : R →+* ℂ),
      W_lift.map red = W ∧ red W_lift.Δ = W.Δ ∧ Function.Injective emb ∧
      (W_lift.map emb).Δ ≠ 0 := by
  intro fZ R
  have hfZ_monic : fZ.Monic := monic_liftPolyInt hf_monic
  have hmap_fZ : fZ.map (Int.castRingHom (ZMod p)) = f := map_liftPolyInt f
  let redRaw : Polynomial ℤ →+* Polynomial (ZMod p) ⧸ Ideal.span {f} :=
    (Ideal.Quotient.mk (Ideal.span {f})).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
  have hred_ker : ∀ g ∈ Ideal.span ({fZ} : Set (Polynomial ℤ)), redRaw g = 0 := fun g hg => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
    simp [redRaw, hmap_fZ]
  let red : R →+* Polynomial (ZMod p) ⧸ Ideal.span {f} := Ideal.Quotient.lift _ redRaw hred_ker
  have hred_surj : Function.Surjective red := fun y => by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (liftPolyInt g), ?_⟩
    change redRaw (liftPolyInt g) = Ideal.Quotient.mk (Ideal.span {f}) g
    simp [redRaw, map_liftPolyInt]
  obtain ⟨a₁', ha₁⟩ := hred_surj W.a₁; obtain ⟨a₂', ha₂⟩ := hred_surj W.a₂
  obtain ⟨a₃', ha₃⟩ := hred_surj W.a₃; obtain ⟨a₄', ha₄⟩ := hred_surj W.a₄
  obtain ⟨a₆', ha₆⟩ := hred_surj W.a₆
  let W_lift : WeierstrassCurve R := ⟨a₁', a₂', a₃', a₄', a₆'⟩
  have hWmap : W_lift.map red = W := by cases W; simp [W_lift, WeierstrassCurve.map, ha₁, ha₂, ha₃, ha₄, ha₆]
  have hredΔ : red W_lift.Δ = W.Δ := by rw [← WeierstrassCurve.map_Δ, hWmap]
  have hf_pos : 0 < f.natDegree := by
    by_contra h0; push Not at h0
    have hdeg0 : f.natDegree = 0 := Nat.eq_zero_of_le_zero h0
    have hc : f.coeff 0 = 1 := by have := hf_monic.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg0] at this
    exact hf_irred.not_isUnit (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_one]; exact isUnit_one)
  have hfC_deg : 0 < (fZ.map (Int.castRingHom ℂ)).degree := by
    rw [Polynomial.degree_eq_natDegree (hfZ_monic.map (Int.castRingHom ℂ)).ne_zero,
      hfZ_monic.natDegree_map (Int.castRingHom ℂ), natDegree_liftPolyInt]
    exact_mod_cast hf_pos
  obtain ⟨α, hα⟩ := Complex.exists_root hfC_deg
  let embRaw : Polynomial ℤ →+* ℂ := Polynomial.eval₂RingHom (Int.castRingHom ℂ) α
  have hcomp : (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext; simp
  have hemb_ker : ∀ g ∈ Ideal.span ({fZ} : Set (Polynomial ℤ)), embRaw g = 0 := fun g hg => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
    simp [map_mul, (by simpa [embRaw, Polynomial.eval_map] using hα : embRaw fZ = 0)]
  let emb : R →+* ℂ := Ideal.Quotient.lift _ embRaw hemb_ker
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]; intro x hx; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hgα : Polynomial.eval₂ (Rat.castHom ℂ) α (g.map (Int.castRingHom ℚ)) = 0 := by
      rw [Polynomial.eval₂_map, hcomp]; exact hx
    have hfQα : Polynomial.eval₂ (Rat.castHom ℂ) α ((liftPolyInt f).map (Int.castRingHom ℚ)) = 0 := by
      rw [Polynomial.eval₂_map, hcomp]; simpa [fZ, Polynomial.eval_map] using hα
    have hdvdQ : fZ.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
      rcases (irreducible_liftPolyInt_rat hf_monic hf_irred).isCoprime_or_dvd (g.map (Int.castRingHom ℚ)) with
        ⟨u, v, huv⟩ | hdvd
      · exfalso; have hev := congrArg (Polynomial.eval₂ (Rat.castHom ℂ) α) huv
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hfQα, hgα,
          mul_zero, add_zero] at hev; exact zero_ne_one hev
      · exact hdvd
    set r := g %ₘ fZ
    have hr_eq : g = r + fZ * (g /ₘ fZ) := (Polynomial.modByMonic_add_div g fZ).symm
    have hrQ_dvd : fZ.map (Int.castRingHom ℚ) ∣ r.map (Int.castRingHom ℚ) := by
      have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) hr_eq
      rw [Polynomial.map_add, Polynomial.map_mul] at h1; rw [h1] at hdvdQ
      exact (dvd_add_left (dvd_mul_right _ _)).mp hdvdQ
    have hrQ0 : r.map (Int.castRingHom ℚ) = 0 := by
      by_contra hne
      have hlt : (r.map (Int.castRingHom ℚ)).degree < (fZ.map (Int.castRingHom ℚ)).degree := by
        rw [Polynomial.degree_map_eq_of_injective Int.cast_injective,
          Polynomial.degree_map_eq_of_injective Int.cast_injective]
        exact Polynomial.degree_modByMonic_lt g hfZ_monic
      exact not_lt_of_ge (Polynomial.degree_le_of_dvd hrQ_dvd hne) hlt
    have hr0 : r = 0 := Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hrQ0)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      ⟨g /ₘ fZ, by rw [← zero_add (fZ * (g /ₘ fZ)), ← hr0, ← hr_eq]⟩)
  have hΔR : W_lift.Δ ≠ 0 := fun h0 => hΔ (by rw [← hredΔ, h0, map_zero])
  exact ⟨W_lift, red, emb, hWmap, hredΔ, hemb_inj, by
    rw [WeierstrassCurve.map_Δ]; exact fun h0 => hΔR (hemb_inj (h0.trans (map_zero emb).symm))⟩

end BridgeClosure

end
