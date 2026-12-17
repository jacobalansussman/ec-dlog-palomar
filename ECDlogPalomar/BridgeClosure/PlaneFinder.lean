module

public import ECDlogPalomar.LHalf2.SumOfTwoSquares
public import ECDlogPalomar.LHalf2.HyperplaneRecovery
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.SumTwoSquares

@[expose] public section

/-!
# Deterministic Isotropic Plane Finder & 9-Point Univariate Lagrange Recovery

Formalizes Section 23.1 and the 9-point univariate recovery of `F(Y, u(X))`:
1. **Norm-one halving in `𝔽_ℓ[i]` (`ℓ ≡ 3 [MOD 4]`):** explicit `c = 2 + z + z⁻¹` identity,
   nonvanishing of `c` off `z = -1`, and preservation of the loop invariant across the
   deterministic halving step starting from `z₀ = i`.
2. **Sum-of-two-squares reduction (`ℓ ≡ 1 [MOD 4]`):** for any prime `ℓ` and integers
   `a^2 + b^2 = ℓ`, `(b : ZMod ℓ) ≠ 0` and `a₀ = a * b⁻¹` satisfies `a₀^2 + 0^2 = -1`.
3. **9-point univariate Lagrange recovery:** each coefficient `F_u_coeff x s k` has
   `natDegree ≤ 8`, so evaluating `invPolyF M (uVec a₀ b₀ t)` at `t ∈ {0, …, 8}` uniquely
   recovers `F_u_coeff x s k` and `F_u_poly x s` via `Lagrange.interpolate`.
-/

namespace BridgeClosure
open LHalf2
open scoped Matrix

/-! ### Part 1: Deterministic Norm-One Halving in `𝔽_ℓ[i]` (`ℓ ≡ 3 [MOD 4]`) -/

/-- Inverse `z⁻¹ = z̄` for norm-one elements in `𝔽_ℓ[i] ≃ ZMod ℓ × ZMod ℓ`. -/
def gInv {ℓ : ℕ} (z : ZMod ℓ × ZMod ℓ) : ZMod ℓ × ZMod ℓ := gConj z

lemma gMul_gInv_of_gNorm_one {ℓ : ℕ} {z : ZMod ℓ × ZMod ℓ} (hz : gNorm z = 1) :
    gMul z (gInv z) = gOne := by rw [gInv, gMul_gConj, hz]; rfl

/-- Explicit `c = 2 + z + z⁻¹` halving identity in `𝔽_ℓ[i]`. -/
theorem norm_one_halving_c_eq {ℓ : ℕ} (z : ZMod ℓ × ZMod ℓ) :
    gAdd (2, 0) (gAdd z (gInv z)) = (doublingC z, 0) :=
  doublingC_eq_trace z

/-- For odd prime `ℓ` and norm-one `z ≠ (-1, 0)`, `c = 2 + z + z⁻¹ ≠ 0`. -/
theorem doublingC_ne_zero_of_ne_neg_one {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {z : ZMod ℓ × ZMod ℓ} (hz : gNorm z = 1) (hne : z ≠ (-1, 0)) : doublingC z ≠ 0 := by
  intro hc
  have hz1 : z.1 = -1 := by
    have hmul : (2 : ZMod ℓ) * (1 + z.1) = 0 := by simp only [doublingC] at hc; linear_combination hc
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hmul).resolve_left (two_ne_zero_zmod hodd))
  have hz2 : z.2 = 0 := by
    simp only [gNorm, hz1, neg_sq, one_pow] at hz
    exact eq_zero_of_pow_eq_zero (by linear_combination hz : z.2 ^ 2 = 0)
  exact hne (Prod.ext hz1 hz2)

/-- Complete deterministic halving step for `ℓ ≡ 3 [MOD 4]`: starting from any norm-one `z`
with `z ≠ gOne` and `z ≠ (-1, 0)`, setting `c = 2 + z + z⁻¹`, `r = c ^ ((ℓ + 1) / 4)`,
`w = (1 + z) / r` either halves the argument while preserving the loop invariant
`(gNorm w = 1 ∧ gMul w w = z ∧ w ≠ gOne ∧ w ≠ (-1, 0))` or yields `w.1^2 + w.2^2 = -1`. -/
theorem deterministic_halving_step_mod3 {ℓ : ℕ} [Fact ℓ.Prime] (hmod : ℓ % 4 = 3)
    {z : ZMod ℓ × ZMod ℓ} (hz : gNorm z = 1) (hne1 : z ≠ gOne) (hneneg1 : z ≠ (-1, 0)) :
    let r := doublingC z ^ ((ℓ + 1) / 4)
    let w := gScale r⁻¹ (gAdd gOne z)
    (gNorm w = 1 ∧ gMul w w = z ∧ w ≠ gOne ∧ w ≠ (-1, 0)) ∨ (w.1 ^ 2 + w.2 ^ 2 = -1) := by
  have hc : doublingC z ≠ 0 := doublingC_ne_zero_of_ne_neg_one (by omega) hz hneneg1
  rcases deterministic_doubling_dichotomy hmod hz hc with ⟨hwn, hwsq⟩ | hsol
  · left
    refine ⟨hwn, hwsq, fun h1 => hne1 ?_, fun hm1 => hne1 ?_⟩
    · rw [← hwsq, h1]; ext <;> simp [gMul, gOne]
    · rw [← hwsq, hm1]; ext <;> simp [gMul, gOne]
  · exact Or.inr hsol

/-- Base seed `z₀ = gI = (0, 1)` satisfies the halving invariant for every odd prime `ℓ`. -/
theorem gI_satisfies_halving_invariant {ℓ : ℕ} [Fact ℓ.Prime] :
    gNorm (gI (ℓ := ℓ)) = 1 ∧ gI (ℓ := ℓ) ≠ gOne ∧ gI (ℓ := ℓ) ≠ (-1, 0) :=
  ⟨gNorm_gI, fun h => one_ne_zero (congrArg Prod.snd h), fun h => one_ne_zero (congrArg Prod.snd h)⟩

/-! ### Part 2: Exact Sum-of-Two-Squares Reduction (`ℓ ≡ 1 [MOD 4]`) -/

/-- **Sum-of-two-squares reduction**: for any prime `ℓ` and integers `a, b` with `a^2 + b^2 = ℓ`,
`b ≢ 0 (mod ℓ)` and `a₀ = a * b⁻¹` satisfies `a₀^2 + 0^2 = -1` in `ZMod ℓ`. -/
theorem plane_from_sum_two_squares {ℓ : ℕ} [Fact ℓ.Prime] (a b : ℤ)
    (hab : a ^ 2 + b ^ 2 = (ℓ : ℤ)) :
    (b : ZMod ℓ) ≠ 0 ∧
    let a₀ : ZMod ℓ := (a : ZMod ℓ) * (b : ZMod ℓ)⁻¹
    a₀ ^ 2 + (0 : ZMod ℓ) ^ 2 = -1 := by
  have hprime : ℓ.Prime := Fact.out
  have hb_ne : (b : ZMod ℓ) ≠ 0 := by
    intro hb0
    obtain ⟨kb, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b ℓ).mp hb0
    have hadvd2 : (ℓ : ℤ) ∣ a ^ 2 := ⟨1 - (ℓ : ℤ) * kb ^ 2, by linear_combination hab⟩
    obtain ⟨ka, rfl⟩ := (Nat.prime_iff_prime_int.mp hprime).dvd_of_dvd_pow hadvd2
    have hsq : (ℓ : ℤ) * ((ℓ : ℤ) * (ka ^ 2 + kb ^ 2)) = (ℓ : ℤ) * 1 := by linear_combination hab
    have h1 : (ℓ : ℤ) * (ka ^ 2 + kb ^ 2) = 1 :=
      mul_left_cancel₀ (Int.natCast_ne_zero.mpr hprime.ne_zero) hsq
    have hle : ℓ ≤ 1 := Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp ⟨ka ^ 2 + kb ^ 2, h1.symm⟩)
    exact absurd hle (not_le_of_gt hprime.one_lt)
  refine ⟨hb_ne, ?_⟩
  have hmod : (a : ZMod ℓ) ^ 2 + (b : ZMod ℓ) ^ 2 = 0 := by
    simpa using congrArg (Int.cast : ℤ → ZMod ℓ) hab
  simp only [zero_pow two_ne_zero, add_zero, mul_pow]
  rw [show (a : ZMod ℓ) ^ 2 = -((b : ZMod ℓ) ^ 2) by linear_combination hmod]
  field_simp [hb_ne]

/-- For every prime `ℓ ≡ 1 [MOD 4]`, there exists `a₀ ∈ ZMod ℓ` with `a₀^2 + 0^2 = -1`. -/
theorem exists_plane_mod1 {ℓ : ℕ} [Fact ℓ.Prime] (hmod : ℓ % 4 = 1) :
    ∃ a₀ : ZMod ℓ, a₀ ^ 2 + (0 : ZMod ℓ) ^ 2 = -1 := by
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := ℓ) (by omega)
  have habZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (ℓ : ℤ) := by exact_mod_cast hab
  exact ⟨(a : ZMod ℓ) * (b : ZMod ℓ)⁻¹, by simpa using (plane_from_sum_two_squares (a : ℤ) (b : ℤ) habZ).2⟩

/-! ### Part 3: 9-Point Univariate Lagrange Recovery of `F(Y, u(X))` -/

private lemma prod_X_sub_C_coeff_natDegree_le {R : Type*} [CommRing R] {ι : Type*}
    (S : Finset ι) (q : ι → Polynomial R) (hq : ∀ i ∈ S, (q i).natDegree ≤ 2) (m : ℕ) :
    ((∏ i ∈ S, (Polynomial.X - Polynomial.C (q i))).coeff m).natDegree ≤ 2 * S.card := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, mul_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | @insert a S ha ih =>
    set P : Polynomial (Polynomial R) := ∏ i ∈ S, (Polynomial.X - Polynomial.C (q i))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      mul_comm (Polynomial.X - Polynomial.C (q a)) P, mul_sub, Polynomial.coeff_sub,
      Polynomial.coeff_mul_C]
    have hqS : ∀ i ∈ S, (q i).natDegree ≤ 2 := fun i hi => hq i (Finset.mem_insert_of_mem hi)
    have h1 : ((P * Polynomial.X).coeff m).natDegree ≤ 2 * S.card := by
      cases m with
      | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
      | succ n => rw [Polynomial.coeff_mul_X]; exact ih hqS n
    have h2 : (P.coeff m * q a).natDegree ≤ 2 * (S.card + 1) :=
      (Polynomial.natDegree_mul_le).trans (by
        have ha2 := hq a (Finset.mem_insert_self a S); have hih := ih hqS m; omega)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (h1.trans (by omega)) h2)

/-- Every nonleading `Y^k`-coefficient `F_u_coeff x s k` has degree `≤ 8` in `X`. -/
theorem F_u_coeff_natDegree_le_eight {ℓ : ℕ} (x : ZMod ℓ) (s : Fin 4 → ZMod ℓ) (k : Fin 4) :
    (F_u_coeff x s k).natDegree ≤ 8 := by
  unfold F_u_coeff F_u_poly
  have hq : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (((Polynomial.X - Polynomial.C x) * Polynomial.C (s i)) ^ 2).natDegree ≤ 2 := fun i _ => by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hsub : (Polynomial.X - Polynomial.C x).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X_le])
    have hlin : ((Polynomial.X - Polynomial.C x) * Polynomial.C (s i)).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C, add_zero]; exact hsub)
    omega
  simpa using prod_X_sub_C_coeff_natDegree_le Finset.univ
    (fun i => ((Polynomial.X - Polynomial.C x) * Polynomial.C (s i)) ^ 2) hq k.1

/-- Pointwise evaluation of `F_u_coeff x s k` at `t` equals `[Y^k] invPolyF M (uVec t)`. -/
theorem eval_F_u_coeff_eq_invPolyF {ℓ : ℕ} {a₀ b₀ : ZMod ℓ} (x t : ZMod ℓ)
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x)
    (k : Fin 4) :
    (F_u_coeff x ((M.map (Int.cast : ℤ → ZMod ℓ)).mulVec (d₂ a₀ b₀)) k).eval t =
      (invPolyF M (uVec a₀ b₀ t)).coeff k.1 := by
  have hmap : (F_u_poly x ((M.map (Int.cast : ℤ → ZMod ℓ)).mulVec (d₂ a₀ b₀))).map
      (Polynomial.evalRingHom t) = invPolyF M (uVec a₀ b₀ t) := by
    rw [invPolyF_uVec_eq x t hker]
    simp [F_u_poly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  simpa [F_u_coeff, Polynomial.coeff_map] using congrArg (fun p => p.coeff k.1) hmap

/-- **9-Point Univariate Lagrange Recovery Theorem**: for any prime `ℓ > 8`, evaluating
`invPolyF M (uVec a₀ b₀ t)` at the 9 points `t ∈ {0, …, 8}` along `u(t) = e₁ + t • d₂`
uniquely recovers every coefficient `F_u_coeff x s k` and the full polynomial `F_u_poly x s`
via univariate Lagrange interpolation (no 4-variable interpolation required). -/
theorem lagrange_nine_point_recovers_F_u {ℓ : ℕ} [Fact ℓ.Prime] (hℓ8 : 8 < ℓ)
    {a₀ b₀ : ZMod ℓ} (x : ZMod ℓ) {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x) :
    let s := (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec (d₂ a₀ b₀)
    let pts : Fin 9 → ZMod ℓ := fun t => (t.1 : ZMod ℓ)
    (∀ k : Fin 4,
      Lagrange.interpolate Finset.univ pts (fun t => (invPolyF M (uVec a₀ b₀ (pts t))).coeff k.1) =
        F_u_coeff x s k) ∧
    Polynomial.X ^ 4 + ∑ k : Fin 4, Polynomial.monomial k.1
      (Lagrange.interpolate Finset.univ pts (fun t => (invPolyF M (uVec a₀ b₀ (pts t))).coeff k.1)) =
        F_u_poly x s := by
  intro s pts
  have hinj : Set.InjOn pts (Finset.univ : Finset (Fin 9)) := fun a _ b _ hab => by
    have ha : (pts a).val = a.1 := ZMod.val_natCast_of_lt (by omega)
    have hb : (pts b).val = b.1 := ZMod.val_natCast_of_lt (by omega)
    exact Fin.ext (by rw [← ha, ← hb, hab])
  have hrec : ∀ k : Fin 4,
      Lagrange.interpolate Finset.univ pts (fun t => (invPolyF M (uVec a₀ b₀ (pts t))).coeff k.1) =
        F_u_coeff x s k := fun k => by
    have hdeg2 : (F_u_coeff x s k).degree < (Finset.univ : Finset (Fin 9)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_le_natDegree).trans_lt
        (WithBot.coe_lt_coe.mpr (show (F_u_coeff x s k).natDegree < 9 by
          have := F_u_coeff_natDegree_le_eight x s k; omega))
    exact (Lagrange.eq_interpolate_of_eval_eq (f := F_u_coeff x s k)
      (fun t => (invPolyF M (uVec a₀ b₀ (pts t))).coeff k.1) hinj hdeg2
      fun t _ => eval_F_u_coeff_eq_invPolyF x (pts t) hker k).symm
  refine ⟨hrec, ?_⟩
  ext1; ext1 m
  simp_rw [hrec, Polynomial.coeff_add, Polynomial.coeff_X_pow]
  rw [← Polynomial.lcoeff_apply (R := Polynomial (ZMod ℓ)) m, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  have hdeg : (F_u_poly x s).natDegree = 4 := by
    rw [F_u_poly, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hlead : (F_u_poly x s).coeff 4 = 1 := by
    rw [← hdeg]; exact (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _).leadingCoeff
  by_cases hm4 : m < 4
  · rw [ite_eq_right (by omega), zero_add,
      Finset.sum_eq_single (⟨m, hm4⟩ : Fin 4) (fun b _ hb => by simp [show b.1 ≠ m from fun h => hb (Fin.ext h)])
        (fun h => absurd (Finset.mem_univ _) h)]; simp [F_u_coeff]
  · rw [Finset.sum_eq_zero fun b _ => by simp [show b.1 ≠ m by omega], add_zero]
    by_cases hmeq : m = 4
    · subst hmeq; rw [ite_eq_left rfl, hlead]
    · rw [ite_eq_right hmeq, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

end BridgeClosure

end
