module

public import ECDlogPalomar.CMCollapse.QuadOrder
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# 2D Hermitian Orthogonal Matrix, Invariant Pair `(invA, invB)`, & Exact CM Recovery

Unified 2D CM collapse over any `QuadOrder t n`: Hermitian orthogonality `M† M = M M† = L · I₂`,
unit/row-swap-invariant pair `(invA, invB)` with `invA² + 4 N(invB) = L²` and `quadForm_factor`,
exact `ZMod ℓ` recovery + automatic non-degeneracy, and scale-`c` higher class-number normalization.
-/

namespace CMCollapse

open QuadOrder

section HermitianAlgebra
variable {t n : ℤ}

/-- 2×2 Hermitian orthogonal endomorphism matrix `M(u, v) = [[u, v], [-conj v, conj u]]`. -/
def hermMat (u v : QuadOrder t n) : Matrix (Fin 2) (Fin 2) (QuadOrder t n) :=
  Matrix.of ![![u, v], ![-conj v, conj u]]

/-- Hermitian conjugate-transpose `A†_{ij} = conj (A_{ji})`. -/
def hermAdj (A : Matrix (Fin 2) (Fin 2) (QuadOrder t n)) :
    Matrix (Fin 2) (Fin 2) (QuadOrder t n) :=
  Matrix.of fun i j => conj (A j i)

theorem hermAdj_mul_hermMat {u v : QuadOrder t n} {L : ℤ} (hL : u.norm + v.norm = L) :
    hermAdj (hermMat u v) * hermMat u v =
      (⟨L, 0⟩ : QuadOrder t n) • (1 : Matrix (Fin 2) (Fin 2) (QuadOrder t n)) := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> ext <;>
    simp [hermMat, hermAdj, Matrix.mul_apply, Fin.sum_univ_two, ← hL, QuadOrder.norm] <;> ring

theorem hermMat_mul_hermAdj {u v : QuadOrder t n} {L : ℤ} (hL : u.norm + v.norm = L) :
    hermMat u v * hermAdj (hermMat u v) =
      (⟨L, 0⟩ : QuadOrder t n) • (1 : Matrix (Fin 2) (Fin 2) (QuadOrder t n)) := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> ext <;>
    simp [hermMat, hermAdj, Matrix.mul_apply, Fin.sum_univ_two, ← hL, QuadOrder.norm] <;> ring

/-- Unit-invariant recovery coordinates `invA = N(u) - N(v)` and `invB = u · conj v`. -/
def invA (u v : QuadOrder t n) : ℤ := u.norm - v.norm
def invB (u v : QuadOrder t n) : QuadOrder t n := u * conj v

theorem invPair_identity {u v : QuadOrder t n} {L : ℤ} (hL : u.norm + v.norm = L) :
    (invA u v) ^ 2 + 4 * (invB u v).norm = L ^ 2 := by rw [invA, invB, norm_mul, norm_conj, ← hL]; ring

theorem invPair_unit_invariant {ζ u v : QuadOrder t n} (hζ : ζ.norm = 1) :
    invA (ζ * u) (ζ * v) = invA u v ∧ invB (ζ * u) (ζ * v) = invB u v :=
  ⟨by simp [invA, norm_mul, hζ],
    by calc invB (ζ * u) (ζ * v) = (ζ * conj ζ) * (u * conj v) := by simp only [invB, conj_mul]; ring
      _ = invB u v := by rw [mul_conj_of_norm_one hζ, one_mul, invB]⟩

theorem invPair_row_swap (u v : QuadOrder t n) :
    invA (-conj v) (conj u) = -invA u v ∧ invB (-conj v) (conj u) = -invB u v :=
  ⟨by simp [invA], by simp only [invB, conj_conj]; ring⟩

/-- Binary quadratic form of the unordered row pair `(u, v)` and `(-conj v, conj u)`. -/
theorem quadForm_factor (u v X Y : QuadOrder t n) :
    (u * X + v * Y) * (-conj v * X + conj u * Y) =
      -(invB u v) * X ^ 2 + ⟨invA u v, 0⟩ * X * Y + conj (invB u v) * Y ^ 2 := by
  have hu := mul_conj_eq_norm u; have hv := mul_conj_eq_norm v
  have hsub : (⟨u.norm, 0⟩ : QuadOrder t n) - ⟨v.norm, 0⟩ = ⟨invA u v, 0⟩ := by ext <;> simp [invA]
  have hBconj : conj (invB u v) = conj u * v := by simp only [invB, conj_mul, conj_conj]
  rw [hBconj, ← hsub, ← hu, ← hv, invB]; ring

end HermitianAlgebra

section ZModRecovery
variable {t n : ℤ}

/-- Ring homomorphism `QuadOrder t n →+* ZMod ℓ` sending `ω ↦ lam` (`lam² - t lam + n = 0`). -/
def evalLam {ℓ : ℕ} (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0) : QuadOrder t n →+* ZMod ℓ where
  toFun z := (z.a : ZMod ℓ) + (z.b : ZMod ℓ) * lam
  map_one' := by simp
  map_mul' z w := by
    change ((z.a * w.a - n * z.b * w.b : ℤ) : ZMod ℓ) +
        ((z.a * w.b + z.b * w.a + t * z.b * w.b : ℤ) : ZMod ℓ) * lam =
        ((z.a : ZMod ℓ) + (z.b : ZMod ℓ) * lam) * ((w.a : ZMod ℓ) + (w.b : ZMod ℓ) * lam)
    push_cast; linear_combination -(z.b : ZMod ℓ) * (w.b : ZMod ℓ) * hlam
  map_zero' := by simp
  map_add' z w := by
    change ((z.a + w.a : ℤ) : ZMod ℓ) + ((z.b + w.b : ℤ) : ZMod ℓ) * lam = _; push_cast; ring

@[simp] lemma evalLam_ofInt {ℓ : ℕ} (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0) (k : ℤ) :
    evalLam lam hlam ⟨k, 0⟩ = (k : ZMod ℓ) := by simp [evalLam]

theorem evalLam_mul_conj {ℓ : ℕ} (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0) (z : QuadOrder t n) :
    evalLam lam hlam z * evalLam lam hlam (conj z) = (z.norm : ZMod ℓ) := by
  rw [← map_mul, mul_conj_eq_norm, evalLam_ofInt]

/-- **Exact CM Discrete-Log Congruence:** `2 * evalLam (conj (invB u v)) * x = -(invA u v)`. -/
theorem cm_congruence {ℓ : ℕ} (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0) (u v : QuadOrder t n) (x : ZMod ℓ)
    (h1 : evalLam lam hlam u + x * evalLam lam hlam v = 0)
    (h2 : -x * evalLam lam hlam (conj u) + evalLam lam hlam (conj v) = 0) :
    2 * evalLam lam hlam (conj (invB u v)) * x = -(invA u v : ZMod ℓ) := by
  have hB : evalLam lam hlam (conj (invB u v)) = evalLam lam hlam (conj u) * evalLam lam hlam v := by
    simp only [invB, conj_mul, conj_conj, map_mul]
  rw [hB, invA, Int.cast_sub, ← evalLam_mul_conj lam hlam u, ← evalLam_mul_conj lam hlam v]
  linear_combination evalLam lam hlam (conj u) * h1 - evalLam lam hlam v * h2

theorem cm_norm_sum_zero {ℓ : ℕ} (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0) (u v : QuadOrder t n) (x : ZMod ℓ)
    (h1 : evalLam lam hlam u + x * evalLam lam hlam v = 0)
    (h2 : -x * evalLam lam hlam (conj u) + evalLam lam hlam (conj v) = 0) :
    ((u.norm + v.norm : ℤ) : ZMod ℓ) = 0 := by
  rw [Int.cast_add, ← evalLam_mul_conj lam hlam u, ← evalLam_mul_conj lam hlam v]
  linear_combination evalLam lam hlam (conj u) * h1 + evalLam lam hlam v * h2

/-- Zero-ambiguity discrete-log recovery ratio `-invA / (2 * evalLam (conj invB))`. -/
noncomputable def recoverRatio {ℓ : ℕ} (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0) (u v : QuadOrder t n) : ZMod ℓ :=
  -(invA u v : ZMod ℓ) * (2 * evalLam lam hlam (conj (invB u v)))⁻¹

/-- **Exact CM Discrete-Log Recovery:** -/
theorem cm_recover_x {ℓ : ℕ} [Fact ℓ.Prime] (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0) (u v : QuadOrder t n) (x : ZMod ℓ)
    (h1 : evalLam lam hlam u + x * evalLam lam hlam v = 0)
    (h2 : -x * evalLam lam hlam (conj u) + evalLam lam hlam (conj v) = 0)
    (h2B : 2 * evalLam lam hlam (conj (invB u v)) ≠ 0) :
    x = -(invA u v : ZMod ℓ) * (2 * evalLam lam hlam (conj (invB u v)))⁻¹ := by
  rw [← cm_congruence lam hlam u v x h1 h2, mul_assoc, mul_comm x, ← mul_assoc,
    mul_inv_cancel₀ h2B, one_mul]

/-- `recoverRatio` is invariant under arbitrary unit scaling and row swap. -/
theorem recoverRatio_invariances {ℓ : ℕ} [Fact ℓ.Prime] (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0) (u v : QuadOrder t n) :
    (∀ ζ : QuadOrder t n, ζ.norm = 1 →
      recoverRatio lam hlam (ζ * u) (ζ * v) = recoverRatio lam hlam u v) ∧
    recoverRatio lam hlam (-conj v) (conj u) = recoverRatio lam hlam u v := by
  refine ⟨fun ζ hζ => ?_, ?_⟩
  · obtain ⟨hA, hB⟩ := invPair_unit_invariant (u := u) (v := v) hζ; simp only [recoverRatio, hA, hB]
  · obtain ⟨hA, hB⟩ := invPair_row_swap u v
    simp only [recoverRatio, hA, hB, Int.cast_neg, conj_neg, map_neg, mul_neg, inv_neg,
      neg_neg, neg_mul]

/-- Scale-`c` normalized discriminant identity `tA² + 4 N(tB) = ℓ²` for arbitrary `h(D) ≥ 1`. -/
theorem normalized_disc_identity {u v tB : QuadOrder t n} {c ℓ tA : ℤ}
    (hc : c ≠ 0) (hL : u.norm + v.norm = c * ℓ)
    (hA : invA u v = c * tA) (hB : invB u v = ⟨c, 0⟩ * tB) : tA ^ 2 + 4 * tB.norm = ℓ ^ 2 := by
  have hid := invPair_identity hL; rw [hA, hB, norm_mul, norm_ofInt] at hid
  exact mul_left_cancel₀ (pow_ne_zero 2 hc)
    (by linarith only [hid] : c ^ 2 * (tA ^ 2 + 4 * tB.norm) = c ^ 2 * ℓ ^ 2)

/-- Scale-`c` normalized CM congruence `2 * evalLam (conj tB) * x = -tA`. -/
theorem normalized_cm_congruence {ℓ : ℕ} [Fact ℓ.Prime] (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0)
    (u v tB : QuadOrder t n) (x : ZMod ℓ) {c tA : ℤ} (hc : (c : ZMod ℓ) ≠ 0)
    (h1 : evalLam lam hlam u + x * evalLam lam hlam v = 0)
    (h2 : -x * evalLam lam hlam (conj u) + evalLam lam hlam (conj v) = 0)
    (hA : invA u v = c * tA) (hB : invB u v = ⟨c, 0⟩ * tB) :
    2 * evalLam lam hlam (conj tB) * x = -(tA : ZMod ℓ) := by
  have hcong := cm_congruence lam hlam u v x h1 h2
  rw [hA, hB, conj_mul, conj_ofInt, map_mul, evalLam_ofInt, Int.cast_mul] at hcong
  apply mul_left_cancel₀ hc; linear_combination hcong

/-- Scale-`c` normalized discrete-log recovery `x = -tA * (2 * evalLam (conj tB))⁻¹`. -/
theorem normalized_cm_recover_x {ℓ : ℕ} [Fact ℓ.Prime] (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0)
    (u v tB : QuadOrder t n) (x : ZMod ℓ) {c tA : ℤ} (hc : (c : ZMod ℓ) ≠ 0)
    (h1 : evalLam lam hlam u + x * evalLam lam hlam v = 0)
    (h2 : -x * evalLam lam hlam (conj u) + evalLam lam hlam (conj v) = 0)
    (hA : invA u v = c * tA) (hB : invB u v = ⟨c, 0⟩ * tB)
    (h2tB : 2 * evalLam lam hlam (conj tB) ≠ 0) :
    x = -(tA : ZMod ℓ) * (2 * evalLam lam hlam (conj tB))⁻¹ := by
  rw [← normalized_cm_congruence lam hlam u v tB x hc h1 h2 hA hB,
    mul_assoc, mul_comm x, ← mul_assoc, mul_inv_cancel₀ h2tB, one_mul]

private lemma false_of_norm_eq_c_mul_l {ℓ : ℕ} [Fact ℓ.Prime] (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0)
    (hsplit : lam ≠ (t : ZMod ℓ) - lam) (z : QuadOrder t n) {c : ℤ}
    (hc : (c : ZMod ℓ) ≠ 0) (hz : z.norm = c * (ℓ : ℤ))
    (hz1 : evalLam lam hlam z = 0) (hz2 : evalLam lam hlam (conj z) = 0) : False := by
  have hdiff : (z.b : ZMod ℓ) * (lam - ((t : ZMod ℓ) - lam)) = 0 := by
    have h1 : (z.a : ZMod ℓ) + (z.b : ZMod ℓ) * lam = 0 := hz1
    have h2 : ((z.a + t * z.b : ℤ) : ZMod ℓ) + ((-z.b : ℤ) : ZMod ℓ) * lam = 0 := hz2
    push_cast at h2; linear_combination h1 - h2
  have hzb : (z.b : ZMod ℓ) = 0 := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hsplit)
  have hza : (z.a : ZMod ℓ) = 0 := by
    have h1 : (z.a : ZMod ℓ) + (z.b : ZMod ℓ) * lam = 0 := hz1; simpa [hzb] using h1
  obtain ⟨qa, hqa⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.a ℓ).mp hza
  obtain ⟨qb, hqb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.b ℓ).mp hzb
  have hq : z.norm = (ℓ : ℤ) ^ 2 * (qa ^ 2 + t * qa * qb + n * qb ^ 2) := by
    unfold QuadOrder.norm; rw [hqa, hqb]; ring
  have hℓpos : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  exact hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c ℓ).mpr
    ⟨qa ^ 2 + t * qa * qb + n * qb ^ 2, mul_left_cancel₀ hℓpos.ne' (by linarith only [hz, hq])⟩)

/-- Automatic non-degeneracy for arbitrary class number `h(D) ≥ 1` and scale `c` coprime to `ℓ`. -/
theorem normalized_cm_nondegenerate_of_prime {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    (hD : disc t n < 0) (lam : ZMod ℓ)
    (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0)
    (hsplit : lam ≠ (t : ZMod ℓ) - lam)
    (u v tB : QuadOrder t n) (x : ZMod ℓ) (hx : x ≠ 0) {c tA : ℤ}
    (hc : (c : ZMod ℓ) ≠ 0) (hL : u.norm + v.norm = c * (ℓ : ℤ))
    (h1 : evalLam lam hlam u + x * evalLam lam hlam v = 0)
    (h2 : -x * evalLam lam hlam (conj u) + evalLam lam hlam (conj v) = 0)
    (hA : invA u v = c * tA) (hB : invB u v = ⟨c, 0⟩ * tB) :
    2 * evalLam lam hlam (conj tB) ≠ 0 := by
  have htwo : (2 : ZMod ℓ) ≠ 0 := fun h2 => by
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h2))
    have hgt : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt; omega
  refine mul_ne_zero htwo fun htB0 => ?_
  have hcong := normalized_cm_congruence lam hlam u v tB x hc h1 h2 hA hB
  rw [htB0, mul_zero, zero_mul] at hcong
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd tA ℓ).mp (neg_eq_zero.mp hcong.symm)
  have hid := normalized_disc_identity (fun h => hc (by simp [h])) hL hA hB
  have hℓpos : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  have hk2 : k ^ 2 ≤ 1 := by
    have hle : ((ℓ : ℤ) ^ 2) * k ^ 2 ≤ (ℓ : ℤ) ^ 2 := by
      have : tA ^ 2 ≤ (ℓ : ℤ) ^ 2 := by linarith only [hid, norm_nonneg hD tB]
      rw [hk] at this; linarith only [this]
    nlinarith only [hle, sq_pos_of_pos hℓpos]
  have hkcases : k = 0 ∨ k = 1 ∨ k = -1 := by
    have ⟨_, _⟩ : -1 ≤ k ∧ k ≤ 1 := ⟨by nlinarith only [hk2], by nlinarith only [hk2]⟩; omega
  rcases hkcases with rfl | hk1
  · have h4 : 4 * tB.norm = (ℓ : ℤ) ^ 2 := by rw [hk] at hid; linarith only [hid]
    have h2nat : 2 ∣ ℓ ^ 2 := Int.ofNat_dvd.mp ⟨2 * tB.norm, by push_cast; linarith only [h4]⟩
    exact hodd (((Nat.dvd_prime (Fact.out : ℓ.Prime)).mp
      (Nat.prime_two.dvd_of_dvd_pow h2nat)).resolve_left (by decide)).symm
  · have hk_sq : k ^ 2 = 1 := by rcases hk1 with rfl | rfl <;> norm_num
    have htAsq : tA ^ 2 = (ℓ : ℤ) ^ 2 := by rw [hk, mul_pow, hk_sq, mul_one]
    have htBzero : tB = 0 := (norm_eq_zero_iff hD tB).mp (by linarith only [hid, htAsq])
    have huv0 : u.norm * v.norm = 0 := by
      simpa [invB, norm_mul, norm_conj, htBzero] using congrArg QuadOrder.norm hB
    rcases mul_eq_zero.mp huv0 with hu0 | hv0
    · have hu : u = 0 := (norm_eq_zero_iff hD u).mp hu0
      exact false_of_norm_eq_c_mul_l lam hlam hsplit v hc (by linarith only [hL, hu0])
        (by rw [hu, map_zero, zero_add] at h1; exact (mul_eq_zero.mp h1).resolve_left hx)
        (by simpa [hu] using h2)
    · have hv : v = 0 := (norm_eq_zero_iff hD v).mp hv0
      exact false_of_norm_eq_c_mul_l lam hlam hsplit u hc (by linarith only [hL, hv0])
        (by simpa [hv] using h1)
        (by rw [hv, conj_zero, map_zero, add_zero] at h2
            exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hx))

/-- Automatic non-degeneracy for principal/class-number-1 splitting (`u.norm + v.norm = ℓ`). -/
theorem cm_nondegenerate_of_prime {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2) (hD : disc t n < 0)
    (lam : ZMod ℓ) (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0)
    (hsplit : lam ≠ (t : ZMod ℓ) - lam) (u v : QuadOrder t n) (x : ZMod ℓ) (hx : x ≠ 0)
    (hnorm : u.norm + v.norm = (ℓ : ℤ))
    (h1 : evalLam lam hlam u + x * evalLam lam hlam v = 0)
    (h2 : -x * evalLam lam hlam (conj u) + evalLam lam hlam (conj v) = 0) :
    2 * evalLam lam hlam (conj (invB u v)) ≠ 0 :=
  normalized_cm_nondegenerate_of_prime hodd hD lam hlam hsplit u v (invB u v) x hx
    (c := 1) (tA := invA u v) (by simp) (by simpa using hnorm) h1 h2 (by ring) (one_mul _).symm

end ZModRecovery
end CMCollapse
end
