module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Barrier 1: Unknown-Order Annihilation & Period-Free Jacobi Cancellation

Establishes three unconditional algebraic barriers against constructing a deterministic
factor-separating summation engine over `ℤ/Nℤ` without knowing the secret group order `φ(N)`:

1. **`incomplete_geom_sum_eq_zero_iff` (Theorem F1a):** Over any field `K`, for `z ≠ 1`,
   the geometric character sum `∑ j ∈ Finset.range L, z ^ j` vanishes if and only if `z ^ L = 1`.
   Thus character cancellation at unknown multiplicative order `r` requires `r ∣ L`.
2. **`central_binom_dvd_lcm` & `lcm_annihilator_exp_lb` (Theorem F1b):** By Kummer–Legendre
   `p`-adic valuation bounds, `(2 * m).choose m ∣ (Finset.Icc 1 (2 * m)).lcm id`, yielding the
   unconditional exponential lower bound `4 ^ m ≤ (2 * m + 1) * (Finset.Icc 1 (2 * m)).lcm id`.
   Hence any universal annihilating multiple `M` of `{1, …, 2m}` has bit-length `≥ 2m - log₂(2m+1)`.
3. **`symmetric_jacobi_truncation_vanishes` (Theorem F1c):** Over any commutative ring `R`,
   the period-free symmetric truncation of a quadratic-exponent Jacobi sum vanishes identically
   in `R[a]` by exact involution pairing `k ↔ -1 - k`, carrying zero factor-separating power.
-/

namespace ECDlogPalomar.FactoringBarriers

/-- **Theorem F1a (Incomplete Geometric Sum Cancellation Criterion):**
Over any field `K`, for `z ≠ 1`, the geometric sum of length `L` vanishes if and only if
`z ^ L = 1`. -/
theorem incomplete_geom_sum_eq_zero_iff {K : Type*} [Field K] (z : K) (L : ℕ) (hz : z ≠ 1) :
    (∑ j ∈ Finset.range L, z ^ j) = 0 ↔ z ^ L = 1 := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hgeom : (∑ j ∈ Finset.range L, z ^ j) * (z - 1) = z ^ L - 1 := geom_sum_mul z L
  constructor
  · intro hsum
    have : z ^ L - 1 = 0 := by rw [← hgeom, hsum, zero_mul]
    exact sub_eq_zero.mp this
  · intro hpow
    have hmul : (∑ j ∈ Finset.range L, z ^ j) * (z - 1) = 0 := by
      rw [hgeom, hpow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right hsub

private lemma two_mul_div_le_two_mul_div_add_one (m d : ℕ) :
    2 * m / d ≤ 2 * (m / d) + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hmod := Nat.div_add_mod m d
    have hlt : m % d < d := Nat.mod_lt m hd
    have hbound : 2 * m < d * (2 * (m / d) + 2) := by
      have h2m : 2 * m = d * (2 * (m / d)) + 2 * (m % d) := by
        calc
          2 * m = 2 * (d * (m / d) + m % d) := by rw [hmod]
          _ = d * (2 * (m / d)) + 2 * (m % d) := by ring
      nlinarith
    have hdiv : 2 * m / d < 2 * (m / d) + 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by linarith)
    omega

private lemma central_binom_factorization_le_log {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) :
    ((2 * m).choose m).factorization p ≤ Nat.log p (2 * m) := by
  have : Fact p.Prime := ⟨hp⟩
  let b := Nat.log p (2 * m) + 1
  have hchoose_ne : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hfact_m_ne : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  have hmul_id : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    simpa [show 2 * m - m = m by omega] using h
  have hfac_eq :
      ((2 * m).choose m).factorization p + 2 * (m.factorial).factorization p =
        ((2 * m).factorial).factorization p := by
    have h1 := congrArg (fun x => x.factorization p) hmul_id
    simp only [Nat.factorization_mul (mul_ne_zero hchoose_ne hfact_m_ne) hfact_m_ne,
      Nat.factorization_mul hchoose_ne hfact_m_ne, FunLike.coe_add, Pi.add_apply] at h1
    omega
  have h2m : ((2 * m).factorial).factorization p = ∑ i ∈ Finset.Ico 1 b, 2 * m / p ^ i := by
    rw [Nat.factorization_def _ hp]
    exact multiplicity_factorial (Nat.lt_succ_self _)
  have hm_fac : (m.factorial).factorization p = ∑ i ∈ Finset.Ico 1 b, m / p ^ i := by
    rw [Nat.factorization_def _ hp]
    have hlog : Nat.log p m < b :=
      Nat.lt_succ_of_le (Nat.log_mono_right (by omega : m ≤ 2 * m))
    exact multiplicity_factorial hlog
  have hsum_le :
      ∑ i ∈ Finset.Ico 1 b, 2 * m / p ^ i ≤
        2 * (∑ i ∈ Finset.Ico 1 b, m / p ^ i) + Nat.log p (2 * m) := by
    calc
      ∑ i ∈ Finset.Ico 1 b, 2 * m / p ^ i
          ≤ ∑ i ∈ Finset.Ico 1 b, (2 * (m / p ^ i) + 1) :=
        Finset.sum_le_sum fun i _ => two_mul_div_le_two_mul_div_add_one m (p ^ i)
      _ = (∑ i ∈ Finset.Ico 1 b, 2 * (m / p ^ i)) + ∑ _i ∈ Finset.Ico 1 b, 1 :=
        Finset.sum_add_distrib
      _ = 2 * (∑ i ∈ Finset.Ico 1 b, m / p ^ i) + (Finset.Ico 1 b).card := by
        rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
      _ = 2 * (∑ i ∈ Finset.Ico 1 b, m / p ^ i) + Nat.log p (2 * m) := by
        simp [b]
  omega

private lemma lcm_Icc_ne_zero (m : ℕ) : (Finset.Icc 1 (2 * m)).lcm id ≠ 0 := by
  intro hzero
  rw [Finset.lcm_eq_zero_iff] at hzero
  rcases hzero with ⟨x, hx, hx0⟩
  simp only [Finset.mem_Icc, id_eq] at hx hx0
  omega

/-- **Theorem F1b (Kummer–Legendre Divisibility of `lcm(1..2m)` by `C(2m, m)`):**
For every `m : ℕ`, the central binomial coefficient `(2 * m).choose m` divides
`(Finset.Icc 1 (2 * m)).lcm id`. -/
theorem central_binom_dvd_lcm (m : ℕ) :
    (2 * m).choose m ∣ (Finset.Icc 1 (2 * m)).lcm id := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hchoose_ne : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hlcm_ne : (Finset.Icc 1 (2 * m)).lcm id ≠ 0 := lcm_Icc_ne_zero m
    rw [← Nat.factorization_le_iff_dvd hchoose_ne hlcm_ne]
    intro p
    by_cases hp : p.Prime
    · have hle : ((2 * m).choose m).factorization p ≤ Nat.log p (2 * m) :=
        central_binom_factorization_le_log hm hp
      have hpow_le : p ^ ((2 * m).choose m).factorization p ≤ 2 * m :=
        (Nat.pow_le_pow_right hp.pos hle).trans (Nat.pow_log_le_self p (by omega))
      have hpow_pos : 1 ≤ p ^ ((2 * m).choose m).factorization p :=
        Nat.one_le_pow _ _ hp.pos
      have hdvd : p ^ ((2 * m).choose m).factorization p ∣ (Finset.Icc 1 (2 * m)).lcm id := by
        have hmem : p ^ ((2 * m).choose m).factorization p ∈ Finset.Icc 1 (2 * m) :=
          Finset.mem_Icc.mpr ⟨hpow_pos, hpow_le⟩
        rcases Finset.dvd_lcm (f := id) hmem with ⟨k, hk⟩
        exact ⟨k, hk⟩
      exact (hp.pow_dvd_iff_le_factorization hlcm_ne).mp hdvd
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

/-- **Theorem F1b (Exponential Universal-Annihilator Lower Bound):**
For every `m : ℕ`, `4 ^ m ≤ (2 * m + 1) * (Finset.Icc 1 (2 * m)).lcm id`.
In particular, any universal annihilating exponent divisible by all periods `≤ 2m`
requires bit-length `≥ 2m - log₂(2m + 1)`. -/
theorem lcm_annihilator_exp_lb (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * (Finset.Icc 1 (2 * m)).lcm id := by
  have hlcm_pos : 0 < (Finset.Icc 1 (2 * m)).lcm id :=
    Nat.pos_of_ne_zero (lcm_Icc_ne_zero m)
  have hbinom_le_lcm : (2 * m).choose m ≤ (Finset.Icc 1 (2 * m)).lcm id :=
    Nat.le_of_dvd hlcm_pos (central_binom_dvd_lcm m)
  have h4_eq : 4 ^ m = ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k := by
    rw [Nat.sum_range_choose, show 4 ^ m = (2 ^ 2) ^ m by norm_num, ← pow_mul]
  have hsum_le :
      ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k ≤ (2 * m + 1) * (2 * m).choose m := by
    calc
      ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k
          ≤ ∑ _k ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
        refine Finset.sum_le_sum fun k _ => ?_
        simpa [Nat.mul_div_right m (by norm_num : 0 < 2)] using Nat.choose_le_middle k (2 * m)
      _ = (2 * m + 1) * (2 * m).choose m := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  calc
    4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := h4_eq ▸ hsum_le
    _ ≤ (2 * m + 1) * (Finset.Icc 1 (2 * m)).lcm id := Nat.mul_le_mul_left _ hbinom_le_lcm

/-- **Theorem F1c (Period-Free Symmetric Jacobi Truncation Vanishes Identically):**
For any commutative ring `R`, element `a : R`, and truncation bound `B : ℕ`, the symmetric
truncation over `k ∈ [-B, B)` vanishes identically via exact reflection pairing `k ↔ -1 - k`. -/
theorem symmetric_jacobi_truncation_vanishes {R : Type*} [CommRing R] (a : R) (B : ℕ) :
    ∑ k ∈ Finset.Ico (-(B : ℤ)) (B : ℤ),
      (-1 : R) ^ (k + (B : ℤ)).toNat * a ^ (k * (k + 1) / 2).toNat = 0 := by
  let f : ℤ → R := fun k => (-1 : R) ^ (k + (B : ℤ)).toNat * a ^ (k * (k + 1) / 2).toNat
  change ∑ k ∈ Finset.Ico (-(B : ℤ)) (B : ℤ), f k = 0
  have hdisj : Disjoint (Finset.Ico (-(B : ℤ)) 0) (Finset.Ico 0 (B : ℤ)) :=
    Finset.Ico_disjoint_Ico_consecutive (-(B : ℤ)) 0 (B : ℤ)
  have hunion : Finset.Ico (-(B : ℤ)) 0 ∪ Finset.Ico 0 (B : ℤ) = Finset.Ico (-(B : ℤ)) (B : ℤ) :=
    Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)
  have hsplit :
      ∑ k ∈ Finset.Ico (-(B : ℤ)) (B : ℤ), f k =
        (∑ k ∈ Finset.Ico (-(B : ℤ)) 0, f k) + ∑ k ∈ Finset.Ico 0 (B : ℤ), f k := by
    rw [← hunion, Finset.sum_union hdisj]
  have hbij :
      ∑ k ∈ Finset.Ico (-(B : ℤ)) 0, f k = ∑ k ∈ Finset.Ico 0 (B : ℤ), f (-1 - k) := by
    refine Finset.sum_bij (fun k _ => -1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    · intro k₁ _ k₂ _ h
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      exact ⟨-1 - k, by omega, by omega⟩
    · intro k _
      have : -1 - (-1 - k) = k := by ring
      rw [this]
  rw [hsplit, hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk => ?_
  simp only [Finset.mem_Ico] at hk
  have hquad : (-1 - k) * (-1 - k + 1) = k * (k + 1) := by ring
  have hpar : (-1 - k + (B : ℤ)).toNat + (k + (B : ℤ)).toNat = 2 * (B - 1) + 1 := by omega
  have hsign : (-1 : R) ^ (-1 - k + (B : ℤ)).toNat = -(-1 : R) ^ (k + (B : ℤ)).toNat := by
    have hprod :
        (-1 : R) ^ (-1 - k + (B : ℤ)).toNat * (-1 : R) ^ (k + (B : ℤ)).toNat = -1 := by
      rw [← pow_add, hpar, pow_succ, pow_mul]
      norm_num
    have hsq : (-1 : R) ^ (k + (B : ℤ)).toNat * (-1 : R) ^ (k + (B : ℤ)).toNat = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (-1 : R) ^ (-1 - k + (B : ℤ)).toNat
          = (-1 : R) ^ (-1 - k + (B : ℤ)).toNat *
              ((-1 : R) ^ (k + (B : ℤ)).toNat * (-1 : R) ^ (k + (B : ℤ)).toNat) := by
        rw [hsq, mul_one]
      _ = ((-1 : R) ^ (-1 - k + (B : ℤ)).toNat * (-1 : R) ^ (k + (B : ℤ)).toNat) *
            (-1 : R) ^ (k + (B : ℤ)).toNat := by ring
      _ = -(-1 : R) ^ (k + (B : ℤ)).toNat := by rw [hprod]; ring
  simp only [f, hquad, hsign]
  ring

end ECDlogPalomar.FactoringBarriers
end
