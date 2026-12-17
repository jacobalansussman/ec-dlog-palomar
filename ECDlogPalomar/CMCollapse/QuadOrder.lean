module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Unified Imaginary Quadratic Orders `O_{t,n} = ℤ[ω] / (ω² - t ω + n)`

Parameterized quadratic order `QuadOrder t n` with minimal polynomial `ω² - t ω + n = 0`,
discriminant `disc t n = t² - 4 n`, conjugation, norm, multiplicativity, positivity for
`disc t n < 0`, and unit characterization `ζ.norm = 1 ↔ IsUnit ζ`.
-/

namespace CMCollapse

/-- Quadratic integer `a + b ω ∈ ℤ[ω] / (ω² - t ω + n)`. -/
@[ext] structure QuadOrder (t n : ℤ) where
  a : ℤ
  b : ℤ
deriving DecidableEq

namespace QuadOrder

variable {t n : ℤ}

instance : Zero (QuadOrder t n) := ⟨⟨0, 0⟩⟩
instance : One (QuadOrder t n) := ⟨⟨1, 0⟩⟩
instance : Add (QuadOrder t n) := ⟨fun z w => ⟨z.a + w.a, z.b + w.b⟩⟩
instance : Neg (QuadOrder t n) := ⟨fun z => ⟨-z.a, -z.b⟩⟩
instance : Mul (QuadOrder t n) :=
  ⟨fun z w => ⟨z.a * w.a - n * z.b * w.b, z.a * w.b + z.b * w.a + t * z.b * w.b⟩⟩

@[simp] lemma zero_a : (0 : QuadOrder t n).a = 0 := rfl
@[simp] lemma zero_b : (0 : QuadOrder t n).b = 0 := rfl
@[simp] lemma one_a : (1 : QuadOrder t n).a = 1 := rfl
@[simp] lemma one_b : (1 : QuadOrder t n).b = 0 := rfl
@[simp] lemma add_a (z w : QuadOrder t n) : (z + w).a = z.a + w.a := rfl
@[simp] lemma add_b (z w : QuadOrder t n) : (z + w).b = z.b + w.b := rfl
@[simp] lemma neg_a (z : QuadOrder t n) : (-z).a = -z.a := rfl
@[simp] lemma neg_b (z : QuadOrder t n) : (-z).b = -z.b := rfl
@[simp] lemma mul_a (z w : QuadOrder t n) : (z * w).a = z.a * w.a - n * z.b * w.b := rfl
@[simp] lemma mul_b (z w : QuadOrder t n) :
    (z * w).b = z.a * w.b + z.b * w.a + t * z.b * w.b := rfl

instance : CommRing (QuadOrder t n) where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp <;> ring
  neg_add_cancel _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

@[simp] lemma sub_a (z w : QuadOrder t n) : (z - w).a = z.a - w.a := by
  rw [sub_eq_add_neg]; simp; ring

@[simp] lemma sub_b (z w : QuadOrder t n) : (z - w).b = z.b - w.b := by
  rw [sub_eq_add_neg]; simp; ring

@[simp] lemma natCast_eq (k : ℕ) : (k : QuadOrder t n) = ⟨(k : ℤ), 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.cast_succ, ih]; ext <;> simp

@[simp] lemma intCast_eq (k : ℤ) : (k : QuadOrder t n) = ⟨k, 0⟩ := by
  cases k with
  | ofNat k => simp
  | negSucc k => rw [Int.cast_negSucc, natCast_eq]; ext <;> simp [Int.negSucc_eq]

/-- Algebraic generator `ω = ⟨0, 1⟩` satisfying `ω² - t ω + n = 0`. -/
def gen : QuadOrder t n := ⟨0, 1⟩

/-- Quadratic conjugation `conj (a + b ω) = (a + t b) - b ω`. -/
def conj (z : QuadOrder t n) : QuadOrder t n := ⟨z.a + t * z.b, -z.b⟩

/-- Algebraic norm `N(a + b ω) = a² + t a b + n b²`. -/
def norm (z : QuadOrder t n) : ℤ := z.a ^ 2 + t * z.a * z.b + n * z.b ^ 2

/-- Discriminant `D = t² - 4 n` of the order `O_{t,n}`. -/
def disc (t n : ℤ) : ℤ := t ^ 2 - 4 * n

@[simp] lemma gen_a : (gen : QuadOrder t n).a = 0 := rfl
@[simp] lemma gen_b : (gen : QuadOrder t n).b = 1 := rfl
@[simp] lemma conj_a (z : QuadOrder t n) : (conj z).a = z.a + t * z.b := rfl
@[simp] lemma conj_b (z : QuadOrder t n) : (conj z).b = -z.b := rfl

/-- Minimal polynomial relation `ω² - t ω + n = 0`. -/
theorem gen_minimal_poly :
    (gen : QuadOrder t n) ^ 2 - (t : QuadOrder t n) * gen + (n : QuadOrder t n) = 0 := by
  rw [sq]; ext <;> simp

@[simp] theorem conj_zero : conj (0 : QuadOrder t n) = 0 := by ext <;> simp
@[simp] theorem conj_one : conj (1 : QuadOrder t n) = 1 := by ext <;> simp
@[simp] theorem conj_ofInt (k : ℤ) : conj (⟨k, 0⟩ : QuadOrder t n) = ⟨k, 0⟩ := by ext <;> simp

@[simp] theorem conj_conj (z : QuadOrder t n) : conj (conj z) = z := by
  ext <;> simp

@[simp] theorem conj_add (z w : QuadOrder t n) : conj (z + w) = conj z + conj w := by
  ext <;> simp <;> ring

@[simp] theorem conj_neg (z : QuadOrder t n) : conj (-z) = -conj z := by
  ext
  · simp; ring
  · simp

@[simp] theorem conj_sub (z w : QuadOrder t n) : conj (z - w) = conj z - conj w := by
  ext <;> simp <;> ring

@[simp] theorem conj_mul (z w : QuadOrder t n) : conj (z * w) = conj z * conj w := by
  ext <;> simp <;> ring

theorem mul_conj_eq_norm (z : QuadOrder t n) : z * conj z = ⟨z.norm, 0⟩ := by
  ext <;> simp [norm] <;> ring

theorem conj_mul_eq_norm (z : QuadOrder t n) : conj z * z = ⟨z.norm, 0⟩ := by
  rw [mul_comm, mul_conj_eq_norm]

/-- Completing-the-square identity `4 N(z) = (2 a + t b)² + (-D) b²`. -/
theorem four_mul_norm (z : QuadOrder t n) :
    4 * z.norm = (2 * z.a + t * z.b) ^ 2 + (-disc t n) * z.b ^ 2 := by
  unfold norm disc; ring

theorem norm_nonneg (hD : disc t n < 0) (z : QuadOrder t n) : 0 ≤ z.norm := by
  have h4 := four_mul_norm z
  have h1 : 0 ≤ (2 * z.a + t * z.b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (-disc t n) * z.b ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  linarith only [h4, h1, h2]

theorem norm_eq_zero_iff (hD : disc t n < 0) (z : QuadOrder t n) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have h4 := four_mul_norm z
    have h1 : 0 ≤ (2 * z.a + t * z.b) ^ 2 := sq_nonneg _
    have hDpos : 0 < -disc t n := by omega
    have hb2 : z.b ^ 2 = 0 := by
      by_contra hne
      have hpos : 1 ≤ z.b ^ 2 := by
        have := sq_nonneg z.b
        omega
      nlinarith only [h4, hz, h1, hDpos, hpos]
    have hb : z.b = 0 := sq_eq_zero_iff.mp hb2
    have ha2 : (2 * z.a) ^ 2 = 0 := by
      rw [hb, hz] at h4
      ring_nf at h4 ⊢
      linarith only [h4]
    have ha : z.a = 0 := by
      have := sq_eq_zero_iff.mp ha2
      omega
    ext <;> simp [ha, hb]
  · rintro rfl; simp [norm]

@[simp] theorem norm_zero : (0 : QuadOrder t n).norm = 0 := by simp [norm]
@[simp] theorem norm_one : (1 : QuadOrder t n).norm = 1 := by simp [norm]
@[simp] theorem norm_ofInt (k : ℤ) : (⟨k, 0⟩ : QuadOrder t n).norm = k ^ 2 := by simp [norm]
@[simp] theorem norm_neg (z : QuadOrder t n) : (-z).norm = z.norm := by unfold norm; simp
@[simp] theorem norm_conj (z : QuadOrder t n) : (conj z).norm = z.norm := by unfold norm; simp; ring

theorem norm_mul (z w : QuadOrder t n) : (z * w).norm = z.norm * w.norm := by
  unfold norm; simp; ring

theorem mul_conj_of_norm_one {ζ : QuadOrder t n} (hζ : ζ.norm = 1) : ζ * conj ζ = 1 := by
  rw [mul_conj_eq_norm, hζ]; rfl

theorem conj_mul_of_norm_one {ζ : QuadOrder t n} (hζ : ζ.norm = 1) : conj ζ * ζ = 1 := by
  rw [mul_comm, mul_conj_of_norm_one hζ]

theorem norm_eq_one_iff_isUnit (hD : disc t n < 0) (ζ : QuadOrder t n) :
    ζ.norm = 1 ↔ IsUnit ζ := by
  constructor
  · intro h
    exact ⟨⟨ζ, conj ζ, mul_conj_of_norm_one h, conj_mul_of_norm_one h⟩, rfl⟩
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    dsimp only
    have hm : u.norm * v.norm = 1 := by rw [← norm_mul, huv, norm_one]
    have hu := norm_nonneg hD u
    have hv := norm_nonneg hD v
    have hv1 : 1 ≤ v.norm := by
      have hv0 : v.norm ≠ 0 := fun h0 => by simp [h0] at hm
      omega
    nlinarith only [hm, hu, hv1]

end QuadOrder

end CMCollapse

end
