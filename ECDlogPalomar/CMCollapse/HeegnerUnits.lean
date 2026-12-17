module

public import ECDlogPalomar.CMCollapse.QuadOrder
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Unified Unit Groups & All Nine Heegner Class-Number-1 Discriminants

Classifies the unit group `O_{t,n}^*` for every imaginary quadratic order:
- `D < -4`: `{±1}` (order 2),
- `D = -4` (`t = 0, n = 1`): `{±1, ±i}` (order 4),
- `D = -3` (`t = ±1, n = 1`): `{±1, ±ω, ±(ω ∓ 1)}` (order 6),
and packages all nine Heegner discriminants `{-3, -4, -7, -8, -11, -19, -43, -67, -163}`
with kernel-checked discriminant identities, negativity, exact unit lists, and unit orders.
-/

namespace CMCollapse

open QuadOrder

/-! ### 1. Complete Unit Group Classification for Imaginary Quadratic Orders -/

/-- Every imaginary quadratic order with `D < -4` has unit group `{±1}`. -/
theorem units_of_disc_lt_neg_four {t n : ℤ} (hD : disc t n < -4) (ζ : QuadOrder t n) :
    ζ.norm = 1 ↔ ζ = 1 ∨ ζ = -1 := by
  constructor
  · intro h
    have h4 := four_mul_norm ζ
    have h1 : 0 ≤ (2 * ζ.a + t * ζ.b) ^ 2 := sq_nonneg _
    have hD5 : 5 ≤ -disc t n := by omega
    have hb0 : ζ.b = 0 := by
      by_contra hne
      have hb2 : 1 ≤ ζ.b ^ 2 := by
        have := sq_pos_of_ne_zero hne
        omega
      nlinarith only [h4, h, h1, hD5, hb2]
    have ha2 : ζ.a ^ 2 = 1 := by
      rw [hb0, h] at h4
      ring_nf at h4
      linarith only [h4]
    have ha : ζ.a = 1 ∨ ζ.a = -1 := by
      have : (ζ.a - 1) * (ζ.a + 1) = 0 := by linarith only [ha2]
      rcases mul_eq_zero.mp this with h' | h' <;> [left; right] <;> omega
    rcases ha with ha | ha
    · left; ext <;> simp [ha, hb0]
    · right; ext <;> simp [ha, hb0]
  · rintro (rfl | rfl) <;> simp

/-- Gaussian integers (`D = -4`, `t = 0, n = 1`): exact order-4 unit group `{±1, ±i}`. -/
theorem units_gaussian (ζ : QuadOrder 0 1) :
    ζ.norm = 1 ↔ ζ = 1 ∨ ζ = -1 ∨ ζ = gen ∨ ζ = -gen := by
  constructor
  · intro h
    have hnorm : ζ.a ^ 2 + ζ.b ^ 2 = 1 := by simpa [QuadOrder.norm] using h
    have ha1 : -1 ≤ ζ.a := by nlinarith only [hnorm, sq_nonneg ζ.b]
    have ha2 : ζ.a ≤ 1 := by nlinarith only [hnorm, sq_nonneg ζ.b]
    have hb1 : -1 ≤ ζ.b := by nlinarith only [hnorm, sq_nonneg ζ.a]
    have hb2 : ζ.b ≤ 1 := by nlinarith only [hnorm, sq_nonneg ζ.a]
    rcases ζ with ⟨a, b⟩
    dsimp only at ha1 ha2 hb1 hb2 hnorm
    have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | decide | omega
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Eisenstein integers (`D = -3`, `t = 1, n = 1`, `ω² - ω + 1 = 0`): order-6 unit group. -/
theorem units_eisenstein_pos (ζ : QuadOrder 1 1) :
    ζ.norm = 1 ↔
      ζ = 1 ∨ ζ = -1 ∨ ζ = gen ∨ ζ = -gen ∨ ζ = gen - 1 ∨ ζ = -(gen - 1) := by
  constructor
  · intro h
    have h2 : ζ.a ^ 2 + ζ.b ^ 2 + (ζ.a + ζ.b) ^ 2 = 2 := by
      have : 2 * ζ.norm = ζ.a ^ 2 + ζ.b ^ 2 + (ζ.a + ζ.b) ^ 2 := by unfold QuadOrder.norm; ring
      linarith only [this, h]
    have ha1 : -1 ≤ ζ.a := by nlinarith only [h2, sq_nonneg ζ.b, sq_nonneg (ζ.a + ζ.b)]
    have ha2 : ζ.a ≤ 1 := by nlinarith only [h2, sq_nonneg ζ.b, sq_nonneg (ζ.a + ζ.b)]
    have hb1 : -1 ≤ ζ.b := by nlinarith only [h2, sq_nonneg ζ.a, sq_nonneg (ζ.a + ζ.b)]
    have hb2 : ζ.b ≤ 1 := by nlinarith only [h2, sq_nonneg ζ.a, sq_nonneg (ζ.a + ζ.b)]
    rcases ζ with ⟨a, b⟩
    dsimp only at ha1 ha2 hb1 hb2 h2
    have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | decide | omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Eisenstein integers (`D = -3`, `t = -1, n = 1`, `ω² + ω + 1 = 0`): order-6 unit group. -/
theorem units_eisenstein_neg (ζ : QuadOrder (-1) 1) :
    ζ.norm = 1 ↔
      ζ = 1 ∨ ζ = -1 ∨ ζ = gen ∨ ζ = -gen ∨ ζ = gen + 1 ∨ ζ = -(gen + 1) := by
  constructor
  · intro h
    have h2 : ζ.a ^ 2 + ζ.b ^ 2 + (ζ.a - ζ.b) ^ 2 = 2 := by
      have : 2 * ζ.norm = ζ.a ^ 2 + ζ.b ^ 2 + (ζ.a - ζ.b) ^ 2 := by unfold QuadOrder.norm; ring
      linarith only [this, h]
    have ha1 : -1 ≤ ζ.a := by nlinarith only [h2, sq_nonneg ζ.b, sq_nonneg (ζ.a - ζ.b)]
    have ha2 : ζ.a ≤ 1 := by nlinarith only [h2, sq_nonneg ζ.b, sq_nonneg (ζ.a - ζ.b)]
    have hb1 : -1 ≤ ζ.b := by nlinarith only [h2, sq_nonneg ζ.a, sq_nonneg (ζ.a - ζ.b)]
    have hb2 : ζ.b ≤ 1 := by nlinarith only [h2, sq_nonneg ζ.a, sq_nonneg (ζ.a - ζ.b)]
    rcases ζ with ⟨a, b⟩
    dsimp only at ha1 ha2 hb1 hb2 h2
    have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | decide | omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-! ### 2. All Nine Heegner Class-Number-1 Discriminants -/

/-- The nine Heegner imaginary quadratic discriminants of class number `h(D) = 1`. -/
inductive HeegnerDisc where
  | d3 | d4 | d7 | d8 | d11 | d19 | d43 | d67 | d163
deriving DecidableEq, Repr

namespace HeegnerDisc

/-- Trace parameter `t` in the maximal-order generator equation `ω² - t ω + n = 0`. -/
def tParam : HeegnerDisc → ℤ
  | d3 => 1 | d4 => 0 | d7 => 1 | d8 => 0
  | d11 => 1 | d19 => 1 | d43 => 1 | d67 => 1 | d163 => 1

/-- Norm parameter `n` in the maximal-order generator equation `ω² - t ω + n = 0`. -/
def nParam : HeegnerDisc → ℤ
  | d3 => 1 | d4 => 1 | d7 => 2 | d8 => 2
  | d11 => 3 | d19 => 5 | d43 => 11 | d67 => 17 | d163 => 41

/-- Fundamental discriminant `D = t² - 4 n`. -/
def discVal : HeegnerDisc → ℤ
  | d3 => -3 | d4 => -4 | d7 => -7 | d8 => -8
  | d11 => -11 | d19 => -19 | d43 => -43 | d67 => -67 | d163 => -163

/-- Order `|O_D^*|` of the unit group for each Heegner discriminant. -/
def unitOrder : HeegnerDisc → ℕ
  | d3 => 6
  | d4 => 4
  | _ => 2

/-- Maximal quadratic order `O_D = QuadOrder h.tParam h.nParam`. -/
abbrev Order (h : HeegnerDisc) : Type := QuadOrder h.tParam h.nParam

/-- Exact finite set of all units in `O_D`. -/
def unitFinset : (h : HeegnerDisc) → Finset h.Order
  | d3 => {1, -1, gen, -gen, gen - 1, -(gen - 1)}
  | d4 => {1, -1, gen, -gen}
  | d7 | d8 | d11 | d19 | d43 | d67 | d163 => {1, -1}

theorem heegner_disc_eq (h : HeegnerDisc) : disc h.tParam h.nParam = h.discVal := by cases h <;> rfl
theorem heegner_disc_neg (h : HeegnerDisc) : disc h.tParam h.nParam < 0 := by cases h <;> decide
theorem heegner_unitFinset_card (h : HeegnerDisc) : h.unitFinset.card = h.unitOrder := by cases h <;> decide

/-- Unified unit characterization across all nine Heegner discriminants. -/
theorem heegner_mem_unitFinset_iff (h : HeegnerDisc) (ζ : h.Order) :
    ζ ∈ h.unitFinset ↔ ζ.norm = 1 := by
  cases h with
  | d3 =>
    simp only [unitFinset, Finset.mem_insert, Finset.mem_singleton]
    exact (units_eisenstein_pos ζ).symm
  | d4 =>
    simp only [unitFinset, Finset.mem_insert, Finset.mem_singleton]
    exact (units_gaussian ζ).symm
  | d7 | d8 | d11 | d19 | d43 | d67 | d163 =>
    simp only [unitFinset, Finset.mem_insert, Finset.mem_singleton]
    exact (units_of_disc_lt_neg_four (by decide) ζ).symm

theorem heegner_isUnit_iff_mem_unitFinset (h : HeegnerDisc) (ζ : h.Order) :
    IsUnit ζ ↔ ζ ∈ h.unitFinset := by
  rw [← norm_eq_one_iff_isUnit (heegner_disc_neg h), heegner_mem_unitFinset_iff]

/-- Every unit `ζ ∈ O_D^*` satisfies `ζ ^ |O_D^*| = 1` across all 9 Heegner discriminants. -/
theorem heegner_unit_pow_unitOrder (h : HeegnerDisc) {ζ : h.Order} (hζ : ζ.norm = 1) :
    ζ ^ h.unitOrder = 1 := by
  rw [← heegner_mem_unitFinset_iff] at hζ
  cases h with
  | d3 =>
    simp only [unitFinset, Finset.mem_insert, Finset.mem_singleton] at hζ
    rcases hζ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | d4 =>
    simp only [unitFinset, Finset.mem_insert, Finset.mem_singleton] at hζ
    rcases hζ with rfl | rfl | rfl | rfl <;> decide
  | d7 | d8 | d11 | d19 | d43 | d67 | d163 =>
    simp only [unitFinset, Finset.mem_insert, Finset.mem_singleton] at hζ
    rcases hζ with rfl | rfl <;> decide

end HeegnerDisc

end CMCollapse

end
