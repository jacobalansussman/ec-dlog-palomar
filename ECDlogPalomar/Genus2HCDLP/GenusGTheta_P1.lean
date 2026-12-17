module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Matrix.Basic
public import ECDlogPalomar.LHalf2.ThetaUniformization_P1

@[expose] public section

/-!
# Genus-`g` Riemann Theta Functions, Oddness, and `V_x ⊗ L` Orthogonality

Defines `riemannTheta` and its 4-fold product `riemannTheta4` for arbitrary genus `g : ℕ`
and half-integer characteristics `(α, β : Fin g → Bool)`. Proves absolute convergence under
`PosDefIm Ω`, 4-fold Fourier series expansion, parity/oddness (`riemannTheta_neg_of_oddChar`,
`riemannTheta_zero_of_oddChar`), and `V_x ⊗ L` character-sum orthogonality over
`(Fin g → Fin ℓ) × (Fin g → Fin ℓ)`.
-/

noncomputable section
namespace Genus2HCDLP
open Complex Real
open scoped Classical

def charBit (b : Bool) : ℤ := if b then 1 else 0
def charParity {g : ℕ} (α β : Fin g → Bool) : ℕ :=
  (∑ r : Fin g, (if α r then 1 else 0) * (if β r then 1 else 0)) % 2
def oddChar {g : ℕ} (α β : Fin g → Bool) : Prop := charParity α β = 1
def PosDefIm {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * (∑ r, (x r) ^ 2) ≤ ∑ r, ∑ s, x r * (Ω r s).im * x s

lemma PosDefIm.smul_nat {g ℓ : ℕ} (hℓ : 0 < ℓ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : PosDefIm Ω) : PosDefIm ((ℓ : ℂ) • Ω) := by
  obtain ⟨c, hc, hle⟩ := hΩ
  refine ⟨(ℓ : ℝ) * c, mul_pos (Nat.cast_pos.mpr hℓ) hc, fun x => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hle x) (Nat.cast_nonneg ℓ)
  have h2 : (ℓ : ℝ) * (∑ r, ∑ s, x r * (Ω r s).im * x s) = ∑ r, ∑ s, x r * (((ℓ : ℂ) • Ω) r s).im * x s := by
    simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  linarith only [h1, h2]

def riemannThetaTerm (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → Bool)
    (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  let ν : Fin g → ℂ := fun r => 2 * (n r : ℂ) + (charBit (α r) : ℂ)
  Complex.exp (Complex.I * Real.pi * (∑ r, ∑ s, ν r * Ω r s * ν s) / 4 +
    Complex.I * Real.pi * (∑ r, ν r * z r) + Complex.I * Real.pi * (∑ r, ν r * (charBit (β r) : ℂ)) / 2)

def riemannTheta (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → Bool) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, riemannThetaTerm g Ω α β z n

def riemannTheta4Term (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → Bool)
    (Y : Fin 4 → Fin g → ℂ) (N : Fin 4 → Fin g → ℤ) : ℂ :=
  ∏ i : Fin 4, riemannThetaTerm g Ω α β (Y i) (N i)

def riemannTheta4 (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → Bool)
    (Y : Fin 4 → Fin g → ℂ) : ℂ := ∏ i : Fin 4, riemannTheta g Ω α β (Y i)

lemma pow_mod_two_of_sq_eq_one {x : ℂ} (hx : x ^ 2 = 1) (n : ℕ) : x ^ n = x ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hx, one_pow, one_mul]

lemma riemannTheta4Term_eq_exp (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → Bool)
    (Y : Fin 4 → Fin g → ℂ) (N : Fin 4 → Fin g → ℤ) :
    let ν : Fin 4 → Fin g → ℂ := fun i r => 2 * (N i r : ℂ) + (charBit (α r) : ℂ)
    riemannTheta4Term g Ω α β Y N = Complex.exp (Complex.I * Real.pi * (∑ i, ∑ r, ∑ s, ν i r * Ω r s * ν i s) / 4 +
      Complex.I * Real.pi * (∑ i, ∑ r, ν i r * Y i r) + Complex.I * Real.pi * (∑ i, ∑ r, ν i r * (charBit (β r) : ℂ)) / 2) := by
  intro ν; unfold riemannTheta4Term riemannThetaTerm; rw [← Complex.exp_sum]; congr 1
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]; rfl

lemma norm_riemannThetaTerm (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → Bool)
    (z : Fin g → ℂ) (n : Fin g → ℤ) :
    let ν : Fin g → ℝ := fun r => 2 * (n r : ℝ) + (charBit (α r) : ℝ)
    ‖riemannThetaTerm g Ω α β z n‖ =
      Real.exp (-Real.pi * (∑ r, ∑ s, ν r * (Ω r s).im * ν s) / 4 - Real.pi * (∑ r, ν r * (z r).im)) := by
  intro ν; unfold riemannThetaTerm; rw [Complex.norm_exp]; congr 1
  have hνc : ∀ r : Fin g, 2 * (n r : ℂ) + (charBit (α r) : ℂ) = (ν r : ℂ) := fun r => by simp [ν]
  have hq : ∑ r, ∑ s, (ν r : ℂ) * Ω r s * (ν s : ℂ) = ∑ r, ∑ s, ((ν r * ν s : ℝ) : ℂ) * Ω r s :=
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by push_cast; ring
  have hβ : ∑ r, (ν r : ℂ) * (charBit (β r) : ℂ) = ((∑ r, ν r * (charBit (β r) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  simp only [hνc, hq, hβ]
  rw [show Complex.I * (Real.pi : ℂ) * (∑ r, ∑ s, ((ν r * ν s : ℝ) : ℂ) * Ω r s) / 4 +
      Complex.I * (Real.pi : ℂ) * (∑ r, (ν r : ℂ) * z r) +
      Complex.I * (Real.pi : ℂ) * ((∑ r, ν r * (charBit (β r) : ℝ) : ℝ) : ℂ) / 2 =
      (Real.pi : ℂ) * (Complex.I * ((∑ r, ∑ s, ((ν r * ν s : ℝ) : ℂ) * Ω r s) / 4 +
        (∑ r, (ν r : ℂ) * z r) + (((∑ r, ν r * (charBit (β r) : ℝ)) / 2 : ℝ) : ℂ))) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.I_mul_re, Complex.add_im, Complex.add_im, Complex.ofReal_im,
    add_zero, Complex.div_ofNat_im, Complex.im_sum, Complex.im_sum]
  simp only [Complex.im_sum, Complex.im_ofReal_mul]
  rw [show ∑ r, ∑ s, ν r * ν s * (Ω r s).im = ∑ r, ∑ s, ν r * (Ω r s).im * ν s from
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring]; ring

private lemma summable_exp_quad_1d {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    Summable (fun k : ℤ => Real.exp (-c * (2 * (k : ℝ) + a) ^ 2 - b * (2 * (k : ℝ) + a))) := by
  let τ : ℂ := ((4 * c / Real.pi : ℝ) : ℂ) * Complex.I
  let y : ℂ := (((2 * c * (a - 1) + b) / Real.pi : ℝ) : ℂ) * Complex.I
  refine ((LHalf2.ThetaUniformization.summable_norm_oddTheta1Term
    (by simp [τ]; positivity [Real.pi_pos, hc] : 0 < τ.im) y).mul_left
    (Real.exp (-c * (a - 1) ^ 2 - b * (a - 1)))).congr fun k => ?_
  rw [LHalf2.ThetaUniformization.norm_oddTheta1Term, ← Real.exp_add]; congr 1
  simp only [τ, y, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero]; field_simp [Real.pi_ne_zero]; ring

private lemma summable_pi_prod_nonneg : ∀ {g : ℕ} (f : Fin g → ℤ → ℝ),
    (∀ r k, 0 ≤ f r k) → (∀ r, Summable (f r)) → Summable (fun n : Fin g → ℤ => ∏ r, f r (n r))
  | 0, _, _, _ => (hasSum_fintype _).summable
  | g + 1, f, hnn, hsum => by
    have hp := (hsum 0).mul_of_nonneg (summable_pi_prod_nonneg (fun r : Fin g => f r.succ)
      (fun r k => hnn r.succ k) (fun r => hsum r.succ)) (hnn 0)
      fun n => Finset.prod_nonneg fun r _ => hnn r.succ (n r)
    let e : (Fin (g + 1) → ℤ) ≃ ℤ × (Fin g → ℤ) := ⟨fun n => (n 0, fun r => n r.succ), fun p => Fin.cons p.1 p.2,
      fun n => by ext i; exact Fin.cases rfl (fun _ => rfl) i, fun ⟨_, _⟩ => by ext <;> simp⟩
    exact (e.summable_iff.mpr hp).congr fun n => by simp [e, Fin.prod_univ_succ]

theorem summable_norm_riemannThetaTerm {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : PosDefIm Ω) (α β : Fin g → Bool) (z : Fin g → ℂ) :
    Summable (fun n : Fin g → ℤ => ‖riemannThetaTerm g Ω α β z n‖) := by
  obtain ⟨c, hc, hle⟩ := hΩ
  let f : Fin g → ℤ → ℝ := fun r k => Real.exp (-(Real.pi * c / 4) * (2 * (k : ℝ) + (charBit (α r) : ℝ)) ^ 2 -
      Real.pi * (z r).im * (2 * (k : ℝ) + (charBit (α r) : ℝ)))
  refine (summable_pi_prod_nonneg f (fun _ _ => (Real.exp_pos _).le)
    (fun r => summable_exp_quad_1d (by positivity [Real.pi_pos, hc]) _ _)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_riemannThetaTerm]; simp only [f, ← Real.exp_sum]; apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left (hle (fun r => 2 * (n r : ℝ) + (charBit (α r) : ℝ)))
    (by positivity [Real.pi_pos] : 0 ≤ Real.pi / 4)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show ∑ r, Real.pi * (z r).im * (2 * (n r : ℝ) + (charBit (α r) : ℝ)) =
      Real.pi * ∑ r, (2 * (n r : ℝ) + (charBit (α r) : ℝ)) * (z r).im from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring]; linarith only [hmul]

private def fin4FunEquiv (α : Type*) : (Fin 4 → α) ≃ (α × α) × (α × α) :=
  ⟨fun k => ((k 0, k 1), (k 2, k 3)),
   fun p i => match i with | ⟨0, _⟩ => p.1.1 | ⟨1, _⟩ => p.1.2 | ⟨2, _⟩ => p.2.1 | ⟨3, _⟩ => p.2.2,
   fun k => by ext i; fin_cases i <;> rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩

private lemma summable_norm_pm {α β : Type*} {f : α → ℂ} {g : β → ℂ}
    (hf : Summable (fun a => ‖f a‖)) (hg : Summable (fun b => ‖g b‖)) :
    Summable (fun p : α × β => ‖f p.1 * g p.2‖) := by
  simpa only [norm_mul] using hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

theorem summable_riemannTheta4Term {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : PosDefIm Ω) (α β : Fin g → Bool) (Y : Fin 4 → Fin g → ℂ) :
    Summable (riemannTheta4Term g Ω α β Y) := by
  have h := fun i => summable_norm_riemannThetaTerm hΩ α β (Y i)
  exact (((fin4FunEquiv (Fin g → ℤ)).summable_iff.mpr (summable_norm_pm (summable_norm_pm (h 0) (h 1))
    (summable_norm_pm (h 2) (h 3)))).congr fun N => by
      simp only [riemannTheta4Term, Fin.prod_univ_four, Function.comp_apply, fin4FunEquiv, Equiv.coe_fn_mk, mul_assoc]).of_norm

theorem riemannTheta4_eq_tsum {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : PosDefIm Ω) (α β : Fin g → Bool) (Y : Fin 4 → Fin g → ℂ) :
    riemannTheta4 g Ω α β Y = ∑' N : Fin 4 → Fin g → ℤ, riemannTheta4Term g Ω α β Y N := by
  have h := fun i => summable_norm_riemannThetaTerm hΩ α β (Y i)
  calc riemannTheta4 g Ω α β Y
      = (riemannTheta g Ω α β (Y 0) * riemannTheta g Ω α β (Y 1)) * (riemannTheta g Ω α β (Y 2) * riemannTheta g Ω α β (Y 3)) := by
        simp only [riemannTheta4, Fin.prod_univ_four]; ring
    _ = ∑' p : ((Fin g → ℤ) × (Fin g → ℤ)) × ((Fin g → ℤ) × (Fin g → ℤ)),
          (riemannThetaTerm g Ω α β (Y 0) p.1.1 * riemannThetaTerm g Ω α β (Y 1) p.1.2) *
          (riemannThetaTerm g Ω α β (Y 2) p.2.1 * riemannThetaTerm g Ω α β (Y 3) p.2.2) := by
        unfold riemannTheta
        rw [tsum_mul_tsum_of_summable_norm (h 0) (h 1), tsum_mul_tsum_of_summable_norm (h 2) (h 3),
          tsum_mul_tsum_of_summable_norm (summable_norm_pm (h 0) (h 1)) (summable_norm_pm (h 2) (h 3))]
    _ = _ := by
        rw [← (fin4FunEquiv (Fin g → ℤ)).tsum_eq]; exact tsum_congr fun N => by
          simp only [riemannTheta4Term, Fin.prod_univ_four, fin4FunEquiv, Equiv.coe_fn_mk, mul_assoc]

theorem riemannTheta_neg (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → Bool) (z : Fin g → ℂ) :
    riemannTheta g Ω α β (-z) = ((-1 : ℂ) ^ (charParity α β)) * riemannTheta g Ω α β z := by
  unfold riemannTheta
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := ⟨fun n r => -n r - charBit (α r), fun n r => -n r - charBit (α r),
    fun _ => by ext r; dsimp; omega, fun _ => by ext r; dsimp; omega⟩
  rw [← e.tsum_eq, ← tsum_mul_left]; refine tsum_congr fun n => ?_
  simp only [e, Equiv.coe_fn_mk, riemannThetaTerm, Pi.neg_apply,
    show ∀ r : Fin g, 2 * ((-n r - charBit (α r) : ℤ) : ℂ) + (charBit (α r) : ℂ) =
      -(2 * (n r : ℂ) + (charBit (α r) : ℂ)) from fun r => by push_cast; ring]
  have hq : ∑ r, ∑ s, (-(2 * (n r : ℂ) + (charBit (α r) : ℂ))) * Ω r s * (-(2 * (n s : ℂ) + (charBit (α s) : ℂ))) =
      ∑ r, ∑ s, (2 * (n r : ℂ) + (charBit (α r) : ℂ)) * Ω r s * (2 * (n s : ℂ) + (charBit (α s) : ℂ)) :=
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have hl : ∑ r, (-(2 * (n r : ℂ) + (charBit (α r) : ℂ))) * (-z r) =
      ∑ r, (2 * (n r : ℂ) + (charBit (α r) : ℂ)) * z r := Finset.sum_congr rfl fun r _ => by ring
  have hβ : Complex.I * Real.pi * (∑ r, (-(2 * (n r : ℂ) + (charBit (α r) : ℂ))) * (charBit (β r) : ℂ)) / 2 =
      ((-(∑ r : Fin g, (2 * n r + charBit (α r)) * charBit (β r) : ℤ) : ℤ) : ℂ) * (Real.pi * Complex.I) +
      Complex.I * Real.pi * (∑ r, (2 * (n r : ℂ) + (charBit (α r) : ℂ)) * (charBit (β r) : ℂ)) / 2 := by
    push_cast; rw [show ∑ r, (-(2 * (n r : ℂ) + (charBit (α r) : ℂ))) * (charBit (β r) : ℂ) =
      -(∑ r, (2 * (n r : ℂ) + (charBit (α r) : ℂ)) * (charBit (β r) : ℂ)) from by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ => by ring]; ring
  rw [hq, hl, hβ, show ∀ a b c d : ℂ, a + b + (c + d) = c + (a + b + d) by intros; ring,
    Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]; congr 1
  have h1 : ∑ r : Fin g, (2 * n r + charBit (α r)) * charBit (β r) = 2 * ∑ r : Fin g, n r * charBit (β r) +
      ((∑ r : Fin g, (if α r then 1 else 0) * (if β r then 1 else 0) : ℕ) : ℤ) := by
    push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by cases α r <;> cases β r <;> simp [charBit]
  rw [show -(∑ r : Fin g, (2 * n r + charBit (α r)) * charBit (β r)) =
      2 * (-(∑ r : Fin g, n r * charBit (β r)) - ((∑ r : Fin g, (if α r then 1 else 0) * (if β r then 1 else 0) : ℕ) : ℤ)) +
      ((∑ r : Fin g, (if α r then 1 else 0) * (if β r then 1 else 0) : ℕ) : ℤ) by omega,
    zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_natCast]
  exact pow_mod_two_of_sq_eq_one (by norm_num) _

theorem riemannTheta_neg_of_oddChar {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) {α β : Fin g → Bool}
    (hodd : oddChar α β) (z : Fin g → ℂ) : riemannTheta g Ω α β (-z) = -riemannTheta g Ω α β z := by
  rw [riemannTheta_neg, hodd]; simp

theorem riemannTheta_zero_of_oddChar {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) {α β : Fin g → Bool}
    (hodd : oddChar α β) : riemannTheta g Ω α β 0 = 0 := by
  have h := riemannTheta_neg_of_oddChar Ω hodd 0; rw [neg_zero] at h; linear_combination (2 : ℂ)⁻¹ * h

theorem fin_vec_char_orthogonality {g ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin g → ℤ) :
    ∑ j : Fin g → Fin ℓ, Complex.exp (2 * Complex.I * Real.pi * ((∑ r, a r * (j r : ℤ) : ℤ) : ℂ) / (ℓ : ℂ)) =
    if (∀ r : Fin g, (ℓ : ℤ) ∣ a r) then ((ℓ : ℂ) ^ g) else 0 := by
  have hprod : ∀ j : Fin g → Fin ℓ, Complex.exp (2 * Complex.I * Real.pi * ((∑ r, a r * (j r : ℤ) : ℤ) : ℂ) / (ℓ : ℂ)) =
      ∏ r, Complex.exp (2 * Complex.I * Real.pi * ((a r * (j r : ℤ) : ℤ) : ℂ) / (ℓ : ℂ)) :=
    fun j => by rw [← Complex.exp_sum]; congr 1; simp only [Int.cast_sum, Finset.mul_sum, Finset.sum_div]
  simp_rw [hprod]; rw [← Fintype.prod_sum (fun r (x : Fin ℓ) => Complex.exp (2 * Complex.I * Real.pi * ((a r * (x : ℤ) : ℤ) : ℂ) / (ℓ : ℂ)))]
  have h1d : ∀ r : Fin g, ∑ x : Fin ℓ, Complex.exp (2 * Complex.I * Real.pi * ((a r * (x : ℤ) : ℤ) : ℂ) / (ℓ : ℂ)) =
      if (ℓ : ℤ) ∣ a r then (ℓ : ℂ) else 0 := fun r => by
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => Complex.exp (2 * Complex.I * Real.pi * ((a r * (x : ℤ) : ℤ) : ℂ) / (ℓ : ℂ)))]
    exact LHalf2.ThetaUniformization.fin_char_orthogonality hℓ (a r)
  simp_rw [h1d]; split_ifs with h
  · simp [h]
  · push Not at h; obtain ⟨r, hr⟩ := h; exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

theorem fin_prod_char_orthogonality {g ℓ : ℕ} (hℓ : 0 < ℓ) (a b : Fin g → ℤ) :
    ∑ j : Fin g → Fin ℓ, ∑ k : Fin g → Fin ℓ, Complex.exp (2 * Complex.I * Real.pi *
        ((∑ r, (a r * (j r : ℤ) + b r * (k r : ℤ)) : ℤ) : ℂ) / (ℓ : ℂ)) =
    if (∀ r : Fin g, (ℓ : ℤ) ∣ a r ∧ (ℓ : ℤ) ∣ b r) then ((ℓ : ℂ) ^ (2 * g)) else 0 := by
  have hsplit : ∀ j k : Fin g → Fin ℓ, Complex.exp (2 * Complex.I * Real.pi *
      ((∑ r, (a r * (j r : ℤ) + b r * (k r : ℤ)) : ℤ) : ℂ) / (ℓ : ℂ)) =
      Complex.exp (2 * Complex.I * Real.pi * ((∑ r, a r * (j r : ℤ) : ℤ) : ℂ) / (ℓ : ℂ)) *
      Complex.exp (2 * Complex.I * Real.pi * ((∑ r, b r * (k r : ℤ) : ℤ) : ℂ) / (ℓ : ℂ)) :=
    fun j k => by rw [← Complex.exp_add]; congr 1; simp only [Finset.sum_add_distrib, Int.cast_add]; ring
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, fin_vec_char_orthogonality hℓ]
  by_cases ha : ∀ r : Fin g, (ℓ : ℤ) ∣ a r <;> by_cases hb : ∀ r : Fin g, (ℓ : ℤ) ∣ b r <;>
    simp [ha, hb, forall_and, ← pow_add, two_mul]

end Genus2HCDLP

end
