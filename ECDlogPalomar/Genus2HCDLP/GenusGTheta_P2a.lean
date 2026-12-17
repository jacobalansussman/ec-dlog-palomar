module

public import ECDlogPalomar.Genus2HCDLP.GenusGTheta_P1
public import ECDlogPalomar.LHalf2.IsotropicPlane

@[expose] public section

/-!
# Genus-`g` Shift, `Mᵀ` Index Bijection, and Coset Helpers (Phase 2a)

Shared lattice-bijection, parity-sign, translation-shift, and `ℓ^2`-coset lemmas used by
`GenusGTheta_P2` to prove Theorem G1a (`plane_sum_genusG_theta4_factor`) and Theorem G1b
(`single_point_coset_expansion`).
-/

noncomputable section
namespace Genus2HCDLP
open Complex Real LHalf2
open scoped Matrix Classical

def signM (M : Matrix (Fin 4) (Fin 4) ℤ) : ℂ := (-1 : ℂ) ^ (∑ i : Fin 4, ((∑ j : Fin 4, M i j) - 1) / 2)
lemma signM_sq (M : Matrix (Fin 4) (Fin 4) ℤ) : signM M ^ 2 = 1 := by
  unfold signM; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num

def cosetRep (d1_int d2_int : Fin 4 → ℤ) {ℓ : ℕ} (c₁ c₂ : Fin ℓ) : Fin 4 → ℤ :=
  fun j => (c₁ : ℤ) * d1_int j + (c₂ : ℤ) * d2_int j

def cosetShift (M : Matrix (Fin 4) (Fin 4) ℤ) (ℓ : ℕ) (r : Fin 4 → ℤ) (i : Fin 4) : Fin 2 → ℂ :=
  ![0, (∑ j : Fin 4, (M i j : ℂ) * (r j : ℂ)) / (ℓ : ℂ)]

def cosetFactor (Ω : Matrix (Fin 2) (Fin 2) ℂ) (ℓ : ℕ) (β : Fin 2 → Bool) (Z : Fin 4 → Fin 2 → ℂ) (r : Fin 4 → ℤ) : ℂ :=
  ((-1 : ℂ) ^ (charBit (β 1) * ∑ j : Fin 4, r j)) *
    Complex.exp (Complex.I * Real.pi * Ω 1 1 * (∑ j : Fin 4, (r j : ℂ) ^ 2) +
      2 * Complex.I * Real.pi * (ℓ : ℂ) * (∑ j : Fin 4, (r j : ℂ) * Z j 1))

lemma riemannTheta4Term_shift {g ℓ : ℕ} (hℓ : Odd ℓ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (α β : Fin g → Bool) (Y : Fin 4 → Fin g → ℂ) (W N : Fin 4 → Fin g → ℤ) :
    ((-1 : ℂ) ^ (∑ r : Fin g, ∑ i : Fin 4, charBit (α r) * W i r)) *
      riemannTheta4Term g Ω α β (fun i r => Y i r + (W i r : ℂ) / (ℓ : ℂ)) N =
    riemannTheta4Term g Ω α β Y N * Complex.exp (2 * Complex.I * Real.pi *
      ((∑ r : Fin g, ∑ i : Fin 4, ((2 * N i r + charBit (α r) + charBit (α r) * (ℓ : ℤ)) / 2) * W i r : ℤ) : ℂ) / (ℓ : ℂ)) := by
  obtain ⟨h, hh⟩ := hℓ; have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [riemannTheta4Term_eq_exp, riemannTheta4Term_eq_exp]
  have h1 : ∑ i : Fin 4, ∑ r : Fin g, (2 * (N i r : ℂ) + (charBit (α r) : ℂ)) * (Y i r + (W i r : ℂ) / (ℓ : ℂ)) =
      (∑ i, ∑ r, (2 * (N i r : ℂ) + (charBit (α r) : ℂ)) * Y i r) +
      (∑ r, ∑ i, (2 * (N i r : ℂ) + (charBit (α r) : ℂ)) * (W i r : ℂ)) / (ℓ : ℂ) := by
    simp only [mul_add, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have hchar : ((-1 : ℂ) ^ (∑ r : Fin g, ∑ i : Fin 4, charBit (α r) * W i r)) *
      Complex.exp (Complex.I * Real.pi * (∑ r, ∑ i, (2 * (N i r : ℂ) + (charBit (α r) : ℂ)) * (W i r : ℂ)) / (ℓ : ℂ)) =
      Complex.exp (2 * Complex.I * Real.pi * ((∑ r, ∑ i, ((2 * N i r + charBit (α r) + charBit (α r) * (ℓ : ℤ)) / 2) * W i r : ℤ) : ℂ) / (ℓ : ℂ)) := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul, ← Complex.exp_add]; congr 1
    push_cast; simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    have hi : (2 : ℂ) * (((2 * N i r + charBit (α r) + charBit (α r) * (ℓ : ℤ)) / 2 : ℤ) : ℂ) =
        2 * (N i r : ℂ) + (charBit (α r) : ℂ) + (charBit (α r) : ℂ) * (ℓ : ℂ) := by
      exact_mod_cast (by cases α r with | false => simp [charBit] | true => simp [charBit]; omega :
        (2 : ℤ) * ((2 * N i r + charBit (α r) + charBit (α r) * (ℓ : ℤ)) / 2) = 2 * N i r + charBit (α r) + charBit (α r) * (ℓ : ℤ))
    have h2 : 2 * Complex.I * ↑Real.pi * ((((2 * N i r + charBit (α r) + charBit (α r) * ↑ℓ) / 2 : ℤ) : ℂ) * ↑(W i r)) =
        Complex.I * ↑Real.pi * (2 * (((2 * N i r + charBit (α r) + charBit (α r) * ↑ℓ) / 2 : ℤ) : ℂ)) * ↑(W i r) := by ring
    rw [h2, hi]; field_simp [hℓne]; ring
  rw [h1, mul_add, show ∀ a b c d : ℂ, a + (b + c) + d = (a + b + d) + c by intros; ring,
    Complex.exp_add, mul_left_comm, ← mul_div_assoc, hchar]

lemma dvd_half_shift_iff {ℓ : ℕ} (hℓ : Odd ℓ) (b : Bool) (u n : Fin 4 → ℤ) :
    (ℓ : ℤ) ∣ (∑ i : Fin 4, ((2 * n i + charBit b + charBit b * (ℓ : ℤ)) / 2) * u i) ↔
    (ℓ : ℤ) ∣ (∑ i : Fin 4, (2 * n i + charBit b) * u i) := by
  obtain ⟨r, hr⟩ := hℓ; have hrZ : (ℓ : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hr
  have h2 : 2 * (∑ i, ((2 * n i + charBit b + charBit b * (ℓ : ℤ)) / 2) * u i) =
      (∑ i, (2 * n i + charBit b) * u i) + (ℓ : ℤ) * (charBit b * ∑ i, u i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : 2 * ((2 * n i + charBit b + charBit b * (ℓ : ℤ)) / 2) = 2 * n i + charBit b + charBit b * (ℓ : ℤ) := by
      cases b with | false => simp [charBit] | true => simp [charBit]; omega
    linear_combination u i * hi
  exact ⟨fun ⟨q, hq⟩ => ⟨2 * q - charBit b * ∑ i, u i, by linear_combination -h2 + 2 * hq⟩,
    fun ⟨q, hq⟩ => ⟨(∑ i, ((2 * n i + charBit b + charBit b * (ℓ : ℤ)) / 2) * u i) - (r : ℤ) * (q + charBit b * ∑ i, u i),
      by linear_combination -(∑ i, ((2 * n i + charBit b + charBit b * (ℓ : ℤ)) / 2) * u i) * hrZ - (r : ℤ) * h2 - (r : ℤ) * hq⟩⟩

lemma row_sum_odd_g2 {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMMt : M * Mᵀ = (ℓ : ℤ) • 1) (i : Fin 4) : Odd (∑ j : Fin 4, M i j) := by
  have hsq : ∑ j, (M i j) ^ 2 = (ℓ : ℤ) := by simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrFun (congrFun hMMt i) i
  obtain ⟨k, hk⟩ := (Fact.out : ℓ.Prime).odd_of_ne_two hodd
  have ⟨t, ht⟩ : Even ((∑ j, (M i j) ^ 2) - ∑ j, M i j) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.even_sum _ fun j _ => ?_
    obtain ⟨q, hq⟩ | ⟨q, hq⟩ := Int.even_or_odd (M i j)
    · exact ⟨2 * q ^ 2 - q, by rw [hq]; ring⟩
    · exact ⟨2 * q ^ 2 + q, by rw [hq]; ring⟩
  exact ⟨(k : ℤ) - t, by omega⟩

lemma col_sum_odd_g2 {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (j : Fin 4) : Odd (∑ i : Fin 4, M i j) := by
  simpa [Matrix.transpose_apply] using row_sum_odd_g2 hodd (M := Mᵀ) (by simpa using hMtM) j

lemma dot_MT_mulVec {ℓ : ℕ} {M : Matrix (Fin 4) (Fin 4) ℤ} (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (u v : Fin 4 → ℤ) : (Mᵀ.mulVec u) ⬝ᵥ (Mᵀ.mulVec v) = (ℓ : ℤ) * (u ⬝ᵥ v) := by
  calc (Mᵀ.mulVec u) ⬝ᵥ (Mᵀ.mulVec v) = (u ᵥ* M) ⬝ᵥ (Mᵀ.mulVec v) := by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    _ = u ⬝ᵥ ((M * Mᵀ).mulVec v) := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = (ℓ : ℤ) * (u ⬝ᵥ v) := by rw [hMMt, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

lemma mem_planeV_iff_dvd_uv {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a₀ b₀ : ZMod ℓ}
    (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ) {u_int v_int : Fin 4 → ℤ}
    (hu : ∀ i, (u_int i : ZMod ℓ) = uVec a₀ b₀ x i) (hv : ∀ i, (v_int i : ZMod ℓ) = vVec a₀ b₀ x i) (ν : Fin 4 → ℤ) :
    (fun i => (ν i : ZMod ℓ)) ∈ planeV a₀ b₀ x ↔ (ℓ : ℤ) ∣ (∑ i, ν i * u_int i) ∧ (ℓ : ℤ) ∣ (∑ i, ν i * v_int i) := by
  have hdu : (ℓ : ℤ) ∣ (∑ i, ν i * u_int i) ↔ (fun i => (ν i : ZMod ℓ)) ⬝ᵥ uVec a₀ b₀ x = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp only [dotProduct, Int.cast_sum, Int.cast_mul, hu]
  have hdv : (ℓ : ℤ) ∣ (∑ i, ν i * v_int i) ↔ (fun i => (ν i : ZMod ℓ)) ⬝ᵥ vVec a₀ b₀ x = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp only [dotProduct, Int.cast_sum, Int.cast_mul, hv]
  rw [planeV_self_orthogonal hodd hab x, hdu, hdv]
  exact ⟨fun h => ⟨h _ (Submodule.subset_span (by simp)), h _ (Submodule.subset_span (by simp))⟩,
    fun ⟨h1, h2⟩ z hz => by rcases (mem_planeV_iff z).mp hz with ⟨α, β, rfl⟩; simp [h1, h2]⟩

lemma mem_planeV_iff_exists_mulVec {ℓ : ℕ} [Fact ℓ.Prime] {a₀ b₀ x : ZMod ℓ}
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hMtM : Mᵀ * M = (ℓ : ℤ) • 1)
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x) (ν : Fin 4 → ℤ) :
    (fun j => (ν j : ZMod ℓ)) ∈ planeV a₀ b₀ x ↔ ∃ μ : Fin 4 → ℤ, ν = Mᵀ.mulVec μ := by
  have hℓne : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  refine ⟨fun hν => ?_, fun ⟨μ, hμ⟩ => ?_⟩
  · have hz := (hker _).mpr hν; let μ : Fin 4 → ℤ := fun i => (M.mulVec ν) i / (ℓ : ℤ)
    have hMν : M.mulVec ν = (ℓ : ℤ) • μ := by
      ext i; obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((M.mulVec ν) i) ℓ).mp
        (by simpa [Matrix.mulVec, dotProduct] using congrFun hz i)
      simp [μ, hq, Int.mul_ediv_cancel_left _ hℓne]
    refine ⟨μ, funext fun j => mul_left_cancel₀ hℓne ?_⟩
    have h1 : (ℓ : ℤ) • ν = (ℓ : ℤ) • Mᵀ.mulVec μ := by
      calc (ℓ : ℤ) • ν = (Mᵀ * M).mulVec ν := by rw [hMtM]; simp
        _ = (ℓ : ℤ) • Mᵀ.mulVec μ := by rw [← Matrix.mulVec_mulVec, hMν, Matrix.mulVec_smul]
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun h1 j
  · subst hμ
    rw [show (fun j => (Mᵀ.mulVec μ j : ZMod ℓ)) = ∑ i : Fin 4, (μ i : ZMod ℓ) • (fun j => (M i j : ZMod ℓ)) by
      ext j; simp [Matrix.mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hrows i)

def mapIndex1D (M : Matrix (Fin 4) (Fin 4) ℤ) (a : Bool) (m : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun j => (∑ i : Fin 4, M i j * m i) + charBit a * (((∑ i : Fin 4, M i j) - 1) / 2)

lemma mapIndex1D_mulVec {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (a : Bool) (m : Fin 4 → ℤ) (j : Fin 4) :
    2 * mapIndex1D M a m j + charBit a = Mᵀ.mulVec (fun i => 2 * m i + charBit a) j := by
  obtain ⟨c, hc⟩ := col_sum_odd_g2 hodd hMtM j
  have hdiv : 2 * (charBit a * (((∑ i, M i j) - 1) / 2)) + charBit a = charBit a * ∑ i, M i j := by
    cases a with | false => simp [charBit] | true => simp [charBit]; omega
  simp only [mapIndex1D, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [mul_add, add_assoc, hdiv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma mapIndex1D_inj {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1) (a : Bool) : Function.Injective (mapIndex1D M a) := by
  intro m₁ m₂ h; have hℓne : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hmv : Mᵀ.mulVec (fun i => 2 * m₁ i + charBit a) = Mᵀ.mulVec (fun i => 2 * m₂ i + charBit a) := by
    ext j; rw [← mapIndex1D_mulVec hodd hMtM, ← mapIndex1D_mulVec hodd hMtM, h]
  have hmul : (ℓ : ℤ) • (fun i => 2 * m₁ i + charBit a) = (ℓ : ℤ) • (fun i => 2 * m₂ i + charBit a) := by
    calc (ℓ : ℤ) • (fun i => 2 * m₁ i + charBit a) = (M * Mᵀ).mulVec (fun i => 2 * m₁ i + charBit a) := by rw [hMMt]; simp
      _ = (M * Mᵀ).mulVec (fun i => 2 * m₂ i + charBit a) := by rw [← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_mulVec]
      _ = (ℓ : ℤ) • (fun i => 2 * m₂ i + charBit a) := by rw [hMMt]; simp
  ext i; have := mul_left_cancel₀ hℓne (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hmul i); omega

lemma mapIndex1D_surj {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a₀ b₀ x : ZMod ℓ}
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x)
    (a : Bool) {n : Fin 4 → ℤ} (hn : (fun j => ((2 * n j + charBit a : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x) :
    n ∈ Set.range (mapIndex1D M a) := by
  obtain ⟨μ, hμ⟩ := (mem_planeV_iff_exists_mulVec hMtM hrows hker (fun j => 2 * n j + charBit a)).mp hn
  have hpar : ∀ i : Fin 4, 2 * ((μ i - charBit a) / 2) + charBit a = μ i := fun i => by
    have h1 : (ℓ : ℤ) • μ = M.mulVec (fun j => 2 * n j + charBit a) := by
      calc (ℓ : ℤ) • μ = (M * Mᵀ).mulVec μ := by rw [hMMt]; simp
        _ = M.mulVec (fun j => 2 * n j + charBit a) := by rw [← Matrix.mulVec_mulVec, ← hμ]
    have hmul : (ℓ : ℤ) * μ i = 2 * (∑ j, M i j * n j) + charBit a * ∑ j, M i j := by
      have hi : (ℓ : ℤ) * μ i = ∑ j, M i j * (2 * n j + charBit a) := by
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun h1 i
      rw [hi, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    obtain ⟨r, hr⟩ := row_sum_odd_g2 hodd hMMt i; obtain ⟨k, hk⟩ := (Fact.out : ℓ.Prime).odd_of_ne_two hodd
    have hℓZ : (ℓ : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    rcases Int.even_or_odd (μ i) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hlin : 2 * ((ℓ : ℤ) * t) = 2 * (∑ j, M i j * n j) + charBit a * (2 * r + 1) := by rw [← hr, ← hmul, ht]; ring
      cases a with | false => simp [charBit]; omega | true => simp [charBit] at hlin; omega
    · have hlin : 2 * ((ℓ : ℤ) * t + (k : ℤ)) + 1 = 2 * (∑ j, M i j * n j) + charBit a * (2 * r + 1) := by
        rw [← hr, ← hmul, ht, hℓZ]; ring
      cases a with | false => simp [charBit] at hlin; omega | true => simp [charBit]; omega
  refine ⟨fun i => (μ i - charBit a) / 2, funext fun j => ?_⟩
  have h2 := mapIndex1D_mulVec hodd hMtM a (fun i => (μ i - charBit a) / 2) j
  rw [show (fun i => 2 * ((μ i - charBit a) / 2) + charBit a) = μ from funext hpar] at h2
  have := congrFun hμ j; omega

lemma mapIndex1D_beta_sign {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1) (a b : Bool) (m : Fin 4 → ℤ) :
    Complex.exp (Complex.I * Real.pi * (∑ j, (2 * (mapIndex1D M a m j : ℂ) + (charBit a : ℂ)) * (charBit b : ℂ)) / 2) =
    (signM M) ^ ((if a then 1 else 0) * (if b then 1 else 0)) *
      Complex.exp (Complex.I * Real.pi * (∑ i, (2 * (m i : ℂ) + (charBit a : ℂ)) * (charBit b : ℂ)) / 2) := by
  have hr : ∀ i : Fin 4, 2 * (((∑ j, M i j) - 1) / 2) + 1 = ∑ j, M i j := fun i => by obtain ⟨t, ht⟩ := row_sum_odd_g2 hodd hMMt i; omega
  have hsum : ∑ j, (2 * mapIndex1D M a m j + charBit a) =
      2 * (∑ i, (((∑ j, M i j) - 1) / 2) * (2 * m i + charBit a)) + ∑ i, (2 * m i + charBit a) := by
    have hmv : ∑ j, (2 * mapIndex1D M a m j + charBit a) = ∑ i, (∑ j, M i j) * (2 * m i + charBit a) := by
      trans ∑ j, ∑ i, M i j * (2 * m i + charBit a)
      · exact Finset.sum_congr rfl fun j _ => mapIndex1D_mulVec hodd hMtM a m j
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    rw [hmv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; (conv_lhs => rw [← hr i]); ring
  have harg : Complex.I * Real.pi * (∑ j, (2 * (mapIndex1D M a m j : ℂ) + (charBit a : ℂ)) * (charBit b : ℂ)) / 2 =
      ((charBit b * ∑ i, (((∑ j, M i j) - 1) / 2) * (2 * m i + charBit a) : ℤ) : ℂ) * (Real.pi * Complex.I) +
      Complex.I * Real.pi * (∑ i, (2 * (m i : ℂ) + (charBit a : ℂ)) * (charBit b : ℂ)) / 2 := by
    have hC := congrArg (Int.cast : ℤ → ℂ) hsum; push_cast at hC ⊢; rw [← Finset.sum_mul, ← Finset.sum_mul, hC]; ring
  rw [harg, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]; congr 1
  have hpar : charBit b * ∑ i, (((∑ j, M i j) - 1) / 2) * (2 * m i + charBit a) =
      2 * (charBit b * ∑ i, (((∑ j, M i j) - 1) / 2) * m i) + (charBit a * charBit b) * ∑ i, ((∑ j, M i j) - 1) / 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hpar, zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
  cases a <;> cases b <;> simp [charBit, signM]

lemma coset_bij_1d {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1)
    (x : ZMod ℓ) {d1_int d2_int : Fin 4 → ℤ} (hd1 : ∀ i, (d1_int i : ZMod ℓ) = d₁ a₀ b₀ i)
    (hd2 : ∀ i, (d2_int i : ZMod ℓ) = d₂ a₀ b₀ i) {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x) (a : Bool) :
    Function.Bijective (fun p : (Fin ℓ × Fin ℓ) × (Fin 4 → ℤ) => fun j => mapIndex1D M a p.2 j + cosetRep d1_int d2_int p.1.1 p.1.2 j) := by
  have h2ne : (2 : ZMod ℓ) ≠ 0 := two_ne_zero_zmod hodd
  have hduv : uVec a₀ b₀ x ⬝ᵥ d₁ a₀ b₀ = 1 ∧ uVec a₀ b₀ x ⬝ᵥ d₂ a₀ b₀ = 0 ∧
      vVec a₀ b₀ x ⬝ᵥ d₁ a₀ b₀ = 0 ∧ vVec a₀ b₀ x ⬝ᵥ d₂ a₀ b₀ = 1 :=
    ⟨by simp [uVec, dot_e₁_d₁ hodd hab, dotProduct_comm (d₂ a₀ b₀), dot_d₁_d₂], by simp [uVec, dot_e₁_d₂, dot_d₂_d₂ hab],
     by simp [vVec, dot_e₂_d₁, dot_d₁_d₁ hab], by simp [vVec, dot_e₂_d₂ hodd hab, dot_d₁_d₂]⟩
  refine ⟨fun ⟨⟨c₁, c₂⟩, m⟩ ⟨⟨c₁', c₂'⟩, m'⟩ h => ?_, fun N => ?_⟩
  · have hmem : (fun j => ((2 * (cosetRep d1_int d2_int c₁ c₂ j - cosetRep d1_int d2_int c₁' c₂' j) : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x := by
      rw [mem_planeV_iff_exists_mulVec hMtM hrows hker]; refine ⟨fun i => 2 * (m' i - m i), funext fun j => ?_⟩
      have h1 := mapIndex1D_mulVec hodd hMtM a m j; have h2 := mapIndex1D_mulVec hodd hMtM a m' j
      have hj : mapIndex1D M a m j + cosetRep d1_int d2_int c₁ c₂ j = mapIndex1D M a m' j + cosetRep d1_int d2_int c₁' c₂' j := congrFun h j
      have hs : Mᵀ.mulVec (fun i => 2 * (m' i - m i)) j = Mᵀ.mulVec (fun i => 2 * m' i + charBit a) j - Mᵀ.mulVec (fun i => 2 * m i + charBit a) j := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      omega
    rw [show (fun j => ((2 * (cosetRep d1_int d2_int c₁ c₂ j - cosetRep d1_int d2_int c₁' c₂' j) : ℤ) : ZMod ℓ)) =
        (2 : ZMod ℓ) • ((((c₁ : ZMod ℓ) - (c₁' : ZMod ℓ)) • d₁ a₀ b₀) + (((c₂ : ZMod ℓ) - (c₂' : ZMod ℓ)) • d₂ a₀ b₀)) by
      ext j; simp only [cosetRep, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Int.cast_mul, Int.cast_sub,
        Int.cast_add, Int.cast_natCast, Int.cast_ofNat, hd1, hd2]; ring] at hmem
    have hu0 := (planeV_self_orthogonal hodd hab x _).mp hmem (uVec a₀ b₀ x) (Submodule.subset_span (by simp))
    have hv0 := (planeV_self_orthogonal hodd hab x _).mp hmem (vVec a₀ b₀ x) (Submodule.subset_span (by simp))
    rw [dotProduct_comm] at hu0 hv0
    simp only [dotProduct_smul, dotProduct_add, hduv, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hu0 hv0
    have hc1 : c₁ = c₁' := Fin.ext (by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt c₁.isLt, Nat.mod_eq_of_lt c₁'.isLt]
        using congrArg ZMod.val (sub_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_left h2ne)))
    have hc2 : c₂ = c₂' := Fin.ext (by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt c₂.isLt, Nat.mod_eq_of_lt c₂'.isLt]
        using congrArg ZMod.val (sub_eq_zero.mp ((mul_eq_zero.mp hv0).resolve_left h2ne)))
    cases hc1; cases hc2
    exact Prod.ext rfl (mapIndex1D_inj hodd hMtM hMMt a (funext fun j => by
      have hj : mapIndex1D M a m j + cosetRep d1_int d2_int c₁ c₂ j = mapIndex1D M a m' j + cosetRep d1_int d2_int c₁ c₂ j := congrFun h j
      dsimp only; omega))
  · let w : Fin 4 → ZMod ℓ := fun j => ((2 * N j + charBit a : ℤ) : ZMod ℓ)
    let c₁ : Fin ℓ := ⟨((2 : ZMod ℓ)⁻¹ * (w ⬝ᵥ uVec a₀ b₀ x)).val, ZMod.val_lt _⟩
    let c₂ : Fin ℓ := ⟨((2 : ZMod ℓ)⁻¹ * (w ⬝ᵥ vVec a₀ b₀ x)).val, ZMod.val_lt _⟩
    have hmem : (fun j => ((2 * (N j - cosetRep d1_int d2_int c₁ c₂ j) + charBit a : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x := by
      rw [show (fun j => ((2 * (N j - cosetRep d1_int d2_int c₁ c₂ j) + charBit a : ℤ) : ZMod ℓ)) =
          w - (2 : ZMod ℓ) • ((c₁ : ZMod ℓ) • d₁ a₀ b₀ + (c₂ : ZMod ℓ) • d₂ a₀ b₀) by
        ext j; simp only [w, cosetRep, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, hd1, hd2]; ring,
        planeV_self_orthogonal hodd hab x]
      have h2i : (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 := mul_inv_cancel₀ h2ne
      intro z hz; rcases (mem_planeV_iff z).mp hz with ⟨s, t, rfl⟩
      rw [dotProduct_comm]
      simp only [add_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, dotProduct_add, hduv,
        show (c₁ : ZMod ℓ) = (2 : ZMod ℓ)⁻¹ * (w ⬝ᵥ uVec a₀ b₀ x) by simp [c₁],
        show (c₂ : ZMod ℓ) = (2 : ZMod ℓ)⁻¹ * (w ⬝ᵥ vVec a₀ b₀ x) by simp [c₂],
        dotProduct_comm (uVec a₀ b₀ x) w, dotProduct_comm (vVec a₀ b₀ x) w, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      linear_combination -(s * (w ⬝ᵥ uVec a₀ b₀ x) + t * (w ⬝ᵥ vVec a₀ b₀ x)) * h2i
    obtain ⟨m, hm⟩ := mapIndex1D_surj hodd hMtM hMMt hrows hker a hmem
    exact ⟨((c₁, c₂), m), funext fun j => by have hj : mapIndex1D M a m j = N j - cosetRep d1_int d2_int c₁ c₂ j := congrFun hm j; dsimp only; omega⟩

end Genus2HCDLP

end
