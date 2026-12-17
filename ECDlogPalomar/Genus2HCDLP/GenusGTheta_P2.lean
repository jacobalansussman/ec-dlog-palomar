module

public import ECDlogPalomar.Genus2HCDLP.GenusGTheta_P2a

@[expose] public section

/-!
# Genus-`g` Plane-Sum Factorization (G1a) & Single-Point Coset Expansion (G1b)

Proves `plane_sum_genusG_theta4_factor` (Theorem G1a, exact `4g`-dim factorization for ALL `g`
and `(α, β)` with universal sign `(signM M)^(charParity α β)`) and `single_point_coset_expansion`
(Theorem G1b, exact `ℓ^2`-coset expansion of the single-point `V_x ⊗ ⟨P₁⟩` sum for `g = 2`).
-/

noncomputable section
namespace Genus2HCDLP
open Complex Real LHalf2
open scoped Matrix Classical

/-- **Theorem G1a (`plane_sum_genusG_theta4_factor`)**: Exact `4g`-dim factorization for ALL `g` and `(α, β)`. -/
theorem plane_sum_genusG_theta4_factor {g ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ) {u_int v_int : Fin 4 → ℤ}
    (hu : ∀ i, (u_int i : ZMod ℓ) = uVec a₀ b₀ x i) (hv : ∀ i, (v_int i : ZMod ℓ) = vVec a₀ b₀ x i)
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : PosDefIm Ω) (α β : Fin g → Bool) (Z : Fin 4 → Fin g → ℂ) :
    ∑ j : Fin g → Fin ℓ, ∑ k : Fin g → Fin ℓ,
      ((-1 : ℂ) ^ (∑ r : Fin g, ∑ i : Fin 4, charBit (α r) * ((j r : ℤ) * u_int i + (k r : ℤ) * v_int i))) *
        riemannTheta4 g Ω α β (fun i r => (ℓ : ℂ) * Z i r + (((j r : ℤ) * u_int i + (k r : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ)) =
    ((ℓ : ℂ) ^ (2 * g)) * ((signM M) ^ (charParity α β)) *
      riemannTheta4 g ((ℓ : ℂ) • Ω) α β (fun i r => (ℓ : ℂ) * ∑ j : Fin 4, (M i j : ℂ) * Z j r) := by
  have hℓodd : Odd ℓ := (Fact.out : ℓ.Prime).odd_of_ne_two hodd; have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  let au : (Fin 4 → Fin g → ℤ) → Fin g → ℤ := fun N r => ∑ i, ((2 * N i r + charBit (α r) + charBit (α r) * (ℓ : ℤ)) / 2) * u_int i
  let av : (Fin 4 → Fin g → ℤ) → Fin g → ℤ := fun N r => ∑ i, ((2 * N i r + charBit (α r) + charBit (α r) * (ℓ : ℤ)) / 2) * v_int i
  let F : (Fin g → Fin ℓ) → (Fin g → Fin ℓ) → (Fin 4 → Fin g → ℤ) → ℂ := fun j k N =>
    riemannTheta4Term g Ω α β (fun i r => (ℓ : ℂ) * Z i r) N *
      Complex.exp (2 * Complex.I * Real.pi * ((∑ r, (au N r * (j r : ℤ) + av N r * (k r : ℤ)) : ℤ) : ℂ) / (ℓ : ℂ))
  have hpt : ∀ (j k : Fin g → Fin ℓ) (N : Fin 4 → Fin g → ℤ),
      ((-1 : ℂ) ^ (∑ r, ∑ i, charBit (α r) * ((j r : ℤ) * u_int i + (k r : ℤ) * v_int i))) *
      riemannTheta4Term g Ω α β (fun i r => (ℓ : ℂ) * Z i r + (((j r : ℤ) * u_int i + (k r : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ)) N = F j k N := fun j k N => by
    have harg : (∑ r, ∑ i, ((2 * N i r + charBit (α r) + charBit (α r) * (ℓ : ℤ)) / 2) * ((j r : ℤ) * u_int i + (k r : ℤ) * v_int i)) =
        ∑ r, (au N r * (j r : ℤ) + av N r * (k r : ℤ)) := Finset.sum_congr rfl fun r _ => by
      simp only [au, av, Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [riemannTheta4Term_shift hℓodd, harg]
  have hFsum : ∀ j k, Summable (F j k) := fun j k => ((summable_riemannTheta4Term hΩ α β _).mul_left _).congr (hpt j k)
  have hstep1 : (∑ j : Fin g → Fin ℓ, ∑ k : Fin g → Fin ℓ,
      ((-1 : ℂ) ^ (∑ r, ∑ i, charBit (α r) * ((j r : ℤ) * u_int i + (k r : ℤ) * v_int i))) *
        riemannTheta4 g Ω α β (fun i r => (ℓ : ℂ) * Z i r + (((j r : ℤ) * u_int i + (k r : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ))) =
      ((ℓ : ℂ) ^ (2 * g)) * ∑' N : Fin 4 → Fin g → ℤ,
        if (∀ r, (fun i => ((2 * N i r + charBit (α r) : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x)
        then riemannTheta4Term g Ω α β (fun i r => (ℓ : ℂ) * Z i r) N else 0 := by
    have houter : ∀ j ∈ (Finset.univ : Finset (Fin g → Fin ℓ)), Summable (fun N => ∑ k : Fin g → Fin ℓ, F j k N) :=
      fun j _ => summable_sum fun k _ => hFsum j k
    calc (∑ j : Fin g → Fin ℓ, ∑ k : Fin g → Fin ℓ,
            ((-1 : ℂ) ^ (∑ r, ∑ i, charBit (α r) * ((j r : ℤ) * u_int i + (k r : ℤ) * v_int i))) *
              riemannTheta4 g Ω α β (fun i r => (ℓ : ℂ) * Z i r + (((j r : ℤ) * u_int i + (k r : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ)))
        = ∑ j : Fin g → Fin ℓ, ∑' N, ∑ k : Fin g → Fin ℓ, F j k N := Finset.sum_congr rfl fun j _ => by
            rw [Summable.tsum_finsetSum (fun k _ => hFsum j k)]
            exact Finset.sum_congr rfl fun k _ => by rw [riemannTheta4_eq_tsum hΩ, ← tsum_mul_left]; exact tsum_congr (hpt j k)
      _ = ∑' N, ∑ j : Fin g → Fin ℓ, ∑ k : Fin g → Fin ℓ, F j k N := (Summable.tsum_finsetSum houter).symm
      _ = _ := by
          rw [← tsum_mul_left]; refine tsum_congr fun N => ?_
          simp only [F, ← Finset.mul_sum, fin_prod_char_orthogonality hℓpos, au, av, dvd_half_shift_iff hℓodd, ← mem_planeV_iff_dvd_uv hodd hab x hu hv]
          split_ifs <;> ring
  let φ : (Fin 4 → Fin g → ℤ) → (Fin 4 → Fin g → ℤ) := fun m j r => mapIndex1D M (α r) (fun i => m i r) j
  have hinj : Function.Injective φ := fun m₁ m₂ h => by
    ext i r; exact congrFun (mapIndex1D_inj hodd hMtM hMMt (α r) (funext fun j => congrFun (congrFun h j) r)) i
  have hsupp : Function.support (fun N : Fin 4 → Fin g → ℤ =>
      if (∀ r, (fun j => ((2 * N j r + charBit (α r) : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x)
      then riemannTheta4Term g Ω α β (fun j r => (ℓ : ℂ) * Z j r) N else 0) ⊆ Set.range φ := by
    intro N hN; by_contra hnot; apply hN; rw [ite_eq_right_iff]; intro hmem; exfalso; apply hnot
    choose m hm using fun r => mapIndex1D_surj hodd hMtM hMMt hrows hker (α r) (hmem r)
    exact ⟨fun i r => m r i, by ext j r; exact congrFun (hm r) j⟩
  have hmem : ∀ m r, (fun j => ((2 * φ m j r + charBit (α r) : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x := fun m r => by
    rw [mem_planeV_iff_exists_mulVec hMtM hrows hker]
    exact ⟨fun i => 2 * m i r + charBit (α r), funext fun j => mapIndex1D_mulVec hodd hMtM (α r) _ j⟩
  have hterm : ∀ m, riemannTheta4Term g Ω α β (fun j r => (ℓ : ℂ) * Z j r) (φ m) =
      ((signM M) ^ (charParity α β)) * riemannTheta4Term g ((ℓ : ℂ) • Ω) α β (fun i r => (ℓ : ℂ) * ∑ j, (M i j : ℂ) * Z j r) m := fun m => by
    rw [riemannTheta4Term_eq_exp, riemannTheta4Term_eq_exp]; dsimp only
    have hν : ∀ r j, (2 * (φ m j r : ℂ) + (charBit (α r) : ℂ)) = ∑ i, (M i j : ℂ) * (2 * (m i r : ℂ) + (charBit (α r) : ℂ)) := fun r j => by
      simpa [Matrix.mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℂ) (mapIndex1D_mulVec hodd hMtM (α r) (fun i => m i r) j)
    have hq : ∑ j, ∑ r, ∑ s, (2 * (φ m j r : ℂ) + (charBit (α r) : ℂ)) * Ω r s * (2 * (φ m j s : ℂ) + (charBit (α s) : ℂ)) =
        ∑ i, ∑ r, ∑ s, (2 * (m i r : ℂ) + (charBit (α r) : ℂ)) * (((ℓ : ℂ) • Ω) r s) * (2 * (m i s : ℂ) + (charBit (α s) : ℂ)) := by
      (conv_lhs => rw [Finset.sum_comm]); (conv_rhs => rw [Finset.sum_comm])
      refine Finset.sum_congr rfl fun r _ => ?_
      (conv_lhs => rw [Finset.sum_comm]); (conv_rhs => rw [Finset.sum_comm])
      refine Finset.sum_congr rfl fun s _ => ?_
      have hC : ∑ j, (2 * (φ m j r : ℂ) + (charBit (α r) : ℂ)) * (2 * (φ m j s : ℂ) + (charBit (α s) : ℂ)) =
          (ℓ : ℂ) * ∑ i, (2 * (m i r : ℂ) + (charBit (α r) : ℂ)) * (2 * (m i s : ℂ) + (charBit (α s) : ℂ)) := by
        have hZ := dot_MT_mulVec hMMt (fun i => 2 * m i r + charBit (α r)) (fun i => 2 * m i s + charBit (α s))
        simp_rw [dotProduct, ← mapIndex1D_mulVec hodd hMtM] at hZ; simpa [φ] using congrArg (Int.cast : ℤ → ℂ) hZ
      calc _ = Ω r s * ∑ j, (2 * (φ m j r : ℂ) + (charBit (α r) : ℂ)) * (2 * (φ m j s : ℂ) + (charBit (α s) : ℂ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = Ω r s * ((ℓ : ℂ) * ∑ i, (2 * (m i r : ℂ) + (charBit (α r) : ℂ)) * (2 * (m i s : ℂ) + (charBit (α s) : ℂ))) := by rw [hC]
        _ = _ := by simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hl : ∑ j, ∑ r, (2 * (φ m j r : ℂ) + (charBit (α r) : ℂ)) * ((ℓ : ℂ) * Z j r) =
        ∑ i, ∑ r, (2 * (m i r : ℂ) + (charBit (α r) : ℂ)) * ((ℓ : ℂ) * ∑ j, (M i j : ℂ) * Z j r) := by
      (conv_lhs => rw [Finset.sum_comm]); (conv_rhs => rw [Finset.sum_comm])
      refine Finset.sum_congr rfl fun r _ => ?_; simp_rw [hν r, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hβ : Complex.exp (Complex.I * Real.pi * (∑ j, ∑ r, (2 * (φ m j r : ℂ) + (charBit (α r) : ℂ)) * (charBit (β r) : ℂ)) / 2) =
        ((signM M) ^ (charParity α β)) *
          Complex.exp (Complex.I * Real.pi * (∑ i, ∑ r, (2 * (m i r : ℂ) + (charBit (α r) : ℂ)) * (charBit (β r) : ℂ)) / 2) := by
      (conv_lhs => rw [Finset.sum_comm]); (conv_rhs => rw [Finset.sum_comm])
      rw [Finset.mul_sum, Finset.sum_div, Complex.exp_sum, Finset.mul_sum, Finset.sum_div, Complex.exp_sum]
      trans ∏ r : Fin g, ((signM M) ^ ((if α r then 1 else 0) * (if β r then 1 else 0)) *
          Complex.exp (Complex.I * Real.pi * (∑ i, (2 * (m i r : ℂ) + (charBit (α r) : ℂ)) * (charBit (β r) : ℂ)) / 2))
      · exact Finset.prod_congr rfl fun r _ => mapIndex1D_beta_sign hodd hMtM hMMt (α r) (β r) (fun i => m i r)
      · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_mod_two_of_sq_eq_one (signM_sq M)]; rfl
    simp only [Complex.exp_add]; rw [hq, hl, hβ]; ring
  rw [hstep1, ← hinj.tsum_eq hsupp, tsum_congr fun m => ite_eq_left (hmem m),
    tsum_congr hterm, tsum_mul_left, ← riemannTheta4_eq_tsum (hΩ.smul_nat hℓpos), mul_assoc]

/-- **Theorem G1b (`single_point_coset_expansion`)**: Exact `ℓ^2`-coset expansion of the
    single-point `V_x ⊗ ⟨P₁⟩` sum for `g = 2`, explicitly displaying the `ℓ^2` coset shifts `(0, (1/ℓ) M r)`. -/
theorem single_point_coset_expansion {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ) {u_int v_int d1_int d2_int : Fin 4 → ℤ}
    (hu : ∀ i, (u_int i : ZMod ℓ) = uVec a₀ b₀ x i) (hv : ∀ i, (v_int i : ZMod ℓ) = vVec a₀ b₀ x i)
    (hd1 : ∀ i, (d1_int i : ZMod ℓ) = d₁ a₀ b₀ i) (hd2 : ∀ i, (d2_int i : ZMod ℓ) = d₂ a₀ b₀ i)
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x)
    {Ω : Matrix (Fin 2) (Fin 2) ℂ} (hΩ : PosDefIm Ω) (hΩsym : Ω 0 1 = Ω 1 0)
    (α β : Fin 2 → Bool) (Z : Fin 4 → Fin 2 → ℂ) :
    ∑ j : Fin ℓ, ∑ k : Fin ℓ,
      ((-1 : ℂ) ^ (∑ i : Fin 4, charBit (α 0) * ((j : ℤ) * u_int i + (k : ℤ) * v_int i))) *
        riemannTheta4 2 Ω α β (fun i => ![(ℓ : ℂ) * Z i 0 + (((j : ℤ) * u_int i + (k : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ), (ℓ : ℂ) * Z i 1]) =
    ((ℓ : ℂ) ^ 2) * ((signM M) ^ (charParity α β)) *
      ∑ c₁ : Fin ℓ, ∑ c₂ : Fin ℓ, let r := cosetRep d1_int d2_int c₁ c₂
        cosetFactor Ω ℓ β Z r * riemannTheta4 2 ((ℓ : ℂ) • Ω) α β (fun i s =>
          (ℓ : ℂ) * (∑ j : Fin 4, (M i j : ℂ) * Z j s) + ∑ t : Fin 2, (((ℓ : ℂ) • Ω) s t) * cosetShift M ℓ r i t) := by
  have hℓodd : Odd ℓ := (Fact.out : ℓ.Prime).odd_of_ne_two hodd; have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓpos.ne'
  let au : (Fin 4 → Fin 2 → ℤ) → ℤ := fun N => ∑ i, ((2 * N i 0 + charBit (α 0) + charBit (α 0) * (ℓ : ℤ)) / 2) * u_int i
  let av : (Fin 4 → Fin 2 → ℤ) → ℤ := fun N => ∑ i, ((2 * N i 0 + charBit (α 0) + charBit (α 0) * (ℓ : ℤ)) / 2) * v_int i
  let F : Fin ℓ → Fin ℓ → (Fin 4 → Fin 2 → ℤ) → ℂ := fun j k N =>
    riemannTheta4Term 2 Ω α β (fun i s => (ℓ : ℂ) * Z i s) N *
      Complex.exp (2 * Complex.I * Real.pi * ((au N * (j : ℤ) : ℤ) : ℂ) / (ℓ : ℂ)) *
      Complex.exp (2 * Complex.I * Real.pi * ((av N * (k : ℤ) : ℤ) : ℂ) / (ℓ : ℂ))
  have hpt : ∀ (j k : Fin ℓ) (N : Fin 4 → Fin 2 → ℤ),
      ((-1 : ℂ) ^ (∑ i, charBit (α 0) * ((j : ℤ) * u_int i + (k : ℤ) * v_int i))) *
      riemannTheta4Term 2 Ω α β (fun i => ![(ℓ : ℂ) * Z i 0 + (((j : ℤ) * u_int i + (k : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ), (ℓ : ℂ) * Z i 1]) N = F j k N := fun j k N => by
    let W : Fin 4 → Fin 2 → ℤ := fun i s => match s with | ⟨0, _⟩ => (j : ℤ) * u_int i + (k : ℤ) * v_int i | ⟨1, _⟩ => 0
    rw [show (fun i => ![(ℓ : ℂ) * Z i 0 + (((j : ℤ) * u_int i + (k : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ), (ℓ : ℂ) * Z i 1]) =
        (fun i s => (ℓ : ℂ) * Z i s + (W i s : ℂ) / (ℓ : ℂ)) by ext i s; fin_cases s <;> simp [W]]
    have hsh := riemannTheta4Term_shift hℓodd Ω α β (fun i s => (ℓ : ℂ) * Z i s) W N
    simp only [Fin.sum_univ_two, W, mul_zero, Finset.sum_const_zero, add_zero] at hsh ⊢
    rw [hsh]; simp only [F, mul_assoc, ← Complex.exp_add]; congr 2
    rw [show (∑ i, ((2 * N i 0 + charBit (α 0) + charBit (α 0) * (ℓ : ℤ)) / 2) * ((j : ℤ) * u_int i + (k : ℤ) * v_int i)) =
        au N * (j : ℤ) + av N * (k : ℤ) by simp only [au, av, Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring]
    push_cast; ring
  have hFsum : ∀ j k, Summable (F j k) := fun j k => ((summable_riemannTheta4Term hΩ α β _).mul_left _).congr (hpt j k)
  have hstep1 : (∑ j : Fin ℓ, ∑ k : Fin ℓ, ((-1 : ℂ) ^ (∑ i, charBit (α 0) * ((j : ℤ) * u_int i + (k : ℤ) * v_int i))) *
        riemannTheta4 2 Ω α β (fun i => ![(ℓ : ℂ) * Z i 0 + (((j : ℤ) * u_int i + (k : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ), (ℓ : ℂ) * Z i 1])) =
      ((ℓ : ℂ) ^ 2) * ∑' N : Fin 4 → Fin 2 → ℤ,
        if (fun i => ((2 * N i 0 + charBit (α 0) : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x
        then riemannTheta4Term 2 Ω α β (fun i s => (ℓ : ℂ) * Z i s) N else 0 := by
    calc _ = ∑ j : Fin ℓ, ∑' N, ∑ k : Fin ℓ, F j k N := Finset.sum_congr rfl fun j _ => by
            rw [Summable.tsum_finsetSum (fun k _ => hFsum j k)]
            exact Finset.sum_congr rfl fun k _ => by rw [riemannTheta4_eq_tsum hΩ, ← tsum_mul_left]; exact tsum_congr (hpt j k)
      _ = ∑' N, ∑ j : Fin ℓ, ∑ k : Fin ℓ, F j k N := (Summable.tsum_finsetSum fun j _ => summable_sum fun k _ => hFsum j k).symm
      _ = _ := by
          rw [← tsum_mul_left]; refine tsum_congr fun N => ?_
          have hf : ∑ j : Fin ℓ, ∑ k : Fin ℓ, F j k N = riemannTheta4Term 2 Ω α β (fun i s => (ℓ : ℂ) * Z i s) N *
              (∑ j : Fin ℓ, Complex.exp (2 * Complex.I * Real.pi * ((au N * (j : ℤ) : ℤ) : ℂ) / (ℓ : ℂ))) *
              (∑ k : Fin ℓ, Complex.exp (2 * Complex.I * Real.pi * ((av N * (k : ℤ) : ℤ) : ℂ) / (ℓ : ℂ))) := by simp only [F, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [hf, Fin.sum_univ_eq_sum_range (fun j : ℕ => Complex.exp (2 * Complex.I * Real.pi * ((au N * (j : ℤ) : ℤ) : ℂ) / (ℓ : ℂ))),
            Fin.sum_univ_eq_sum_range (fun k : ℕ => Complex.exp (2 * Complex.I * Real.pi * ((av N * (k : ℤ) : ℤ) : ℂ) / (ℓ : ℂ))),
            LHalf2.ThetaUniformization.fin_char_orthogonality hℓpos, LHalf2.ThetaUniformization.fin_char_orthogonality hℓpos]
          simp only [au, av, dvd_half_shift_iff hℓodd, mem_planeV_iff_dvd_uv hodd hab x hu hv]
          by_cases h1 : (ℓ : ℤ) ∣ ∑ i, (2 * N i 0 + charBit (α 0)) * u_int i <;>
            by_cases h2 : (ℓ : ℤ) ∣ ∑ i, (2 * N i 0 + charBit (α 0)) * v_int i <;> simp [h1, h2]
          ring
  let ψ : (Fin ℓ × Fin ℓ) × (Fin 4 → Fin 2 → ℤ) → (Fin 4 → Fin 2 → ℤ) := fun ⟨⟨c₁, c₂⟩, m⟩ j s =>
    match s with | ⟨0, _⟩ => mapIndex1D M (α 0) (fun i => m i 0) j | ⟨1, _⟩ => mapIndex1D M (α 1) (fun i => m i 1) j + cosetRep d1_int d2_int c₁ c₂ j
  have hbij := coset_bij_1d hodd hab x hd1 hd2 hMtM hMMt hrows hker (α 1)
  have hψinj : Function.Injective ψ := by
    rintro ⟨c, m⟩ ⟨c', m'⟩ h
    have hm0 := mapIndex1D_inj hodd hMtM hMMt (α 0) (funext fun j => congrFun (congrFun h j) 0)
    have h1 : (c, fun i => m i 1) = (c', fun i => m' i 1) := hbij.1 (funext fun j => congrFun (congrFun h j) 1)
    exact Prod.ext (show c = c' from congrArg Prod.fst h1) (funext fun i => funext fun s => by
      fin_cases s; exact congrFun hm0 i; exact congrFun (congrArg Prod.snd h1) i)
  have hψsupp : Function.support (fun N : Fin 4 → Fin 2 → ℤ =>
      if (fun j => ((2 * N j 0 + charBit (α 0) : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x
      then riemannTheta4Term 2 Ω α β (fun i s => (ℓ : ℂ) * Z i s) N else 0) ⊆ Set.range ψ := by
    intro N hN; by_contra hnot; apply hN; rw [ite_eq_right_iff]; intro hmem0; exfalso; apply hnot
    obtain ⟨m0, hm0⟩ := mapIndex1D_surj hodd hMtM hMMt hrows hker (α 0) hmem0
    obtain ⟨⟨c, m1⟩, hm1⟩ := hbij.2 (fun j => N j 1)
    refine ⟨(c, fun i s => match s with | ⟨0, _⟩ => m0 i | ⟨1, _⟩ => m1 i), funext fun j => funext fun s => ?_⟩
    fin_cases s; exact congrFun hm0 j; exact congrFun hm1 j
  have hψmem : ∀ p, (fun j => ((2 * ψ p j 0 + charBit (α 0) : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x := fun ⟨_, m⟩ => by
    rw [mem_planeV_iff_exists_mulVec hMtM hrows hker]; exact ⟨fun i => 2 * m i 0 + charBit (α 0), funext fun j => mapIndex1D_mulVec hodd hMtM (α 0) _ j⟩
  have hterm : ∀ c₁ c₂ m, riemannTheta4Term 2 Ω α β (fun i s => (ℓ : ℂ) * Z i s) (ψ ((c₁, c₂), m)) =
      ((signM M) ^ (charParity α β)) * cosetFactor Ω ℓ β Z (cosetRep d1_int d2_int c₁ c₂) *
        riemannTheta4Term 2 ((ℓ : ℂ) • Ω) α β (fun i s => (ℓ : ℂ) * (∑ j, (M i j : ℂ) * Z j s) +
          ∑ t, (((ℓ : ℂ) • Ω) s t) * cosetShift M ℓ (cosetRep d1_int d2_int c₁ c₂) i t) m := by
    intro c₁ c₂ m; set r := cosetRep d1_int d2_int c₁ c₂
    rw [riemannTheta4Term_eq_exp, riemannTheta4Term_eq_exp]; dsimp only; unfold cosetFactor
    have hν0 : ∀ j, (2 * (ψ ((c₁, c₂), m) j 0 : ℂ) + (charBit (α 0) : ℂ)) = ∑ i, (M i j : ℂ) * (2 * (m i 0 : ℂ) + (charBit (α 0) : ℂ)) := fun j => by
      simpa [ψ, Matrix.mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℂ) (mapIndex1D_mulVec hodd hMtM (α 0) (fun i => m i 0) j)
    have hν1 : ∀ j, (2 * (ψ ((c₁, c₂), m) j 1 : ℂ) + (charBit (α 1) : ℂ)) = (∑ i, (M i j : ℂ) * (2 * (m i 1 : ℂ) + (charBit (α 1) : ℂ))) + 2 * (r j : ℂ) := fun j => by
      have h1 := congrArg (Int.cast : ℤ → ℂ) (mapIndex1D_mulVec hodd hMtM (α 1) (fun i => m i 1) j)
      simp only [ψ, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Int.cast_sum] at h1 ⊢; linear_combination h1
    have hdot : ∀ u v : Fin 4 → ℤ, ∑ j, (∑ i, (M i j : ℂ) * (u i : ℂ)) * (∑ i, (M i j : ℂ) * (v i : ℂ)) = (ℓ : ℂ) * ∑ i, (u i : ℂ) * (v i : ℂ) :=
      fun u v => by simpa [Matrix.mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℂ) (dot_MT_mulVec hMMt u v)
    have hdotR : ∀ (u : Fin 4 → ℤ) (w : Fin 4 → ℂ), ∑ j, (∑ i, (M i j : ℂ) * (u i : ℂ)) * w j = ∑ i, (u i : ℂ) * (∑ j, (M i j : ℂ) * w j) :=
      fun u w => by simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hpull1 : ∀ (c : ℂ) (f g : Fin 4 → ℂ), ∑ j, f j * c * g j = c * ∑ j, f j * g j := fun c f g => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hpull2 : ∀ (c : ℂ) (f g : Fin 4 → ℂ), ∑ j, f j * (c * g j) = c * ∑ j, f j * g j := fun c f g => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hpull3 : ∀ (c : ℂ) (f g : Fin 4 → ℂ), ∑ j, (c * f j) * g j = c * ∑ j, f j * g j := fun c f g => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hq_hl : Complex.I * Real.pi * (∑ j : Fin 4, ∑ s : Fin 2, ∑ t : Fin 2,
        (2 * (ψ ((c₁, c₂), m) j s : ℂ) + (charBit (α s) : ℂ)) * Ω s t * (2 * (ψ ((c₁, c₂), m) j t : ℂ) + (charBit (α t) : ℂ))) / 4 +
        Complex.I * Real.pi * (∑ j : Fin 4, ∑ s : Fin 2, (2 * (ψ ((c₁, c₂), m) j s : ℂ) + (charBit (α s) : ℂ)) * ((ℓ : ℂ) * Z j s)) =
        (Complex.I * Real.pi * Ω 1 1 * (∑ j : Fin 4, (r j : ℂ) ^ 2) + 2 * Complex.I * Real.pi * (ℓ : ℂ) * (∑ j : Fin 4, (r j : ℂ) * Z j 1)) +
        (Complex.I * Real.pi * (∑ i : Fin 4, ∑ s : Fin 2, ∑ t : Fin 2, (2 * (m i s : ℂ) + (charBit (α s) : ℂ)) * (((ℓ : ℂ) • Ω) s t) * (2 * (m i t : ℂ) + (charBit (α t) : ℂ))) / 4 +
        Complex.I * Real.pi * (∑ i : Fin 4, ∑ s : Fin 2, (2 * (m i s : ℂ) + (charBit (α s) : ℂ)) *
          ((ℓ : ℂ) * (∑ j, (M i j : ℂ) * Z j s) + ∑ t, (((ℓ : ℂ) • Ω) s t) * cosetShift M ℓ r i t))) := by
      simp only [Fin.sum_univ_two, hν0, hν1, cosetShift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul, mul_zero, zero_add, hΩsym]
      set μ0 : Fin 4 → ℤ := fun i => 2 * m i 0 + charBit (α 0); set μ1 : Fin 4 → ℤ := fun i => 2 * m i 1 + charBit (α 1)
      have hμ0c : ∀ i, 2 * (m i 0 : ℂ) + (charBit (α 0) : ℂ) = (μ0 i : ℂ) := fun i => by simp [μ0]
      have hμ1c : ∀ i, 2 * (m i 1 : ℂ) + (charBit (α 1) : ℂ) = (μ1 i : ℂ) := fun i => by simp [μ1]
      simp only [hμ0c, hμ1c]
      set A0 : Fin 4 → ℂ := fun j => ∑ i, (M i j : ℂ) * (μ0 i : ℂ); set A1 : Fin 4 → ℂ := fun j => ∑ i, (M i j : ℂ) * (μ1 i : ℂ)
      have hA0 : ∀ j, ∑ i, (M i j : ℂ) * (μ0 i : ℂ) = A0 j := fun _ => rfl; have hA1 : ∀ j, ∑ i, (M i j : ℂ) * (μ1 i : ℂ) = A1 j := fun _ => rfl
      have hsh : ∀ (c : ℂ) (i : Fin 4), (ℓ : ℂ) * c * ((∑ j, (M i j : ℂ) * (r j : ℂ)) / (ℓ : ℂ)) = c * (∑ j, (M i j : ℂ) * (r j : ℂ)) := fun _ _ => by field_simp [hℓne]
      have hrr : ∑ j, 2 * (r j : ℂ) * Ω 1 1 * (2 * (r j : ℂ)) = 4 * Ω 1 1 * ∑ j, (r j : ℂ) ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have hcomm1 : ∀ (f g : Fin 4 → ℂ), ∑ j, g j * f j = ∑ j, f j * g j := fun f g => Finset.sum_congr rfl fun j _ => by ring
      simp only [hA0, hA1, hsh, mul_add, add_mul, Finset.sum_add_distrib, hrr, hpull1, hpull2, hpull3]
      rw [hcomm1 A0 (fun j => (r j : ℂ)), hcomm1 A1 (fun j => (r j : ℂ)),
        (hdot μ0 μ0 : ∑ j, A0 j * A0 j = _), (hdot μ0 μ1 : ∑ j, A0 j * A1 j = _), (hdot μ1 μ0 : ∑ j, A1 j * A0 j = _),
        (hdot μ1 μ1 : ∑ j, A1 j * A1 j = _), (hdotR μ0 (fun j => (r j : ℂ)) : ∑ j, A0 j * (r j : ℂ) = _),
        (hdotR μ1 (fun j => (r j : ℂ)) : ∑ j, A1 j * (r j : ℂ) = _), (hdotR μ0 (fun j => Z j 0) : ∑ j, A0 j * Z j 0 = _),
        (hdotR μ1 (fun j => Z j 1) : ∑ j, A1 j * Z j 1 = _)]; ring
    have hβ : Complex.exp (Complex.I * Real.pi * (∑ j, ∑ s, (2 * (ψ ((c₁, c₂), m) j s : ℂ) + (charBit (α s) : ℂ)) * (charBit (β s) : ℂ)) / 2) =
        ((signM M) ^ (charParity α β)) * ((-1 : ℂ) ^ (charBit (β 1) * ∑ j : Fin 4, r j)) *
        Complex.exp (Complex.I * Real.pi * (∑ i, ∑ s, (2 * (m i s : ℂ) + (charBit (α s) : ℂ)) * (charBit (β s) : ℂ)) / 2) := by
      simp only [Fin.sum_univ_two, Finset.sum_add_distrib, mul_add, add_div, Complex.exp_add]
      have h1r : Complex.exp (Complex.I * Real.pi * (∑ j, (2 * (ψ ((c₁, c₂), m) j 1 : ℂ) + (charBit (α 1) : ℂ)) * (charBit (β 1) : ℂ)) / 2) =
          ((-1 : ℂ) ^ (charBit (β 1) * ∑ j : Fin 4, r j)) *
          Complex.exp (Complex.I * Real.pi * (∑ j, (2 * (mapIndex1D M (α 1) (fun i => m i 1) j : ℂ) + (charBit (α 1) : ℂ)) * (charBit (β 1) : ℂ)) / 2) := by
        rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul, ← Complex.exp_add]; congr 1
        simp only [ψ, Int.cast_add, Int.cast_mul, Int.cast_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1r, mapIndex1D_beta_sign hodd hMtM hMMt (α 0) (β 0), mapIndex1D_beta_sign hodd hMtM hMMt (α 1) (β 1),
        show charParity α β = ((if α 0 then 1 else 0) * (if β 0 then 1 else 0) + (if α 1 then 1 else 0) * (if β 1 then 1 else 0)) % 2 by
          simp [charParity, Fin.sum_univ_two], ← pow_mod_two_of_sq_eq_one (signM_sq M), pow_add]; ring
    simp only [Complex.exp_add]; rw [← Complex.exp_add, hq_hl, hβ]; simp only [Complex.exp_add]; ring
  have hsum_ψ : Summable (fun p : (Fin ℓ × Fin ℓ) × (Fin 4 → Fin 2 → ℤ) => riemannTheta4Term 2 Ω α β (fun i s => (ℓ : ℂ) * Z i s) (ψ p)) :=
    (summable_riemannTheta4Term hΩ α β _).comp_injective hψinj
  rw [hstep1, ← hψinj.tsum_eq hψsupp, tsum_congr fun p => ite_eq_left (hψmem p), hsum_ψ.tsum_prod, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [tsum_congr fun m => hterm _ _ m, tsum_mul_left, ← riemannTheta4_eq_tsum (hΩ.smul_nat hℓpos), mul_assoc, ← Finset.mul_sum]

end Genus2HCDLP

end
