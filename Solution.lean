module

public import ECDlogPalomar

@[expose] public section

/-!
# Proved Solutions (`ECDlogPalomar`)

Connects all definitions and all four advertised headline theorems in `Challenge.lean` to the
verified Lean 4 (`v4.37.0`) proof development in `ECDlogPalomar/`.
-/

namespace ECDlogPalomar

open scoped BigOperators Matrix
noncomputable section

abbrev Eta := Fin 4 → Bool

def xorEta (a b : Eta) : Eta := fun i => xor (a i) (b i)

def allOnes : Eta := fun _ => true

def hammingWt (η : Eta) : ℕ := (Finset.univ.filter (fun i : Fin 4 => η i = true)).card

def whtSign {R : Type*} [CommRing R] (a b : Eta) : R :=
  ∏ i : Fin 4, if a i && b i then (-1 : R) else 1

def whtPair {R : Type*} [CommRing R] (hU hV : Eta → R) (a : Eta) : R :=
  ∑ η : Eta, whtSign a η * (hU η * hV η)

def intParity (n : Fin 4 → ℤ) : Eta := fun i => decide (n i % 2 = 1)

def oddVec (n : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => 2 * n i + 1

def quadForm (M : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℤ) : ℂ :=
  ∑ i, ∑ j, (v i : ℂ) * M i j * (v j : ℂ)

def linForm (U : Fin 4 → ℂ) (v : Fin 4 → ℤ) : ℂ :=
  ∑ i : Fin 4, U i * (v i : ℂ)

def oddExp (M : Matrix (Fin 4) (Fin 4) ℂ) (U : Fin 4 → ℂ) (n : Fin 4 → ℤ) : ℂ :=
  Complex.exp (quadForm M (oddVec n) + linForm U (oddVec n))

def oddTheta (M : Matrix (Fin 4) (Fin 4) ℂ) (U : Fin 4 → ℂ) (η : Eta) : ℂ :=
  ∑' n, whtSign η (intParity n) * oddExp M U n

def e₁ {ℓ : ℕ} (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := ![1, 0, a₀, b₀]
def e₂ {ℓ : ℕ} (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := ![0, 1, -b₀, a₀]
def d₁ {ℓ : ℕ} (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := (2 : ZMod ℓ)⁻¹ • ![1, 0, -a₀, -b₀]
def d₂ {ℓ : ℕ} (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := (2 : ZMod ℓ)⁻¹ • ![0, 1, b₀, -a₀]

def uVec {ℓ : ℕ} (a₀ b₀ X : ZMod ℓ) : Fin 4 → ZMod ℓ := e₁ a₀ b₀ + X • d₂ a₀ b₀
def vVec {ℓ : ℕ} (a₀ b₀ X : ZMod ℓ) : Fin 4 → ZMod ℓ := e₂ a₀ b₀ - X • d₁ a₀ b₀

def planeV {ℓ : ℕ} (a₀ b₀ X : ZMod ℓ) : Submodule (ZMod ℓ) (Fin 4 → ZMod ℓ) :=
  Submodule.span (ZMod ℓ) {uVec a₀ b₀ X, vVec a₀ b₀ X}

def charBit (b : Bool) : ℤ := if b then 1 else 0

def charParity {g : ℕ} (α β : Fin g → Bool) : ℕ :=
  (∑ r : Fin g, (if α r then 1 else 0) * (if β r then 1 else 0)) % 2

def PosDefIm {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * (∑ r, (x r) ^ 2) ≤ ∑ r, ∑ s, x r * (Ω r s).im * x s

def riemannThetaTerm (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → Bool)
    (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  let ν : Fin g → ℂ := fun r => 2 * (n r : ℂ) + (charBit (α r) : ℂ)
  Complex.exp (Complex.I * Real.pi * (∑ r, ∑ s, ν r * Ω r s * ν s) / 4 +
    Complex.I * Real.pi * (∑ r, ν r * z r) + Complex.I * Real.pi * (∑ r, ν r * (charBit (β r) : ℂ)) / 2)

def riemannTheta (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → Bool) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, riemannThetaTerm g Ω α β z n

def riemannTheta4 (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → Bool)
    (Y : Fin 4 → Fin g → ℂ) : ℂ :=
  ∏ i : Fin 4, riemannTheta g Ω α β (Y i)

def signM (M : Matrix (Fin 4) (Fin 4) ℤ) : ℂ :=
  (-1 : ℂ) ^ (∑ i : Fin 4, ((∑ j : Fin 4, M i j) - 1) / 2)

def oddTheta1 (τ y : ℂ) : ℂ :=
  ∑' k : ℤ, ((-1 : ℂ) ^ k) * Complex.exp
    (Complex.I * Real.pi * τ * ((2 * (k : ℂ) + 1) ^ 2 / 4) +
     Complex.I * Real.pi * (2 * (k : ℂ) + 1) * y)

def oddTheta4 (τ : ℂ) (y : Fin 4 → ℂ) : ℂ := ∏ i : Fin 4, oddTheta1 τ (y i)

def evenLift {ℓ : ℕ} (c : ZMod ℓ) : ℤ :=
  if c.val % 2 = 0 then (c.val : ℤ) else (c.val : ℤ) + (ℓ : ℤ)

def uBlind (ℓ : ℕ) (a₀ b₀ : ZMod ℓ) (P Q : ℂ) (i : Fin 4) : ℂ :=
  (evenLift (e₁ a₀ b₀ i) : ℂ) * P + (evenLift (d₂ a₀ b₀ i) : ℂ) * Q

def vBlind (ℓ : ℕ) (a₀ b₀ : ZMod ℓ) (P Q : ℂ) (i : Fin 4) : ℂ :=
  (evenLift (e₂ a₀ b₀ i) : ℂ) * P - (evenLift (d₁ a₀ b₀ i) : ℂ) * Q

def complexBlindProbe (τ : ℂ) (ℓ : ℕ) (a₀ b₀ : ZMod ℓ) (P Q : ℂ) (r : ℕ) (z : Fin 4 → ZMod r) : ℂ :=
  ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range ℓ,
    oddTheta4 τ (fun i => ((z i).val : ℂ) / (r : ℂ) + (j : ℂ) * uBlind ℓ a₀ b₀ P Q i +
      (k : ℂ) * vBlind ℓ a₀ b₀ P Q i)

def isBlindHyperplane (τ : ℂ) (ℓ : ℕ) (a₀ b₀ : ZMod ℓ) (P Q : ℂ) (r : ℕ) (w : Fin 4 → ZMod r) : Prop :=
  w ≠ 0 ∧ ∀ z : Fin 4 → ZMod r, w ⬝ᵥ z = 0 → complexBlindProbe τ ℓ a₀ b₀ P Q r z = 0

def blindMvPolyMod (ℓ r : ℕ) (w : Fin 4 → (Fin 4 → ZMod r)) :
    Polynomial (MvPolynomial (Fin 4) (ZMod r)) :=
  ∏ i : Fin 4,
    (Polynomial.X - Polynomial.C
      (MvPolynomial.C ((ℓ : ZMod r) * (w i ⬝ᵥ w i)⁻¹) *
        (∑ j : Fin 4, MvPolynomial.C (w i j) * MvPolynomial.X j) ^ 2))

theorem riemann_level2_wht_identities (M : Matrix (Fin 4) (Fin 4) ℂ) (X Y Z : Fin 4 → ℂ)
    (hXYp : Summable fun n => ‖oddExp M (X + Y) n‖)
    (hXYm : Summable fun n => ‖oddExp M (X - Y) n‖)
    (hXYZ : Summable fun n => ‖oddExp M (X + Y + Z) n‖)
    (hYZ : Summable fun n => ‖oddExp M (Y - Z) n‖)
    (hXZ : Summable fun n => ‖oddExp M (X + Z) n‖)
    (hX : Summable fun n => ‖oddExp M X n‖)
    (hY : Summable fun n => ‖oddExp M Y n‖)
    (hZ : Summable fun n => ‖oddExp M Z n‖)
    (h0 : Summable fun n => ‖oddExp M 0 n‖) (a : Eta) :
    (whtPair (oddTheta M (X + Y)) (oddTheta M (X - Y)) a *
        whtPair (oddTheta M 0) (oddTheta M 0) a =
      whtPair (oddTheta M X) (oddTheta M X) a *
        whtPair (oddTheta M Y) (oddTheta M Y) (xorEta a allOnes)) ∧
    (whtPair (oddTheta M (X + Y + Z)) (oddTheta M X) a *
        whtPair (oddTheta M (Y - Z)) (oddTheta M 0) a =
      whtPair (oddTheta M (X + Y)) (oddTheta M (X + Z)) a *
        whtPair (oddTheta M Y) (oddTheta M Z) (xorEta a allOnes)) ∧
    (∀ (h₀ : Eta → ℂ), (∀ η : Eta, hammingWt η % 2 = 1 → h₀ η = 0) →
      whtPair h₀ h₀ (xorEta a allOnes) = whtPair h₀ h₀ a) :=
  ⟨LHalf2CompactV2.RiemannLevel2WHT.riemann_level2_diff_add M X Y hXYp hXYm hX hY h0 a,
   LHalf2CompactV2.RiemannLevel2WHT.riemann_level2_triple_sum M X Y Z hXYZ hX hYZ h0 hXYp hXZ hY hZ a,
   fun h₀ heven => LHalf2CompactV2.RiemannLevel2WHT.nullwerte_even_symmetry h₀ heven a⟩

theorem genusG_plane_sum_theta4_factor {g ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ) {u_int v_int : Fin 4 → ℤ}
    (hu : ∀ i, (u_int i : ZMod ℓ) = uVec a₀ b₀ x i)
    (hv : ∀ i, (v_int i : ZMod ℓ) = vVec a₀ b₀ x i)
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ,
      (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : PosDefIm Ω) (α β : Fin g → Bool)
    (Z : Fin 4 → Fin g → ℂ) :
    ∑ j : Fin g → Fin ℓ, ∑ k : Fin g → Fin ℓ,
      ((-1 : ℂ) ^ (∑ r : Fin g, ∑ i : Fin 4,
        charBit (α r) * ((j r : ℤ) * u_int i + (k r : ℤ) * v_int i))) *
        riemannTheta4 g Ω α β (fun i r =>
          (ℓ : ℂ) * Z i r + (((j r : ℤ) * u_int i + (k r : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ)) =
    ((ℓ : ℂ) ^ (2 * g)) * ((signM M) ^ (charParity α β)) *
      riemannTheta4 g ((ℓ : ℂ) • Ω) α β
        (fun i r => (ℓ : ℂ) * ∑ j : Fin 4, (M i j : ℂ) * Z j r) :=
  Genus2HCDLP.plane_sum_genusG_theta4_factor hodd hab x hu hv hMtM hMMt hrows hker hΩ α β Z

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
        (∀ r ∈ R,
          F_int.map (MvPolynomial.map (Int.castRingHom (ZMod r))) = blindMvPolyMod ℓ r (w r)) ∧
        (∀ X₀ : ZMod ℓ,
          F_int.map (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod ℓ)) (uVec a₀ b₀ X₀)) =
            Polynomial.X ^ 4 ↔ X₀ = x)) :=
  BridgeClosure.complex_blind_probe_recovers_x hodd hab hx hτ hP hQ hR hprod

theorem integer_hyperbola_polytope_facet_lb
    {N M K : ℕ} (hM : 10 ≤ M) (hN : M ^ 3 ≤ N)
    (a b c : Fin K → ℝ)
    (h_in : ∀ i ∈ Finset.Icc M (2 * M), ∀ k : ℤ, (N : ℤ) ≤ (i : ℤ) * k →
      ∀ j : Fin K, 0 ≤ a j * (i : ℝ) + b j * (k : ℝ) + c j)
    (h_out : ∀ i ∈ Finset.Icc M (2 * M), ∀ k : ℤ, (i : ℤ) * k ≤ (N : ℤ) - 1 →
      ∃ j : Fin K, a j * (i : ℝ) + b j * (k : ℝ) + c j < 0) :
    M + 1 ≤ 10 * K :=
  ECDlogPalomar.FactoringBarriers.hyperbola_polytope_facet_lb hM hN a b c h_in h_out

end
end ECDlogPalomar

end
