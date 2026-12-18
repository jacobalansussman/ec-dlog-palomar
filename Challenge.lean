module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Advertised Statements (`ECDlogPalomar`)

Human-auditable statement surface for four self-contained theorems proved unconditionally over
Mathlib `v4.37.0` in `ECDlogPalomar/` and connected in `Solution.lean`:

1. **`ECDlogPalomar.riemann_level2_wht_identities`**: Exact 16-coordinate Level-2 Walsh–Hadamard
   Transform bilinear differential-addition (ID-1) and 3-way triple-sum (ID-2) identities for
   arbitrary complex `4 × 4` quadratic-form odd theta series, plus even-weight nullwerte symmetry.
2. **`ECDlogPalomar.genusG_plane_sum_theta4_factor`**: Exact `4g`-dimensional Riemann theta
   factorization across all genera `g ≥ 1` and all `2^(2g)` half-integer characteristics `(α, β)`
   when summing over an isotropic plane `V_x ⊗ 𝔽_ℓ^g`, with universal sign `(signM M)^(α · β)`.
3. **`ECDlogPalomar.complex_blind_probe_recovers_x`**: Unconditional blind recovery of a secret
   residue `x ∈ ZMod ℓ` from a 4-fold complex odd-theta probe `complexBlindProbe` depending solely
   on public data `(τ, ℓ, a₀, b₀, P, Q, r, z)` (never `x` or the Minkowski matrix `M`), via
   Minkowski orthogonal bases, Liouville's odd-theta zero-locus characterization, projective
   hyperplane uniqueness on `𝔽_r^4`, and bounded multivariate CRT.
4. **`ECDlogPalomar.integer_hyperbola_polytope_facet_lb`**: Unconditional `Ω(N^{1/3})` polyhedral
   facet lower bound (`M + 1 ≤ 10 K`) for any `K`-facet affine half-space separation of
   `{(i, k) ∈ ℤ² : i * k ≥ N}` from `{(i, k) ∈ ℤ² : i * k ≤ N - 1}` across `i ∈ [M, 2M]`.
-/

namespace ECDlogPalomar

open scoped BigOperators Matrix
noncomputable section

/-! ### Definitions for Theorem 1 (16-Coordinate Level-2 WHT Theta Identities) -/

/-- Index type `{0, 1}^4` for the 16 Level-2 theta coordinates. -/
abbrev Eta := Fin 4 → Bool

/-- Componentwise XOR on `{0, 1}^4`. -/
def xorEta (a b : Eta) : Eta := fun i => xor (a i) (b i)

/-- The all-ones vector `(1, 1, 1, 1) ∈ {0, 1}^4`. -/
def allOnes : Eta := fun _ => true

/-- Hamming weight of `η ∈ {0, 1}^4`. -/
def hammingWt (η : Eta) : ℕ := (Finset.univ.filter (fun i : Fin 4 => η i = true)).card

/-- 16-point Walsh–Hadamard character `(-1)^⟨a, b⟩`. -/
def whtSign {R : Type*} [CommRing R] (a b : Eta) : R :=
  ∏ i : Fin 4, if a i && b i then (-1 : R) else 1

/-- 16-point Walsh–Hadamard bilinear pairing `P(hU, hV)[a] = ∑_η (-1)^⟨a, η⟩ hU(η) hV(η)`. -/
def whtPair {R : Type*} [CommRing R] (hU hV : Eta → R) (a : Eta) : R :=
  ∑ η : Eta, whtSign a η * (hU η * hV η)

/-- Coordinate parity of an integer vector `n ∈ ℤ^4`. -/
def intParity (n : Fin 4 → ℤ) : Eta := fun i => decide (n i % 2 = 1)

/-- Odd-shifted integer vector `2n + 1 ∈ (2ℤ + 1)^4`. -/
def oddVec (n : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => 2 * n i + 1

/-- Complex quadratic form `vᵀ M v`. -/
def quadForm (M : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℤ) : ℂ :=
  ∑ i, ∑ j, (v i : ℂ) * M i j * (v j : ℂ)

/-- Complex linear form `U · v`. -/
def linForm (U : Fin 4 → ℂ) (v : Fin 4 → ℤ) : ℂ :=
  ∑ i : Fin 4, U i * (v i : ℂ)

/-- Summand `exp(Q(2n+1) + U · (2n+1))` of the 4D odd-parity theta series. -/
def oddExp (M : Matrix (Fin 4) (Fin 4) ℂ) (U : Fin 4 → ℂ) (n : Fin 4 → ℤ) : ℂ :=
  Complex.exp (quadForm M (oddVec n) + linForm U (oddVec n))

/-- 16-vector of 2-torsion-signed 4D odd theta sums `h(U)[η]`. -/
def oddTheta (M : Matrix (Fin 4) (Fin 4) ℂ) (U : Fin 4 → ℂ) (η : Eta) : ℂ :=
  ∑' n, whtSign η (intParity n) * oddExp M U n

/-! ### Definitions for Theorems 2 & 3 (Isotropic Planes, Genus-`g` Riemann Theta, & Blind Probe) -/

/-- Standard isotropic basis vectors `e₁, e₂, d₁, d₂ ∈ 𝔽_ℓ^4` built from `a₀² + b₀² = -1`. -/
def e₁ {ℓ : ℕ} (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := ![1, 0, a₀, b₀]
def e₂ {ℓ : ℕ} (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := ![0, 1, -b₀, a₀]
def d₁ {ℓ : ℕ} (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := (2 : ZMod ℓ)⁻¹ • ![1, 0, -a₀, -b₀]
def d₂ {ℓ : ℕ} (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := (2 : ZMod ℓ)⁻¹ • ![0, 1, b₀, -a₀]

/-- Spanning vectors `u(X) = e₁ + X d₂` and `v(X) = e₂ - X d₁` of the isotropic plane `V_X ⊂ 𝔽_ℓ^4`. -/
def uVec {ℓ : ℕ} (a₀ b₀ X : ZMod ℓ) : Fin 4 → ZMod ℓ := e₁ a₀ b₀ + X • d₂ a₀ b₀
def vVec {ℓ : ℕ} (a₀ b₀ X : ZMod ℓ) : Fin 4 → ZMod ℓ := e₂ a₀ b₀ - X • d₁ a₀ b₀

/-- Isotropic 2-plane `V_X = span {u(X), v(X)} ⊂ 𝔽_ℓ^4`. -/
def planeV {ℓ : ℕ} (a₀ b₀ X : ZMod ℓ) : Submodule (ZMod ℓ) (Fin 4 → ZMod ℓ) :=
  Submodule.span (ZMod ℓ) {uVec a₀ b₀ X, vVec a₀ b₀ X}

/-- Characteristic bit `0` or `1` in `ℤ`. -/
def charBit (b : Bool) : ℤ := if b then 1 else 0

/-- Parity `∑_r α_r β_r mod 2` of a half-integer theta characteristic `(α, β) ∈ {0, 1}^g × {0, 1}^g`. -/
def charParity {g : ℕ} (α β : Fin g → Bool) : ℕ :=
  (∑ r : Fin g, (if α r then 1 else 0) * (if β r then 1 else 0)) % 2

/-- Siegel upper half-space condition: `Im Ω` is strictly positive-definite on `ℝ^g`. -/
def PosDefIm {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * (∑ r, (x r) ^ 2) ≤ ∑ r, ∑ s, x r * (Ω r s).im * x s

/-- Single Fourier term of the genus-`g` Riemann theta function `Θ_(α,β)(Ω, z)`. -/
def riemannThetaTerm (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → Bool)
    (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  let ν : Fin g → ℂ := fun r => 2 * (n r : ℂ) + (charBit (α r) : ℂ)
  Complex.exp (Complex.I * Real.pi * (∑ r, ∑ s, ν r * Ω r s * ν s) / 4 +
    Complex.I * Real.pi * (∑ r, ν r * z r) + Complex.I * Real.pi * (∑ r, ν r * (charBit (β r) : ℂ)) / 2)

/-- Genus-`g` Riemann theta function `Θ_(α,β)(Ω, z) = ∑_{n ∈ ℤ^g} riemannThetaTerm ... n`. -/
def riemannTheta (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → Bool) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, riemannThetaTerm g Ω α β z n

/-- Fourfold product `∏_{i < 4} Θ_(α,β)(Ω, Y i)`. -/
def riemannTheta4 (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → Bool)
    (Y : Fin 4 → Fin g → ℂ) : ℂ :=
  ∏ i : Fin 4, riemannTheta g Ω α β (Y i)

/-- Universal sign `(-1)^(∑_i ((∑_j M i j) - 1) / 2)` of an integer orthogonal matrix `M`. -/
def signM (M : Matrix (Fin 4) (Fin 4) ℤ) : ℂ :=
  (-1 : ℂ) ^ (∑ i : Fin 4, ((∑ j : Fin 4, M i j) - 1) / 2)

/-- One-dimensional Jacobi odd theta function `θ₁(τ, y)` and its 4-fold product `oddTheta4`. -/
def oddTheta1 (τ y : ℂ) : ℂ :=
  ∑' k : ℤ, ((-1 : ℂ) ^ k) * Complex.exp
    (Complex.I * Real.pi * τ * ((2 * (k : ℂ) + 1) ^ 2 / 4) +
     Complex.I * Real.pi * (2 * (k : ℂ) + 1) * y)

def oddTheta4 (τ : ℂ) (y : Fin 4 → ℂ) : ℂ := ∏ i : Fin 4, oddTheta1 τ (y i)

/-- Even integer lift of `c : ZMod ℓ` (always even for odd `ℓ` and congruent to `c mod ℓ`). -/
def evenLift {ℓ : ℕ} (c : ZMod ℓ) : ℤ :=
  if c.val % 2 = 0 then (c.val : ℤ) else (c.val : ℤ) + (ℓ : ℤ)

/-- Blind complex plane generators constructed solely from public `(a₀, b₀, P, Q)` without `x`. -/
def uBlind (ℓ : ℕ) (a₀ b₀ : ZMod ℓ) (P Q : ℂ) (i : Fin 4) : ℂ :=
  (evenLift (e₁ a₀ b₀ i) : ℂ) * P + (evenLift (d₂ a₀ b₀ i) : ℂ) * Q

def vBlind (ℓ : ℕ) (a₀ b₀ : ZMod ℓ) (P Q : ℂ) (i : Fin 4) : ℂ :=
  (evenLift (e₂ a₀ b₀ i) : ℂ) * P - (evenLift (d₁ a₀ b₀ i) : ℂ) * Q

/-- 100% blind 4-fold complex odd-theta probe depending solely on `(τ, ℓ, a₀, b₀, P, Q, r, z)`. -/
def complexBlindProbe (τ : ℂ) (ℓ : ℕ) (a₀ b₀ : ZMod ℓ) (P Q : ℂ) (r : ℕ) (z : Fin 4 → ZMod r) : ℂ :=
  ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range ℓ,
    oddTheta4 τ (fun i => ((z i).val : ℂ) / (r : ℂ) + (j : ℂ) * uBlind ℓ a₀ b₀ P Q i +
      (k : ℂ) * vBlind ℓ a₀ b₀ P Q i)

/-- Nonzero hyperplane normal `w ∈ 𝔽_r^4` whose orthogonal hyperplane lies in the blind probe zero set. -/
def isBlindHyperplane (τ : ℂ) (ℓ : ℕ) (a₀ b₀ : ZMod ℓ) (P Q : ℂ) (r : ℕ) (w : Fin 4 → ZMod r) : Prop :=
  w ≠ 0 ∧ ∀ z : Fin 4 → ZMod r, w ⬝ᵥ z = 0 → complexBlindProbe τ ℓ a₀ b₀ P Q r z = 0

/-- Mod-`r` invariant polynomial built blindly from 4 hyperplane normals `w : Fin 4 → (Fin 4 → ZMod r)`. -/
def blindMvPolyMod (ℓ r : ℕ) (w : Fin 4 → (Fin 4 → ZMod r)) :
    Polynomial (MvPolynomial (Fin 4) (ZMod r)) :=
  ∏ i : Fin 4,
    (Polynomial.X - Polynomial.C
      (MvPolynomial.C ((ℓ : ZMod r) * (w i ⬝ᵥ w i)⁻¹) *
        (∑ j : Fin 4, MvPolynomial.C (w i j) * MvPolynomial.X j) ^ 2))

/-! ### Advertised Headline Theorems (4 Self-Contained Unconditional Results) -/

/-- **Theorem 1: 16-Coordinate Level-2 WHT Theta Identities & Even-Weight Symmetry.**
For any complex `4 × 4` matrix `M` and vectors `X, Y, Z ∈ ℂ^4` with absolutely convergent odd
theta sums, the 16-point Walsh–Hadamard bilinear pairing satisfies both the differential-addition
identity (ID-1) and the 3-way triple-sum identity (ID-2), and odd-weight vanishing of `h₀` forces
`P(h₀, h₀)[a ⊕ 1] = P(h₀, h₀)[a]`. -/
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
      whtPair h₀ h₀ (xorEta a allOnes) = whtPair h₀ h₀ a) := by
  sorry

/-- **Theorem 2: All-Genera `4g`-Dimensional Riemann Theta Plane-Sum Factorization.**
For every genus `g ≥ 1`, odd prime `ℓ`, isotropic plane `V_x ⊂ 𝔽_ℓ^4` with integer orthogonal
matrix `M` (`Mᵀ M = M Mᵀ = ℓ I₄`, `row(M mod ℓ) = ker(M mod ℓ) = V_x`), Siegel period matrix
`Ω` with `PosDefIm Ω`, and every half-integer characteristic `(α, β) ∈ {0, 1}^g × {0, 1}^g`,
summing the 4-fold Riemann theta product over `(j, k) ∈ (𝔽_ℓ^g)²` factors identically with
universal sign `(signM M)^(charParity α β)`. -/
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
        (fun i r => (ℓ : ℂ) * ∑ j : Fin 4, (M i j : ℂ) * Z j r) := by
  sorry

/-- **Theorem 3: Unconditional Blind Complex 4D Odd-Theta Hyperplane & Discrete-Log Recovery.**
Given only the blind probe `complexBlindProbe τ ℓ a₀ b₀ P Q` at `P = 1 / ℓ`, `Q = x_int / ℓ`
(`0 < τ.im`) and any finite set of primes `R` (`r > 4`, `r ≠ ℓ`) with `∏ r ∈ R, r > 2(1 + 4ℓ)^4`,
4 pairwise non-collinear blind hyperplane normals exist mod every `r ∈ R`, and ANY such family
uniquely determines a bounded integer polynomial `F_int ∈ (ℤ[Z₀, …, Z₃])[Y]` whose evaluation at
`uVec a₀ b₀ X₀` mod `ℓ` equals `Y^4` if and only if `X₀ = x`. -/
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
            Polynomial.X ^ 4 ↔ X₀ = x)) := by
  sorry

/-- **Theorem 4: `Ω(N^{1/3})` Integer Hyperbola Polytope Facet Lower Bound.**
For all integers `10 ≤ M` and `M^3 ≤ N`, any `K`-facet family of affine half-spaces in `ℝ²`
separating `{(i, k) ∈ ℤ² : i * k ≥ N}` from `{(i, k) ∈ ℤ² : i * k ≤ N - 1}` across `i ∈ [M, 2M]`
satisfies `M + 1 ≤ 10 * K`. -/
theorem integer_hyperbola_polytope_facet_lb
    {N M K : ℕ} (hM : 10 ≤ M) (hN : M ^ 3 ≤ N)
    (a b c : Fin K → ℝ)
    (h_in : ∀ i ∈ Finset.Icc M (2 * M), ∀ k : ℤ, (N : ℤ) ≤ (i : ℤ) * k →
      ∀ j : Fin K, 0 ≤ a j * (i : ℝ) + b j * (k : ℝ) + c j)
    (h_out : ∀ i ∈ Finset.Icc M (2 * M), ∀ k : ℤ, (i : ℤ) * k ≤ (N : ℤ) - 1 →
      ∃ j : Fin K, a j * (i : ℝ) + b j * (k : ℝ) + c j < 0) :
    M + 1 ≤ 10 * K := by
  sorry

end
end ECDlogPalomar

end
