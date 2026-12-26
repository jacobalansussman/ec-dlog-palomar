module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# The mixed-plane cross-Gram obstruction

The standard genus-two plane-sum collapse replaces the period matrix `Ω` by `ℓ • Ω`.
If different orthogonal plane matrices are used in two analytic coordinates, the
off-diagonal coefficient of `Ω` acquires the cross-Gram matrix `Mx * M0ᵀ`.

This file formalizes the obstruction in two steps.  First, for nonzero symmetric
off-diagonal coupling, equality of the mixed and collapsed cross-quadratic forms
implies `Mx * M0ᵀ = ℓ • 1`.  Coordinate vectors recover every matrix entry.
Second, together with `Mxᵀ * Mx = ℓ • 1`, that identity forces `M0 = Mx`.

Thus a fixed public auxiliary plane cannot replace the secret plane in the
standard non-diagonal genus-two collapse.  The result does not disprove the
same-plane RM construction.  The development works over any characteristic-zero
field, including `ℂ`.
-/

namespace Genus2HCDLP

open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {K : Type*} [Field K]

/-- The bilinear form associated with a Gram matrix. -/
def gramBilinear (G : Matrix n n K) (x y : n → K) : K :=
  x ⬝ᵥ G *ᵥ y

/-- The two off-diagonal contributions when the period matrix is symmetric and
its equal off-diagonal entries are `ω`. -/
def mixedCrossQuadratic (ω : K) (G : Matrix n n K) (x y : n → K) : K :=
  ω * (gramBilinear G x y + gramBilinear Gᵀ y x)

/-- The two off-diagonal contributions after the standard collapse. -/
def collapsedCrossQuadratic (ω ℓ : K) (x y : n → K) : K :=
  ω * (2 * (ℓ * (x ⬝ᵥ y)))

omit [DecidableEq n] in
@[simp]
theorem gramBilinear_transpose_swap (G : Matrix n n K) (x y : n → K) :
    gramBilinear Gᵀ y x = gramBilinear G x y := by
  exact Matrix.dotProduct_transpose_mulVec G y x

omit [DecidableEq n] in
theorem mixedCrossQuadratic_eq (ω : K) (G : Matrix n n K) (x y : n → K) :
    mixedCrossQuadratic ω G x y = ω * (2 * gramBilinear G x y) := by
  rw [mixedCrossQuadratic, gramBilinear_transpose_swap, ← two_mul]

/-- A nonzero cross-Gram collapse condition forces the two plane matrices to
coincide.  Only the left inverse of `Mx` is needed; the analogous scaled
orthogonality hypothesis on `M0` does not weaken the conclusion. -/
theorem mixed_plane_crossGram_forces_eq
    {ℓ : K} (hℓ : ℓ ≠ 0) (Mx M0 : Matrix n n K)
    (hxx : Mxᵀ * Mx = ℓ • (1 : Matrix n n K))
    (hx0 : Mx * M0ᵀ = ℓ • (1 : Matrix n n K)) :
    M0 = Mx := by
  have hleft : ((ℓ⁻¹ : K) • Mxᵀ) * Mx = 1 := by
    simp [hxx, smul_smul, hℓ]
  have ht : M0ᵀ = Mxᵀ := by
    calc
      M0ᵀ = (1 : Matrix n n K) * M0ᵀ := (one_mul _).symm
      _ = (((ℓ⁻¹ : K) • Mxᵀ) * Mx) * M0ᵀ := by rw [hleft]
      _ = ((ℓ⁻¹ : K) • Mxᵀ) * (Mx * M0ᵀ) := mul_assoc _ _ _
      _ = ((ℓ⁻¹ : K) • Mxᵀ) * (ℓ • (1 : Matrix n n K)) := by rw [hx0]
      _ = Mxᵀ := by simp [smul_smul, hℓ]
  have h := congrArg Matrix.transpose ht
  simpa using h

/-- For a scaled-orthogonal secret matrix, the standard cross-Gram collapse
condition is equivalent to using the same matrix in the auxiliary coordinate. -/
theorem mixed_plane_crossGram_iff
    {ℓ : K} (hℓ : ℓ ≠ 0) (Mx M0 : Matrix n n K)
    (hxxT : Mx * Mxᵀ = ℓ • (1 : Matrix n n K))
    (hxx : Mxᵀ * Mx = ℓ • (1 : Matrix n n K)) :
    Mx * M0ᵀ = ℓ • (1 : Matrix n n K) ↔ M0 = Mx := by
  constructor
  · exact mixed_plane_crossGram_forces_eq hℓ Mx M0 hxx
  · intro h
    rw [h]
    exact hxxT

/-- Equality of the off-diagonal quadratic forms determines the full cross-Gram
matrix.  No positivity or symmetry hypothesis on `G` is needed. -/
theorem crossGram_of_mixedCrossQuadratic_eq [CharZero K]
    {ω ℓ : K} (hω : ω ≠ 0) (G : Matrix n n K)
    (hquad : ∀ x y, mixedCrossQuadratic ω G x y = collapsedCrossQuadratic ω ℓ x y) :
    G = ℓ • (1 : Matrix n n K) := by
  have hbil : ∀ x y, gramBilinear G x y = ℓ * (x ⬝ᵥ y) := by
    intro x y
    have hxy := hquad x y
    rw [mixedCrossQuadratic_eq] at hxy
    unfold collapsedCrossQuadratic at hxy
    have htwo : (2 : K) ≠ 0 := by norm_num
    exact mul_left_cancel₀ htwo (mul_left_cancel₀ hω hxy)
  ext i j
  have hij := hbil (Pi.single i 1) (Pi.single j 1)
  simpa [gramBilinear, Matrix.one_apply, Pi.single_apply, eq_comm] using hij

/-- The actual mixed-plane obstruction: nonzero off-diagonal period coupling
makes the standard quadratic-form collapse force the auxiliary matrix to equal
the secret matrix. -/
theorem mixed_plane_of_offDiagonal_quadratic_eq [CharZero K]
    {ω ℓ : K} (hω : ω ≠ 0) (hℓ : ℓ ≠ 0) (Mx M0 : Matrix n n K)
    (hxx : Mxᵀ * Mx = ℓ • (1 : Matrix n n K))
    (hquad : ∀ x y,
      mixedCrossQuadratic ω (Mx * M0ᵀ) x y = collapsedCrossQuadratic ω ℓ x y) :
    M0 = Mx := by
  apply mixed_plane_crossGram_forces_eq hℓ Mx M0 hxx
  exact crossGram_of_mixedCrossQuadratic_eq hω (Mx * M0ᵀ) hquad

end Genus2HCDLP

end
