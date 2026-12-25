module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# The mixed-plane cross-Gram obstruction

The standard genus-two plane-sum collapse replaces the period matrix `Ω` by `ℓ • Ω`.
If different orthogonal plane matrices are used in two analytic coordinates, the
off-diagonal coefficient of `Ω` acquires the cross-Gram matrix `Mx * M0ᵀ`.
The standard collapse therefore requires `Mx * M0ᵀ = ℓ • 1`.

This file isolates the elementary matrix obstruction: together with
`Mxᵀ * Mx = ℓ • 1`, that requirement forces `M0 = Mx`.  Thus a fixed public
auxiliary plane cannot replace the secret plane in a non-diagonal genus-two
period matrix.  The result does not disprove the same-plane RM construction.
-/

namespace Genus2HCDLP

open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A nonzero cross-Gram collapse condition forces the two plane matrices to
coincide.  Only the left inverse of `Mx` is needed; the analogous scaled
orthogonality hypothesis on `M0` does not weaken the conclusion. -/
theorem mixed_plane_crossGram_forces_eq
    {ℓ : ℝ} (hℓ : ℓ ≠ 0) (Mx M0 : Matrix n n ℝ)
    (hxx : Mxᵀ * Mx = ℓ • (1 : Matrix n n ℝ))
    (hx0 : Mx * M0ᵀ = ℓ • (1 : Matrix n n ℝ)) :
    M0 = Mx := by
  have hleft : ((ℓ⁻¹ : ℝ) • Mxᵀ) * Mx = 1 := by
    simp [hxx, smul_smul, hℓ]
  have ht : M0ᵀ = Mxᵀ := by
    calc
      M0ᵀ = (1 : Matrix n n ℝ) * M0ᵀ := (one_mul _).symm
      _ = (((ℓ⁻¹ : ℝ) • Mxᵀ) * Mx) * M0ᵀ := by rw [hleft]
      _ = ((ℓ⁻¹ : ℝ) • Mxᵀ) * (Mx * M0ᵀ) := mul_assoc _ _ _
      _ = ((ℓ⁻¹ : ℝ) • Mxᵀ) * (ℓ • (1 : Matrix n n ℝ)) := by rw [hx0]
      _ = Mxᵀ := by simp [smul_smul, hℓ]
  have h := congrArg Matrix.transpose ht
  simpa using h

/-- For a scaled-orthogonal secret matrix, the standard cross-Gram collapse
condition is equivalent to using the same matrix in the auxiliary coordinate. -/
theorem mixed_plane_crossGram_iff
    {ℓ : ℝ} (hℓ : ℓ ≠ 0) (Mx M0 : Matrix n n ℝ)
    (hxxT : Mx * Mxᵀ = ℓ • (1 : Matrix n n ℝ))
    (hxx : Mxᵀ * Mx = ℓ • (1 : Matrix n n ℝ)) :
    Mx * M0ᵀ = ℓ • (1 : Matrix n n ℝ) ↔ M0 = Mx := by
  constructor
  · exact mixed_plane_crossGram_forces_eq hℓ Mx M0 hxx
  · intro h
    rw [h]
    exact hxxT

end Genus2HCDLP

end
