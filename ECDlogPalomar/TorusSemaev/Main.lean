module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Cyclotomic torus symmetry does not directly preserve a Semaev relation

For `E : y² = x³ + x + 1` over `ZMod 1291`, the divisor
`N = 17 = Φ₄(4)` gives the torus automorphism `σ(u) = C₄(u)`.  The triple
`(50, 233, 1161)` satisfies all three `C₁₇(u) = 1` membership equations and
the degree-four Semaev resultant with target `x_R = 4`.  Its coordinatewise
image is `(227, 520, 133)`, for which the same resultant is `375 ≠ 0`.

The module also records exact secant-addition certificates for an actual
curve-point decomposition with these `x`-coordinates:
`(50, 1013) + (233, 640) = (358, 934)` and
`(358, 934) + (1161, 1253) = (4, 533)`.

This is a counterexample to direct coordinatewise `σ`-closure.  It does not
rule out a different, explicitly equivariant relation construction.
-/

namespace ECDlogPalomar.TorusSemaev

/-- The coefficient field of the explicit counterexample. -/
abbrev F := ZMod 1291

/-- The pair `(Cₙ(u), Cₙ₊₁(u))`, computed by the Chebyshev recurrence. -/
def chebPair (u : F) : ℕ → F × F
  | 0 => (1, u)
  | n + 1 =>
      let previous := chebPair u n
      (previous.2, 2 * u * previous.2 - previous.1)

/-- The Chebyshev polynomial `Cₙ`, with `C₀ = 1` and `C₁(u) = u`. -/
def cheb (n : ℕ) (u : F) : F :=
  match n with
  | 0 => 1
  | n + 1 => (chebPair u n).2

/-- The order-four torus map on the `a`-coordinate. -/
def sigma (u : F) : F := 8 * u ^ 4 - 8 * u ^ 2 + 1

/-- Coefficients of a quadratic `aX² + bX + c`. -/
structure Quadratic where
  a : F
  b : F
  c : F

/-- A triple of torus `a`-coordinates. -/
structure Triple where
  x : F
  y : F
  z : F

/-- Coordinatewise application of a map to a triple. -/
def Triple.map (f : F → F) (t : Triple) : Triple := ⟨f t.x, f t.y, f t.z⟩

/-- `S₃(x₁,x₂,X)` for `y² = x³ + Ax + B`, as a quadratic in `X`. -/
def s3Quadratic (A B x₁ x₂ : F) : Quadratic :=
  let s := x₁ + x₂
  let c := x₁ * x₂
  { a := s ^ 2 - 4 * c
    b := -2 * s * (c + A) - 4 * B
    c := (c - A) ^ 2 - 4 * s * B }

/-- The Sylvester resultant of two quadratics. -/
def resultant2 (f g : Quadratic) : F :=
  f.c ^ 2 * g.a ^ 2 - f.c * f.b * g.b * g.a -
    2 * f.c * f.a * g.c * g.a + f.c * f.a * g.b ^ 2 +
    f.b ^ 2 * g.c * g.a - f.b * f.a * g.c * g.b + f.a ^ 2 * g.c ^ 2

/-- The degree-four Semaev relation obtained by eliminating the intermediate
coordinate between `S₃(x₁,x₂,X)` and `S₃(x₃,x_R,X)`. -/
def semaev4 (A B x₁ x₂ x₃ x_R : F) : F :=
  resultant2 (s3Quadratic A B x₁ x₂) (s3Quadratic A B x₃ x_R)

/-- Membership equations and the Semaev equation used by the direct system. -/
def Relation (x_R : F) (t : Triple) : Prop :=
  cheb 17 t.x = 1 ∧ cheb 17 t.y = 1 ∧ cheb 17 t.z = 1 ∧
    semaev4 1 1 t.x t.y t.z x_R = 0

/-- A relation triple for the target whose `x`-coordinate is `4`. -/
def original : Triple := ⟨50, 233, 1161⟩

/-- Its coordinatewise image under `σ = C₄`. -/
def mapped : Triple := Triple.map sigma original

theorem original_semaev4 :
    semaev4 1 1 50 233 1161 4 = 0 := by
  norm_num [semaev4, resultant2, s3Quadratic] ; decide

theorem mapped_semaev4 :
    semaev4 1 1 227 520 133 4 = 375 := by
  norm_num [semaev4, resultant2, s3Quadratic] ; decide

theorem original_relation : Relation 4 original := by
  norm_num [Relation, original, cheb, chebPair, semaev4, resultant2, s3Quadratic] ; decide

theorem mapped_eq : mapped = ⟨227, 520, 133⟩ := by
  norm_num [mapped, original, Triple.map, sigma] ; decide

theorem mapped_not_relation : ¬ Relation 4 mapped := by
  intro h
  have hs : semaev4 1 1 227 520 133 4 = 0 := by
    simpa only [mapped_eq] using h.2.2.2
  rw [mapped_semaev4] at hs
  exact (by decide : (375 : F) ≠ 0) hs

/-- The complete direct relation system is not closed under coordinatewise
`σ`, even before any elimination or linear-algebra stage. -/
theorem direct_sigma_relation_not_closed :
    Relation 4 original ∧ Triple.map sigma original = mapped ∧
      ¬ Relation 4 mapped := by
  exact ⟨original_relation, rfl, mapped_not_relation⟩

/-- Affine membership in `y² = x³ + x + 1`. -/
def onCurve (P : F × F) : Prop := P.2 ^ 2 = P.1 ^ 3 + P.1 + 1

/-- A nonvertical secant-addition certificate.  The line through `P` and `Q`
has slope `λ` and intercept `ν`; `R` is the reflected third intersection. -/
def SecantSum (P Q R : F × F) (lambda nu : F) : Prop :=
  P.1 ≠ Q.1 ∧
    P.2 = lambda * P.1 + nu ∧ Q.2 = lambda * Q.1 + nu ∧
    R.1 = lambda ^ 2 - P.1 - Q.1 ∧ R.2 = -(lambda * R.1 + nu)

/-- Exact certificates for the actual signed factor-base decomposition. -/
theorem actual_relation_secant_certificate :
    let P : F × F := (50, 1013)
    let Q : F × F := (233, 640)
    let S : F × F := (1161, 1253)
    let T : F × F := (358, 934)
    let R : F × F := (4, 533)
    onCurve P ∧ onCurve Q ∧ onCurve S ∧ onCurve T ∧ onCurve R ∧
      SecantSum P Q T 132 868 ∧ SecantSum T S R 584 1004 := by
  norm_num [onCurve, SecantSum] ; decide

end ECDlogPalomar.TorusSemaev
end
