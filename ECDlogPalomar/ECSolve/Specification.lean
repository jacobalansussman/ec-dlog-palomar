module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Self-Contained Finite-Field Elliptic Curve Discrete Logarithm Specification (`v4.37.0`)

Standalone Mathlib-only specification matching `ECSolve.Specification` and `ECSolve.Primary`
(explicit finite-field presentations, smooth affine Weierstrass curves, single-tape Mathlib `TM0`
halting, exact discrete-log / order correctness, and `L[1/2, c]` asymptotic rate).
-/

namespace ECSolve.Primary

open WeierstrassCurve

/-- Explicit finite-field presentation `K = 𝔽_q` of characteristic `p` and degree `degree`. -/
structure Presentation where
  p : ℕ
  [prime : Fact p.Prime]
  degree : ℕ
  degree_pos : 0 < degree
  modulusCoeffs : List (ZMod p)
  K : Type
  [fieldK : Field K]
  [fintypeK : Fintype K]
  [decEqK : DecidableEq K]
  coeffs : K → Fin degree → ZMod p
  card_K : Fintype.card K = p ^ degree

attribute [instance] Presentation.prime Presentation.fieldK Presentation.fintypeK Presentation.decEqK

namespace Presentation

variable (B : Presentation)

def q : ℕ := B.p ^ B.degree

theorem prime_p : B.p.Prime := B.prime.out

theorem card : Fintype.card B.K = B.q := B.card_K

end Presentation

/-- Smooth affine Weierstrass curve over an explicit finite field with basepoint `P` and target `Q`. -/
structure CurveInput where
  presentation : Presentation
  W : Affine presentation.K
  smooth : W.Δ ≠ 0
  P : W.Point
  Q : W.Point

namespace CurveInput

variable (D : CurveInput)

abbrev K := D.presentation.K
abbrev p := D.presentation.p
abbrev q := D.presentation.q

end CurveInput

end ECSolve.Primary

namespace ECSolve.Specification

open ECSolve.Primary WeierstrassCurve Turing Real Filter

abbrev Bits := List Bool

/-- Store low bit first, terminated by `00`. -/
def digits : Bits → Bits
  | [] => [false, false]
  | b :: bs => true :: b :: digits bs

def number (n : ℕ) : Bits := digits n.bits

/-- A pair is `01` followed by the two codes in order. -/
def pair (x y : Bits) : Bits := false :: true :: (x ++ y)

def residues {p : ℕ} : List (ZMod p) → Bits
  | [] => number 0
  | x :: xs => pair (number x.val) (residues xs)

def element (F : Presentation) (x : F.K) : Bits :=
  residues (List.ofFn (F.coeffs x))

def point (F : Presentation) {W : Affine F.K} : W.Point → Bits
  | .zero => number 0
  | .some x y _ => pair (element F x) (element F y)

def input (D : CurveInput) : Bits :=
  let F := D.presentation
  let W := D.W
  let e := element F
  let field := pair (number F.p) (residues F.modulusCoeffs)
  let curve := pair (e W.a₁) (pair (e W.a₂) (pair (e W.a₃) (pair (e W.a₄) (e W.a₆))))
  pair field (pair curve (pair (point F D.P) (point F D.Q)))

def output : Option ℕ → Bits
  | none => number 0
  | some n => pair (number n) (number 0)

theorem no_solution : output none = [false, false] := rfl
theorem log_zero : output (some 0) = [false, true, false, false, false, false] := rfl

/-- Exact minimal discrete-log correctness predicate. -/
def correct (D : CurveInput) (z : Option ℕ) : Prop :=
  (z = none ↔ ¬ ∃ j : ℕ, j • D.P = D.Q) ∧
  ∀ j : ℕ, z = some j ↔ j • D.P = D.Q ∧ ∀ i : ℕ, i • D.P = D.Q → j ≤ i

/-- Joint least-positive-order and minimal discrete-log correctness predicate. -/
def correctPair (D : CurveInput) (r : ℕ) (z : Option ℕ) : Prop :=
  IsLeast {m : ℕ | 0 < m ∧ m • D.P = 0} r ∧ correct D z

/-- Blank `0`, input symbols `1` and `2`, arbitrary fixed finite work alphabet. -/
def tape {a : ℕ} (w : Bits) : Tape (Fin (a + 3)) :=
  Tape.mk₁ (w.map fun b => if b then (2 : Fin (a + 3)) else 1)

/-- Single-tape Mathlib `TM0` halting predicate in `≤ t` steps. -/
def halts {a s : ℕ} (M : TM0.Machine (Fin (a + 3)) (Fin (s + 1)))
    (w v : Bits) (t : ℕ) : Prop :=
  ∃ j ≤ t, ∃ q : Fin (s + 1),
    (fun u : Option (TM0.Cfg (Fin (a + 3)) (Fin (s + 1))) => u.bind (TM0.step M))^[j]
      (some ⟨0, tape w⟩) = some ⟨q, tape v⟩ ∧
    TM0.step M ⟨q, tape v⟩ = none

/-- Exact `L[1/2, c]` asymptotic rate predicate. -/
def rate (t : ℕ → ℕ) (c : ℝ) : Prop :=
  Tendsto (fun q => log (t q) / √(log q * log (log q))) atTop (nhds c) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop,
    (t q : ℝ) ≤ exp ((c + ε) * √(log q * log (log q)))

/-- Single-tape deterministic `L_q[1/2, c]` discrete-log complexity. -/
def SearchAt (c : ℝ) : Prop :=
  ∃ a s : ℕ, ∃ M : TM0.Machine (Fin (a + 3)) (Fin (s + 1)), ∃ t : ℕ → ℕ,
    rate t c ∧ ∀ D : CurveInput, ∃ z : Option ℕ,
      correct D z ∧ halts M (input D) (output z) (t D.q)

/-- Single-tape deterministic `L_q[1/2, c]` joint order-and-discrete-log complexity. -/
def OrderAndSearchAt (c : ℝ) : Prop :=
  ∃ a s : ℕ, ∃ M : TM0.Machine (Fin (a + 3)) (Fin (s + 1)), ∃ t : ℕ → ℕ,
    rate t c ∧ ∀ D : CurveInput, ∃ r : ℕ, ∃ z : Option ℕ,
      correctPair D r z ∧ halts M (input D) (pair (number r) (output z)) (t D.q)

end ECSolve.Specification

end
