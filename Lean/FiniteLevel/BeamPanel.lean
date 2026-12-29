import BeamFive
/-!
# Enclosing the five raw readings without dividing by the partition function
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]

variable {n m d j : ℕ} {r K : ℝ}

variable {ε : ℝ} {c : Cube n}

structure Panel (c : Cube n) (d m : ℕ) (ε r : ℝ) where
  Z : ℝ
  upper : ℝ
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  positive : 0 < Z
  ceiling : Z ≤ upper
  covers : (m+3)*d ≤ n
  fixed : lo 1 ≤ Z*c.reading d
  late (j : ℕ) (h : j ≤ 3) :
    lo (m+j) ≤ Z*c.reading ((m+j)*d) ∧ Z*c.reading ((m+j)*d) ≤ hi (m+j)
  motion : ε*upper ≤ lo 1 - hi m
  decay : hi (m+3)+(1+2*r)*hi (m+1) ≤ r*lo m+(2+r)*lo (m+2)

theorem Panel.drop (P : Panel c d m ε r) (p : 0 < ε) :
    ε ≤ c.reading d - c.reading (m*d) := by
  apply le_of_mul_le_mul_left _ P.positive
  have u := (P.late 0 (by decide)).2
  simp only [Nat.add_zero] at u
  linarith only [mul_le_mul_of_nonneg_left P.ceiling p.le,P.motion,P.fixed,u]

theorem Panel.comparison (P : Panel c d m ε r) (q : 0 < r) :
    bend c.reading d (m+1) ≤ r*bend c.reading d m := by
  apply le_of_mul_le_mul_left _ P.positive
  have h := (P.late 0 (by decide)).1
  simp only [Nat.add_zero] at h
  have y := mul_le_mul_of_nonneg_left (P.late 1 (by decide)).2 (show 0 ≤ 1+2*r by positivity)
  have l := mul_le_mul_of_nonneg_left (P.late 2 (by decide)).1 (show 0 ≤ 2+r by positivity)
  simp only [bend,show m+1+1=m+2 from rfl,show m+1+2=m+3 from rfl]
  linarith only [P.decay,mul_le_mul_of_nonneg_left h q.le,y,l,(P.late 3 le_rfl).2]

#print axioms Panel.drop
#print axioms Panel.comparison

end Beam
end YMCS.Torus.WilsonLoop.Time
