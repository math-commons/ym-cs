import BeamProfile
import BeamTable
/-!
# Positivity of the exact diagonal two-endpoint trace, with its seam phase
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


open Plane
open Vacuum.Forest.Coupling
variable {n j k : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)
variable {ρ : Line N → Mat J} {M : Links N → Mat J}
    {B : Fin (n+1) → Links N → Mat J}
    {L R : Fin (n+1) → Mat J} {f : Fin (n+1) → Links N → ℂ}

variable [DecidableEq J] {V : Mat J} 
    (p : Bool) {F : Field N → ℂ}

variable (x : Base N)

theorem positive (d : EvenBox N) (b : 1 ≤ β) (k : ℕ) (t : Aux.T n) :
    0 ≤ profile e p x β k t := by
  obtain ⟨W,a,h⟩ := modeled e p x (zero_le_one.trans b) k
  have y : 0 ≤ amplitude e p x β k t := by
    refine ge_of_tendsto (h t) (Eventually.of_forall fun i => ?_)
    obtain ⟨D,r⟩ := (a i).table
    rw [r]
    apply Complex.zero_le_real.mpr
    exact sum_nonneg fun j _ => mul_nonneg (mul_nonneg (D.pos _) (pow_nonneg (D.left _) _))
      (pow_nonneg (D.right _) _)
  rw [profile,div_eq_mul_inv]
  exact mul_nonneg y (inv_nonneg.mpr (real_norm d b (k+1)).le)

theorem opened_pos (d : EvenBox N) (b : 1 ≤ β) (k : ℕ) (t : Aux.T n) :
    0 ≤ lineMean e β k (fun _ _ => 1) (opened e x p p 0 t) := by
  simpa only [lineMean,Watch.spatial,prod_const_one,one_mul] using! positive e p x d b k t

#print axioms positive
#print axioms opened_pos

end Beam
end YMCS.Torus.WilsonLoop.Time
