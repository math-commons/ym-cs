import LoopTimeChargePolyGain
/-!
# Exact ratio of twisted to original plaquette products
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

def relative (β : ℝ) (x : Base N) (z : ℂ) (b : Sample N) :=
  ∏ t, ∏ i, Complex.exp (β * (spot e x z b t i - spot e x 0 b t i))

lemma relative_zero (β : ℝ) (x : Base N) (b : Sample N) :
    relative e β x 0 b = 1 := by simp [relative]

lemma local_relative (β : ℝ) (x : Base N) (z : ℂ) (b : Sample N) :
    Tendsto (fun j => interaction e β j x z b / interaction e β j x 0 b)
      atTop (𝓝 (relative e β x z b)) := by
  simp only [interaction,relative,← prod_div_distrib]
  refine tendsto_finsetProd _ fun t _ => tendsto_finsetProd _ fun i _ => ?_
  have h := (poly_limit β (spot e x z b t i)).div
    (poly_limit β (spot e x 0 b t i)) (Complex.exp_ne_zero _)
  rw [faceExp,faceExp,← Complex.exp_sub,← mul_sub,sub_sub_sub_cancel_right] at h
  exact h

lemma interaction_ne (d : NoSelf N) (p : 0 ≤ β) (j : ℕ) (x : Base N) (b : Sample N) :
    interaction e β j x 0 b ≠ 0 := by
  rw [interaction_zero e d]
  exact prod_ne_zero_iff.mpr fun t _ => prod_ne_zero_iff.mpr fun i _ =>
    Complex.ofReal_ne_zero.mpr (plaquette_pos p j _).ne'

end Charge

#print axioms Charge.relative_zero
#print axioms Charge.local_relative
#print axioms Charge.interaction_ne

end YMCS.Torus.WilsonLoop.Time
