import LoopTimeChargeRow
/-!
# Exact Haar reduction of a charged row to one character and spectator traces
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

variable (x : Base N)

def rowValue (w : List (Base N)) (U : Field N) :=
  (w.map fun y => observable e y 1 U).prod

lemma rowValue_cont (w : List (Base N)) : Continuous (rowValue e w) := by
  induction w with
  | nil => exact continuous_const
  | cons y w ih => exact (obs_cont _ _ _).mul ih

lemma row_loop (w : List (Base N)) (U : Field N) (a : Line N) :
    row w (loop e (U,a)) = rowValue e w U := by
  unfold row rowValue
  apply congrArg List.prod
  apply List.map_congr_left
  intro y _
  rw [bare,loop_conjugated,← char_one,char_invariant,observable]

lemma rowValue_mean (β : ℝ) (k m : ℕ) (w : List (Base N))
    (a : x ∉ w) (b : ∀ y ∈ w, y.2 = x.2) :
    measured e β k (rowTest x w m a b).fn =
      expectation β k (fun U => observable e x m U * rowValue e w U) := by
  rw [measured_eq e β k (rowTest x w m a b).type.cont]
  apply congrArg
  funext U
  simp only [rowTest,row_loop,entry,loop_conjugated,integral_mul_const]
  exact congrArg (· * rowValue e w U) (site_integral x ((monomial_cont m).comp (orbit_cont _)))

end Charge

#print axioms Charge.rowValue_cont
#print axioms Charge.row_loop
#print axioms Charge.rowValue_mean

end YMCS.Torus.WilsonLoop.Time
