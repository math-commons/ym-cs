import LoopTimeChargeCharacter
/-!
# A winding holonomy and its gauge-invariant class average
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

def winding (x : Base N) (U : Field N) := loop e (U,1) x

lemma loop_conjugated (U : Field N) (a : Line N) (x : Base N) :
    loop e (U,a) x = conjugate (a x) (winding e x U) := by
  have u (i : Fin (n+1)) : follow a (line e U) i = a * follow 1 (line e U) i := by
    induction i using Fin.induction with
    | zero => simp [follow_zero]
    | succ t ih => rw [follow_succ,follow_succ,ih,mul_assoc]
  unfold winding loop closing stream
  dsimp only
  rw [u]
  simp [conjugate,mul_assoc]

lemma winding_cont (x : Base N) : Continuous (winding e x) :=
  (continuous_apply x).comp ((loop_cont e).comp
    (f:=fun U => (U,1)) (continuous_id.prodMk continuous_const))

def observable (x : Base N) (m : ℕ) (U : Field N) := character m (winding e x U)

lemma obs_cont (x : Base N) (m : ℕ) : Continuous (observable e x m) :=
  (char_cont m).comp (winding_cont e x)

end Charge

#print axioms Charge.loop_conjugated
#print axioms Charge.winding_cont
#print axioms Charge.obs_cont

end YMCS.Torus.WilsonLoop.Time
