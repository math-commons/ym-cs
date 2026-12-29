import ForcePair
/-!
# A volume-independent error for replacing the exact product by its linearization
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

open Vacuum.Forest
variable (x : Base N) {c D : ℝ}
variable {R : ℝ} {w : ℂ}

def faceCost (c R : ℝ) := 32 * R^3 * (amp R)^4 * Real.exp (c*4)

lemma local_cost (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (y : Mirror.Funded N β k D c) (r : 1 ≤ R) (a : R^2 ≤ β) (h : ‖w‖ ≤ R)
    (g : Line N) :
    ‖sample β k (fun U => four x (fun i => adjusted e x β w i (U,g))) -
      sample β k (fun U => four x (fun i => literal e x β w i (U,g)))‖ ≤
      (faceCost c R / β) * ‖Z N β k‖ := by
  have t (i : Plane.Edge N) := approx_entry e x d p b y r a h i g
  have u := (((t (x,0)).mul (t (previous x 0,0))).mul
    ((t (x,1)).mul (t (previous x 1,1)))).total
  have z (f : Plane.Edge N → Sample N → ℂ) :
      read β k (touched e x)
        (fun U => four x (fun i => f i (U,g) * damp (β/2) (slot e i) U)) =
      sample β k (fun U => four x (fun i => f i (U,g))) := by
    rw [read]
    apply congrArg (sample β k)
    funext U
    exact cancel e x (no_self d) β (fun i => f i (U,g)) U
  rw [← z (adjusted e x β w),← z (literal e x β w)]
  rw [touched_card e x (no_self d)] at u
  refine u.trans_eq ?_
  simp only [faceCost,loss,Nat.cast_ofNat]
  ring

#print axioms local_cost

end Pulse
end YMCS.Torus.WilsonLoop.Time
