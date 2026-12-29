import LoopTimeChargeCentralProbe
/-!
# Each remaining column is a bounded transverse slice insertion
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

def vertical (d : NoSelf N) (p : 0 ≤ β) (t : ℝ) (a : Line N)
    (y : Base N) (w : y.1 = x.1) : Layer N 0 where
  atSite := Plane.join x 0
  fn U := spoke e x β t (y,1) (U,a)
  cont := (spoke_cont e x β t _).comp (continuous_id.prodMk continuous_const)
  bound _ := spoke_bound e x d p _ _ _
  depends U V h := by
    have j (z : Base N) (k : z.1 = x.1) : Tracks e U V z :=
      fun s => h (point e (z,s)) 2 k (by decide)
    have g : Crosses e U V (y,1) :=
      fun s => h (point e (y,s)) 1 w (by decide)
    exact spoke_eq e β t a (j x rfl) (j y w) (j (δ 1 y) w) g

end Charge

#print axioms Charge.vertical

end YMCS.Torus.WilsonLoop.Time
