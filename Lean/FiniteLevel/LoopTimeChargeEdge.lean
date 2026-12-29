import LoopTimeChargeDeformFace
/-!
# The analytic continuation of a single marked temporal plaquette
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

variable (x : Base N) (e : Plane.Edge N)

def deformed (z : ℂ) (h v : Line N) (A B : Links N) : ℂ :=
  if src e = x then shiftedHalf z (front (h x) (v (src e)) (v (dst e)) (A e) (B e))
  else if dst e = x then shiftedHalf (-z) (back (h x) (v (src e)) (v (dst e)) (A e) (B e))
  else half ((v (src e))⁻¹ * A e * v (dst e) * (B e)⁻¹)

def ordinary (e : Plane.Edge N) (v : Line N) (A B : Links N) :=
  Bridge.rotate src dst v⁻¹ A e * (B e)⁻¹

lemma bent (w : src e ≠ dst e) (h v : Line N) (A B : Links N) (t : ℝ) :
    half (ordinary e (fun y => (h y)⁻¹ * ((pin x t y)⁻¹ * (h y*v y))) A B) =
      deformed x e (angle t) h v A B := by
  unfold ordinary Bridge.rotate deformed
  simp only [Pi.inv_apply,inv_inv]
  by_cases a : src e = x
  · have d : dst e ≠ x := by rw [← a];exact Ne.symm w
    simpa [pin,a,d] using front_shift (h x) (v x) (v (dst e)) (A e) (B e) t
  by_cases d : dst e = x
  · simp [pin,a,d,back_shift]
  simp [pin,a,d]

end Charge

#print axioms Charge.bent

end YMCS.Torus.WilsonLoop.Time
