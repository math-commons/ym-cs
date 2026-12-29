import PulseControl
import LoopTimeChargeUpper
import FacetCore
/-!
# The four links and oriented defect of a temporal plaquette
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

def slot (i : Plane.Edge N) : Place N :=
  (point e (i.1,0), if i.2 = 0 then 1 else 0)

lemma support {i : Plane.Edge N} {U V : Field N} (a : Facet.agree (slot e i) U V) :
    line e U 0 (src i) = line e V 0 (src i) ∧
    line e U 0 (dst i) = line e V 0 (dst i) ∧
    Plane.links e U 0 i = Plane.links e V 0 i ∧
    Plane.links e U (finRotate _ 0) i = Plane.links e V (finRotate _ 0) i := by
  obtain ⟨x,i⟩ := i
  change Facet.side U V (point e (x,0)) ((if i = 0 then 1 else 0)+1)
      ((if i = 0 then 1 else 0)+2) ∧
    Facet.side U V (point e (x,0)) ((if i = 0 then 1 else 0)+2)
      ((if i = 0 then 1 else 0)+1) at a
  have w : Facet.side U V (point e (x,0)) 2 i.castSucc ∧
      Facet.side U V (point e (x,0)) i.castSucc 2 := by
    fin_cases i
    · exact a
    · exact a.symm
  rw [Facet.side,Facet.side,point_space,point_time] at w
  exact ⟨w.1.1,w.1.2,w.2⟩

lemma tag (U : Field N) (i : Plane.Edge N) :
    mark true (slot e i) U =
    1 - half (ordinary i (line e U 0) (Plane.links e U 0) (Plane.links e U (finRotate _ 0))) := by
  obtain ⟨x,i⟩ := i
  have q (p : Site N) (j : Fin 2) : SiteCut.mark true (p,if j = 0 then 1 else 0) U =
      defect (face U p j.castSucc 2) := by
    have y : face U p 2 0 = (face U p 0 2)⁻¹ := by simp [face,mul_assoc]
    have w : defect (face U p 2 0) = defect (face U p 0 2) := by
      rw [y]
      simp only [defect,su_inverse,Complex.conj_re]
    fin_cases j
    · exact w
    · rfl
  have z (a b c d : SU) :
      ((a⁻¹*b*c)*d⁻¹).val.trace = (b*c*d⁻¹*a⁻¹).val.trace := by
    rw [su_cyclic (b*c*d⁻¹) a⁻¹]
    simp only [mul_assoc]
  rw [slot,q]
  simp only [ordinary,Bridge.rotate,src,dst,Plane.line,Plane.links,Pi.inv_apply,inv_inv,
    face,point_time,point_space,defect,half,z]

#print axioms support
#print axioms tag

end Pulse
end YMCS.Torus.WilsonLoop.Time
