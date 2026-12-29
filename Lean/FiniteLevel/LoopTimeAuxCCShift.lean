import LoopTimeAuxCCSign
/-!
# Transposed signed nearest-neighbor terms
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

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

lemma parity_real (i : Fin 2) : star (parity i) = parity i := by
  fin_cases i <;> simp [parity]

lemma signed_shift (U : Field N) (r : Axis) (z w : Site N) (i j : Color) :
    Torus.shift U r z w i j =
      parity i * parity j * star (Torus.shift U r z w (flip i) (flip j)) := by
  have h : star (Torus.seam z r) = Torus.seam z r := by
    unfold Torus.seam
    split <;> simp
  by_cases u : Torus.step z r = w
  · rw [Torus.shift,Torus.shift,if_pos u,if_pos u,star_mul,h,color_signed (U (z,r)) i j]
    ring
  simp [Torus.shift,u]

lemma signed_star_shift (U : Field N) (r : Axis) (z w : Site N) (i j : Color) :
    star (Torus.shift U r z w i j) =
      parity i * parity j * Torus.shift U r z w (flip i) (flip j) := by
  rw [signed_shift U r z w i j,star_mul,star_mul,parity_real,parity_real,star_star]
  ring

lemma hop_dual (U : Field N) (r : Axis) (a b : State N) :
    Torus.hop U r a b = charge a * charge b *
      Torus.hop U r (reverseState N b) (reverseState N a) := by
  rcases a with ⟨z,i,s⟩
  rcases b with ⟨w,j,t⟩
  simp only [Torus.hop,reverseState,Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map,
    charge]
  rw [gamma_signed r s t,gamma_signed_rev r s t,signed_shift U r z w i j,
    signed_star_shift U r w z j i]
  ring

end Aux
end Charge

#print axioms Charge.Aux.parity_real
#print axioms Charge.Aux.signed_shift
#print axioms Charge.Aux.signed_star_shift
#print axioms Charge.Aux.hop_dual

end YMCS.Torus.WilsonLoop.Time
