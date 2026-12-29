import LoopTimeAuxCCCurrent
/-!
# Both orientations of the first temporal current have identical mean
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

variable (e : (N 2).val = n+1)

variable (x y : Base N) (p q : Bool) (s t : T n)

open Track Interlace
variable {β : ℝ} {f : T n → Links N → ℂ}

open Beam

lemma one_hop_eq (U : Field N) :
    oneHop (Plane.point e (x,s)) U = edgeSign s * nextPair e x false s U := by
  simp only [oneHop,lower_trace,sign_time,Plane.point_time,← Finset.mul_sum]
  rfl

lemma first_hop :
    Track.opened e x false false 0 0 = fun U => -oneHop (Plane.point e (x,0)) U := by
  funext U
  rw [lower_first,one_hop_eq]

lemma last_hop :
    returned e x true true 0 (Fin.last n) =
      fun U => -oneHop (Plane.point e (x,Fin.last n)) U := by
  funext U
  rw [upper_last,one_hop_eq,cc_one]

lemma same_hop (β : ℝ) (k : ℕ) :
    reverseProfile e true x β k (Fin.last n) = Beam.profile e false x β k 0 := by
  have d (z : Site N) : plain β k (fun U => -oneHop z U) = -plain β k (oneHop z) := by
    simp only [plain,mul_neg,neg_mul,integral_neg,neg_div]
  change plain β k (returned e x true true 0 (Fin.last n)) =
    plain β k (Track.opened e x false false 0 0)
  rw [first_hop,last_hop,d,d,← site_independent,← site_independent β k (Plane.point e (x,0))]

end Aux
end Charge

#print axioms Charge.Aux.one_hop_eq
#print axioms Charge.Aux.first_hop
#print axioms Charge.Aux.last_hop
#print axioms Charge.Aux.same_hop

end YMCS.Torus.WilsonLoop.Time
