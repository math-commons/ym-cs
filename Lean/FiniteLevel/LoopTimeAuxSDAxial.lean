import LoopTimeAuxSDOrigin
/-!
# The temporal hopping sign at the origin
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

lemma axial_profile (β : ℝ) (k : ℕ) :
    -plain β k (axialAt (N:=N) 0 2) =
    Beam.profile e false 0 β k 0 + reverseProfile e true 0 β k (Fin.last n) := by
  have a : Continuous (Track.opened e 0 false false 0 0) := by
    rw [funext (lower_first e 0)]
    exact (continuous_const.mul (show Continuous (nextPair e 0 false 0) from
      pair_cont e 0 0 false false 0 _ (Q:=fun U => line e U 0 0) (continuous_apply _))).neg
  have v : Continuous (returned e 0 true true 0 (Fin.last n)) := by
    rw [funext (upper_last e 0)]
    exact (continuous_const.mul (show Continuous (prevPair e 0 true (Fin.last n)) from
      pair_cont e 0 0 true true _ _ (Q:=fun U => (line e U (Fin.last n) 0)⁻¹)
        (continuous_apply _).inv)).neg
  rw [← neg_one_mul,← line_plain e,← line_scale,funext (axial_endpoint e),line_plain,
    plain_add e β k a v]
  rfl

theorem local_positive (d : EvenBox N) (b : 1 ≤ β) (k : ℕ) :
    0 ≤ plain β k (scalarAt (N:=N) 0) ∧ plain β k (axialAt (N:=N) 0 2) ≤ 0 := by
  obtain ⟨r,u⟩ := even_time d
  rw [scalar_profile u,← neg_nonneg,axial_profile u]
  exact ⟨add_nonneg (Beam.positive u true 0 d b k _) (Beam.reverse_positive u false 0 d b k _),
    add_nonneg (Beam.positive u false 0 d b k _) (Beam.reverse_positive u true 0 d b k _)⟩

end Aux
end Charge

#print axioms Charge.Aux.axial_profile
#print axioms Charge.Aux.local_positive

end YMCS.Torus.WilsonLoop.Time
