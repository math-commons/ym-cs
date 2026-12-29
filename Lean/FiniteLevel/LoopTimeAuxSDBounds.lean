import LoopTimeAuxSDSigned
/-!
# All local scalar and temporal derivatives are uniformly bounded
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

variable (d : EvenBox N) (b : 1 ≤ β) (k : ℕ)
  (a : ∀ i, Continuous (f i)) (u : ∀ i X, ‖f i X‖ ≤ 1)
include d b a u

theorem scalar_bound (z : Site N) : ‖lineMean e β k f (scalarAt z)‖ ≤ 24 := by
  obtain ⟨⟨y,r⟩,rfl⟩ := (Plane.point e).surjective z
  have h (p : Bool) : Continuous (localPair e y p p r) :=
    pair_cont e y y p p r r (Q:=fun _ => 1) continuous_const
  rw [funext (scalar_split e y r),line_add e β k a (h true) (h false)]
  exact (norm_add_le _ _).trans ((add_le_add (local_bound e y true true r d b k a u)
    (local_bound e y false false r d b k a u)).trans (by norm_num))

theorem temporal_bound (z : Site N) : ‖lineMean e β k f (axialAt z 2)‖ ≤ 24 := by
  obtain ⟨⟨y,r⟩,rfl⟩ := (Plane.point e).surjective z
  obtain ⟨v,rfl⟩ := (finRotate _).surjective r
  have h : Continuous (prevPair e y true v) :=
    pair_cont e y y true true (finRotate _ v) v (Q:=fun U => (line e U v y)⁻¹)
      (continuous_apply _).inv
  have w : Continuous (nextPair e y false (finRotate _ v)) :=
    pair_cont e y y false false (finRotate _ v) (finRotate _ (finRotate _ v))
      (Q:=fun U => line e U (finRotate _ v) y) (continuous_apply _)
  have l (i : T n) : ‖edgeSign i‖ = 1 := rowPhase_norm false i
  rw [funext (axial_split e y v),line_add e β k a (F:=fun U => edgeSign v * prevPair e y true v U)
    (G:=fun U => edgeSign (finRotate _ v) * nextPair e y false (finRotate _ v) U)
    (continuous_const.mul h)
    (continuous_const.mul w),line_scale,line_scale]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,l,l,one_mul,one_mul]
  exact (add_le_add (prev_bound e y true v d b k a u)
    (next_bound e y false _ d b k a u)).trans (by norm_num)

end Aux
end Charge

#print axioms Charge.Aux.scalar_bound
#print axioms Charge.Aux.temporal_bound

end YMCS.Torus.WilsonLoop.Time
