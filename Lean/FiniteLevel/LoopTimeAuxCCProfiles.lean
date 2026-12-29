import LoopTimeAuxCCReflect
/-!
# Opposite-spin profile reflection with translated spectators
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

lemma path_cont (a l : ℕ) : Continuous fun U => pathFrom (line e U) a l x := by
  induction l with
  | zero => exact continuous_const
  | succ r ih =>
    simp only [pathFrom,Pi.mul_apply]
    exact ih.mul (continuous_apply (Plane.point e (x,cyc n (a+r)),2))

lemma opened_cont : Continuous (Track.opened e x p p 0 t) := by
  have a : Continuous (fun U => physicalLine (line e U) x p 0 t) := by
    simp only [temporal_forward]
    exact path_cont e x _ _
  have b : Continuous (physicalTransport e x p p 0 t) :=
    pair_cont e x x p p 0 (landing p t) a
  have c : Track.opened e x p p 0 t =
      fun U => physicalFactor p p 0 t * physicalTransport e x p p 0 t U :=
    funext fun U => physical_identity e x p p 0 t U
  rw [c]
  exact continuous_const.mul b

theorem spectator_reflection (β : ℝ) (k : ℕ) {F : Field N → ℂ} (h : Continuous F) :
    plain β k (fun U => F U * Track.opened e x p p 0 t U) =
      plain β k (fun U => F (Rigid.slide (timeShift e (n+1-extent p t)) U) *
        returned e x (!p) (!p) 0 t.rev U) := by
  rw [plain_slide (timeShift e (n+1-extent p t)) β k
    (F:=fun U => F U * Track.opened e x p p 0 t U) (h.mul (opened_cont e x p t))]
  simp only [reflected]

theorem pair_reflection (β : ℝ) (k : ℕ) :
    Beam.profile e p x β k t = Beam.reverseProfile e (!p) x β k t.rev := by
  change plain β k (Track.opened e x p p 0 t) = plain β k (returned e x (!p) (!p) 0 t.rev)
  rw [plain_slide (timeShift e (n+1-extent p t)) β k (opened_cont e x p t)]
  simp only [reflected]

end Aux
end Charge

#print axioms Charge.Aux.opened_cont
#print axioms Charge.Aux.spectator_reflection
#print axioms Charge.Aux.pair_reflection

end YMCS.Torus.WilsonLoop.Time
