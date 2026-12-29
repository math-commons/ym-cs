import LoopTimeAuxCCHop
/-!
# First-date amplitudes are independent of their transverse site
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

def coincident (z : Site N) (U : Field N) := ∑ i : Color, (dirac U).adjugate (z,i,0) (z,i,0)

lemma coincident_eq : localPair e x true true s = coincident (Plane.point e (x,s)) := by
  funext U
  rw [localPair,sum_single_color]
  rfl

lemma coincident_slide (z : Site N) (U : Field N) :
    coincident 0 (Rigid.slide z U) = coincident z U := by
  unfold coincident
  apply Finset.sum_congr rfl
  intro i _
  rw [slide_adjugate,mul_right_comm,Rigid.phase_sq,one_mul]
  simp [Rigid.lift,Rigid.addr]

lemma scalar_independent (β : ℝ) (k : ℕ) (z : Site N) :
    plain β k (coincident (0:Site N)) = plain β k (coincident z) := by
  have h : Continuous (coincident (0:Site N)) := by
    unfold coincident
    exact continuous_finsetSum _ fun i _ =>
      dirac_continuous.matrix_adjugate.matrix_elem (0,i,0) (0,i,0)
  rw [plain_slide z β k h]
  simp only [coincident_slide]

theorem profile_origin (β : ℝ) (k : ℕ) :
    Beam.profile e p x β k 0 = Beam.profile e p 0 β k 0 := by
  change plain β k (Track.opened e x p p 0 0) = plain β k (Track.opened e 0 p p 0 0)
  cases p
  · rw [first_hop,first_hop,point_origin]
    have d (z : Site N) : plain β k (fun U => -oneHop z U) = -plain β k (oneHop z) := by
      simp only [plain,mul_neg,neg_mul,integral_neg,neg_div]
    rw [d,d,← site_independent]
  rw [funext (upper_first e x),funext (upper_first e 0),coincident_eq,coincident_eq,
    point_origin,← scalar_independent]

end Aux
end Charge

#print axioms Charge.Aux.coincident_eq
#print axioms Charge.Aux.coincident_slide
#print axioms Charge.Aux.scalar_independent
#print axioms Charge.Aux.profile_origin

end YMCS.Torus.WilsonLoop.Time
