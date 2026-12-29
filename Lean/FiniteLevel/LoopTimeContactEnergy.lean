import LoopTimeSquaredLink
/-!
# The exact contact contribution to the squared Hamiltonian norm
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

open CommonTime
namespace Transfer
variable (A : CommonTime.Flow E)

def unprojected (x : E) := delta A (delta A x)

variable [CompleteSpace E]

lemma commute_delta (x : E) :
    project A (delta A x) = delta (reduced A) (project A x) := by
  rw [delta,map_sub,delta,commute_projection]

lemma unprojected_image (x : E) : project A (unprojected A x) = imageTrial A x := by
  rw [unprojected,commute_delta,commute_delta,imageTrial]

lemma residual_delta (x : E) :
    delta A x - (project A (delta A x):E) = x - (project A x:E) := by
  rw [delta,map_sub,Submodule.coe_sub,project_mem A (in_support A zero_lt_one x)]
  abel

theorem derivative_defect (x : E) :
    ‖unprojected A x‖^2 = ‖imageTrial A x‖^2 + (distribution A x).real (atom 0) := by
  rw [← unprojected_image,zero_atom,← sub_eq_iff_eq_add',contact_weight,
    unprojected,residual_delta,residual_delta]

lemma derivative_clean (x : E) : ‖unprojected A x‖^2 = ‖imageTrial A x‖^2 ↔ x ∈ support A := by
  rw [derivative_defect,add_eq_left,measureReal_eq_zero_iff,no_atom]

end Transfer

open Transfer

def fourth (S : Data) (v : TestWord) := lowerByOne (lowerByOne (scanBend S v))

namespace Model
variable [CompleteSpace E] (A : Model S E) (v : TestWord)

lemma full_scan (t : ℝ≥0) :
    ⟪A.probe v,A.flow.T t (A.probe v)⟫_ℂ = scan S v t := by
  rw [probe,A.shift,A.basis.inner]
  rfl

theorem fourth_entry (t : ℝ≥0) :
    fourth S v t =
    ⟪unprojected A.flow (A.probe v),A.flow.T t (unprojected A.flow (A.probe v))⟫_ℂ := by
  simp only [unprojected,scan_delta,A.full_scan,fourth,lowerByOne,scanBend]

theorem fourth_zero :
    (fourth S v 0).re = ‖imageTrial A.flow (A.probe v)‖^2 +
      (distribution A.flow (A.probe v)).real (atom 0) := by
  rw [A.fourth_entry,A.flow.start,← derivative_defect]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem fourth_right :
    Tendsto (fun t => (fourth S v t).re) (𝓝[>] 0) (𝓝 (‖imageTrial A.flow (A.probe v)‖^2)) := by
  have d := (Complex.continuous_re.tendsto _).comp
    (weak_limit A.flow (unprojected A.flow (A.probe v)) (unprojected A.flow (A.probe v)))
  simpa only [Function.comp_def,A.fourth_entry,unprojected_image,← RCLike.re_to_complex,
    inner_self_eq_norm_sq] using d

theorem fourth_contact :
    Tendsto (fun t => (fourth S v 0).re - (fourth S v t).re) (𝓝[>] 0)
      (𝓝 ((distribution A.flow (A.probe v)).real (atom 0))) := by
  have h := (A.fourth_right v).const_sub (fourth S v 0).re
  rwa [A.fourth_zero,add_sub_cancel_left,← A.fourth_zero] at h
end Model

#print axioms Transfer.commute_delta
#print axioms Transfer.unprojected_image
#print axioms Transfer.residual_delta
#print axioms Transfer.derivative_defect
#print axioms Transfer.derivative_clean
#print axioms Model.full_scan
#print axioms Model.fourth_entry
#print axioms Model.fourth_zero
#print axioms Model.fourth_right
#print axioms Model.fourth_contact

end YMCS.Torus.WilsonLoop.Time
