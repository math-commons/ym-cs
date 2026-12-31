import ParityStartResult
import JetRealForm
/-!
# Real input marks and a possibly complex action on the first scale

The imaginary direct increment is given up to order eight by the first
two density coefficients against the real quadratic and cubic marks.
This statement imposes no additional assumption on the signed action.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open PairStep.Inherited YMCS.Curvature YMCS.Curvature.Scales
variable (S : LadderScheme l τ 1)


variable {Z : Cluster.Sample} {s : PairStep 1} {x z : ℝ}
    (h : started S Z x s) (spacing : x = z * s.output)

include h in
theorem initial_base (v : FirstRows s) : v.directBase.im = 0 :=
  v.real_base s h.2.2.2.2.2.2

include h spacing in
theorem initial_phase (v : FirstRows s) :
    |s.value.im| ≤ initialPrice S z x 1 ∧
    |s.value.im - v.densityResponse| ≤ initialPrice S z x 2 := by
  obtain ⟨_,a,b⟩ := start_three S h spacing v
  have c := (Complex.abs_im_le_norm _).trans a
  have e := (Complex.abs_im_le_norm _).trans b
  rw [Complex.sub_im,initial_base S h v,sub_zero] at c
  rw [Complex.sub_im,Complex.add_im,initial_base S h v,zero_add,
    v.phase_response h.2.2.2.2.2.2] at e
  exact ⟨c,e⟩

#print axioms initial_base
#print axioms initial_phase
end YMCS.Torus.ParityClover.Grid
end
