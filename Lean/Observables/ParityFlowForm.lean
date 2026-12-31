import ParityFlowRow
import ParityPhaseResidual
/-!
# The same effective density matrix for both tag systems
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited Bare
open Filter
open scoped Topology
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


open YMCS.Curvature.Jet.Response


def form (s : PairStep 1) (T : CoreForm s.E s.p.t 0) {n : ℕ} (P : YMCS.Vertices.Parameters)
    (Y : Free s.l s.M ⊕ Fin n → Colour.Triple) := law_colourForm s T (BoundMarks.highClip P Y)

theorem pair_phase :
    phase v.probes v.P BoundMarks.tag (selected v) v.spare = form s T (n:=2) v.P := by
  funext Y
  rw [form,← law_colour_read v T _ (BoundMarks.highClip_mem v.P Y),
    kernel_eq v T _ (BoundMarks.highClip_mem v.P Y)]
  exact congrArg Complex.im
    (BoundMarks.quadratic_read s.p.s₂ v.P (TwoFields.corners s.l s.M) v.D s.q v.G v.spare Y)

def chosen := keep v.mixed BoundMarks.tag (Resolution.jointFactors a)

theorem mean_phase :
    phase v.mixed v.P BoundMarks.tag (chosen v) v.spare = form s T (n:=1) v.P := by
  funext Y
  rw [form,← law_colour_read v T _ (BoundMarks.highClip_mem v.P Y),
    kernel_eq v T _ (BoundMarks.highClip_mem v.P Y)]
  exact congrArg Complex.im
    (BoundMarks.quadratic_read s.p.s₂ v.P (TwoFields.corners s.l s.M) v.H a.q v.G v.spare Y)

include v in
lemma invariant (T' : CoreForm s.E s.p.t 0) (i j : Free s.l s.M) :
    scalar s T i j = scalar s T' i j := by
  simp only [scalar,pinEntry,probe v T _ _ (by norm_num : |(1:ℝ)| ≤ 1),
    probe v T _ _ (by norm_num : |(-1:ℝ)| ≤ 1),
    probe v T' _ _ (by norm_num : |(1:ℝ)| ≤ 1),
    probe v T' _ _ (by norm_num : |(-1:ℝ)| ≤ 1)]

#print axioms pair_phase
#print axioms mean_phase
#print axioms invariant
end YMCS.Torus.ParityClover.Flow
end
