import ParityFlowKernel
/-!
# Finite matrix reconstruction on every restricted chart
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


variable (i j : Pin (Free s.l s.M))

def pinEntry (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (i j : Pin (Free s.l s.M)) :=
  kernel s T (probeAt i j 1) - kernel s T (probeAt i j (-1))

include v in
lemma probe {r : ℝ} (hr : |r| ≤ 1) :
    kernel s T (probeAt i j r) = (sourceQuad v (probeAt i j r)).im := by
  refine kernel_eq v T _ ?_
  intro x
  simpa using probe_box v.P i j hr x

include v in
theorem matrix
    (h : X ∈ Gibbs.box (Free s.l s.M) (v.P.δ/v.P.t)) :
    kernel s T X = formAt (pinEntry s T) X := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have row := TwoFields.joint_row s.p.s₂ b v.G v.anchor v.ok.toTuning
  have e : sourceQuad v X = reconstruct (sourceQuad v) X := by
    apply Sparse.polar _ v.P _ X (BoundMarks.vacuum_bound s.p.s₂ b) row
    · intro a j
      exact ⟨_,fun _ => rfl⟩
    intro i
    simpa using h i
  rw [kernel_eq v T X h,e]
  simp only [reconstruct,formAt,Complex.im_sum,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,mul_zero,add_zero,sub_zero,Complex.sub_im,pinEntry,
    probe v T _ _ (by norm_num : |(1:ℝ)| ≤ 1),
    probe v T _ _ (by norm_num : |(-1:ℝ)| ≤ 1)]


lemma at_start (b : s.laws = Laws.start _ s.β 1) :
    pinEntry s T i j = responseEntry s T i j := by
  rw [pinEntry,kernel_start T _ b,kernel_start T _ b]
  rfl

#print axioms matrix
#print axioms at_start
end YMCS.Torus.ParityClover.Flow
end
