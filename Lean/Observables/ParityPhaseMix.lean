import ParityPhaseRows
import JetResolution
import TaylorRead
import ViewCost
/-!
# A cutoff-independent allocation of the fluctuation logarithm

Enlarging the analytic radius leaves the high law and all actual
density terms unchanged. The physical cutoff is retained throughout.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk


namespace PairStep.Inherited.Resolution
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving TwoFields.Coarse
open YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence YMCS.MeanSeries
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    (u : AngleSlot s.M → ℝ) (b : ‖u‖ ≤ s.p.c) (T : CoreForm s.E s.p.t u)
variable [LinearOrder (Free s.l s.M)]

def correctionRows := phaseRows s.p.s₂ v.G (enlarge v.P)

include b in
omit [LinearOrder (Free s.l s.M)] in
lemma low_box : ScoreRows.Propagation.Box u :=
  fun i => (norm_le_pi_norm u i).trans (b.trans (chart_small s.p).le)

theorem raw_mix (hu : ScoreRows.Propagation.Box u) :
    mixIntegral s.p.s₂ (enlarge v.P) v.G u hu =
    ∫ X : Modes s.l s.M, Complex.exp
      (∑' i, TwoFields.factors s.p.s₂ (TwoFields.corners s.l s.M) (fun j => (u j:ℂ)) i *
        (TwoFields.input s.p.s₂ (TwoFields.corners s.l s.M) v.G).term v.P X i)
      ∂YMCS.Conditioned.product volume (s.p.ε/s.ε) := by
  have e : (enlarge v.P).δ / (enlarge v.P).t = s.p.ε/s.ε :=
    congrArg₂ (· / ·) v.width v.temp
  rw [mixIntegral,to_complex hu,YMCS.Occurrence.actual,e]
  refine integral_congr_ae (Eventually.of_forall fun X => congrArg Complex.exp ?_)
  refine (TwoFields.Coarse.unchanged s.p.s₂ (TwoFields.corners s.l s.M) v.G
    (enlarge v.P) X (fun j => (u j:ℂ)) univ).trans ?_
  simp only [YMCS.PatchLaw.exponent,Finset.subset_univ,if_true]
  rfl

include b in
theorem factorization :
    s.window.cut.applyK (heat s.τ s.ε) s.laws.a (expPoint s.p.t u) =
      signedPacket T s.laws.a s.ε (s.p.ε/s.ε) 0 *
        Complex.exp (sumAt v.correctionRows u) := by
  have h := s.pos
  have e := div_pos s.p.room.scale h
  have hu := low_box (s:=s) u b
  rw [correctionRows,phase_rows v.anchor v.ok.enlarge s.hl u hu,v.raw_mix,
    ← integral_const_mul,Forest.Repeated.signed_integral T _
      (s.cut.window.cut _ b T).1 h e s.cut.read.regular.a]
  exact integral_congr_ae ((Gibbs.cube (I:=Free s.l s.M) (volume : Measure Colour.Triple) e).full.mono
    (v.density u b T).2)

#print axioms raw_mix
#print axioms factorization
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
