import ParityPhasePacket
/-!
# Covariance of the relative density throughout the low chart
-/
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Finset MeasureTheory
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary Comparison
variable {l : ℕ+} {M : Shape} {τ : ℝ} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  (W : Form (Slice.bare l M τ A V U))
  (J : Field (fine l M) → ℂ) (t R : ℝ)

lemma varying_transport {V' : Field M} {U' : Field (fine l M)}
    (W' : Form (Slice.bare l M τ A V' U')) (g : Frames M)
    (e : V' = rotate g V) (f : U' = rotate (expand l M g) U)
    (a : Previous A U g) (h : ∀ G X, J (rotate G X) = J X)
    (X : Modes l M) :
    varying W J t X = varying W' J t (fun i => high l M g i (X i)) := by
  subst V' U'
  exact (varying_pair W W' a J t X (h _ _) (h _ _)).symm

end YMCS.Torus.Vacuum.Slice.Continuation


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

include b in
lemma low_form : Nonempty (CoreForm s.E s.p.t u) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,core,_,cover,margin,_⟩ := s.move.data
  obtain ⟨W,_⟩ := (core.kinetic.matched.2.2.1 _ (cover.2.2 (b.trans_lt margin))).2
  exact ⟨W⟩

include b in
theorem varying_turn {w : AngleSlot s.M → ℝ} (d : ‖w‖ ≤ s.p.c)
    (Z : CoreForm s.E s.p.t w) (g : Frames s.M)
    (e : expPoint s.p.t w = Torus.rotate g (expPoint s.p.t u))
    (X : Modes s.l s.M) :
    Slice.varying T s.laws.a s.ε X =
      Slice.varying Z s.laws.a s.ε (fun i => Slice.high s.l s.M g i (X i)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,core,_,cover,margin,_⟩ := s.move.data
  have i := cover.2.2 (b.trans_lt margin)
  have j := cover.2.2 (d.trans_lt margin)
  rw [e] at j
  exact varying_transport T _ _ Z g e ((congrArg s.E.center e).trans
    (core.kinetic.matched.1 _ g i j)) (core.kinetic.matched.2.2.2 _ g i j)
    s.cut.read.regular.a.inv X

#print axioms varying_transport
#print axioms low_form
#print axioms varying_turn
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
