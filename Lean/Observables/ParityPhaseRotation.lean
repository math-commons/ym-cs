import ParityPhaseTurn
/-!
# Rotation of the full vacuum source on the physical noise box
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
open YMCS.OutputRow YMCS.Ward YMCS.Ward.Link
variable [LinearOrder (Free s.l s.M)]
variable {w : AngleSlot s.M → ℝ} (d : ‖w‖ ≤ s.p.c)
    (g : Frames s.M) (e : expPoint s.p.t w = Torus.rotate g (expPoint s.p.t u))

include b in
lemma density_read (X : Modes s.l s.M) (y : ∀ i, ‖X i‖ ≤ (enlarge v.P).δ/(enlarge v.P).t) :
    Complex.exp (YMCS.PatchLaw.exponent
      (TwoFields.input s.p.s₂ (TwoFields.corners s.l s.M) v.G) (enlarge v.P) univ
      (TwoFields.factors s.p.s₂ (TwoFields.corners s.l s.M) (fun j => (u j:ℂ))) X) =
      Slice.varying T s.laws.a s.ε X := by
  have c : X ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε) := by
    rw [← v.temp,← v.width]
    exact (box_balls X).mpr y
  obtain ⟨h,k⟩ := v.density u b T
  simp only [YMCS.PatchLaw.exponent,Finset.subset_univ,if_true]
  exact relative_packet T _ _ _ h X (k X c)

include b d e in
theorem source_turn :
    Rotated (TwoFields.input s.p.s₂ (TwoFields.corners s.l s.M) v.G) (enlarge v.P)
      (TwoFields.factors s.p.s₂ (TwoFields.corners s.l s.M) (fun j => (u j:ℂ)))
      (TwoFields.factors s.p.s₂ (TwoFields.corners s.l s.M) (fun j => (w j:ℂ))) := by
  obtain ⟨T⟩ := low_form u b
  obtain ⟨Z⟩ := low_form w d
  refine ⟨Slice.high s.l s.M g,fun X h => ?_⟩
  rw [v.density_read u b T X h,v.density_read w d Z _ (fun i => by simpa using h i)]
  exact varying_turn u b T d Z g e X

#print axioms density_read
#print axioms source_turn
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
