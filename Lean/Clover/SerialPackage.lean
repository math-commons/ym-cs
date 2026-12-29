import GermWindow
/-!
# Lift the three trimmed laws to the untrimmed chart on a common tube
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open Chosen Charts
variable {P : Plan l 1} {k i n d m : ℕ} {δ t J ρ s p w q : ℝ} {ht : 0 < t}
    {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {I : Laws M}
    {X : ℕ → Record}

namespace Serial

def OnTube (h : ℝ) (I Y : Laws M) :=
  ∀ V ∈ tube M h, ∀ i, component I i V = component Y i V

lemma OnTube.step {Y Z : Laws (fine l M)} (f : OnTube h Y Z) (ph : 0 < h) (delay : 0 < d)
    {W : Comparison.Window l M} (j : Back (trimTube W h) h d) (hb : 0 ≤ β) :
    OnTube h (Y.out (trimTube W h).cut hb) (Z.out W.cut hb) := by
  intro V mem i
  rw [component_out,component_out]
  unfold Cut.applyK
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases q : (project l M U,V) ∈ W.region
  · have accept : (trimTube W h).cut.accept U V = 1 :=
      Set.indicator_of_mem (show (project l M U,V) ∈ (trimTube W h).region from ⟨q,mem⟩)
        (fun _ => (1:ℝ))
    have in₀ := j.step U V accept 0 delay (by simpa only [rad,pow_zero,one_mul] using mem)
    dsimp only
    rw [f U (tube_mono (rad_le ph 1) in₀) i]
    simp only [Cut.K,Comparison.Window.cut,trimTube,Set.indicator,Set.mem_inter_iff,
      Set.mem_preimage,mem,and_true]
  · have miss : (project l M U,V) ∉ (trimTube W h).region := fun y => q y.1
    simp only [Cut.K,Comparison.Window.cut,Set.indicator_of_notMem miss,
      Set.indicator_of_notMem q,mul_zero,zero_smul]

structure Book where
  pure : Slice.Continuation.Allowance
  log : Slice.Continuation.Ledger
  frame : ℝ
  nn : 0 ≤ frame

def At (P : Plan l 1) (g : 0 < r) (w : Book) (h : ℝ) (k n : ℕ) (x : Record) :=
  ∃ (C : Schur.Cov x.shape) (A : Field x.shape → ℝ) (Y : Laws x.shape),
    Slice.Continuation.Ready 1 g.le w.pure x.coupling C A ∧
    (∀ {C' : Schur.Cov x.shape} {A' : Field x.shape → ℝ} {G' : Dens x.shape},
      P.Has n x.shape x.coupling C' A' G' → A =ᶠ[𝓝 1] A') ∧
    Y.Regular ∧ OnTube h x.law Y ∧ JointLog (w.log.times k) w.frame A Y

def Priced (P : Plan l 1) (ht : 0 < t) (J ρ h : ℝ) (k n : ℕ) (x : Record) :=
  ∀ {C : Schur.Cov x.shape} {A : Field x.shape → ℝ} {G : Dens x.shape},
    P.Has n x.shape x.coupling C A G →
    Tent.LocalCorrection ht J ρ h x.coupling k x.law (candidate n P.t x.coupling A G) ∧
    SignedInput.Rows x.law ht J ρ h k

#print axioms OnTube.step
end Serial

end YMCS.Level.PureGuard
