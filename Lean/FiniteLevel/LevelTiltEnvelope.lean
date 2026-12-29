import LevelTiltMoment
/-!
# Read the tree comparison directly on the real part of the tilted logarithm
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
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {I : Laws (fine l M)} {ht : 0 ≤ t} {v η₀ : ℝ}
variable {R θ price : ℝ} {φ : Field M → Field (fine l M) → ℝ}
open Metric
variable {f : TiltData l M}
variable {C D c κ a₀ : ℝ}

lemma vacuum_in (M : Shape) (hs : 0 ≤ s) : (1 : Field M) ∈ Noise.region M s := by
  intro x i j
  have e : face (1 : Field M) x i j = 1 := by simp [Torus.face]
  have v : op.d 1 1 ^ 2 = 2 * defect (1 : SU) := wilson_norm _
  rw [op.zero] at v
  rw [e]
  linarith only [hs,v]

def TiltData.logSize (f : TiltData l M) (V : Field M) := f.a V + (f.F V Complex.I).re

theorem TiltData.Disk.at_output (d₀ : f.Disk W I s t price) (hV : V ∈ Noise.region M s) :
    cappedOut W I s t V = exp (f.logSize V) := by
  rw [cappedOut,Set.indicator_of_mem hV,← (d₀.liftPhase V hV).value]
  have h : Complex.I ∈ ball (0:ℂ) f.R := by simpa [mem_ball] using d₀.disk
  exact Contour.axis _ _ _ _ _ _ _ (d₀.val V hV _ h) (by simp)

def TiltData.Sandwich (f : TiltData l M) (s t C b a₀ : ℝ) :=
  ∀ V ∈ Noise.region M s,
    -(C * Forest.count M) - a₀*t*energy V ≤ f.logSize V - f.logSize 1 ∧
    f.logSize V - f.logSize 1 ≤ C * Forest.count M - b*t*energy V

theorem TiltData.Disk.envelope (d₀ : f.Disk W I s t price) (hs : 0 ≤ s)
    (e : f.Sandwich s t C b a₀) :
    Forest.Envelope (cappedOut W I s t) t s C b a₀ := by
  constructor
  · intro V hV
    rw [d₀.at_output (vacuum_in M hs),d₀.at_output hV,← exp_add,exp_le_exp]
    linarith only [(e V hV).1]
  intro V nz
  have hV : V ∈ Noise.region M s := by
    by_contra h
    exact nz (Set.indicator_of_notMem h _)
  rw [d₀.at_output (vacuum_in M hs),d₀.at_output hV,Torus.gauge,← exp_add,← exp_add,exp_le_exp]
  linarith only [(e V hV).2]

#print axioms vacuum_in
#print axioms TiltData.Disk.at_output
#print axioms TiltData.Disk.envelope

end YMCS.Level.PureGuard
