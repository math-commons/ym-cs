import LevelTiltRead
/-!
# Passing a physical cap logarithm and energy moment to the signed step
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

theorem TiltData.Disk.control (d₀ : f.Disk W I s t price) (ht : 0 ≤ t)
    (e : f.Moment W I s t) : (f.fiber W I s t).Control := by
  obtain ⟨iw,id₀,ia,m⟩ := d₀.mass_bounds ht e
  refine ⟨d₀.nn,d₀.small,d₀.disk,iw,id₀,ia,m,?_,?_,?_⟩
  · intro (V : Field M)
    by_cases hV : V ∈ Noise.region M s
    · simp only [TiltData.fiber,if_pos hV]
      exact d₀.diff V hV
    simp only [TiltData.fiber,if_neg hV]
    exact differentiableOn_const _
  · intro (V : Field M) z hz
    by_cases hV : V ∈ Noise.region M s
    · simp only [TiltData.fiber,if_pos hV]
      exact d₀.val V hV z hz
    simp [TiltData.fiber,hV,Contour.tilt,Measure.real]
    exact (congrArg ENNReal.toReal (measure_univ (μ:=prior (fine l M)))).trans ENNReal.toReal_one
  intro (V : Field M)
  by_cases hV : V ∈ Noise.region M s
  · simp only [TiltData.fiber,if_pos hV]
    exact d₀.size V hV
  refine ⟨0,?_⟩
  simp [TiltData.fiber,hV]

theorem TiltData.Disk.phase (d₀ : f.Disk W I s t price) (ht : 0 ≤ t)
    (e : f.Moment W I s t) : Phase W s t I ht price := by
  obtain ⟨signed,positive⟩ := d₀.values ht
  exact ⟨f.fiber W I s t,d₀.control ht e,signed,positive,d₀.paid⟩

#print axioms TiltData.Disk.control
#print axioms TiltData.Disk.phase

end YMCS.Level.PureGuard
