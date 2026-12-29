import LevelTiltPositive
/-!
# The signed physical kernel at imaginary tilt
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

def outgoing (W : Comparison.Window l M) (t : ℝ) (I : Laws (fine l M)) (V : Field M) :=
  ‖W.cut.applyK t I.a V‖

theorem signed_cap (W : Comparison.Window l M) (s : ℝ) (ht : 0 ≤ t)
    (I : Laws (fine l M)) :
    (capLaw s (I.out W.cut ht)).mass =
      ∫ V in Noise.region M s, outgoing W t I V ∂prior M := by
  rw [← integral_indicator (borel M s),Laws.mass]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  change ‖(Noise.region M s).indicator (I.out W.cut ht).a V‖ =
    (Noise.region M s).indicator (outgoing W t I) V
  by_cases h : V ∈ Noise.region M s
  · simp only [Set.indicator_of_mem h]; rfl
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,norm_zero]

/-- Any real lift of the phase is allowed on active pairs. The lift may depend
on the output and may carry an arbitrary common unit factor there. -/
def LiftedAt (W : Comparison.Window l M) (t : ℝ) (I : Laws (fine l M))
    (V : Field M) (φ : Field (fine l M) → ℝ) :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ U, W.cut.K t U V ≠ 0 →
    (‖I.a U‖ : ℂ) * Complex.exp (Complex.I * (φ U : ℂ)) = c * I.a U

theorem LiftedAt.value {φ : Field (fine l M) → ℝ}
    (h : LiftedAt W t I V φ) :
    ‖Contour.tilt (prior (fine l M)) (weight W t I V) φ Complex.I‖ = outgoing W t I V := by
  obtain ⟨c,hc,e⟩ := h
  have j : Contour.tilt (prior (fine l M)) (weight W t I V) φ Complex.I =
      c * W.cut.applyK t I.a V := by
    rw [Contour.tilt,Cut.applyK,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    simp only [weight,Complex.ofReal_mul,Complex.real_smul]
    by_cases k : W.cut.K t U V = 0
    · simp [k]
    rw [mul_assoc,e _ k]
    ring
  rw [j,norm_mul,hc,one_mul,outgoing]

#print axioms signed_cap
#print axioms LiftedAt.value

end YMCS.Level.PureGuard
