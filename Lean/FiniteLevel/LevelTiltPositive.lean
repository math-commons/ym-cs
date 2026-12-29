import LevelInnerCommon
import ContourMoment
/-!
# Physical modulus integral over the retained output cap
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

def modulusLaw {N : Shape} (I : Laws N) : Laws N :=
  { I with a := fun U => (‖I.a U‖ : ℂ), ia := I.ia.norm.ofReal }

def weight (W : Comparison.Window l M) (t : ℝ) (I : Laws (fine l M)) (V : Field M)
    (U : Field (fine l M)) := W.cut.K t U V * ‖I.a U‖

def incoming (W : Comparison.Window l M) (t : ℝ) (I : Laws (fine l M)) (V : Field M) :=
  ∫ U, weight W t I V U ∂prior (fine l M)

lemma incoming_eq (W : Comparison.Window l M) (t : ℝ) (I : Laws (fine l M)) :
    incoming W t I = W.cut.applyK t (fun U => ‖I.a U‖) := rfl

theorem positive_cap (W : Comparison.Window l M) (s : ℝ) (ht : 0 ≤ t)
    (I : Laws (fine l M)) :
    admitted W s t I = ∫ V in Noise.region M s, incoming W t I V ∂prior M := by
  apply Complex.ofReal_injective
  have h := Noise.accepted (event_meas W s) (modulusLaw I) ht
  rw [cap_out] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rw [admitted,← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    by_cases b₀ : z ∈ event W s
    · rw [Set.indicator_of_mem b₀,Set.indicator_of_mem b₀]; rfl
    rw [Set.indicator_of_notMem b₀,Set.indicator_of_notMem b₀,norm_zero,Complex.ofReal_zero]
  rw [Laws.trace,← integral_complex_ofReal]
  change (∫ V, (Noise.region M s).indicator
    (W.cut.applyK t (fun U => (‖I.a U‖ : ℂ))) V ∂prior M) = _
  rw [integral_indicator (borel M s),incoming_eq,W.cast t (fun U => ‖I.a U‖)]

#print axioms positive_cap

end YMCS.Level.PureGuard
