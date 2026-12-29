import HaarSharp
/-!
# Separating the unavoidable volume cost and the remaining phase loss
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
open Extract
namespace HaarCost
variable {x : Record} {D θ c b E κ u : ℝ} {R : Shape3} {γ : Grid D θ k l.val}

def PhasePrice (s F : ℝ) (k : ℕ) (x : Record) :=
  capMass s x * exp (-slackLog F k) ≤ ‖capTrace s x‖

def SignedPrice (s E : ℝ) (k : ℕ) (x : Record) :=
  vacuumSize x * exp (-slackLog E k) ≤ ‖capTrace s x‖

def centralCost (D θ : ℝ) := 24 * (D/θ)^3

lemma compose (a b : ℝ) (k : ℕ) :
    exp (-slackLog (a+b) k) = exp (-slackLog a k) * exp (-slackLog b k) := by
  rw [← Real.exp_add]
  congr 1
  unfold slackLog
  ring

theorem charge {F : ℝ}
    (floor : vacuumSize x * exp (-slackLog (centralCost D θ + ε) k) ≤ capMass s x)
    (phase : PhasePrice s F k x) : SignedPrice s (centralCost D θ + ε + F) k x := by
  rw [SignedPrice,compose,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right floor (exp_pos _).le).trans phase

theorem Estimate.sufficient {F : ℝ} (e : Estimate D θ s ε k big x)
    (phase : PhasePrice s F k x) : SignedPrice s (centralCost D θ + ε + F) k x := by
  have w := e.2.1
  rw [central] at w
  exact charge w phase

theorem Estimate.required (e : Estimate D θ s ε k big x) (signed : SignedPrice s E k x) :
    PhasePrice s (E - (centralCost D θ - ε)) k x := by
  have w := e.2.2
  rw [central,← centralCost] at w
  refine le_trans (mul_le_mul_of_nonneg_right w (exp_pos _).le) ?_
  rw [mul_assoc,← compose,add_sub_cancel]
  exact signed

theorem Estimate.threshold (e : Estimate D θ s ε k big x) (signed : SignedPrice s E k x)
    (hk : 1 < k) : centralCost D θ - ε ≤ E := by
  have v := e.2.2
  rw [central,← centralCost] at v
  have z := le_of_mul_le_mul_left ((show vacuumSize x * exp (-slackLog E k) ≤ ‖capTrace s x‖
    from signed).trans ((cap_bound s x).trans v)) e.1
  exact le_of_mul_le_mul_right (neg_le_neg_iff.mp (exp_le_exp.mp z))
    (pow_pos (Real.log_pos (by exact_mod_cast hk : (1:ℝ) < k)) _)

#print axioms charge
#print axioms Estimate.sufficient
#print axioms Estimate.required
#print axioms Estimate.threshold

end HaarCost

end YMCS.Level.PureGuard
