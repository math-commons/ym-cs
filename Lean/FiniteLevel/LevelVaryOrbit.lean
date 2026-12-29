import LevelVaryAngles
/-!
# A common normalized action on the angular tube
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
variable {L : Finset (Site M × Axis)}
variable {u v : Space M} {δ q : ℝ} {F : Field M → ℝ} {G : Dens M}
  {P : Plan l 1} {n m : ℕ}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}

/-- The extension off the tube is immaterial. -/
def orbitValue (q β : ℝ) (F : Field M → ℝ) (U : Field M) :=
  if e : ∃ g : Frames M, Small q (rotate g U)
    then normalizedAction β F (rotate e.choose U) else 0

lemma read_orbit (hF : Slice.Matches F q) (e : Small q (rotate g U)) :
    orbitValue q β F U = normalizedAction β F (rotate g U) := by
  have k : ∃ f, Small q (rotate f U) := ⟨g,e⟩
  rw [orbitValue,dif_pos k]
  have j : rotate (k.choose*g⁻¹) (rotate g U) = rotate k.choose U := by
    rw [rotate_both,inv_mul_cancel_right]
  have y₀ := hF (rotate g U) (k.choose*g⁻¹) e (by rw [j]; exact k.choose_spec)
  rw [j] at y₀
  rw [normalizedAction,normalizedAction,y₀]

def actionAt (P : Plan l 1) (n : ℕ) (β : ℝ) (A : Field M → ℝ) (G : Dens M) :=
  orbitValue P.q β (candidate n P.t β A G)

theorem action_series (f : Interior P a h) (deep : h ≤ P.y/2)
    (old : P.Has n M β C A G) :
    ∃ H : Dens M, pays P.core.rate.le P.L H ∧
      ∀ (U : Field M) (g : Frames M) (u : Space M), ‖u‖ ≤ h → lift u = rotate g U →
        chartSum P.y H u = (actionAt P n β A G U : ℂ) := by
  obtain ⟨H,c,b⟩ := paid_chart P.core.rate P.core.width (P.core.disk old).disk
  refine ⟨H,c,fun U g u s e => ?_⟩
  have k : Small P.q (rotate g U) := by
    rw [← e]; exact small_mono (f.core s) (half_le_self P.core.pos.le)
  rw [b u (s.trans deep),e,actionAt,read_orbit (fixed_pairs P.core old) k]

#print axioms read_orbit
#print axioms action_series

end YMCS.Level.PureGuard
