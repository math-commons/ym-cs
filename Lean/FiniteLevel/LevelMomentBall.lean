import LevelMomentSeries
/-!
# A common analytic neighborhood for all four test fields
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
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}

def halfSpin (p : Fin 4) : Frames M := fun _ => palette p
def turnPoint (V : Field M) (p : Fin 4) := Vacuum.coord (rotate (halfSpin p) V)

def BallReady (β h : ℝ) := 0 < β ∧ 4/√β ≤ h ∧ ∀ {M : Shape} {V : Field M},
    (∀ e, defect (V e) ≤ β⁻¹) →
    ∀ p, ‖turnPoint V p‖ ≤ 4/√β ∧ lift (turnPoint V p) = rotate (halfSpin p) V

theorem eventual_ball (hh : 0 < h) : ∀ᶠ β : ℝ in atTop, BallReady β h := by
  obtain ⟨q₀,hq,f₀⟩ := from_link hh
  filter_upwards [Combined.inner_scales q₀ h hq hh] with β hb
  obtain ⟨b,a₀,i,t₀⟩ := hb
  refine ⟨b,t₀,?_⟩
  intro M V near p
  have bv (e) : defect ((rotate (halfSpin p) V) e) ≤ β⁻¹ :=
    (spin_defect (palette p) (V e)).trans_le (near e)
  have h₀ := (f₀ (Combined.is_small b i bv)).2.1
  refine ⟨?_,h₀⟩
  have nn : 0 ≤ 4/√β := by positivity
  apply (pi_norm_le_iff_of_nonneg nn).mpr
  intro e
  exact (pi_norm_le_iff_of_nonneg nn).mpr fun j => Combined.coord_bound b a₀ bv (e,j)

lemma turnPoint_zero (V : Field M) (y : ℝ) (i : AngleSlot M) :
    ∑ p, divide y (turnPoint V p) i = 0 := by
  change ∑ p, y⁻¹ * Angular.get (spinUp (palette p) (V i.1)) i.2 = 0
  rw [← mul_sum,palette_get,mul_zero]

#print axioms eventual_ball
#print axioms turnPoint_zero

end YMCS.Level.PureGuard
