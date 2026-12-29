import LevelRadialDensity
/-!
# Read the three radial scales from the same paid density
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
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Higher
open YMCS.Peak.Lattice
variable {U V W Y : Field M} {C : Schur.Cov M} {A : Field M → ℝ} {G H : Dens M}
  {P : Plan l 1} {n : ℕ} {D : Field M → ℝ} {u v : Space M} {d : ℝ}
open YMCS.AnalyticHistory
open Slice.Continuation.Combined.Axial
def scaled (y : ℝ) (u : Space M) : Config M := fun i => divide y u i

def deltaAt (D : Field M → ℝ) (u v : Space M) (t : ℝ) :=
  D (lift (t • u)) - D (lift (t • v))

lemma divide_scale (y t : ℝ) (u : Space M) : divide y (t • u) = t • divide y u := by
  funext i
  change y⁻¹ * (t * u i.1 i.2) = t * (y⁻¹ * u i.1 i.2)
  ring

lemma radius_scale (hu : ‖u‖ ≤ h) (ht : 0 ≤ t) (sm : t ≤ 1) : ‖t • u‖ ≤ h := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  exact (mul_le_of_le_one_left (norm_nonneg _) sm).trans hu

lemma Reads.increment (z : Reads D H y h) (hu : ‖u‖ ≤ h) (hv : ‖v‖ ≤ h)
    (ht : 0 ≤ t) (sm : t ≤ 1) :
    totalDiff H (scaled y u) (scaled y v) t = (deltaAt D u v t:ℂ) := by
  unfold scaled
  rw [total_real,← divide_scale,← divide_scale,deltaAt,Complex.ofReal_sub,
    ← z _ (radius_scale hu ht sm),← z _ (radius_scale hv ht sm)]
  rfl

theorem Reads.combined (z : Reads D H y h) (hu : ‖u‖ ≤ h) (hv : ‖v‖ ≤ h)
    (ht : 0 < t) (sm : t ≤ 1) :
    comb t (totalDiff H (scaled y u) (scaled y v)) = comb t (fun s => deltaAt D u v s) := by
  rw [comb,comb,z.increment hu hv zero_le_one le_rfl,z.increment hu hv ht.le sm,
    z.increment hu hv (half_pos ht).le ((half_le_self ht.le).trans sm)]

#print axioms Reads.combined

end Higher

end YMCS.Level.PureGuard
