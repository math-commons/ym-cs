import LevelVarySum
/-!
# Power series evaluated in the physical angular variables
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

def chartSum (y : ℝ) (G : Dens M) (u : Space M) := SeriesGradient.total G (divide y u)

lemma scaled_bound (hy : 0 < y) (hu : ‖u‖ ≤ δ*y) (i : AngleSlot M) :
    |divide y u i| ≤ δ := by
  change |y⁻¹ * u i.1 i.2| ≤ _
  rw [abs_mul,abs_inv,abs_of_pos hy,inv_mul_le_iff₀ hy,mul_comm]
  exact (norm_le_pi_norm (u i.1) i.2).trans ((norm_le_pi_norm u i.1).trans hu)

theorem chart_bound (hr : 0 < r) (hK : 0 ≤ K) (hy : 0 < y) (g : pays hr.le K G)
    (he : 0 ≤ ε) (hu : ‖u‖ ≤ y/2) (hv : ‖v‖ ≤ y/2) (hd : ‖u-v‖ ≤ ε*y)
    (off : ∀ i ∉ L, u i = v i) :
    ‖chartSum y G u - chartSum y G v‖ ≤ 2 * ε * (L.card * Mixed.volume r) * K := by
  rw [show y/2 = 1/2*y by ring] at hu hv
  refine vary_total hr hK g he (scaled_bound hy hu) (scaled_bound hy hv) ?_ ?_
  · intro i
    change |y⁻¹ * u i.1 i.2 - y⁻¹ * v i.1 i.2| ≤ _
    rw [← mul_sub]
    exact scaled_bound hy hd i
  intro i hi
  change y⁻¹ * u i.1 i.2 = y⁻¹ * v i.1 i.2
  rw [off _ hi]

theorem paid_chart (hr : 0 < r) (hy : 0 < y) (a₀ : Continuation.Paid hr.le K y β F) :
    ∃ G : Dens M, pays hr.le K G ∧ ∀ u : Space M, ‖u‖ ≤ y/2 →
      chartSum y G u = (normalizedAction β F (lift u) : ℂ) := by
  obtain ⟨G,c,e⟩ := a₀
  refine ⟨G,c,fun u h => ?_⟩
  have b : Propagation.Box (divide y u) := fun i => scaled_bound hy
    (show ‖u‖ ≤ 1*y by rw [one_mul]; exact h.trans (half_le_self hy.le)) i
  unfold chartSum
  rw [e _ b,atField,← map_smul,divide_read hy]

#print axioms chart_bound
#print axioms paid_chart

end YMCS.Level.PureGuard
