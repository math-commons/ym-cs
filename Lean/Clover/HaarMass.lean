import SerialCriterion
import TerminalFloor
/-!
# Normalized Haar volume on the actual capped law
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

theorem cap_integral (s : ℝ) (x : Record) :
    capMass s x = ∫ U, cappedWeight s x.law U ∂prior x.shape := by
  rw [capMass,capLaw,Laws.mass]
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  by_cases e : U ∈ Noise.region x.shape s
  · simp [Noise.restrict,cappedWeight,e]
  simp [Noise.restrict,cappedWeight,e]

theorem floor_only (p₀ : Forest.Prices c b) (wide : Forest.Wide M)
    (hb : 1 ≤ β) (inv : Slice.Admitted I.a) (hs : 0 < s)
    (inside : ∀ V : Field M, (∀ e, defect (V e) ≤ β⁻¹) →
      cappedWeight s I 1 * exp (-(u * Forest.count M)) ≤ cappedWeight s I V) :
    ‖I.a 1‖ * exp (floorLog M u 0 b (√β)) ≤ capMass s ⟨M,β,I⟩ := by
  have eq : cappedWeight s I 1 = ‖I.a 1‖ :=
    Set.indicator_of_mem (vacuum_in M hs.le) _
  rw [cap_integral,← eq]
  have q : exp (-b - 3 * log (√β)) ≤ ∫ z, Forest.ball (((√β)⁻¹)^2) z ∂haar := by
    rw [ball_test]
    exact p₀.lower _ (one_le_sqrt.mpr hb)
  let n := 2 * Fintype.card (Site M) + 1
  have small (V : Field M) (j : 0 < allLinks (Forest.ball (((√β)⁻¹)^2)) V) :=
    inside V (by simpa only [inv_pow,sq_sqrt (zero_le_one.trans hb)] using in_ball V j)
  refine le_trans ?_ (tree_lower wide (weight_ball _) ((exp_pos _).trans_le q)
    (Joint.cap_int I s) (Joint.cap_nn I s) (Joint.cap_frames inv s) small)
  rw [floorLog,mul_zero,add_zero,neg_mul,exp_add,← mul_assoc,
    show 2*Forest.count M + 1 = (n:ℝ) by unfold n Forest.count; push_cast; rfl,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le q n)
    (mul_nonneg (Joint.cap_nn I s 1) (exp_pos _).le)

theorem roof_only (p₀ : Forest.Prices c b) (wide : Forest.Wide M)
    (hb : 1 ≤ β) (hs : 0 < s) (hk : 0 ≤ κ)
    (e : Forest.LinkBall (cappedWeight s I) β u (κ+2*c^2)) :
    capMass s ⟨M,β,I⟩ ≤ ‖I.a 1‖ * exp (roofLog M u b (√β)) := by
  have eq : cappedWeight s I 1 = ‖I.a 1‖ :=
    Set.indicator_of_mem (vacuum_in M hs.le) _
  rw [cap_integral,← eq]
  exact e.roof.unweighted wide p₀ (one_le_sqrt.mpr hb)
    (sq_sqrt (zero_le_one.trans hb)).symm (Joint.cap_nn I s) (Joint.cap_int I s) hk

#print axioms cap_integral
#print axioms floor_only
#print axioms roof_only

end HaarCost

end YMCS.Level.PureGuard
