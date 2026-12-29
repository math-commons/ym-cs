import LevelMomentHalf
/-!
# A quadratic bound for the real part of a paid log after rotation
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

lemma centered_series {X : Type} (T : Series X)
    {z : Fin 4 → X → ℂ} (hε : 0 ≤ ε) (small : ε ≤ 1) (hz : ∀ p i, ‖z p i‖ ≤ ε)
    (e : ∀ i, ∑ p, z p i = 0) :
    ‖∑ p, (Hol.eval T (z p) - Hol.eval T 0)‖ ≤ (4 * ε^2) * ‖T‖ := by
  have s : HasSum (fun m => ∑ p, (Hol.mon T m (z p) - Hol.mon T m 0))
      (∑ p, (Hol.eval T (z p) - Hol.eval T 0)) :=
    hasSum_sum fun p _ => ((Hol.series T fun i => (hz p i).trans small).hasSum.sub
      (Hol.series T (z:=0) (by simp)).hasSum)
  rw [← s.tsum_eq]
  exact (tsum_of_norm_bounded ((absolute T).1.hasSum.mul_left _)
    (fun m => centered_mon m T hε small hz e)).trans
    (mul_le_mul_of_nonneg_left (absolute T).2 (by positivity))

theorem centered_total {hr : 0 < r} (g₀ : pays hr.le K G)
    {z : Fin 4 → AngleSlot M → ℝ} (hε : 0 ≤ ε) (small : ε ≤ 1)
    (hz : ∀ p i, |z p i| ≤ ε) (e : ∀ i, ∑ p, z p i = 0) :
    |∑ p, ((SeriesGradient.total G (z p)).re - (SeriesGradient.total G 0).re)| ≤
      4 * ε^2 * K * Forest.count M := by
  simp only [← Complex.sub_re,← Complex.re_sum]
  apply le_trans (Complex.abs_re_le_norm _)
  unfold SeriesGradient.total
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x : Site M, 4 * ε^2 * K := by
      refine sum_le_sum fun x _ => ?_
      exact (centered_series (G x) (z:=fun p i => z p i) hε small
        (by simpa using hz) (by simp [← Complex.ofReal_sum,e])).trans
          (mul_le_mul_of_nonneg_left ((boundNorm _ _).trans (g₀ x)) (by positivity))
    _ = _ := by simp [Forest.count,mul_comm]

#print axioms centered_series
#print axioms centered_total

end YMCS.Level.PureGuard
