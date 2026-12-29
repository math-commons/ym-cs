import LevelMomentLog
import BareEnergy
import LinkBallPrice
/-!
# Uniform lower comparison on a link ball for the actual recorded modulus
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
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}

def cappedWeight (s : ℝ) (I : Laws M) :=
  (Noise.region M s).indicator (fun V => ‖I.a V‖)

theorem RealChart.positive_tube (x : RealChart ht J ρ h β k I D)
    (inside : V ∈ tube M h) : 0 < ‖I.a V‖ := by
  obtain ⟨G,c,_,point₀⟩ := x
  obtain ⟨g,v,b,e⟩ := inside
  rw [(point₀ V g v b e).1]
  exact exp_pos _

theorem RealChart.floor (x : RealChart ht J ρ h β k I D) (pure : PureChart P h D)
    (b₀ : BallReady β h) (hy : 0 < ρ) (width : h ≤ ρ) (deep : h ≤ P.y)
    (hJ : 0 ≤ J) (level : (k:ℝ) ≤ β) (price₀ : ballPrice P ρ J ≤ b)
    (hs : 0 < s) (cap : 16 ≤ s*β) (near : ∀ e, defect (V e) ≤ β⁻¹) :
    cappedWeight s I 1 * exp (-(b * Forest.count M)) ≤ cappedWeight s I V := by
  have flat : V ∈ Noise.region M s := fun a₀ i j =>
    le_of_mul_le_mul_left ((Forest.WilsonBall.face_price b₀.1 near a₀ i j).trans
      (cap.trans_eq (mul_comm _ _))) b₀.1
  obtain ⟨nv,e⟩ := b₀.2.2 near 0
  have v := x.positive_tube (V:=V) ⟨halfSpin 0,_,nv.trans b₀.2.1,e⟩
  have hh := (norm_nonneg _).trans (nv.trans b₀.2.1)
  have w := x.positive_tube (V:=1) ⟨1,0,by simpa using hh,by rw [lift_zero,neutral]⟩
  rw [cappedWeight,Set.indicator_of_mem flat,Set.indicator_of_mem (vacuum_in M hs.le)]
  have y₀ := x.log_ball pure b₀ hy width deep hJ level near
  rw [← Real.log_le_log_iff (mul_pos w (exp_pos _)) v,Real.log_mul w.ne' (exp_pos _).ne',
    Real.log_exp]
  linarith only [(abs_le.mp y₀).1,
    mul_le_mul_of_nonneg_right price₀ (Forest.count_pos M).le]

#print axioms RealChart.positive_tube
#print axioms RealChart.floor

end YMCS.Level.PureGuard
