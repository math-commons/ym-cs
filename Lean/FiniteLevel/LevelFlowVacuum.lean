import LevelFlowRay
import PeakSymbolUnit
/-!
# Uniform coercivity of the actual Schur operator on exact fields independently of nonlinear control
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
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Peak.Lattice
variable {o x : Site M} {i j : Axis} {e : Site M × Axis}
  {L B C₀ t₀ h₀ m d : ℝ} {S : Set (Field M)}
open YMCS.Peak.Shift
variable {L₀ Q : ℝ}

open YMCS.AnalyticHistory

theorem Coercive.schur (f : Coercive P t c) (ht : 0 < t)
    (old : P.Has n M β C A G) (v : Space M) :
    let F := rawCurl 1 (colors v)
    c * pairing 1 F F ≤ YMCS.Peak.Lattice.form (plaquetteMap C) 1 F F := by
  have j := lift_jet (x:=fun s : ℝ => s • v) (zero_smul _ v) (ray_linear v)
  have a := bare_expands zero_lt_one M _ _ j
  rw [angular_identity] at a
  have b₀ : Tendsto (fun s : ℝ => s • v) (𝓝[≠] 0) (𝓝 0) :=
    (show Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) by
      simpa using (ray_linear v).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul a) (Plan.hessian old v)
  filter_upwards [b₀.eventually (Metric.ball_mem_nhds _ ht)] with s hz
  have p₀ : ‖s • v‖ < t := by simpa [Metric.mem_ball] using hz
  have z := (f old).2 _ ⟨1,_,p₀.le,(neutral _).symm⟩
  rw [one_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [z]) (sq_nonneg _)

theorem Coercive.positive (f : Coercive P t c) (ht : 0 < t)
    (old : P.Has n M β C A G) : PositiveExact (plaquetteMap C) 1 c := by
  intro F e
  obtain ⟨E,rfl⟩ := e.potential
  let v : Space M := fun e => (E e.2 e.1).ofLp
  have x : colors v = E := rfl
  have a := f.schur ht old v
  dsimp only at a
  rw [x,YMCS.Peak.Lattice.form,pairing_comm 1 (plaquetteMap C _)] at a
  simpa only [YMCS.Peak.Lattice.pairing,pair_norm_sq] using a

#print axioms Coercive.schur
#print axioms Coercive.positive

end YMCS.Level.PureGuard
