import LevelFlowMetric
import PeakSymbolEnergy
/-!
# The matched quadratic form is the actual stationary angular second differential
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

lemma Plan.orbit_germ (old : P.Has n M β C A G) :
    actionAt P n β A G =ᶠ[𝓝 1] fun V => A V / β := by
  filter_upwards [near_small (M:=M) P.core.pos,(P.core.disk old).germ] with U hu e
  have k : Small P.q (rotate 1 U) := by rwa [neutral]
  rw [actionAt,read_orbit (fixed_pairs P.core old) k,neutral,normalizedAction,e]

theorem Plan.hessian (old : P.Has n M β C A G) (v : Space M) :
    Tendsto (fun t : ℝ => 2*actionAt P n β A G (lift (t • v)) / t^2)
      (𝓝[≠] 0) (𝓝 (YMCS.Peak.Lattice.form (plaquetteMap C) 1
        (rawCurl 1 (colors v)) (rawCurl 1 (colors v)))) := by
  have f := lift_jet (x:=fun t : ℝ => t • v) (zero_smul _ v) (ray_linear v)
  obtain ⟨h,_,_,q⟩ := tower_properties (data (Route.ends P.hr P.hw old).1).2.1
  obtain ⟨hb,hc,_⟩ := Schur.history h
  have b₀ := (q _ _ f).div_const β
  rw [angular_form hc hb,mul_div_cancel_left₀ _ hb.ne'] at b₀
  refine b₀.congr' ?_
  filter_upwards [((identity_limit f).mono_left nhdsWithin_le_nhds).eventually
    (Plan.orbit_germ old)] with t e
  rw [e]
  ring

#print axioms Plan.orbit_germ
#print axioms Plan.hessian

end YMCS.Level.PureGuard
