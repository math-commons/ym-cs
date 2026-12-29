import GramFirst
import MixedPhysical
/-!
# The gauge overlap bound on the larger radius and the physical identity on the tube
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

namespace FirstChart
variable {ρ t J b : ℝ} {k : ℕ} {G : Dens M} {I X : Laws M}
  {A : Field M → ℝ} {ht : 0 < t}

lemma box (hy : 0 < ρ) {u : Space M} (hu : ‖u‖ ≤ ρ) : Propagation.Box (divide ρ u) :=
  fun i => scaled_bound hy (by simpa using hu : ‖u‖ ≤ 1*ρ) i

lemma overlap (hy : 0 < ρ) (e : LocalVariation ρ J G) (x : Site M) :
    Tent.Agrees (G x) ρ J := by
  intro v u g hv hu h
  have a := e _ _ (box hy hv) (box hy hu) g
  rw [atField,atField,← map_smul,← map_smul,divide_read hy,divide_read hy] at a
  exact a h x

theorem joint_rows {out : Continuation.Ledger} (off : JointLog (out.times k) b A I)
    (hb : 0 < β) (hy : 0 < ρ) (sub : h ≤ ρ)
    (rate : t ≤ out.r) (rad : ρ ≤ out.ρ) (cost : out.K ≤ J) (fr : b ≤ J)
    (e : ∀ u : Space M, ‖u‖ ≤ h → X.a (lift u) = I.a (lift u)) :
    Tent.LocalCorrection ht J ρ h β k X A ∧ SignedInput.Rows X ht J ρ h k := by
  let w : Continuation.Ledger := ⟨ρ,hy,t,ht,J,out.nn.trans cost⟩
  have fits : FitsIn (w.times k) (out.times k) :=
    ⟨rad,rate,mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _)⟩
  obtain ⟨c,G,p,ag,val⟩ := off.real.restrict fits fr
  refine ⟨⟨G,c,p,overlap hy ag,fun u hu => ?_⟩,
    (rows (ht := ht) off.signed hb hy sub rate rad cost e).2⟩
  have eq := val _ (box hy (hu.trans sub))
  change ‖I.a (lift (atField ρ (divide ρ u)))‖ =
    exp (c + (chartSum ρ G u).re - A (lift (atField ρ (divide ρ u)))) at eq
  rw [atField,← map_smul,divide_read hy] at eq
  rw [e u hu,normalizedAction,mul_div_cancel₀ _ hb.ne']
  exact eq

#print axioms overlap
#print axioms joint_rows
end FirstChart

end YMCS.Level.PureGuard
