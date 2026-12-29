import MixedFirst
import LevelIncomeOrigin
import LevelTubeGauge
/-!
# Read a common series for the real correction and the signed phase after trimming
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
open Orbit
variable {ρ t J : ℝ} {k : ℕ} {G : Dens M} {I X : Laws M}
  {A : Field M → ℝ} {c : ℂ} {ht : 0 < t}

lemma trim_eq (Y : Laws (fine l M)) (W : Comparison.Window l M) (hp : 0 ≤ β)
    {u : Space M} (hu : ‖u‖ ≤ h) :
    (Y.out (trimTube W h).cut hp).a (lift u) = (Y.out W.cut hp).a (lift u) := by
  have mem : lift u ∈ tube M h := ⟨1,u,hu,(neutral _).symm⟩
  change (trimTube W h).cut.applyK β Y.a (lift u) = W.cut.applyK β Y.a (lift u)
  unfold Cut.applyK
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  simp only [Cut.K,Comparison.Window.cut,trimTube,Set.indicator,Set.mem_inter_iff,
    Set.mem_preimage,mem,and_true]

theorem split (hy : 0 < ρ) (sub : h ≤ ρ) (hb : 0 < β)
    (rep : income A I.a ρ c G) (e : ∀ u : Space M, ‖u‖ ≤ h → X.a (lift u) = I.a (lift u)) :
    PhaseRows X G ρ h ∧ ∀ u : Space M, ‖u‖ ≤ h →
      ‖X.a (lift u)‖ = exp (Real.log ‖c‖ + (chartSum ρ G u).re - β * normalizedAction β A (lift u)) := by
  constructor
  · obtain ⟨z,hz,p⟩ := SignedInput.read hy sub rep
    refine ⟨z,hz,fun u hu => ?_⟩
    rw [e u hu]
    exact p u hu
  intro u hu
  have box : Propagation.Box (divide ρ u) :=
    fun i => scaled_bound hy (by simpa using hu.trans sub : ‖u‖ ≤ 1*ρ) i
  have eq := rep.2 _ box
  rw [atField,← map_smul,divide_read hy] at eq
  rw [e u hu,eq,norm_mul,Complex.norm_exp,Complex.add_re,Complex.neg_re,
    Complex.ofReal_re,normalizedAction,mul_div_cancel₀ _ hb.ne',sub_eq_add_neg,add_assoc,
    exp_add (Real.log ‖c‖),exp_log (norm_pos_iff.mpr rep.1)]
  rw [add_comm (-A (lift u))]
  rfl

theorem rows {out : Continuation.Ledger} (off : HasLog (out.times k) A I)
    (hb : 0 < β) (hy : 0 < ρ) (sub : h ≤ ρ)
    (rate : t ≤ out.r) (rad : ρ ≤ out.ρ) (cost : out.K ≤ J)
    (e : ∀ u : Space M, ‖u‖ ≤ h → X.a (lift u) = I.a (lift u)) :
    Correction ht J ρ h β k X A ∧ SignedInput.Rows X ht J ρ h k := by
  let w : Continuation.Ledger := ⟨ρ,hy,t,ht,J,out.nn.trans cost⟩
  have fits : FitsIn (w.times k) (out.times k) :=
    ⟨rad,rate,mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _)⟩
  obtain ⟨c,G,p,rep⟩ := off.restrict fits .signed
  obtain ⟨a,b⟩ := split hy sub hb rep e
  exact ⟨⟨G,_,p,b⟩,⟨G,p,a⟩⟩

#print axioms trim_eq
#print axioms split
#print axioms rows
end FirstChart

end YMCS.Level.PureGuard
