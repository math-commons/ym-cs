import LoopMarkedMatrixStage
import PatchInjective
/-!
# A real pullback for the prescribed color-compatible stationary angular substitution
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
variable {s₀ : Scale l m H}
  {R K : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀}
  {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open Hue

def decode {N : Shape} (t : ℝ) (Y : Field N) (i : AngleSlot N) :=
  (t/2)⁻¹ * Angular.angle (Y i.1) i.2

lemma decode_low {N : Shape} (z : SingleChart t) (ht : 0 < t)
    (u : AngleSlot N → ℝ) (h : ‖u‖ ≤ 1) : decode t (expPoint t u) = u := by
  funext i
  have v : Angular.angle (expPoint t u i.1) = atField (t/2) u i.1 := by
    apply z
    have a := half_pos ht
    apply (pi_norm_le_iff_of_nonneg a.le).mpr
    intro j
    change ‖t/2 * u (i.1,j)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg a.le]
    exact mul_le_of_le_one_right a.le ((norm_le_pi_norm u _).trans h)
  rw [decode,v]
  exact inv_mul_cancel_left₀ (half_pos ht).ne' _

lemma fixed_spin (P : Smoothing.MatrixData.Potential l M) (g : SU)
    (u : AngleSlot M → ℝ) (hu : ‖u‖ ≤ b) (hg : ‖spinRow g u‖ ≤ b)
    (w : Move s₀ s R K t b ε δ E₀ E W₀) :
    stationary E (gaugeCopy P) t (spinRow g u) =
      rotate (fun _ => g) (stationary E (gaugeCopy P) t u) := by
  rw [stationary,stationary,(spin_center w g hu hg).1]
  funext e
  simp only [rotate,gauge_spin]
  group

def stationField (E : Vacuum.Branch l M β τ A) (P : Smoothing.MatrixData.Potential l M)
    (t : ℝ) (Y : Field M) :=
  stationary E (gaugeCopy P) t (decode t Y)

variable {P₀ : Smoothing.MatrixData.Potential l M}
    (r : FixedRows s E t b ε δ ξ D (gaugeCopy P₀) L) (z : SingleChart t) (ht : 0 < t)
include src hb r z ht mv

theorem station : ∃ S : Stage M (fine l M) t b D, S.field = stationField E P₀ t := by
  have f (u : AngleSlot M → ℝ) (hu : ‖u‖ ≤ b) :
      stationField E P₀ t (expPoint t u) = stationary E (gaugeCopy P₀) t u := by
    rw [stationField,decode_low z ht u (hu.trans r.room.le)]
  refine ⟨⟨stationField E P₀ t,?_,stable_price r,r.room.le,?_,?_⟩,rfl⟩
  · rw [← exp_zero (M:=M) t,f _ (by simpa using hb.le),stationary_zero]
  · intro u hu
    obtain ⟨V⟩ := mv.returns.forms u hu
    rw [f _ hu]
    exact stationary_read src r hu V
  intro g a u hu
  have d : FitsBox g := by
    rcases a with ⟨j,rfl⟩|rfl
    · exact fits_half _
    exact fits_wheel
  have y := fits_spin g hu d
  rw [← exp_spin,f _ y,f _ hu]
  exact fixed_spin P₀ g u hu y mv

#print axioms decode_low
#print axioms fixed_spin
#print axioms station
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
