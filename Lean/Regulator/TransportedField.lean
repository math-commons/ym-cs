import AngularGate
import ProductInside
import RawFrameChange
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}
variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
    {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
    {Λ : ℝ}


def readCenter (Y : Displacement l M) (t : ℝ) (u : AngleSlot M → ℝ) :=
  rawPoint (vector (realRead Y (enter t u)))

def readHigh (V : SeriesMat l M) (t z : ℝ) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) :=
  vector fun i => z * ∑ j, (evaluateReal (V i j) (enter t u)).re * x j

def pushedField (Y : Displacement l M) (V : SeriesMat l M) (t z : ℝ)
    (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) : Field (fine l M) :=
  displace l M (readCenter Y t u) (readHigh V t z u x).ofLp

def representative (L : JointLift l M) (t : ℝ)
    (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) : Field (fine l M) :=
  expPoint t (realRead L (Sum.elim x u))

theorem transport_at (gate : Gate t) (a : ContDiffAt ℝ ω f p)
    (b : ContDiffAt ℝ ω g p) (h : ‖f p‖ < 1) :
    FieldAt (fun y => pushedField Y V t z (f y) (g y)) p := by
  have c := (gate.inside h.le).trans_lt h
  have w := (gate.regular h).comp p a
  apply field_displaced
  · have k := vector_at ((realRead_at Y c).comp p w)
    exact fun e i j => (raw_regular _ e i j).comp p k
  apply vector_at
  apply contDiffAt_pi.mpr
  intro i
  refine contDiffAt_const.mul (ContDiffAt.sum fun j _ => ?_)
  exact (Germ.real ((analytic_eval (V i j) c).comp p w)).mul (contDiffAt_pi.mp b j)

theorem representative_at (a : ContDiffAt ℝ ω f p) (b : ContDiffAt ℝ ω g p)
    (h : ‖f p‖ < 1) (k : ‖g p‖ < 1) :
    FieldAt (fun y => representative L t (f y) (g y)) p := by
  have c := (joint_norm _ _).trans_lt (max_lt h k)
  have w := (realRead_at L c).comp p (joint_at a b)
  exact Colour.angle_field (chart_at (t := t/2) w)

end
end YMCS.Torus.Vacuum.Slice.Continuation
