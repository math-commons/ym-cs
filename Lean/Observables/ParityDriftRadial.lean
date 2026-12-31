import ParityPoleContinuation
/-!
# Joint scaling of the source, including the classical powers

Scaling both the classical parameter and the high argument by t
multiplies a term of effective order p by t^p. The additional low
scaling is independent of the high one.
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SeriesGradient ScoreRows ScoreRows.Propagation
open Propagation.Assembly Propagation.Assembly.Moving
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {t z : ℝ} {k : ℤ}
    {V : SeriesMat l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}
    {G G₁ G₂ G₃ : JointSource l M}
open Conversion YMCS.AnalyticHistory Angular
open YMCS.Degrees YMCS.RootCount YMCS.Vertices YMCS.Occurrence
open YMCS.Torus.ParityClover.Bare
namespace Drift
open TwoFields
variable {m H ξ : ℝ} {s : Scale l m H}
    (a : TwoFields.Anchors s (TwoFields.corners l M) ξ G)
    {u : AngleSlot M → ℝ} {x : Slot l M → ℝ} {ε : ℝ}
local notation "phaseOf" => YMCS.Torus.ParityClover.Bare.turn

abbrev Index (l : ℕ+) (M : Shape) := TwoFields.Letter l M (AngleSlot M)

def hi (i : Index l M) := powerAt (dropLow i)
def lo (i : Index l M) := deg (TwoFields.low i.val.2)
def atAngle (u : AngleSlot M → ℝ) := fun j => (u j:ℂ)

def term (G : JointSource l M) (ε : ℝ) (x : Slot l M → ℝ) (u : AngleSlot M → ℝ)
    (i : Index l M) := addend G ε (combined x (atAngle u)) i.val

lemma positive (i : Index l M) : 0 < hi i := power_pos (dropLow i)

lemma low_scale (t : ℝ) (i : Index l M) :
    term G ε x (t • u) i = (t:ℂ)^lo i * term G ε x u i := by
  unfold term addend combined atAngle lo
  rw [both_power,both_power,value_scaled u]
  ring

lemma high_scale {t : ℝ} (ht : t ≠ 0) (i : Index l M) :
    term G (t*ε) (t • x) u i = (t:ℂ)^hi i * term G ε x u i := by
  have h : deg (TwoFields.high i.val.2) = hi i + surplus i.val.1 :=
    (relations (dropLow i)).1
  unfold term addend combined
  rw [both_power,both_power,value_scaled x,h,pow_add,mul_pow,Complex.ofReal_mul,
    _root_.mul_inv_rev,Complex.ofReal_pow,Complex.ofReal_pow]
  have q : (t:ℂ)^surplus i.val.1 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht)
  field_simp

def series (G : JointSource l M) (ε : ℝ) (x : Slot l M → ℝ) (u : AngleSlot M → ℝ) :=
  ∑' i, term G ε x u i

set_option maxHeartbeats 950000 in
include a in
lemma exp_series (hu : Propagation.Box u) (hx : Propagation.Box x) :
    Complex.exp (series G ε x u) = response G ε u x := by
  rw [response_eq hu hx]
  have c : atAngle u = Conversion.coord (unitPoint u hu) := by
    funext i
    rw [Conversion.coord,unitPoint,Occurrence.point]
    rfl
  unfold series term
  rw [c]
  exact congrArg Complex.exp (exp_labels s (TwoFields.corners l M) G a
    (joint_unit hx (fun _ => (unitPoint u hu).le _)) ε).tsum_eq

#print axioms low_scale
#print axioms high_scale
#print axioms exp_series
end Drift
end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
end
