import LoopMarkedMatrixRotation
/-!
# The tangent of an occupied leg with two connector rotations is determined by the chart data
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
namespace Model
variable (U V : Model l M ε δ) (p : 0 < ε) (h : 0 < δ/ε)

include p h in
theorem unique (g : ∀ X ∈ Gibbs.box (Free l M) (δ/ε), U.U X = V.U X) :
    U.p = V.p := by
  apply LinearMap.ext
  intro X
  apply (smul_right_injective T p.ne')
  apply Colour.faithful
  ext i j
  apply ((U.linear.jet X).2 i j).unique
  refine ((V.linear.jet X).2 i j).congr_of_eventuallyEq ?_
  have c : Continuous (fun z : ℝ => z • X) := by fun_prop
  have d := c.tendsto 0
  rw [zero_smul] at d
  filter_upwards [d.eventually (Metric.closedBall_mem_nhds 0 h)] with z hz
  have y : z • X ∈ Gibbs.box (Free l M) (δ/ε) := by
    rw [box_balls]
    exact fun i => (norm_le_pi_norm _ i).trans (by simpa using hz)
  exact congrArg (fun u : SU => u.val i j) (g _ y)

end Model

namespace Chart
variable {U V : Model l M ε δ} {C B : Chart (fine l M) t b}

lemma Fits.product (g : Fits W C U) (d : Fits W B V) :
    Fits W (C.product B) (U.mul V) := by
  intro X hx
  exact congrArg₂ (· * ·) (g X hx) (d X hx)

lemma Fits.inverse (g : Fits W C U) : Fits W C.inverse U.inv := by
  intro X hx
  exact congrArg Inv.inv (g X hx)

def linked {N : Shape} (C B D : Chart N t b) := (C.product B).product D.inverse

include src in
theorem row_linked {V₁ Q : Model l M ε δ} {D₁ : Chart (fine l M) t b}
    (g : Fits W C U) (d : Fits W B V) (e : Fits W D₁ V₁)
    (q : Fits W (linked C B D₁) Q) :
    Q.p = U.p + V.p - V₁.p := by
  rw [sub_eq_add_neg]
  exact Q.unique ((U.mul V).mul V₁.inv) (physical_disc src.source).1 (radius_positive src)
    (fun X h => (q X h).trans ((((g.product W d).product W (e.inverse W)) X h).symm))

#print axioms Model.unique
#print axioms Fits.product
#print axioms Fits.inverse
#print axioms row_linked
end Chart
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
