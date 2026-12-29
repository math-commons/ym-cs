import LoopMarkedMatrixSelect
/-!
# Zero-angle covariance for the finite color generators already gives the exact lifted row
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
lemma upgrade {ι : Type} [Fintype ι] (P : Map ι) (e : Equivariant (rows P)) :
    natural P := by
  have h (X : ι → T) : P X = ∑ i, scalar (rows P) i • X i := by
    conv_lhs => rw [Ball.split X,map_sum,Fintype.sum_prod_type]
    refine sum_congr rfl (fun i _ => ?_)
    conv_rhs => rw [decompose (X i),smul_sum]
    refine sum_congr rfl (fun a _ => ?_)
    rw [map_smul,← row_value P,e.diagonal]
    simp only [e.identity,if_true]
    exact smul_comm (X i a) (scalar (rows P) i) (unit a)
  intro g X
  rw [h,h,map_sum]
  exact sum_congr rfl (fun i _ => (map_smul _ _ _).symm)

variable {U : Modes l M → SU} {V : Modes l M →ₗ[ℝ] Block} {r : ℝ}
    (hr : 0 < r) (h : LinearReading U V)
    (cov : Covariant r (fun X => (U X).val))

include hr h cov

theorem finite_turns (g : SU) (a : (∃ b, g = halfturn b) ∨ g = wheel)
    (X : Modes l M) : V (act g X) = g.val * V X * (g⁻¹).val := by
  ext i j
  apply ((h (act g X)).2 i j).unique
  refine ((turn_jet (h X) g).2 i j).congr_of_eventuallyEq ?_
  have c : Continuous (fun z : ℝ => z • X) := by fun_prop
  have d := c.tendsto 0
  rw [zero_smul] at d
  filter_upwards [d.eventually (Metric.closedBall_mem_nhds 0 hr)] with z hz
  have y : z • X ∈ Gibbs.box (Free l M) r := by
    rw [box_balls]
    exact fun i => (norm_le_pi_norm _ i).trans (by simpa using hz)
  have f : act g (z • X) = z • act g X := by
    funext k
    simp [act]
  have u := cov g a _ y
  rw [f] at u
  exact congrArg (fun m : Block => m i j) u

theorem by_colors (u : 0 < ε) : HasRow ε U (ε⁻¹ • unpackRow h) := by
  refine ⟨upgrade _ ?_,?_⟩
  · intro g a i j
    rw [row_value,row_value,LinearMap.smul_apply,LinearMap.smul_apply,map_smul]
    apply congrArg (ε⁻¹ • ·)
    apply Colour.faithful
    change Colour.lie (Colour.unpack (V (act g _))) =
      Colour.lie (Colour.turn g (Colour.unpack (V _)))
    rw [Colour.represent,unpacks h,unpacks h,finite_turns hr h cov g a]
  intro X
  rw [LinearMap.smul_apply,smul_inv_smul₀ u.ne']
  change Jet _ (Colour.lie (Colour.unpack (V X)))
  rw [unpacks h]
  exact h X

#print axioms upgrade
#print axioms finite_turns
#print axioms by_colors
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
