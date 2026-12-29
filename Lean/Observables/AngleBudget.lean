import AngleProduct

/-!
# Linear angle rows and the common fine-lattice weight
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Chart
open Torus Torus.Cells Finset Filter Topology
open scoped Classical ContDiff
open Torus.Vacuum Torus.Vacuum.Slice Torus.Vacuum.Germ
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData Assembly.Moving
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open Marked.XJ.Match.Compatible
open AbsoluteComposition AbsoluteSeries RowSubstitution SeriesGradient Degrees
open Stokes First
variable {M : Shape} {l : ℕ+} {τ β r a b c Z μ δ t : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F} {P : Potential l M} {S : EdgeRows l M}
open ScoreRows Torus.Vacuum.Slice.Continuation MeanSeries Evaluation

def weight (hr : 0 ≤ r) (x : Site (fine l M)) :=
  w (rawMark l M) hr {scaledSite l x}

lemma linear_cost (hr : 0 ≤ r) (h : r ≤ μ) (x : Site (fine l M)) (v : Row M) :
    cost (weight hr x) (asSeries M v) ≤ mass l μ x v := by
  rw [asSeries,mass]
  refine (sumCost _ _ _).trans (sum_le_sum fun i _ => ?_)
  rw [scaleCost,variableRow,atomCost]
  simp [weight,w,Finsupp.support_single,Metric.diam_pair]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h dist_nonneg)) (abs_nonneg _)

lemma linear_read (v u : Row M) (hu : Propagation.Box u) :
    evaluateReal (asSeries M v) u = (pairing v u:ℂ) := by
  rw [eval_eq _ _ hu,MatrixData.pairing,Complex.ofReal_sum]
  change evaluate _ (∑ j, v j • variableRow j) = _
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,Complex.real_smul,Complex.ofReal_mul]
  change _ * evaluate _ (letter j 1) = _
  rw [letter_eval,mul_one]

lemma turn_apply (hr : 0 ≤ r) (ha : 0 < a) (w₀ : TurnDisk a)
    (x : Site (fine l M)) (J : Index → OutputSeries M)
    (b : ∀ j, cost (weight hr x) (J j) ≤ a) (i : Axis) :
    ∃ T, cost (weight hr x) T ≤ 1 ∧
      ∀ u, Propagation.Box u → ∀ v : Triple, (∀ j, evaluateReal (J j) u = (v j:ℂ)) →
        evaluateReal T u = (turn v i : ℂ) := by
  obtain ⟨A,e,f⟩ := w₀ i
  have d := unit_cost hr ha (rawMark l M) (scaledSite l x) J b
  refine ⟨subst A (a⁻¹ • J),?_,?_⟩
  · exact (controls (rawMark l M) hr {scaledSite l x} (fun _ => scaledSite l x)
      A (a⁻¹ • J) (by simp) d).2.trans (by simpa using e)
  intro u hu v g
  obtain ⟨z,p⟩ := unit_read hr ha (rawMark l M) (scaledSite l x) J b hu v g
  rw [apply_rows (fun j => (boundNorm _ _).trans (d j)) hu z p,eval_eq _ _ z,
    f _ z,smul_inv_smul₀ ha.ne']
  rfl

#print axioms linear_cost
#print axioms linear_read
#print axioms turn_apply

end YMCS.Descent.Chart
