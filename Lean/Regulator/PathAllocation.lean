import PathKernel
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
variable {A B V : Mat l M} (a : V*A = 1) (b : A*V = 1)
  {D : Domain M} (fa : frames D t A) (fb : frames D t B)
  (small : Rows (geo l M h) (changeBy A B V) (1/4))

include a b in
theorem change_frame (u v : InputValue M) (g : Frames (fine l M))
    (ha : ev u A = framed g (ev v A)) (hb : ev u B = framed g (ev v B)) :
    ev u (changeBy A B V) = framed g (ev v (changeBy A B V)) := by
  have y := congrArg (framed g) (read_step b v B)
  rw [framed_mul,framed_residual,← ha,← hb] at y
  have z := congrArg (ev u V * ·) ((read_step b u B).trans y.symm)
  simp only [← mul_assoc,eval_inverse a,one_mul] at z
  exact sub_right_inj.mp z

def newLog (A B V : Mat l M) := collect l (WilsonFree.root (changeBy A B V))

include a b fa fb small in
theorem invariant :
    Invariant D (t/2) (newLog A B V) := by
  intro u v p y
  obtain ⟨hu,hv,g,U,e,f,w,z⟩ := p
  have c := change_frame a b _ _ (Slice.expand l M g)
    (fa _ _ ⟨hu,hv,g,U,e,f,w,z⟩ hu hv g U e f w z)
    (fb _ _ ⟨hu,hv,g,U,e,f,w,z⟩ hu hv g U e f w z)
  rw [← Scalar.read _ _ hu,← Scalar.read _ _ hv,newLog,collect,map_sum,map_sum]
  exact sum_congr rfl fun x _ => root_invariant x _ small (by norm_num) le_rfl
    small (by norm_num) le_rfl c

include small in
theorem step_price : AnalyticHistory.fits h (newLog A B V) ((l.val:ℝ)^3 * 2) := by
  apply collect_price h _ (by norm_num)
  intro x
  have k := (TraceSeries.sum_log small (by norm_num) le_rfl).2
  exact (per_site k x).trans (by norm_num)

include b small in
theorem determinant_step (v : InputValue M) :
    (ev v A).det * Complex.exp (AnalyticHistory.total (newLog A B V) v) = (ev v B).det := by
  rw [newLog,collect_sum,sum_root,TraceSeries.log_det v small (by norm_num) le_rfl,
    ← det_mul]
  exact congrArg Matrix.det (read_step b v B)

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
