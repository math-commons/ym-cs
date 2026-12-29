import PathAllocation
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)

/-- A logarithmic change of determinant, allocated at coarse sites. -/
def Shift (h : 0 < r) (t C : ℝ) (A B : Mat l M) :=
  ∃ X, Eligible h t C X ∧ ∀ v : InputValue M,
    (ev v A).det * Complex.exp (AnalyticHistory.total X v) = (ev v B).det

variable {A B F : Mat l M} {D : Domain M}

theorem stay (A : Mat l M) : Shift h t 0 A A := by
  exact ⟨0,(null_family h M).1,fun v => by simp [AnalyticHistory.total]⟩

theorem Shift.append (a : Shift h t K A B) (b : Shift h t C B F) :
    Shift h t (K+C) A F := by
  obtain ⟨X,u,f⟩ := a
  obtain ⟨Y,w,g⟩ := b
  refine ⟨X+Y,ratio_add h u w,fun v => ?_⟩
  have e : AnalyticHistory.total (X+Y) v =
      AnalyticHistory.total X v + AnalyticHistory.total Y v := by
    simp only [AnalyticHistory.total, Pi.add_apply,map_add,sum_add_distrib]
  rw [e,Complex.exp_add,← mul_assoc,f,g]

def fee (l : ℕ+) := (l.val:ℝ)^3 * 2

theorem step (a : price h A K) (fa : frames D t A) (fb : frames D t B)
    (f : Rows (geo l M h) (A-B) d) (p : 0 ≤ d) (sm : K*d ≤ 1/4) :
    Shift h t (fee l) A B := by
  obtain ⟨V,x,y,g⟩ := a
  have z : Rows (geo l M h) (changeBy A B V) (1/4) :=
    KernelRows.mono (KernelRows.product g f p) sm
  exact ⟨newLog A B V,⟨step_price h z,D,invariant h x y fa fb z⟩,
    determinant_step h y z⟩
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
