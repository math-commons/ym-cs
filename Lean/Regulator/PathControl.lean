import PathInverse
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
open scoped Matrix.Norms.L2Operator
open YMCS.SpectralRows
variable {θ s : ℝ} {F : Kernel (fine l M)}

variable {T : ℝ} {G H : Field M → ℂ}

/-- The estimates before the weighted inverse and logarithm constructions. -/
def Control (l : ℕ+) (h : 0 < r) (t d θ T : ℝ) (G H : Field M → ℂ) :=
  ∃ X Y : Mat l M, Ends t X Y G H ∧ Rows (geo l M h) Y T ∧
    ∃ D, ∀ u ∈ Set.Icc (0:ℝ) 1, frames D t (line X Y u) ∧
      ∃ F : Kernel (fine l M), Free d θ F ∧
        Rows (geo l M h) (line X Y u - embed _ F) (T*t)

def Tests (l : ℕ+) (h : 0 < r) (t d θ T : ℝ) :=
  ∀ M, ∃ G H : Field M → ℂ,
    Control l h t d θ T (determinant 1) G ∧ Control l h t d θ T G H ∧
    Control l h t d θ T H (fun U => determinant 1 (spread l U))

variable (b : Bound l d θ K h) (k : 0 < K) (p : 0 ≤ T*t) (tiny : K*(T*t) ≤ 1/4)

include b k p tiny in
lemma control_pass (z : Control l h t d θ T G H) :
    Pass l h t (2*K) T G H := by
  obtain ⟨X,Y,e,y,D,u⟩ := z
  refine ⟨X,Y,⟨y,D,fun i a => ?_⟩,e⟩
  obtain ⟨f,F,m,n⟩ := u i a
  obtain ⟨V,v,_,w⟩ := b M F m
  have j := inverse_step v w p k.le n tiny
  rw [add_sub_cancel] at j
  exact ⟨j,f⟩

include b k p tiny in
lemma control_paths (z : Tests l h t d θ T) : Insertions l h t (2*K) T := by
  intro M
  obtain ⟨G,H,x,y,z⟩ := z M
  exact ⟨G,H,control_pass h b k p tiny x,control_pass h b k p tiny y,
    control_pass h b k p tiny z⟩
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
