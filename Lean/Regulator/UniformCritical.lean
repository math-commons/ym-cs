import CriticalBox
import BranchDisk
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

def InjectivePatch (l : ℕ+) (M : Shape) (β τ : ℝ)
    (A : Field (fine l M) → ℝ) (d : ℝ) :=
  ∀ V : Field M, Small d V → ∀ U W : Field (fine l M), Small d U → Small d W →
    Critical l M β τ A V U → Critical l M β τ A V W → U = W

/-- The larger of two stationary charts supplies a uniqueness region
before the periods and the compact selection are fixed. -/
theorem injective_radius (p : 0 < σ*b) (a : 0 < t) (k : 0 < d) :
    ∃ u : ℝ, 0 < u ∧ u ≤ d ∧ (∀ {M : Shape} {U : Field M}, Small u U → Front U) ∧
      ∀ {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
        {X : Slot l M → OutputSeries M}, ScoreRows.Chart B hr σ b t X →
          InjectivePatch l M β τ A u := by
  obtain ⟨u,m,f⟩ := front_radius
  obtain ⟨v,j,g⟩ := from_link (half_pos p)
  obtain ⟨w,i,h⟩ := from_link (mul_pos p a)
  let x := min u (min v (min w d))
  have b₁ : x ≤ u := min_le_left _ _
  obtain ⟨b₂,b₃⟩ := le_min_iff.mp (show x ≤ min v (min w d) from min_le_right _ _)
  obtain ⟨b₄,b₅⟩ := le_min_iff.mp b₃
  refine ⟨x,lt_min m (lt_min j (lt_min i k)),b₅,fun z => f (small_mono z b₁),?_⟩
  intro M β τ A B X c V q U W J L y z
  have dv := (h (small_mono q b₄)).1
  have pair {U : Field (fine l M)} (s : Small x U) (e : Critical l M β τ A V U) :=
    unique_box c p a dv (f (small_mono s b₁)) (g (small_mono s b₂)).1 e
  exact (pair J y).trans (pair L z).symm

end
end YMCS.Torus.Vacuum.Slice.Continuation
