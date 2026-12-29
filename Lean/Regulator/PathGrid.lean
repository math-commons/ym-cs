import PathBridge
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
variable {X Y : Mat l M} {N j : ℕ} {T : ℝ}

/-- Three insertions of discarded layers in reverse elimination order. -/
def Insertions (l : ℕ+) (h : 0 < r) (t K T : ℝ) :=
  ∀ M, ∃ G H : Field M → ℂ,
    Pass l h t K T (determinant 1) G ∧ Pass l h t K T G H ∧
    Pass l h t K T H (fun U => determinant 1 (spread l U))

def fare (l : ℕ+) (N : ℕ) := 3 * N * fee l

theorem positive_grid (a : Mesh K T N) (n : 0 ≤ T) (b : Insertions l h t K T) :
    Grid l h t 1 (fare l N) := by
  intro M
  obtain ⟨G,H,p,q,r⟩ := b M
  have f := Along.join h (Along.join h (bridge h n a p) (bridge h n a q)) (bridge h n a r)
  rw [show fare l N = (N:ℝ)*fee l + N*fee l + N*fee l by unfold fare; ring]
  exact f

theorem grid (k : ℤ) (a : Mesh K T N) (n : 0 ≤ T) (b : Insertions l h t K T) :
    Grid l h t k (k.natAbs * fare l N) :=
  signed_grid h k (positive_grid h a n b)

theorem fare_nonneg (l : ℕ+) (N : ℕ) (k : ℤ) :
    0 ≤ (k.natAbs:ℝ) * fare l N := by
  unfold fare fee
  positivity
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
