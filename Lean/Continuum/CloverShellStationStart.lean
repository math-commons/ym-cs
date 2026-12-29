import CloverShellInteriorPartition
import GaugeRate
/-! Quantitative terminal frame for the shrinking physical domain on every rectangular grid. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)
variable {U : Field (fine l M)} {V : Field M} {δ ε : ℝ}
open YMCS.Torus.GaugeCover

def frameCost (K B : ℝ) (n : ℕ) := K*(√(√(2*radius B)) + 1/(n:ℝ))

theorem core_gauge :
    ∃ K : ℝ, 0 < K ∧ ∀ M : Shape, ∀ n : ℕ, 0 < n → Tall n M →
      ∀ B : ℝ, 0 < B → ∀ V : Field M, flat (radius B) V →
        ∃ g, Small (frameCost K B n) (rotate g V) := by
  obtain ⟨K,p,w⟩ := GaugeCover.gauge_rate
  refine ⟨K,p,fun M n j t B b V f => w M n j t _ (sqrt_nonneg _) V ?_⟩
  intro x i j
  apply (le_sqrt (norm_nonneg _) (mul_nonneg zero_le_two (radius_nn b))).mpr
  change ‖(face V x i j).val-1‖^2 ≤ _
  rw [wilson_norm]
  exact mul_le_mul_of_nonneg_left (f _ _ _) zero_le_two

end
end YMCS.Torus.Vacuum.Forest
