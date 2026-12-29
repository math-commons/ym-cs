import ResizedAction
import IncomingEnergy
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

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


def pointPrice (l : ℕ+) (τ K D : ℝ) := l.val*K+τ⁻¹*D

theorem joined_bound {L : Densities l M} {N : Mismatches l M}
    (ht : 0 < τ) (k : 0 ≤ K) (z : 0 ≤ D)
    (u : ∀ i, cost (w (marks l M) (add_nonneg hr hr) {scaledSite l i.1}) (L i) ≤ K)
    (v : ∀ i, cost (w (marks l M) (add_nonneg hr hr) {Slice.corner l M i.1}) (N i) ≤ D)
    (f : Models (joined τ L N) b β τ A) :
    JointBound hr (pointPrice l τ K D) b β τ A (joined τ L N) := by
  refine ⟨by unfold pointPrice; positivity,f,?_⟩
  intro i
  cases i with
  | inl i =>
    simp only [placeAt,joined,Sum.elim_inl,scaleCost,abs_of_nonneg (show (0:ℝ) ≤ l.val by positivity),pointPrice]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (u i) (by positivity)) (by positivity)
  | inr i =>
    simp only [placeAt,joined,Sum.elim_inr,scaleCost,abs_of_pos (inv_pos.mpr ht),pointPrice]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left (v i) (by positivity))

theorem assembly {T : Axis → Series Axis} (a : Recipe ρ b T) (p : 0 < ρ)
    (e : l.val * ρ ≤ 1/6656) (g : 0 < r) (ht : 0 < τ) (k : 0 ≤ K)
    (hb : 0 < β) (hl : 2 ≤ l.val) (ky : 0 < y) (kb : 0 < b) (le : b ≤ y)
    (m : Paid g.le K y β A) :
    ∃ F : Entries l M → Series (Letter l M),
      JointBound g.le (pointPrice l τ K (mismatchPrice l (r+r) ρ)) b β τ A F ∧
      AnchoredCost F g.le (fee l r τ K (mismatchPrice l (r+r) ρ)) (placeAt l M) := by
  obtain ⟨L,d,u⟩ := insert_raw m hl ky kb le k
  obtain ⟨N,v,w₀⟩ := mismatch_rows (M := M) (add_nonneg g.le g.le) a p.le e
  have z : 0 ≤ mismatchPrice l (r+r) ρ := by unfold mismatchPrice; positivity
  exact ⟨_,joined_bound ht k z u v (joined_read hb L N d w₀),joined_price L N g ht k z u v⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
