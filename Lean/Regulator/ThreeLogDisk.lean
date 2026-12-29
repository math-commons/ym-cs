import StartingLog
import PairIncome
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

open Comparison
variable {T : Axis → Series Axis}


open Forest (LawIndex component)

theorem start_three (M : Shape) (k : ℤ) (β : ℝ) (δ : WilsonFree.Disk r K ρ)
    (γ : ScoreRows.Recipe ρ b T) :
    LogDisk δ.data.pos.le (levelCost r K ρ k + levelCost r K ρ (-k)) b
      (fun U => β * Torus.energy U) (Laws.start M β k) := by
  obtain ⟨c₁,G,h,a⟩ := initial_signed M k β δ γ
  obtain ⟨c₂,H,v,p⟩ := initial_signed M (-k) β δ γ
  have f (k : ℤ) : 0 ≤ levelCost r K ρ k := by
    have g := WilsonFree.size_nn δ
    unfold levelCost
    positivity
  intro i
  cases i with
  | signed => exact ⟨_,_,fun x => (h x).trans (le_add_of_nonneg_right (f _)),a⟩
  | empty =>
    refine ⟨1,0,fun x => ?_,empty_income _⟩
    rw [Pi.zero_apply,zeroCost]
    exact add_nonneg (f _) (f _)
  | paired =>
    refine ⟨c₁*c₂,G+H,fun x => ?_,pair_income a p (fun V => ?_)⟩
    · rw [Pi.add_apply]
      exact (addCost _ _ _).trans (add_le_add (h x) (v x))
    · rw [bare_product,Comparison.empty_eq,Torus.gauge,Complex.ofReal_exp,Complex.ofReal_neg]
      rfl

theorem start_disk (k : ℤ) :
    ∃ w : Ledger, ∀ (M : Shape) (β : ℝ),
      HasLog w (fun U => β * Torus.energy U) (Laws.start M β k) := by
  obtain ⟨r,K,ρ,p,_,δ⟩ := WilsonFree.choose_disk (one_pos : (0:ℝ) < 1)
  obtain ⟨b,h,T,γ⟩ := ScoreRows.recipe p
  refine ⟨⟨b,h,r,δ.data.pos,levelCost r K ρ k + levelCost r K ρ (-k),?_⟩,
    fun M β => start_three M k β δ γ⟩
  have f := WilsonFree.size_nn δ
  unfold levelCost
  positivity

end
end YMCS.Torus.Vacuum.Slice.Continuation
