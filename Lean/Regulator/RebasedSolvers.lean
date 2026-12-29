import RebasedStationary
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


variable {u v a : ℝ}


/-- The action used on the cube needs the solved action only as a germ.
No continuation of its particular compact extension is assumed. -/
def SolvesProxy (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) (t : ℝ) :=
  ∀ b K : ℝ, 0 < b → 0 ≤ K → ∃ v : ℝ, 0 < v ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A P : Field (fine l M) → ℝ},
    Solved τ (fine l M) β C A → ∀ B : Branch l M β τ A, ∀ e : P =ᶠ[𝓝 1] A,
    ∀ F : Entries l M → Series (Letter l M),
    Models F b β τ P → AnchoredCost F hr K (placeAt l M) →
    Charts (rebase B e) hr (b/4) t v

lemma lower_derivative {x : Space M →L[ℝ] Space2 l M} (a : r ≤ u) (i : Free l M) :
    derivativeRow x r i ≤ derivativeRow x u i := by
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun c _ => ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right a dist_nonneg)) (norm_nonneg _)

theorem proxy_solvers (l : ℕ+) (ht : 0 < τ) :
    ∃ α t : ℝ, 0 < α ∧ 0 < t ∧ t ≤ 1/2 ∧
      ∀ r, ∀ h : 0 < r, r ≤ α → SolvesProxy l τ h.le t := by
  obtain ⟨_,_,α,J,R,_,f,g⟩ := actual_rows l ht
  obtain ⟨t,a,e,y,z⟩ := ScoreRows.tune J R
  refine ⟨α/2,t,by positivity,a,e,?_⟩
  intro r h j b K p k
  have n := mul_nonneg (abs_nonneg (-(b/4)⁻¹ * b⁻¹)) k
  obtain ⟨v,c,q⟩ := z _ n
  refine ⟨v,c,?_⟩
  intro N β C A P old B eqn F w cost σ s u
  obtain ⟨d,m₀⟩ := q σ s u
  obtain ⟨H,_,m,bnd⟩ := g old B
  have k₁ := ScoreRows.force_bound h.le F cost b
  have sm := ScoreRows.fit H h.le B (fun i => (lower_derivative j i).trans (bnd i))
    (by linarith : r ≤ α) (inverse_moment H f m) a.le e y s d n m₀ k₁
  obtain ⟨X,o,x⟩ := ImplicitRows.solve _ _ _ _ _ _ sm
  exact ⟨X,rebased_chart B eqn old ht H (represent_force F w p) (by positivity)
    s d a.le e sm o x⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
