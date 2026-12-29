import TripleRegular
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

variable {F : Entries l M → Series (Letter l M)} {p : Space M × Space2 l M}
  (R : MixedRecipe b y) (hb : 0 < β) (a : Models F b β τ A)
  (h : ‖encode l M y (p,0)‖ < 1)

def backShift (x z : Space2 l M) := rawCoord l M (displace l M (rawPoint x) z.ofLp)

lemma shift_zero (x : Space2 l M) : backShift x 0 = x := by
  change rawCoord _ _ (displace l M _ 0) = _
  rw [still,raw_coords]

lemma shift_data (x : Space2 l M) :
    ContDiffAt ℝ ω (backShift x) 0 ∧
    ∀ᶠ z in 𝓝 0, rawPoint (backShift x z) = displace l M (rawPoint x) z.ofLp := by
  let f := fun z : Space2 l M => displace l M (rawPoint x) z.ofLp
  have m : FieldAt f 0 :=
    field_displaced (fun _ _ _ => contDiffAt_const) contDiffAt_id
  have g : Front (f 0) := by
    change Front (displace l M _ 0)
    rw [still]
    exact front_lift _
  refine ⟨(regular_restrict _).comp 0 (coords m g),?_⟩
  filter_upwards [front_open m g] with z c
  exact from_front c (raw_tree (raw_tree_point x) z.ofLp)

theorem physical_zero {a₀ : Space M} {x : Space2 l M} (hb : 0 < β)
    (u : ContDiffAt ℝ ω (ScoreRows.energy l M β τ A) (a₀,x))
    (e : grad l M β τ A (a₀,x) = 0) :
    score (triple β τ A) ((a₀,x),0) = 0 := by
  let f := fun z => ScoreRows.energy l M β τ A (a₀,z)
  have d : HasFDerivAt f (0 : Space2 l M →L[ℝ] ℝ) (backShift x 0) := by
    rw [shift_zero]
    have h₁ : DifferentiableAt ℝ f x := (Stationary.fiber u).differentiableAt (by simp)
    rw [← show fderiv ℝ f x = 0 from grad_zero.mp e]
    exact h₁.hasFDerivAt
  have k := d.comp 0 ((shift_data x).1.differentiableAt (by simp)).hasFDerivAt
  have a₁ : (fun z => triple β τ A ((a₀,x),z)) =ᶠ[𝓝 0] (f ∘ backShift x) := by
    filter_upwards [(shift_data x).2] with z w
    simp only [Function.comp_apply,f,ScoreRows.energy,testCost,triple,mixedEnergy,as_charge hb,w]
  change fderiv ℝ (fun z => triple β τ A ((a₀,x),z)) 0 = _
  rw [a₁.fderiv_eq,k.fderiv,ContinuousLinearMap.zero_comp]

end
end YMCS.Torus.Vacuum.Slice.Continuation
