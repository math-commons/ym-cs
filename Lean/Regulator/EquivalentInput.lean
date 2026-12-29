import RepeatableChart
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

variable {P : Field (fine l M) → ℝ} (B₀ : Branch l M β τ A)
  (eqn : P =ᶠ[𝓝 1] A)


def rebase (B : Branch l M β τ A) (e : P =ᶠ[𝓝 1] A) : Branch l M β τ P where
  center := B.center
  smooth := B.smooth
  tree := B.tree
  compare V v h U w u tr := by
    obtain ⟨_,j⟩ := B.smooth V v h
    filter_upwards [B.compare V v h U w u tr,(identity_limit u).eventually e,
      (identity_limit j).eventually e] with t a b c
    simp only [charge,b,c]
    exact a

include eqn

lemma same_price : (rebase B₀ eqn).output =ᶠ[𝓝 1] B₀.output := by
  filter_upwards [(Slice.center_tends B₀).eventually eqn] with V h
  change charge l M β τ P V (B₀.center V) = _
  rw [charge,h]
  rfl

theorem grad_germ : grad l M β τ P =ᶠ[𝓝 0] grad l M β τ A := by
  have k : ∀ᶠ y in 𝓝 (0:Space2 l M), P (rawPoint y) = A (rawPoint y) :=
    raw_tends.eventually eqn
  have z : Tendsto (Prod.snd (α := Space M) (β := Space2 l M)) (𝓝 0) (𝓝 0) :=
    continuous_snd.tendsto _
  filter_upwards [z.eventually k.eventually_nhds] with y h
  have c : (fun x => ScoreRows.energy l M β τ P (y.1,x)) =ᶠ[𝓝 y.2]
      (fun x => ScoreRows.energy l M β τ A (y.1,x)) := by
    filter_upwards [h] with x g
    rw [ScoreRows.energy,ScoreRows.energy,testCost,testCost,charge,charge,g]
  exact congrArg (InnerProductSpace.toDual ℝ (Space2 l M)).symm c.fderiv_eq

lemma force_germ (b : ℝ) (i : Slot l M) :
    force l M β τ P b i =ᶠ[𝓝 0] force l M β τ A b i := by
  have a := (jointCL l M).continuous.tendsto 0
  rw [map_zero] at a
  filter_upwards [a.eventually (grad_germ eqn)] with v h
  rw [force,force,h]

end
end YMCS.Torus.Vacuum.Slice.Continuation
