import CommonBalls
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

open MeasureTheory
open Forest (LawIndex component Profile)
variable {δ ε m H : ℝ} {u : Sequence l τ hr m t}
  {N : Shape} {β₀ : ℝ} {k : ℤ} {cuts : ℕ → ℝ}
  {n : ℕ} {E : Branch l M β τ A} {J : Laws (fine l M)}


lemma on_raw {a : Space M} (p : 0 < ρ) (h : ‖a‖ < ρ) :
    Propagation.Box (divide ρ a) ∧ atField ρ (divide ρ a) = a := by
  refine ⟨fun i => (norm_le_pi_norm _ i).trans (divide_small p h).le,?_⟩
  rw [atField,← map_smul,divide_read p]

lemma generic_analytic {J : Field M → ℂ} (G : Dens M) (p : 0 < ρ)
    (g : ∀ u : AngleSlot M → ℝ, Propagation.Box u →
      J (lift (atField ρ u)) = YMCS.SeriesGradient.total G u)
    (x : Space M) (hx : ‖x‖ < ρ) :
    ContDiffAt ℝ ω (fun a => J (lift a)) x := by
  have k := (regular_total G (divide_small p hx)).comp x (divide_regular ρ x)
  refine k.congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with a ha
  obtain ⟨h,y⟩ := on_raw p (a := a) ha
  have z := g _ h
  rw [y] at z
  exact z

lemma density_analytic {U : Field M → ℝ} {J : Field M → ℂ} {c : ℂ} {G : Dens M}
    (e : income U J ρ c G) (p : 0 < ρ) (a : Space M) (h : ‖a‖ < ρ)
    (u : ContDiffAt ℝ ω (fun x => (U (lift x):ℂ)) a) :
    J (lift a) ≠ 0 ∧ ContDiffAt ℝ ω (fun x => J (lift x)) a := by
  have t (v : Space M) (hv : ‖v‖ < ρ) :
      J (lift v) = c * Complex.exp (-(U (lift v):ℂ) +
        YMCS.SeriesGradient.total G (divide ρ v)) := by
    obtain ⟨b,y⟩ := on_raw p hv
    have z := e.2 _ b
    rwa [y] at z
  have k := (regular_total G (divide_small p h)).comp a (divide_regular ρ a)
  refine ⟨by rw [t a h]; exact mul_ne_zero e.1 (Complex.exp_ne_zero _),?_⟩
  refine (contDiffAt_const (c := c) |>.mul (u.neg.add k).cexp).congr_of_eventuallyEq ?_
  exact (continuous_norm.continuousAt.eventually (gt_mem_nhds h)).mono t

end
end YMCS.Torus.Vacuum.Slice.Continuation
