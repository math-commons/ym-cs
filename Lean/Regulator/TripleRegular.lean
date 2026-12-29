import MixedCode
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

lemma regular_total {J I : Type} [Fintype I] [Fintype J] (L : I → Series J)
    {z : J → ℝ} (u : ‖z‖ < 1) :
    ContDiffAt ℝ ω (YMCS.SeriesGradient.total L) z :=
  ContDiffAt.sum fun i _ => analytic_eval (L i) u

lemma raw_energy (hb : 0 < β) (p : Space M × Space2 l M) :
    ScoreRows.energy l M β τ A p = triple β τ A (p,0) := by
  rw [triple,mixedEnergy,as_charge hb]
  change _ = _ * charge _ _ _ _ _ _ (displace l M _ 0)
  rw [still]
  rfl

include R hb a
theorem regular_triple {z : TripleSpace l M} (e : ‖encode l M y z‖ < 1) :
    ContDiffAt ℝ ω (triple β τ A) z := by
  have g := regular_total (mixedRows R F) e
  have k := g.comp z (encode l M y).contDiff.contDiffAt
  refine (Complex.reCLM.contDiff.contDiffAt.comp z k).congr_of_eventuallyEq ?_
  filter_upwards [((encode l M y).continuous.norm.tendsto z).eventually
    (gt_mem_nhds e)] with x f
  change _ = (YMCS.SeriesGradient.total _ _).re
  rw [point_read R hb a (le_of_lt f),Complex.ofReal_re]

include h in
theorem regular_raw :
    ContDiffAt ℝ ω (ScoreRows.energy l M β τ A) p := by
  rw [funext (raw_energy (A := A) (τ := τ) hb)]
  exact (regular_triple R hb a h).comp (f := fun p => (p,0)) p
    (contDiffAt_id.prodMk contDiffAt_const)

end
end YMCS.Torus.Vacuum.Slice.Continuation
