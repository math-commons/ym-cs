import FixedFramePair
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


variable {u v a : ℝ}


lemma at_divide (p : 0 < y) (x : Space M) : atField y (divide y x) = x := by
  rw [atField,← map_smul,divide_read p]

theorem paid_regular {F : Field M → ℝ} (h : Paid hr K y β F) (p : 0 < y) (hb : 0 < β)
    {x : Space M} (a : ‖x‖ < y) : ContDiffAt ℝ ω (F ∘ lift) x := by
  obtain ⟨G,_,e⟩ := h
  have f := (regular_total G (divide_small p a)).comp x (divide_regular y x)
  have b := (Germ.real f).mul (contDiffAt_const (c := β))
  refine b.congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds a)] with v hv
  change F (lift v) = (YMCS.SeriesGradient.total G (divide y v)).re * β
  rw [e _ (unit_box (divide_small p hv).le),at_divide p,Complex.ofReal_re,
    normalizedAction,div_mul_cancel₀ _ hb.ne']

theorem paid_links (p : 0 < y) : ∃ v, 0 < v ∧
    ∀ {M : Shape} {β : ℝ} {F : Field M → ℝ}, Paid hr K y β F → 0 < β → OnLinks F v := by
  obtain ⟨v,f,g⟩ := from_link p
  exact ⟨v,f,fun a b x h => paid_regular a p b (by
    simpa only [inverse_coords] using (g h).1)⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
