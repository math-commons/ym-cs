import RebasedKinetic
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


/-- Two analytic representatives of the same action germ agree on any
link ball that both parameterize. All angle bounds use the sup norm. -/
structure Proxy (hr : 0 ≤ r) (K y β : ℝ) (A P : Field M → ℝ) : Prop where
  disk : Paid hr K y β P
  germ : P =ᶠ[𝓝 1] A

theorem share_action {A₀ F₁ F₂ : Field M → ℝ}
    (p : 0 < y) (a : 0 < u) (e : 0 < β)
    (m : Proxy hr K y β A₀ F₁) (n : Proxy hr D u β A₀ F₂)
    {x : Space M} (s : ‖x‖ < min y u) : F₁ (lift x) = F₂ (lift x) := by
  refine continue_real (u := F₁ ∘ lift) (v := F₂ ∘ lift) (lt_min p a)
    (fun _ h => paid_regular m.disk p e (lt_min_iff.mp h).1)
    (fun _ h => paid_regular n.disk a e (lt_min_iff.mp h).2) ?_ s
  have c := (cont_lift (M := M)).tendsto 0
  rw [lift_zero] at c
  exact c.eventually (m.germ.trans n.germ.symm)

theorem share_links {A₀ F₁ F₂ : Field M → ℝ}
    (p : 0 < y) (a : 0 < u) (e : 0 < β)
    (m : Proxy hr K y β A₀ F₁) (n : Proxy hr D u β A₀ F₂)
    {V : Field M} (x : ‖Vacuum.coord V‖ < min y u) (eq : lift (Vacuum.coord V) = V) :
    F₁ V = F₂ V := by
  simpa only [eq] using share_action p a e m n x

theorem output_proxy (eqn : P =ᶠ[𝓝 1] A) {F : Entries l M → Series (Letter l M)}
    (j : JointBound hr D b β τ P F) (c : ScoreRows.Chart (rebase B eqn) hr σ (b/4) t X)
    (s : 0 < σ) (u : σ ≤ 1) (p : 0 < t) (a : t ≤ 1/2) (o : 0 < σ*(b/4)*t) :
    Proxy hr (groupedCost l r D) (σ*(b/4)*t) (β/l.val) B.output (extended c o).output :=
  ⟨transport_action j c s u p a o,
    (same_output (chart_agrees c o)).trans (same_price B eqn)⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
