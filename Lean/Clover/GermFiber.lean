import GermOutput
/-!
# Window fibers depend only on the action germ at the chosen center
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped Matrix.Norms.L2Operator ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open ScoreRows ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open Comparison YMCS.SeriesGradient
noncomputable section
variable {l : ℕ+} {M : Shape} {r ρ t J m H d δ τ β K : ℝ}
  {G : Dens M} {w : Ledger} {A Q : Field M → ℝ} {I : Laws M} {k : ℕ}


variable {U : Field (fine l M)} {V : Field M} {D : Window l M}
    {A₀ A₁ : Field (fine l M) → ℝ}

theorem swap_fiber (e : A₁ =ᶠ[𝓝 U] A₀)
    (w : ∀ Z : Form (Slice.bare l M τ (normalizedAction β A₀) V U), Identifies D Z t r)
    (Z : Form (Slice.bare l M τ (normalizedAction β A₁) V U)) :
    Identifies D Z t r := by
  have germ : Slice.bare l M τ (normalizedAction β A₁) V U =ᶠ[𝓝 0]
      Slice.bare l M τ (normalizedAction β A₀) V U := by
    filter_upwards [(at_displaced U).eventually e] with x h
    simp only [Slice.bare,normalizedAction,h]
  have k₀ : YMCS.HighForm.Second (Slice.bare l M τ (normalizedAction β A₀) V U) Z.op := by
    intro x
    have h : Tendsto (fun t : ℝ => t • x) (𝓝[≠] 0) (𝓝 0) := by
      simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({(0:ℝ)}ᶜ)) ((continuous_id.smul (continuous_const (y := x))).tendsto 0))
    refine (Z.second x).congr' ?_
    filter_upwards [h.eventually germ] with t ht
    rw [ht,germ.eq_of_nhds]
  have g := w ⟨Z.op,Z.symm,Z.positive,k₀⟩
  exact ⟨g.tree,g.small,g.same⟩

theorem same_neighborhood {a b : ℝ} {C : Schur.Cov M} {P : Allowance}
    {F : Field M → ℝ} {hr : 0 ≤ r} {ha : 0 ≤ a}
    (ready : Ready 1 hr P β C Q)
    (proxy : Proxy ha K ρ β A F) (hρ : 0 < ρ) (ag : Q =ᶠ[𝓝 1] A)
    (pb : 0 < b) (sh : ∀ {V : Field M}, Small b V →
      ‖Vacuum.coord V‖ < min ρ P.y ∧ lift (Vacuum.coord V) = V)
    {X : Field M} (x : Small b X) : Q =ᶠ[𝓝 X] F := by
  have pay : Proxy (le_min ha hr) P.K P.y β A Q :=
    ⟨paid_slower (min_le_right _ _) ready.disk,ag⟩
  have alt : Proxy (le_min ha hr) K ρ β A F :=
    ⟨paid_slower (min_le_left _ _) proxy.disk,proxy.germ⟩
  have ev : ∀ᶠ V in 𝓝 X, Small b V := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (show X ∈ Metric.ball 1 b from (small_iff pb).mp x)] with V h
    exact (small_iff pb).mpr h
  filter_upwards [ev] with V h
  exact (share_links hρ P.analytic (Schur.history (tower_properties (data ready.old).2.1).1).1 alt pay (sh h).1 (sh h).2).symm

#print axioms swap_fiber
#print axioms same_neighborhood

end
end YMCS.Torus.Vacuum.Slice.Continuation
