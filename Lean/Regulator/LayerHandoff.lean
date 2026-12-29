import LayerData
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

variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}

theorem output_ready (u : Solved τ (fine l M) β C A) (hl : 2 ≤ l.val) (ht : 0 < τ)
    (g : JointBound hr K b β τ A F)
    (s₁ : 0 < σ) (s₂ : σ ≤ 1) (p : 0 < t) (a : t ≤ 1/2)
    (x : 0 < q) (z : 0 < y) (f : y ≤ σ*(b/4)*t)
    (w : ∀ {N : Shape} {v : AngleSlot N → ℝ}, Propagation.Box v → Small q (lift (atField y v)))
    (m : LocalChoice B E q d hr σ (b/4) t X) (hc : Continuous E.output)
    (nn : 0 ≤ groupedCost l r K) :
    Ready τ hr ⟨groupedCost l r K,y,q,nn,z,x⟩ (β/l.val) (Schur.step l M τ C) E.output := by
  obtain ⟨o,r₀,h,_⟩ := data u
  obtain ⟨i,j⟩ := stationary_branch E r₀ o ht h
  refine ⟨.step u ht hl E hc i j x m.pair.same,?_,m.pair.action⟩
  obtain ⟨L,k,e⟩ := resize (transport_action g m.series s₁ s₂ p a (z.trans_le f)) z f
  refine ⟨L,k,fun v hv => ?_⟩
  have c : E.center (lift (atField y v)) =
      (extended m.series (z.trans_le f)).center (lift (atField y v)) := m.center _ (w hv)
  change _ = (normalizedAction _ _ (lift (atField y v)) : ℂ)
  rw [e v hv,normalizedAction,normalizedAction,Branch.output,Branch.output,c]

theorem close_window (p : 0 < q) (e : 0 < r) :
    ∃ y, 0 < y ∧ y ≤ r ∧
      ∀ {N : Shape} {v : AngleSlot N → ℝ}, Propagation.Box v → Small q (lift (atField y v)) := by
  obtain ⟨u,z,f⟩ := to_link p
  have a := lt_min (half_pos z) e
  exact ⟨_,a,min_le_right _ _,fun h => f (in_window a h
    ((min_le_left _ _).trans_lt (half_lt_self z)))⟩

theorem charts_below {v u : ℝ} (h : Charts B hr b t v) (e : u ≤ v) :
    Charts B hr b t u := fun s p a => h s p (a.trans e)

end
end YMCS.Torus.Vacuum.Slice.Continuation
