import UnchangedCore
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


/-- Choose a single comparison radius for any number of integrations.
A uniform analytic action bound is required as input at every level. -/
theorem fixed_cores (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ α m H, 0 < α ∧ 0 < m ∧ 0 < H ∧
    ∀ r, ∀ g : 0 < r, r ≤ α →
    ∀ K y : ℝ, 0 ≤ K → 0 < y →
    ∃ D v, 0 < v ∧ ∀ q, 0 < q → q ≤ v → CoreStep l τ g.le K y m H D q := by
  obtain ⟨α,t,e,p,a,sol⟩ := proxy_solvers l ht
  obtain ⟨m,H,hm,hh,n⟩ := vacuum_range l ht
  refine ⟨α,m/2,H+m/2,e,half_pos hm,by positivity,?_⟩
  intro r g ne K y k w
  obtain ⟨ρ,o,_,le⟩ := ScoreRows.sizes l
  obtain ⟨b,f,bw,T,c⟩ := cap_recipe o w
  let D := mismatchPrice l (r+r) ρ
  have nn : 0 ≤ D := by unfold D mismatchPrice; positivity
  have price := fee_pos l g ht k nn
  obtain ⟨v,pv,solve⟩ := sol _ g ne _ _ f price
  obtain ⟨w₀,⟨R⟩⟩ := mix_exists f
  obtain ⟨δ,hδ,fit⟩ := choose_motion l g hm f price R.step
  obtain ⟨x,px,reg⟩ := paid_links (hr := g.le) (K := K) w
  obtain ⟨σ,q,ps,s,pq,sep⟩ := repeat_chart g.le l (by positivity : 0 < b/4) p
    (lt_min pv (lt_min one_pos hδ)) px
  obtain ⟨u,pu,small⟩ := from_link w
  refine ⟨rowFee l r w₀ (fee l r τ K D),_,lt_min pq pu,?_⟩
  intro d pd room N β C A P Q old B i j real
  have hb := (Schur.history (tower_properties (data old).2.1).1).1
  obtain ⟨F,y₀,bound⟩ := assembly c o le g ht k hb hl w f bw i.disk
  have t₀ := solve old B i.germ F y₀.value bound
  obtain ⟨x₁,y₁⟩ := le_min_iff.mp room
  obtain ⟨_,z⟩ := le_min_iff.mp s
  obtain ⟨x₃,x₄⟩ := le_min_iff.mp z
  obtain ⟨X,j₁⟩ := sep d pd x₁ _ (reg i.disk hb) real (charts_below t₀ (min_le_left _ _))
  exact advance_core ht g p a hm n w R (fit _ x₄).1 (fit _ x₄).2 ps x₃ f pd price
    (fun h => (small (small_mono h y₁)).1) old i j y₀ bound j₁

end
end YMCS.Torus.Vacuum.Slice.Continuation
