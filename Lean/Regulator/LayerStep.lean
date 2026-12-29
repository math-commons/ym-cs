import LayerHandoff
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


def Available (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) (w : Allowance) (t : ℝ) (s : Layer t) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Ready τ hr w β C A → ∀ B : Branch l M β τ A,
      ∃ E : Branch l M β τ A, Carries hr t s C B E

def Supply (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) (w : Allowance) (t : ℝ) :=
  ∃ b K : ℝ, 0 < b ∧ b ≤ w.y ∧ 0 ≤ K ∧
    ∀ δ d : ℝ, 0 < δ → 0 < d → ∃ s : Layer t,
      s.b = b ∧ s.cost = K ∧ s.σ ≤ δ ∧ s.d ≤ d ∧ Available l τ hr w t s

/-- The input width and the cost can be used to fix an arbitrarily small
positive bound on the normalized stationary displacement. All choices
precede the grid, the coupling and the branch. -/
theorem layer_step (l : ℕ+) (hl : 2 ≤ l.val) (ht : 0 < τ) (g : 0 < r)
    (p : 0 < t) (a : t ≤ 1/2) (sol : Solvers l τ g.le t) (w : Allowance) :
    Supply l τ g.le w t := by
  obtain ⟨ρ,e,_,m⟩ := ScoreRows.sizes l
  obtain ⟨b,f,bw,T,k⟩ := cap_recipe e w.analytic
  let D := mismatchPrice l (r+r) ρ
  have nn : 0 ≤ D := by unfold D mismatchPrice; positivity
  have price := fee_pos l g ht w.cost nn
  obtain ⟨v,pv,solve⟩ := sol b _ f price
  refine ⟨b,_,f,bw,price,?_⟩
  intro δ d pd sd
  obtain ⟨c,pc,pred⟩ := safe_window l
  obtain ⟨u,pu,small⟩ := to_link pc
  have fb : 0 < b/4 := by positivity
  let j := min (min v δ) (min 1 (u/2/(b/4)))
  have pj : 0 < j := lt_min (lt_min pv pd) (lt_min one_pos (by positivity))
  obtain ⟨σ,q,ps,s,pq,qd,sep⟩ := separate g.le l fb p pj w.real sd
  obtain ⟨⟨_,sa⟩,one,r₀⟩ := le_min_iff.mp s |>.imp le_min_iff.mp le_min_iff.mp
  have fit : σ*(b/4)/2 < u/2 :=
    (half_lt_self (mul_pos ps fb)).trans_le ((le_div_iff₀ fb).mp r₀)
  obtain ⟨y,z,h,within⟩ := close_window (half_pos pq) (mul_pos (mul_pos ps fb) p)
  have kw := w.cost
  have pos : 0 ≤ groupedCost l r (pointPrice l τ w.K D) := by
    unfold groupedCost pointPrice
    positivity
  let next : Allowance := ⟨_,y,q/2,pos,z,half_pos pq⟩
  refine ⟨⟨b,σ,d,_,pointPrice l τ w.K D,next,f,ps,one,sd,price,(half_le_self pq.le).trans qd,h⟩,
    rfl,rfl,sa,le_rfl,?_⟩
  intro N β C A u₀ B
  obtain ⟨F,jb,an⟩ := assembly k e m g ht w.cost u₀.coupling hl w.analytic f bw u₀.disk
  have all := solve u₀.old B F jb.value an
  obtain ⟨X,H⟩ := sep B u₀.real
    (charts_below all ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨E,hc,m₀⟩ := paste H pq (mul_pos ps fb) p pu fit small pred
    (tower_properties (data u₀.old).2.1).2.1
  exact ⟨E,⟨F,jb,an⟩,⟨X,m₀⟩,output_ready u₀.old hl ht jb ps one p a
    (half_pos pq) z h within m₀ hc pos⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
