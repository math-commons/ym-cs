import HistoryInteraction
/-! A single spatial weight for all finite depths, including small tori.
The size constant is chosen after the depth. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

variable {l : ℕ+}

theorem finite_price (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ r : ℝ, ∃ hr : 0 < r, ∀ p : ℕ, 0 < p → ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {F : Field M → ℝ},
      Inputs.Stage l τ m M β C F → Priced hr.le K (p+1) β F := by
  obtain ⟨δ,hd,h⟩ := per_depth hl ht
  let r := δ/6
  have hr : 0 < r := by unfold r; positivity
  refine ⟨_,hr,?_⟩
  intro p hp m
  obtain ⟨y,K,hy,hk,a⟩ := h m
  let s := δ/(6*p)
  let q : ℝ := ((p+1:ℕ):ℝ) + 1
  let T := K * (2 / ((y/q)/q))^(p+1)
  have hs : 0 < s := by unfold s; positivity
  have hn : 0 ≤ T := by unfold T q; positivity
  have w := volume_nonneg hs
  have e : 3*r + 3*s*p ≤ δ := by
    unfold r s
    exact le_of_eq (by field_simp; ring)
  refine ⟨allowance p s T,by unfold allowance; positivity,?_⟩
  intro M β C F g
  have old := Inputs.solved g
  have b : Decay (p+1) δ T β F := decay (by omega) old (by positivity) (a g (p+1))
  exact ⟨_,pays_at hr.le hs hn e b,exact_degree old p⟩

theorem finite_jets (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ r : ℝ, ∃ hr : 0 < r, ∀ m : ℕ, ∃ K₃ K₄ : ℝ, 0 ≤ K₃ ∧ 0 ≤ K₄ ∧
      ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {F : Field M → ℝ},
      Inputs.Stage l τ m M β C F → Priced hr.le K₃ 3 β F ∧ Priced hr.le K₄ 4 β F := by
  obtain ⟨r,hr,b⟩ := finite_price hl ht
  refine ⟨r,hr,?_⟩
  intro m
  obtain ⟨A,ha,c⟩ := b 2 (by decide) m
  obtain ⟨D,hd,d⟩ := b 3 (by decide) m
  exact ⟨A,D,ha,hd,fun s => ⟨c s,d s⟩⟩

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
