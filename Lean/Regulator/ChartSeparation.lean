import UniformOverlap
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

variable {v D : ℝ}
/-- A family of solutions for different scale factors. The fractions need
not depend on the grid. The large chart supplies uniqueness for the small one. -/
def Charts (B : Branch l M β τ A) (hr : 0 ≤ r) (b t v : ℝ) :=
  ∀ σ, 0 < σ → σ ≤ v → ∃ X, ScoreRows.Chart B hr σ b t X

structure Chosen (B : Branch l M β τ A) (q d : ℝ)
    (hr : 0 ≤ r) (σ b t : ℝ) (X : Slot l M → OutputSeries M) : Prop where
  positive : 0 < σ*b*t
  series : ScoreRows.Chart B hr σ b t X
  valid : ∀ V : Field M, Small q V → ‖Vacuum.coord V‖ < σ*b*t
  pair : Overlap (extended series positive) q d

theorem separate (hr : 0 ≤ r) (l : ℕ+) (hb : 0 < b) (ht : 0 < t) (hv : 0 < v)
    (hd : 0 < D) (hd₁ : 0 < d) :
    ∃ σ q : ℝ, 0 < σ ∧ σ ≤ v ∧ 0 < q ∧ q ≤ d ∧
      ∀ {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ} (B : Branch l M β τ A),
      Matches A D → Charts B hr b t v →
        ∃ X, Chosen B q d hr σ b t X := by
  obtain ⟨u,pu,small,front,unique⟩ := injective_radius (l := l) (hr := hr) (mul_pos hv hb) ht hd
  let z := min (u/4) d
  have pz : 0 < z := lt_min (by positivity) hd₁
  obtain ⟨y,py,f⟩ := to_link pz
  let σ := min v (y/b)
  have ps : 0 < σ := lt_min hv (by positivity)
  have se : σ ≤ v := min_le_left _ _
  have g : σ*b/2 < y := by
    have w : σ*b ≤ y := (le_div_iff₀ hb).mp (min_le_right _ _)
    linarith
  have p := mul_pos (mul_pos ps hb) ht
  obtain ⟨x,px,r₀⟩ := from_link p
  let q := min z x
  have pq : 0 < q := lt_min pz px
  have qz : q ≤ z := min_le_left _ _
  have zd : z ≤ d := min_le_right _ _
  have room : z+(q+q) ≤ u := by linarith [show z ≤ u/4 from min_le_left _ _]
  refine ⟨σ,q,ps,se,pq,qz.trans zd,?_⟩
  intro M β τ A B m c
  obtain ⟨Y,k⟩ := c v hv le_rfl
  obtain ⟨X,h⟩ := c σ ps se
  have rd (V : Field M) (e : Small q V) := r₀ (small_mono e (min_le_right z x))
  have cu : q ≤ u := by linarith
  have a := interior h (mul_pos ps hb) ht f g (q := q)
    (fun V e => ⟨front (small_mono e cu),rd V e⟩)
  have o := overlap pq pz pu room front (unique k) a (matches_shrink m small)
  exact ⟨X,p,h,fun V e => (rd V e).1,
    interior_mono a le_rfl zd,o.same,o.action,o.previous⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
