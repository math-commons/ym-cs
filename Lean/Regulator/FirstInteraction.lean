import InteractionValue

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

variable {m H : ℝ} (s : Scale l m H) {U : Field (fine l M)} {V : Field M}
    {τ : ℝ} (W : Form (bare l M τ energy V U))


def scaleHigh (s : Scale l m H) := s.σ * allowed s

theorem positive_high : 0 < scaleHigh s := mul_pos s.window.hp (allowed_pos s)

theorem first_interaction (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) :
    ∃ m H, ∃ s : Scale l m H, 0 < scaleHigh s ∧
    ∀ (M : Shape) (β : ℝ), 0 < β →
      ∃ B : Branch l M β τ (fun Z => β*energy Z), ∃ q, 0 < q ∧ Inside B m H s.η q ∧
      ∀ V, Small q V →
        ∃ W : Form (bare l M τ energy V (B.center V)), Controls m H W ∧
        ∀ k, ∃ G, Represents s W β k (allowed s) G := by
  obtain ⟨_,_,_,_,_,m,H,_,p,h,w⟩ := stationary_wilson l hl ht
  obtain ⟨s⟩ := choose_scale l p h
  obtain ⟨η,g⟩ := chart_size s.recipe.pos
  refine ⟨m,H,s,positive_high s,?_⟩
  intro M β hb
  obtain ⟨B,_,_,⟨r,e,b⟩,_⟩ := w (.start (fine l M) hb)
  obtain ⟨q,j,f⟩ := narrow B b.1 e s.window.e
  have a {V : Field M} (d : Small (min q η) V) := small_mono d (min_le_left _ _)
  have c : Inside B m H s.η (min q η) :=
    ⟨⟨fun _ _ x y => f.1.1 _ _ (a x) (a y),
      fun _ _ x y => f.1.2.1 _ _ (a x) (a y),fun _ x => f.1.2.2.1 _ (a x),
      fun _ _ x y => f.1.2.2.2 _ _ (a x) (a y)⟩,fun _ x => f.2 _ (a x)⟩
  refine ⟨B,min q η,lt_min j g.e,c,?_⟩
  intro V hV
  have t := (c.1.2.2.1 _ hV).2
  have d : normalizedAction β (fun Z : Field (fine l M) => β*energy Z) = energy := by
    funext Z
    rw [normalizedAction,mul_div_cancel_left₀ _ hb.ne']
  rw [Controlled,d] at t
  obtain ⟨W,o⟩ := t
  have v := small_mono (c.2 _ hV) (half_lt_self s.window.e).le
  exact ⟨W,o,fun k => high_interaction s W β k o v g (small_mono hV (min_le_right _ _))
    (allowed_pos s).le le_rfl⟩


end
end YMCS.Torus.Vacuum.Slice
