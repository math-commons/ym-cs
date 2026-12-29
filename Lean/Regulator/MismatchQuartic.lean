import JointProfile
/-! Sum over all links after testing the multilinear kernels. -/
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

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation
open Real
variable {b r : ℝ} {e : Site M × Axis} {T : Series (Letter l M)}
variable {I J : Type} {m : I → Shape} {U V W Z : ∀ i, Set (Scaled l (m i))}
    {u v w z : ∀ i, JointPoint l (m i)}

set_option maxHeartbeats 600000 in
theorem mismatch_four
    (h0 : InChart U u) (h1 : InChart V v) (h2 : InChart W w) (h3 : InChart Z z) :
    Tight (fun i => U i ∪ (V i ∪ (W i ∪ (Z i)))) (fun i => ∑ e : Site (m i) × Axis,
      D₄ (cost l e) 0 (u i) (v i) (w i) (z i)) := by
  refine Local.sum (p := fun i (e : Site (m i) × Axis) => Slice.corner l (m i) e.1)
    ?_ (pack_links l m) (fun i => (h0.hit i).mono Set.subset_union_left)
  intro J k e
  have h := (joint_frame l (m ∘ k)).four
    (Q := fun j => cost l (e j))
    (S := fun j => {Slice.corner l (m (k j)) (e j).1})
    ((h0.pull k).est) ((h0.pull k).hit)
    ((h1.pull k).est) ((h1.pull k).hit)
    ((h2.pull k).est) ((h2.pull k).hit)
    ((h3.pull k).est) ((h3.pull k).hit)
    (by
      intro T y a b c d
      have t := mismatch_profile (p := 4) (l := l) (m := m ∘ k ∘ y)
        (fun j => e (y j)) (fun j => ![a j,b j,c j,d j])
      simp only [iteratedFDeriv_succ_apply_right] at t
      apply t.shrink
      intro j x hx
      rcases hx with g | g | g | g | g
      · exact Or.inr ⟨0,g.symm⟩
      · exact Or.inr ⟨1,g.symm⟩
      · exact Or.inr ⟨2,g.symm⟩
      · exact Or.inr ⟨3,g.symm⟩
      · exact Or.inl g)
  apply h.shrink
  intro j x hx
  rcases hx with g | g | g | g | g
  · exact Or.inr (Or.inr (Or.inr (Or.inr (g))))
  · exact Or.inl g
  · exact Or.inr (Or.inl g)
  · exact Or.inr (Or.inr (Or.inl g))
  · exact Or.inr (Or.inr (Or.inr (Or.inl g)))

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
