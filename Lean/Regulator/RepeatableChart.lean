import FixedOverlap
import EnlargedPairs
import PaidAnalytic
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


/-- The old and new comparison radii are literally the same d.
D is the larger analytic reserve, independent of d. -/
theorem repeat_chart (hr : 0 ≤ r) (l : ℕ+) (hb : 0 < b) (ht : 0 < t) (hv : 0 < v)
    (hd : 0 < D) :
    ∃ σ q : ℝ, 0 < σ ∧ σ ≤ v ∧ 0 < q ∧
      ∀ d, 0 < d → d ≤ q →
      ∀ {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ} (B : Branch l M β τ A),
      OnLinks A D → Matches A d → Charts B hr b t v →
        ∃ X, Chosen B d D hr σ b t X := by
  obtain ⟨w,pw,wide⟩ := enlarge hd
  obtain ⟨u,pu,small,front,unique⟩ := injective_radius (l := l) (hr := hr) (mul_pos hv hb) ht pw
  let z := min (u/4) D
  have pz : 0 < z := lt_min (by positivity) hd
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
  have zd : z ≤ D := min_le_right _ _
  have room : z+(q+q) ≤ u := by linarith [show z ≤ u/4 from min_le_left _ _]
  refine ⟨σ,q,ps,se,pq,?_⟩
  intro d pd sm M β τ A B reg m c
  have du : d ≤ u := by linarith
  have y₁ := spread_rule (l := l) pd (wide d pd (du.trans small) reg m)
  obtain ⟨Y,k⟩ := c v hv le_rfl
  obtain ⟨X,h⟩ := c σ ps se
  have rd (V : Field M) (e : Small q V) := r₀ (small_mono e (min_le_right z x))
  have cu : q ≤ u := by linarith
  have a := interior h (mul_pos ps hb) ht f g (q := d)
    (fun V e => ⟨front (small_mono e du),rd V (small_mono e sm)⟩)
  have o := fixed_overlap pd pz pu (by linarith) front (unique k) a
    (fun i g j v₀ W huh => y₁ i g j v₀ W (small_mono huh small))
  exact ⟨X,p,h,fun V e => (rd V (small_mono e sm)).1,
    interior_mono a le_rfl zd,o.same,o.action,o.previous⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
