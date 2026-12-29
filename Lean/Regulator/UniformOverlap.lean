import UniformCritical
import InteriorBranch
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

variable {D u : ℝ}
structure Overlap (B : Branch l M β τ A) (q d : ℝ) : Prop where
  inside : Interior B q d
  same : Paired B q
  action : Matches B.output q
  previous : ∀ V g, Small q V → Small q (rotate g V) →
    Previous (normalizedAction β A) (B.center V) g

lemma matches_shrink (o : Matches A D) (j : u ≤ D) : Matches A u :=
  fun W g v w => o W g (small_mono v j) (small_mono w j)

theorem overlap (pq : 0 < q) (pd : 0 < d) (pu : 0 < u) (room : d+(q+q) ≤ u)
    (f : ∀ {N : Shape} {U : Field N}, Small u U → Front U)
    (unique : InjectivePatch l M β τ A u)
    (s : Interior B q d) (old : Matches A u) : Overlap B q d := by
  have uq : q ≤ u := by linarith
  have du : d ≤ u := by linarith
  have e (V : Field M) (h : Small q V) := small_mono (s V h).1 du
  have j {V : Field M} {g : Frames M} (v : Small q V) (w : Small q (rotate g V)) :
      Small u (rotate (expand l M g) (B.center V)) :=
    small_mono (lifted_bound pq pq v w (s V v).1) room
  have pair : Paired B q := by
    intro V g v w
    obtain ⟨_,_,x,_,_,_,a⟩ := s V v
    obtain ⟨_,_,y,_,_,_,b⟩ := s _ w
    exact unique _ (small_mono w uq) _ _ (e _ w) (j v w) b
      (critical_pair pu g x y (f (e V v)) (f (j v w)) (e V v) (j v w) old a)
  refine ⟨s,pair,?_,?_⟩
  · intro V g v w
    rw [Branch.output,Branch.output,pair V g v w,charge,charge,equal_distance,
      old _ _ (e V v) (j v w)]
  intro V g v w
  have t : FieldAt (fun X : Space2 l M => displace l M (B.center V) X.ofLp) 0 := by
    exact field_displaced (fun _ _ _ => contDiffAt_const) contDiffAt_id
  have r := rotated_regular t (expand l M g)
  have b₀ := e V v
  have a₀ := j v w
  rw [← still (l := l) (M := M) (B.center V)] at b₀ a₀
  filter_upwards [inside pu t b₀,inside pu r a₀]
    with X b a
  rw [normalizedAction,normalizedAction,old _ _ b a]

end
end YMCS.Torus.Vacuum.Slice.Continuation
