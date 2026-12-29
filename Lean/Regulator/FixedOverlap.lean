import FixedFramePair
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


theorem rotate_fixed {x : Space2 l M} {a c : Space M}
    (p : 0 < d) (g : Frames M) (v : lift c = rotate g (lift a))
    (z : Front (movedFrame g x)) (u : Small d (rawPoint x))
    (old : ∀ W, Small d W → A (rotate (expand l M g) W) = A W) (e : grad l M β τ A (a,x) = 0) :
    grad l M β τ A (c,frameMap g x) = 0 := by
  have rev : Front (movedFrame g⁻¹ (frameMap g x)) := by
    rw [inverse_frame g z]
    exact front_lift _
  have b := inverse_pair g⁻¹ rev
  rw [inv_inv] at b
  rw [grad_zero] at e ⊢
  refine transport ((frame_at g z).differentiableAt (by simp))
    ((frame_at _ rev).differentiableAt (by simp)) (inverse_pair g z) b ?_ e
  filter_upwards [inside p (raw_regular x) u,front_open (moved_regular g x) z] with y j f
  have t := old _ j
  simp only [Function.comp_apply,ScoreRows.energy,testCost,charge,frame_read g f,
    movedFrame,v,equal_distance,t]

theorem fixed_critical {V : Field M} {U : Field (fine l M)}
    (p : 0 < d) (g : Frames M) (hV : lift (Vacuum.coord V) = V)
    (hv : lift (Vacuum.coord (rotate g V)) = rotate g V)
    (f : Front U) (n : Front (rotate (expand l M g) U)) (u : Small d U)
    (old : ∀ W, Small d W → A (rotate (expand l M g) W) = A W) (e : Critical l M β τ A V U) :
    Critical l M β τ A (rotate g V) (rotate (expand l M g) U) := by
  have j : rawPoint (rawCoord l M U) = U := from_front f e.1
  have a : movedFrame g (rawCoord l M U) = rotate (expand l M g) U := by rw [movedFrame,j]
  have y := rotate_fixed p g (a := Vacuum.coord V) (c := Vacuum.coord (rotate g V))
    (x := rawCoord l M U) (by rw [hV,hv]) (by rwa [a]) (by rwa [j]) old e.2
  rw [frameMap,a] at y
  exact ⟨rotate_tree e.1 _,y⟩

theorem fixed_overlap (pq : 0 < q) (pd : 0 < d) (pu : 0 < u) (room : d+(q+q) ≤ u)
    (f : ∀ {N : Shape} {U : Field N}, Small u U → Front U)
    (unique : InjectivePatch l M β τ A u)
    (s : Interior B q d) (old : SpreadRule l M A q u) : Overlap B q d := by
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
      (fixed_critical pu g x y (f (e V v)) (f (j v w)) (e V v) (old V g v w) a)
  refine ⟨s,pair,?_,?_⟩
  · intro V g v w
    rw [Branch.output,Branch.output,pair V g v w,charge,charge,equal_distance,
      old V g v w _ (e V v)]
  intro V g v w
  have t : FieldAt (fun X : Space2 l M => displace l M (B.center V) X.ofLp) 0 := by
    exact field_displaced (fun _ _ _ => contDiffAt_const) contDiffAt_id
  have r := rotated_regular t (expand l M g)
  have b₀ := e V v
  have a₀ := j v w
  rw [← still (l := l) (M := M) (B.center V)] at b₀ a₀
  filter_upwards [inside pu t b₀,inside pu r a₀]
    with X b a
  rw [normalizedAction,normalizedAction,old V g v w _ b]

end
end YMCS.Torus.Vacuum.Slice.Continuation
