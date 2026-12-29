import LoopMarkedBirth
/-!
# Extending a direct interval without changing its physical field map
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable

open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum.Slice.ScoreRows
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M N : Shape} {τ β t ξ Z μ₁ H₁ : ℝ} {k : ℤ}

open YMCS.Ward.Curvature
open ScoreRows.Propagation
variable {p : Setup l τ k} {q H : ℝ} {P : Shape} {d : ℕ}
    {T : Field M → Field N} {a : Site N → Site M}
    {F : Field P → Field M} {u : Site M → Site P}

variable {Y : Field M → Field (subGrid l M d)}
    {W : Field (subGrid l M d) → Field (subGrid l M (d+1))}

theorem Direct.more (r : Direct p q H d Y) (e : Passage p q H W) :
    Direct p q H (d+1) (W ∘ Y) := by
  obtain ⟨B,V,g,h,v⟩ := r
  obtain ⟨X,x,s,u⟩ := e.stage
  let A := Function.update B d X
  let L := Function.update V (d+1) (X ∘ LocalLift.view p (V d))
  have b : A d = X := Function.update_self ..
  have a : L (d+1) = X ∘ LocalLift.view p (V d) := Function.update_self ..
  have ac (i : ℕ) (hi : i < d) : A i = B i := Function.update_of_ne hi.ne ..
  have lc (i : ℕ) (hi : i ≤ d) : L i = V i :=
    Function.update_of_ne (show i ≠ d+1 by omega) ..
  refine ⟨A,L,⟨g.small,g.strict,?_,?_,?_⟩,?_,?_⟩
  · rw [lc 0 (Nat.zero_le _)]
    exact g.start
  · intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|t
    · rw [b]
      exact x
    rw [ac i t]
    exact g.step _ t
  · intro i hi U t
    rw [lc i (Nat.le_of_lt_succ hi)]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|w
    · rw [a,b]; rfl
    rw [lc _ w,ac _ w]
    exact g.traj _ w U t
  · intro i hi o
    have k : RowAt p (samples p (A i)) (priorSite l M i o.base) o H := by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|w
      · rw [b]
        exact s o
      rw [ac _ w]
      obtain ⟨c,ct⟩ := h i w o
      exact ⟨c,ct.bound,ct.higher,ct.mass,ct.closed,ct.acts⟩
    obtain ⟨c,ct,y,j,z,m⟩ := k
    exact ⟨c,ct,y,j,z,m⟩
  intro U t
  rw [a,Function.comp_apply,← v U t]
  obtain ⟨_,c⟩ := g.read
  exact u _ ⟨_,(c d le_rfl).box U t,rfl⟩

#print axioms Direct.more
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
