import InvariantRadius
import UniformOverlap
import RetainedField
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


def ReachedBy (A : Field M → ℝ) (q u : ℝ) :=
  ∀ g : Frames M, (∃ V, Small q V ∧ Small q (rotate g V)) →
    ∀ W, Small u W → A (rotate g W) = A W

def SpreadRule (l : ℕ+) (M : Shape) (A : Field (fine l M) → ℝ) (q u : ℝ) :=
  ∀ V g, Small q V → Small q (rotate (N := M) g V) →
    ∀ W, Small u W → A (rotate (expand l M g) W) = A W

open Propagation.Assembly.Moving.Retained in
theorem spread_rule (p : 0 < q) (h : ReachedBy A q u) : SpreadRule l M A q u := by
  have tiny {V : Field M} (v : Small q V) : Small q (spread l V) := by
    intro e
    rw [spread]
    split
    · exact v _
    rwa [op.zero]
  intro V g m n
  exact h _ ⟨spread l V,tiny m,by rw [← spread_covariant]; exact tiny n⟩

open scoped Matrix.Norms.L2Operator in
theorem fixed_shift {g : Frames M} {V W : Field M}
    (m : Small q V) (n : Small q (rotate g V)) (w : Small u W) :
    Small (u+(q+q)) (rotate g W) := by
  intro e
  refine (op.triangle _ (rotate g V e) _).trans_lt ?_
  rw [frame_d,← add_assoc]
  refine add_lt_add ((op.triangle _ 1 _).trans_lt (add_lt_add (w e) ?_)) (n e)
  rw [deq,dist_comm,← deq]
  exact m e

def OnLinks (A : Field M → ℝ) (d : ℝ) : Prop :=
  ∀ x : Space M, Small d (lift x) → ContDiffAt ℝ ω (A ∘ lift) x

theorem along_links {A : Field M → ℝ} {F : Space M → Field M} (e : OnLinks A d)
    (p : 0 < d) (front : ∀ {V : Field M}, Small d V → Front V)
    {x : Space M} (h : FieldAt F x) (m : Small d (F x)) :
    ContDiffAt ℝ ω (fun y => A (F y)) x := by
  have c (V : Field M) (k : Small d V) : lift (Vacuum.coord V) = V :=
    funext fun j => recover V j (front k j)
  have b := e (Vacuum.coord (F x)) (by rw [c _ m]; exact m)
  refine (b.comp x (coords h (front m))).congr_of_eventuallyEq ?_
  filter_upwards [inside p h m] with y j
  exact congrArg A (c _ j).symm

end
end YMCS.Torus.Vacuum.Slice.Continuation
