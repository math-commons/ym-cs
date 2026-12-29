import SaturatedWindow
import PredictionWindow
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


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}


lemma analytic_mean {J : Type} [Fintype J] (y : Site M) (w : J → ℂ)
    (a : J → List Dir) (b : List Dir) {U : I → Field M} (h : FieldAt U p)
    (z : 1/2 < Prediction.size (meanOf w (fun j => (links (U p)).along y (a j))))
    (i j : Color) : ContDiffAt ℝ ω (fun x => prediction (U x) y w a b i j) p := by
  let A (x : I) := avg w (fun r => ((links (U x)).along y (a r)).val)
  have m : ∀ i j, ContDiffAt ℝ ω (fun x => A x i j) p := by
    intro c d
    exact ContDiffAt.sum (s := univ) (f := fun r x =>
      w r * ((links (U x)).along y (a r)).val c d)
      fun r _ => contDiffAt_const.mul (h.path y (a r) c d)
  exact projection m z (fun x => ((links (U x)).along y b).val) i j

def GoodKernel (l : ℕ+) (d : ℝ) : Prop :=
  ∀ {N : Shape} {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
    {p : I} {U : I → Field (fine l N)}, FieldAt U p → Small d (U p) →
      FieldAt (fun x => Vacuum.predict l N (U x)) p

theorem kernel_patch (l : ℕ+) : ∃ d : ℝ, 0 < d ∧ GoodKernel l d := by
  let N₀ : Shape := fun _ => 1
  let p (a : Axis) := fun i => walks l i ++ (TreeQuotient.segment a l.val ++
    TreeQuotient.rev (walks l i))
  have f := fun a => good_mean (grid l N₀).w (grid l N₀).sum (p a)
  choose z u d using f
  refine ⟨univ.inf' univ_nonempty z,by simp [u],?_⟩
  intro N E _ _ x U h s
  rintro ⟨y,a⟩
  exact analytic_mean (Cells.start l y) (grid l N).w (p a) (TreeQuotient.segment a l.val)
    h (d a (small_mono s (inf'_le z (mem_univ a))) _)

theorem regular_distance {U : I → Field (fine l M)} {V : I → Field M}
    (j : GoodKernel l q) (m : FieldAt U p) (a : FieldAt V p)
    (g : Frames (fine l M)) (e : Small q (rotate g (U p))) :
    ContDiffAt ℝ ω (fun x => distance l M (U x) (V x)) p := by
  have h := j (rotated_regular m g) e
  have h₀ := rotated_regular h (cornersOf l M g)⁻¹
  simp only [covariance,Slice.undo] at h₀
  unfold distance
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun y _ =>
    ((a (y,i)).mul (h₀ (y,i)).rev).loss

end
end YMCS.Torus.Vacuum.Slice.Continuation
