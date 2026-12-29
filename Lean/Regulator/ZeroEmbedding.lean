import MixedAngles
import RestoredIntegral
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

variable {s z : ℝ} (hs : 0 ≤ s) (rate : s ≤ r*(1/l.val))
  (root : Moment (anchor l M) (HighForm.root W.symm) r D)
  (hz : 0 ≤ z) (room : 3*D*z ≤ 1/2)


variable {Q : Lift l M}
  (f : Rows (marks l M) (rawMark l M) hr (1/2) (packed X T))
  (v : accepts hr δ Q) (tiny : δ ≤ 1/4)
  (g : Rows (fineMark (fine l M)) (fineMark (fine l M)) hr c U) (ce : c ≤ 1/4)

variable (u : InputValue M)

def coord (i : AngleSlot M) := u.atM (Finsupp.single i 1)
def atZero (l : ℕ+) :=
  TwoFields.point (0 : Slot l M → ℝ) (coord u) (by simp) (fun i => u.le _)

theorem atom_read {I : Type} (x : Value (I →₀ ℕ)) (i : I) :
    evaluate x (letter i 1) = x.atM (Finsupp.single i 1) :=
  (basis_eval x _ (1:ℂ)).trans (mul_one _)

theorem external_zero (l : ℕ+) (F : OutputSeries M) :
    evaluate (atZero u l) (subst F ext) = evaluate u F := by
  let h := le_refl (0:ℝ)
  refine AbsoluteComposition.eval (mix l M) h Set.univ (expand ∘ rawMark l M) F ext
    (fun _ => Set.mem_univ _) (outer h) _ _ ?_
  intro i
  rw [ext,atom_read,atZero,TwoFields.point,Occurrence.point]
  rfl

theorem high_zero (F : HighSeries l M) :
    evaluate (atZero u l) (subst F int) =
    evaluate (unitPoint (0 : Slot l M → ℝ) (by simp)) F := by
  let h := le_refl (0:ℝ)
  refine AbsoluteComposition.eval (mix l M) h Set.univ (markAt l M) F int
    (fun _ => Set.mem_univ _) (inner h) _ _ ?_
  intro i
  rw [int,atom_read,atZero,TwoFields.point,Occurrence.point,unitPoint,Occurrence.point]
  rfl

lemma no_noise (i : Letter l M) :
    evaluate (atZero u l) (noise W z i) = 0 := by
  rcases i with i|i
  · rw [noise,Sum.elim_inl,high_zero,whitened]
    simp [map_sum,letter_eval]
  exact map_zero _

lemma joined_zero (i : Letter l M) :
    evaluate (atZero u l) (joined W z X T i) = evaluate u (packed X T i) := by
  rw [joined,map_add,no_noise,add_zero,external_zero]

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
