import LinkBallMoment
import NoiseRatio
import LogThreshold
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}

/-- The uncut and cut processes on the same grids, with only the
pointwise implication for entry into each chosen window. Both the
fine and the coarse grid are actual periodic shapes. -/
inductive ForwardHistory (l : ℕ+) (τ r ρ : ℝ) (k : ℤ) :
    ℕ → ℝ → {N M : Shape} → Laws N → Laws M → Laws M → Prop where
  | bare (M : Shape) (B : ℝ) :
      ForwardHistory l τ r ρ k 0 B (Laws.start M B k) (Laws.start M B k) (Laws.start M B k)
  | next {n : ℕ} {N M : Shape} {B s : ℝ} {W : Laws N} {I J : Laws (fine l M)}
      (prev : ForwardHistory l τ r ρ k n (l.val*B) W I J)
      (Q : Cut l M) (h : 0 ≤ s) (eq : s = B/τ) (pass : Forward Q r ρ) :
      ForwardHistory l τ r ρ k (n+1) B W (I.out (Cut.whole l M) h) (J.out Q h)

namespace ForwardHistory
variable (h : ForwardHistory l τ r ρ k n B W X Y)
include h

lemma process : Run W X Y := by
  induction h with
  | bare => exact .start
  | next _ Q p _ _ ih => exact .step ih Q p

lemma original : W.good ∧ W.positive ∧ W.Regular := by
  induction h with
  | bare => exact ⟨Laws.initial _ _ _,Laws.actual_positive _ _ _,Laws.start_regular _ _ _⟩
  | next _ _ _ _ _ ih => exact ih

lemma unrestricted : ForwardHistory l τ r ρ k n B W X X := by
  induction h with
  | bare => exact .bare _ _
  | next _ _ p e _ ih =>
    exact .next ih (Cut.whole _ _) p e (fun _ _ _ _ => rfl)

end ForwardHistory

/-- Uniform input to a step, including the volume loss at a possible
first failure. The count is measured at that step, not at the cutoff. -/
def lost (M : Shape) (c B : ℝ) := 24*c*B - log (count M)

lemma exp_lost (M : Shape) (c B : ℝ) :
    exp (-lost M c B) = count M * exp (-(24*c*B)) := by
  rw [lost,neg_sub,sub_eq_add_neg,exp_add,exp_log (count_pos M)]

lemma count_dilation (l : ℕ+) (M : Shape) :
    count (fine l M) = (l.val:ℝ)^3 * count M := by
  have num (A : Shape) : Fintype.card (Site A) = ∏ i, (A i).val := by simp [Site]
  rw [count,count,num,num]
  simp [fine,prod_mul_distrib,Axis]

end
end YMCS.Torus.Vacuum.Forest
