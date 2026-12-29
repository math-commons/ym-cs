import SchurMeanCost
/-!
# The residual of the actual center and high lift in their joint quadratic energy
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

section
open YMCS.Torus YMCS.Torus.Cells
open YMCS.TreeQuotient
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} (r : Schur.History (fine l M) β C) (t : 0 < τ)
include r t

variable {H : Type*} [NormedAddCommGroup H]
    {T : Fields M →+ Fields (fine l M)} {W : H →+ Fields (fine l M)}

theorem joined_diagonal
    (s : ∀ y, T y ∈ tree l M)
    (a : ∀ y, joined l M β τ C y (T y) = metric (β/l.val) (Schur.step l M τ C) y y)
    (v : ∀ b ∈ tree l M, ∃ h, W h = b)
    (w : ∀ h, joined l M β τ C 0 (W h) = ‖h‖^2) :
    Diagonal (metric β C) (metric (β/l.val) (Schur.step l M τ C)) (fun y h => T y + W h)
      (predict l M) (fun x => penalty (β/l.val/τ) x x) := by
  have hc := (Schur.history r).2.1
  have m (y) := (joined_eq (β:=β) (τ:=τ) hc y (T y)).symm.trans (a y)
  have z (y h) := (joined_low r t y (T y+W h)).trans_eq (joined_eq hc y (T y+W h))
  have f : Stationary (metric β C) (metric (β/l.val) (Schur.step l M τ C))
      (penalty (β/l.val/τ)) (predict l M) T W (tree l M) :=
    ⟨metric_energy hc, metric_energy (Schur.pos_step t hc), penalty_energy _,
      tree_meets hc, s, v, m, stationary_of_min (metric_energy hc) (penalty_energy _) m z,
      fun h => (joined_blank (τ:=τ) r (W h)).symm.trans (w h)⟩
  exact f.diagonal


end

open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open Filter
open scoped Topology
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A : YMCS.Torus.Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)
variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
variable (W : Form (Slice.bare l M τ (normalizedAction β A) 1 1))

include old ht in
theorem cost_split (x : Fields M) (w : Space2 l M) :
    penalty (β/l.val/τ) (x - predict l M (lowLift B x + highLift W w))
      (x - predict l M (lowLift B x + highLift W w)) ≤
      metric (β/l.val) (Schur.step l M τ C) x x + ‖w‖^2 := by
  have a := joined_diagonal (solved_history old) ht (low_tree B) (low_cost B old ht)
    (high_onto old W) (high_cost old W)
  rw [← a.square]
  exact le_add_of_nonneg_left (metric_nn (Schur.history (solved_history old)).2.1 _)

#print axioms joined_diagonal
#print axioms cost_split

end YMCS.Curvature.Block
