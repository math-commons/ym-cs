import ReachRestore
/-!
# From one short strip to an arbitrarily distant third side
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Recenter
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

open Arc

def finalCost (r : ℕ) := target r + loss r (log (degree r))
def precision (r : ℕ) (R : ℝ) := expense R (finalCost r)

lemma final_nn (r : ℕ) : 0 ≤ finalCost r :=
  add_nonneg (target_nn _) (loss_nn _ (log_nonneg (degree_one _)))

lemma expense_ge (a : 4 ≤ R) (v : 0 ≤ D) : D ≤ expense R D := by
  obtain ⟨p,q⟩ := delta_bounds a v
  have h := log_nonneg ((le_div_iff₀ p).mpr (by linarith [span_small a] : 1*delta R D ≤ 2))
  exact le_add_of_nonneg_right (by positivity)

lemma precision_ge (r : ℕ) (a : 4 ≤ R) : target r ≤ precision r R :=
  (le_add_of_nonneg_right (loss_nn r (log_nonneg (degree_one _)))).trans
    (expense_ge a (final_nn _))

def Strip (F : Box) (r : ℕ) (x D : ℝ) :=
  ∀ y, 1 ≤ y → y ≤ 4 → OneSquare.score (fun t => F t x y) (r+1) 1 ≤ exp (-D)

lemma slide_score (F : Box) (r : ℕ) (x b z : ℝ) :
    OneSquare.score (fun t => tilt F r x b t z) (r+1) 1 =
    OneSquare.score (fun t => F t x (4*z)) (r+1) 1 :=
  score_shift (fun t => F t x (4*z)) (4*z*b+log (degree r)) _ _

theorem far (a : Trace F) (i : 1 ≤ x) (g : 4 ≤ R) (c : Centered F r x b)
    (k : Strip F r x (precision r R)) :
    OneSquare.score (fun t => F t x R) (r+1) 1 ≤ (1/128:ℝ)^(r+1) := by
  have w (z : ℝ) (p : 1/4 ≤ z) : ∃ X, HeatList (fun t => tilt F r x b t z) X := by
    obtain ⟨Y,u⟩ := a.lists (one_pos.trans_le i) (by linarith : 0 < 4*z)
    exact ⟨_,OneSquare.shifted u (4*z*b+log (degree r))⟩
  have v : 1/4 ≤ R/4 := by linarith
  have h : |curve (tilt F r x b) r 1 (R/4)| ≤ exp (-finalCost r) := by
    refine Arc.read g (final_nn r) (lift a i c (by linarith)) ?_ (by linarith) (by linarith)
    intro z u e
    have p : 1/4 ≤ z := by linarith
    refine (enter (w z p).choose_spec (limits c p).2).trans ?_
    rw [slide_score]
    exact k _ (by linarith) (by linarith [span_small g])
  have e := recover_score (D:=target r) (w _ v).choose_spec (limits c v).1 h
  rw [slide_score,show 4*(R/4)=R by ring,target_eq] at e
  exact e

#print axioms precision_ge
#print axioms slide_score
#print axioms far
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
