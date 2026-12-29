import JointLoss
import JointPlateau

/-!
# An approximate sign reversal and doubling on the middle rectangle
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u : ℝ}
variable {H J τ : ℝ} {A M U V : ℕ → ℝ}

def leftCost (F : Box) (d : ℕ) (t : ℝ) := cost F d (2*t) t (2*t)
def rightCost (F : Box) (d : ℕ) (t : ℝ) := cost F d (2*t) (2*(2*t)) t

lemma JointChain.shifted_loss (a : Trace F) (u : JointChain F d R b₀) :
    Tendsto (fun n => middleCost F d (side R n)-leftCost F d (side R (n+1))) atTop (𝓝 0) := by
  have h := (u.losses a).2
  have j := h.add (plateau_zero d (midCap d) h)
  rw [add_zero] at j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds j ?_ ?_
  · intro n
    have p := side_pos u.pos n
    have i := mul_pos two_pos p
    dsimp only
    rw [side_succ]
    exact sub_nonneg.mpr (count_anti a p i (mul_pos two_pos i) (by linarith) d)
  intro n
  have p := side_pos u.pos n
  have i := mul_pos two_pos p
  dsimp only
  rw [side_succ]
  have t := plateau_drop a (by have := u.rank;omega : 0 < d) p i (mul_pos two_pos i)
    (le_trans (le_abs_self _) (u.bounded a n))
  dsimp only [midLoss,middleCost,midLate,leftCost]
  linarith only [t]

theorem JointChain.feedback (a : Trace F) (u : JointChain F d R b₀) :
    Tendsto (fun n => middleCost F d (side R (n+1))+2*middleCost F d (side R n)) atTop (𝓝 0) := by
  have w := (((u.square a).const_mul 2).add (u.central a)).comp (tendsto_add_atTop_nat 1)
  have j := w.add ((u.shifted_loss a).const_mul 2)
  rw [mul_zero,add_zero,add_zero] at j
  refine j.congr fun n => ?_
  change 2*mainCost F d (side R (n+1)) + nextCost F d (side R (n+1)) + _ = _
  rw [middle_eq a (side_pos u.pos (n+1))]
  unfold nextCost leftCost
  ring

#print axioms JointChain.shifted_loss
#print axioms JointChain.feedback

end YMCS.Five.Exterior.Slab.Band
