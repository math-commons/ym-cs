import ShortEdges
/-!
# The exact volume budget for the unresampled grid
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}
open Corner (Edge Within)

variable {z : ℕ}
lemma entry_nn (r : ℕ) : 0 ≤ entryPrice r := by unfold entryPrice limit; positivity

lemma pad_price (r : ℕ) :
    8^3 * (3*(spanAt r:ℝ)^2)^2 * entryPrice r ≤ FiveBox.tiny := by
  unfold entryPrice limit spanAt FiveBox.tiny
  push_cast
  field_simp
  norm_num

lemma afford_short (a : Region r x y z) :
    growAt x (growAt z (growAt y (entryPrice r))) ≤ FiveBox.tiny := by
  have v : (x:ℝ)*y*z ≤ 3*(spanAt r:ℝ)^2 := by exact_mod_cast a.2.2.2
  refine le_trans ?_ (pad_price r)
  have h := pow_le_pow_left₀ (by positivity) v 2
  have q := mul_le_mul_of_nonneg_right h (entry_nn r)
  unfold growAt
  linarith only [q]


theorem grid_short
    (a : Local F (FiveBox.bulk F) (exp (FiveBox.offset F)) (entryPrice r) 3)
    (c : CyclicLogs F) (b : PowerLines F) : GridNear F r := by
  intro x y z h
  have full := afford_short h
  obtain ⟨p,q,t,_⟩ := h
  have m := entry_nn r
  have n := m.trans (grows q m)
  have j := n.trans (grows t n)
  have mid := (grows p j).trans full
  have low := (grows t n).trans mid
  refine (extend_line b p q t full ?_).trans full
  intro i u
  rw [primed_turn c u.pos q t]
  apply extend_line b t u.pos q mid
  intro d v
  rw [primed_turn c v.pos u.pos q]
  apply extend_line b q v.pos u.pos low
  exact fun w e => a w d i e.1 v.1 u.1 e.2 v.2 u.2


#print axioms pad_price
#print axioms grid_short

end YMCS.Marked.FiniteLevel.WindowTest
