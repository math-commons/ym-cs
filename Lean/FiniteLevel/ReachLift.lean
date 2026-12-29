import ReachCenter
/-!
# The new normalization still admits holomorphic Newton coefficients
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
lemma column (a : Trace F) (i : 1 ≤ x) (c : Centered F r x b)
    (j : 1 ≤ t) (h : 1 < R) :
    Lifts R 1 (fun z => exp (tilt F r x b t z)) := by
  obtain ⟨Y,w⟩ := turn_heat a (one_pos.trans_le j) (one_pos.trans_le i)
  have e := OneSquare.shifted (Plateau.heat_twice (Plateau.heat_twice w)) (4*t*b)
  have s : (fun z => exp (tilt F r x b t z)) =
      (fun z => exp ((F t x (2*(2*z))-z*(4*t*b))-t*log (degree r))) := by
    funext z
    unfold tilt
    ring_nf
  rw [s]
  refine lifts_discount e h _ ?_
  intro z u
  have v := (limits c u).2
  unfold tilt at v
  have p := scale_bound a i j (by linarith : 0 < 4*z)
  rw [show 2*(2*z) = 4*z by ring]
  linarith only [p,mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans j) v]

lemma lift (a : Trace F) (i : 1 ≤ x) (c : Centered F r x b) (h : 1 < R) :
    Lifts R 1 (curve (tilt F r x b) r 1) := by
  unfold curve wedge
  refine lifts_coeff (P:=fun z m => exp (tilt F r x b (m*1) z)) ?_ r
  intro m j
  rw [mul_one]
  exact column a i c (by exact_mod_cast j) h

#print axioms column
#print axioms lift
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
