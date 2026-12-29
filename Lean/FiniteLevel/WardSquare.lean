import WardSurface
import WardRotation
/-!
# Exact reduction of the finite cubic square to two Green rows
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature

open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
variable {L : ℕ+} (l : Fin 3)
variable (s : ℕ)

lemma row_flip {A : Type*} [AddCommGroup A] (v : A) (f : A → ℂ)
    (h : ∀ x, f (-x) = f x) (z : A) : row v s f (-z) = row v s f z := by
  unfold row
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show -z + j • v - i • v = -(z + i • v - j • v) by abel,h]

lemma green_row_turn (p : Equiv.Perm Axis) (z : Point L) :
    row (stepVec L (p l)) s propagator (turn L p z) = row (stepVec L l) s propagator z := by
  unfold row
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← turn_axis, ← map_nsmul, ← map_add, ← map_nsmul, ← map_sub, turn_green]

def square (L : ℕ+) (s : ℕ) : ℂ :=
  row (stepVec L 0) s (row (stepVec L 1) s (periodic L 2 2)) 0

theorem square_formula (L : ℕ+) :
    square L s =
      4 * (row (stepVec L 0) s propagator 0 -
           row (stepVec L 0) s propagator (s • stepVec L 1)) := by
  have e := green_row_turn 0 s (Equiv.swap 0 1) (0 : Point L)
  have h := green_row_turn 0 s (Equiv.swap 0 1) (s • stepVec L 1)
  simp only [Equiv.swap_apply_left, map_zero] at e
  simp only [Equiv.swap_apply_left, map_nsmul, turn_axis, Equiv.swap_apply_right] at h
  rw [square, periodic, surface_boundary, edges, edges,
    row_flip _ _ _ green_even, row_flip _ _ _ green_even, h, e]
  ring

theorem single_square (L : ℕ+) : square L 1 = (2/3) * (1 - 1/(L:ℂ)^3) := by
  simpa [square,row] using periodic_contact 2 L

#print axioms row_flip
#print axioms green_row_turn
#print axioms square_formula
#print axioms single_square

end YMCS.Curvature
