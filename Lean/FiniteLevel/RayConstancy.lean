import RayPins
/-!
# Endpoint agreement from the finite mesh of multiplicities
The mesh size may depend on the rank bound.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace ConvexMesh
variable {p q M ε : ℝ} {L i : ℕ}

theorem Rounds.pin (c : Rounds p q L ε)
    (a : exp p ≤ M) (b : exp q ≤ M) (u : 0 < L) (e : 0 ≤ ε)
    (s : 512*ε*M ≤ 1) (t : 1 ≤ M) (step : 4*|q-p| * M ≤ L) :
    ∃ d : ℕ, 0 < d ∧ ∀ i ≤ L, |ray p q L i - log d| ≤ 50*ε := by
  have small (i : ℕ) (z : i+1 ≤ L) :
      |exp (ray p q L (i+1)) - exp (ray p q L i)| ≤ 1/4 := by
    refine (exp_lip (ray_exp a b u z) (ray_exp a b u (by omega))).trans ?_
    rw [ray_step,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ L),div_mul_eq_mul_div]
    exact (div_le_iff₀ (Nat.cast_pos.mpr u)).mpr (by linarith only [step])
  obtain ⟨d,v,h⟩ := c 0 (by omega)
  refine ⟨d,v,?_⟩
  intro i w
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨j,k,g⟩ := c (i+1) w
    have A := abs_le.mp (rounded_exp (ray_exp a b u (i:=i) (by omega)) e s t v (ih (by omega)))
    have B := abs_le.mp (rounded_exp (ray_exp a b u w) e s t k g)
    have D := abs_le.mp (small i w)
    have wj : j = d := eq_nat (abs_lt.mpr
      ⟨by linarith only [A,B,D],by linarith only [A,B,D]⟩)
    exact wj ▸ g

theorem Rounds.ends (c : Rounds p q L ε)
    (a : exp p ≤ M) (b : exp q ≤ M) (u : 0 < L) (e : 0 ≤ ε)
    (s : 512*ε*M ≤ 1) (t : 1 ≤ M) (step : 4*|q-p| * M ≤ L) :
    |p-q| ≤ 100*ε := by
  obtain ⟨d,_,v⟩ := c.pin a b u e s t step
  have f := v 0 (by omega)
  have g := v L le_rfl
  rw [ray_left] at f
  rw [ray_right _ _ u] at g
  exact abs_le.mpr ⟨by linarith only [abs_le.mp f,abs_le.mp g],
    by linarith only [abs_le.mp f,abs_le.mp g]⟩
end ConvexMesh

#print axioms ConvexMesh.Rounds.pin
#print axioms ConvexMesh.Rounds.ends

end FiveBox
end YMCS.Marked.FiniteLevel
