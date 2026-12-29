import WilsonRidgeBend
/-!
# Midpoint controls at arbitrary stride and arbitrary parity
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Time
open scoped ComplexOrder
variable (C : Spatial N) (e : EvenBox N) (f : 1 ≤ β)


include e f in
theorem normAt_mid (u d : ℤ) (g : 0 ≤ u) (h : u < (N 2).val)
    (c : 0 ≤ u+d+d) (w : u+d+d < (N 2).val) :
    2*normAt β k C (u+d) ≤ normAt β k C u + normAt β k C (u+d+d) := by
  let x := u/2
  let W := ![move x once, move (x+d) once]
  have r : ∀ i : Fin 2, Front N (W i) := by
    intro i
    fin_cases i
    · exact once_front (by dsimp [x]; omega) (by dsimp [x]; omega)
    exact once_front (by dsimp [x]; omega) (by dsimp [x]; omega)
  have p := midpoint (even_odd_form k (mark C) e f W r (d:=u%2) (by omega))
  change 2 * (pair β k (mark C) (move x once) (move (u%2) (move (x+d) once))).re ≤
    (pair β k (mark C) (move x once) (move (u%2) (move x once))).re +
    (pair β k (mark C) (move (x+d) once) (move (u%2) (move (x+d) once))).re at p
  simp only [ridge_offset] at p
  rw [show x+(x+d)+u%2=u+d by dsimp [x]; omega,show x+x+u%2=u by dsimp [x]; omega,
    show x+d+(x+d)+u%2=u+d+d by dsimp [x]; omega] at p
  unfold normAt
  rw [← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right p (sq_nonneg _)

#print axioms normAt_mid
end YMCS.Torus.WilsonLoop.Profile
