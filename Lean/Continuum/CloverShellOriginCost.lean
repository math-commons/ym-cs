import CloverShellVisible
/-! One fixed tile at the origin controls every signed center on the torus, independent of the locations of the other marks. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}
variable {P Q W J : Finset (Site N)} {z : Site N} {m d : ℕ}

def originCost (N : Shape) (β : ℝ) (k : ℤ) (C : ℝ) :=
  Real.sqrt (visibleCost (footprint (0 : Site N)) β k * momentBound 1 0 C 2)

def shiftCostAt (N : Shape) (β : ℝ) (k : ℤ) (C : ℝ) :=
  Real.sqrt ((visibleCost (footprint (0 : Site N)) β k - 1) * momentBound 1 0 C 2)

theorem center_tile (g : 0 < β) (k : ℤ) (w : Wide N) (t : FaceControl N β 0 C)
    (x : Site N) (p : Label) : ‖target β k p x‖ ≤ originCost N β k C := by
  have j := visible_square g.le k (Y_continuous β (0 : Site N) p) (confined_Y w β _ _)
  have z := Real.sqrt_le_sqrt (j.trans (mul_le_mul_of_nonneg_left (cost_Y g t _ _)
    (zero_le_one.trans (visible_lower g.le k _))))
  rw [Real.sqrt_sq (norm_nonneg _)] at z
  rw [target_const β k p x 0]
  exact z

theorem shift_tile (g : 0 < β) (k : ℤ) (w : Wide N) (t : FaceControl N β 0 C)
    (x : Site N) (p : Label) : ‖target β k p x - target β 0 p x‖ ≤ shiftCostAt N β k C := by
  have j := visible_change g.le k (Y_continuous β (0 : Site N) p) (confined_Y w β _ _)
  have z := Real.sqrt_le_sqrt (j.trans (mul_le_mul_of_nonneg_left (cost_Y g t _ _)
    (sub_nonneg.mpr (visible_lower g.le k _))))
  rw [Real.sqrt_sq (norm_nonneg _)] at z
  rw [target_const β k p x 0,target_const β 0 p x 0]
  exact z

end YMCS.Marked.Shell
end
