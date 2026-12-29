import CapFlight
/-!
# Plaquette operator norm bounds pass unchanged to the covariant shifts
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open WilsonFree.Layers
open Vacuum (defect)
variable {U : Field N} {ε : ℝ}

lemma scalar_identity (g : SU) :
    (1:Block) + 1 - ((g⁻¹).val + g.val) = (‖g.val - 1‖^2 : ℝ) • (1:Block) := by
  rw [trace_scalar,wilson_norm,show 2*(1-g.val.trace.re/2) = 2-g.val.trace.re by ring,
    sub_smul,two_smul]

lemma diagonal_square (g : Frames N) :
    star (Torus.diagonal g - 1) * (Torus.diagonal g - 1) =
      Matrix.diagonal (fun i : State N => ((‖(g i.1).val - 1‖^2 : ℝ):ℂ)) := by
  rw [star_sub,star_one,sub_mul,mul_sub,(diag_unit g).1,Matrix.mul_one,Matrix.one_mul,
    star_eq_conjTranspose,diagonal_star]
  have c : 1 - Torus.diagonal g⁻¹ - (Torus.diagonal g - 1) =
      1 + 1 - (Torus.diagonal g⁻¹ + Torus.diagonal g) := by abel
  rw [c]
  apply cells
  intro x y s t
  have d : cell ((1:Kernel N)+1-(Torus.diagonal g⁻¹+Torus.diagonal g)) x y s t =
      cell (1:Kernel N) x y s t + cell (1:Kernel N) x y s t -
      (cell (Torus.diagonal g⁻¹) x y s t + cell (Torus.diagonal g) x y s t) := by rfl
  rw [d,id_cell,diagonal_cell,diagonal_cell,Pi.inv_apply]
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    rw [scalar_identity]
    ext a b
    by_cases e : a = b
    · subst b; simp [cell]
    · simp [cell,diagonal_apply,one_apply,e]
  next h =>
    ext a b
    simp [cell,diagonal_apply]
    grind

lemma diagonal_small {g : Frames N} (a : 0 ≤ ε) (b : ∀ x, ‖(g x).val - 1‖ ≤ ε) :
    ‖Torus.diagonal g - 1‖ ≤ ε := by
  apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) a
  rw [sq,← CStarRing.norm_star_mul_self,diagonal_square,l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg ε)).mpr
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (b _) 2

def Cap (ε : ℝ) (U : Field N) :=
  0 ≤ ε ∧ ∀ x i j, ‖(face U x i j).val - 1‖ ≤ ε

lemma flight_difference (h : Cap ε U) (i j : Axis) :
    ‖flight U i * flight U j - flight U j * flight U i‖ ≤ ε := by
  rw [flight_pair U i j,← sub_one_mul]
  refine (norm_mul_le _ _).trans ?_
  rw [CStarRing.norm_of_mem_unitary ((unitary _).mul_mem (flight_unit U j) (flight_unit U i)),
    mul_one]
  exact diagonal_small h.1 (fun x => h.2 x i j)

end LocalDet

#print axioms LocalDet.scalar_identity
#print axioms LocalDet.diagonal_square
#print axioms LocalDet.diagonal_small
#print axioms LocalDet.flight_difference

end FiveBox
end YMCS.Marked.FiniteLevel
