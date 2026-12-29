import CellFixed
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

open WilsonSlice TimeCycle
open scoped Kronecker

namespace Plane
open Vacuum.Forest.Coupling
variable {N : Shape} {n j r : ℕ} {β : ℝ} {F : AllMat (Row N) → Mat J}

def floorCost (β : ℝ) (N : Shape) := Real.exp (-(2*β)) ^ Fintype.card (Base N)
def bondCost (β : ℝ) (N : Shape) := Real.exp (-(2*β)) ^ Fintype.card (Edge N)

lemma floor_low (β : ℝ) (N : Shape) : 0 < floorCost β N := by unfold floorCost; positivity
lemma bond_low (β : ℝ) (N : Shape) : 0 < bondCost β N := by unfold bondCost; positivity

lemma one_lower (p : 0 ≤ β) (j : ℕ) (U : SU) :
    Real.exp (-(2*β)) ≤ plaquette β j U := by
  have h := (shift_bounds U).1
  exact le_mul_of_one_le_right (Real.exp_pos _).le
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

lemma area_lower (p : 0 ≤ β) (j : ℕ) (X : Links N) : floorCost β N ≤ area β j X := by
  unfold area floorCost
  rw [← card_univ,← prod_const]
  exact prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun _ _ => one_lower p j _)

def alongBond (β : ℝ) (j : ℕ) (y x : Links N) (v : Line N) :=
  ∏ i, plaquette β j (rotate src dst v⁻¹ x i * (y i)⁻¹)

lemma limits (p : 0 ≤ β) (j : ℕ) (y x : Links N) (v : Line N) :
    bondCost β N ≤ alongBond β j y x v ∧ alongBond β j y x v ≤ 1 := by
  unfold alongBond bondCost
  rw [← card_univ,← prod_const]
  exact ⟨prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun _ _ => one_lower p j _),
    prod_le_one (fun _ _ => (plaquette_pos p j _).le) (fun _ _ => plaquette_bound p j _)⟩

end Plane

end Bridge

end
end YMCS.Torus
