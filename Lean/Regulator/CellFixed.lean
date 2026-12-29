import CellFilled
import CellUnpaired
import CellModel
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

lemma fixed_row (v : Line N) (i : Space (Row N)) :
    turn (colour v) (filled _) i = if i = filled _ then 1 else 0 := by
  have a : (colour v⁻¹).det = 1 :=
    (LatticeTrace.temporal (fun x => (v⁻¹ x).val) (fun x => colour_data _)).1
  have z := congrArg star (fixed_col a i)
  have q := (rotation_fock (S := Base N)).inverse v
  change (turn (colour v⁻¹))ᴴ = turn (colour (v⁻¹)⁻¹) at q
  rw [inv_inv] at q
  rw [← q,conjTranspose_apply,z]
  split <;> simp

lemma fixed_layer (x : Links N) :
    M x (filled _) (filled _) = 1 :=
  fixed_entry (LatticeTrace.positive _ _ (-1) (spatial x 0) (spatial x 1) le_rfl) _

variable [DecidableEq J] {b : J}

lemma compress_p (p : 0 ≤ β) (h : Amplifies (fun z => z^r) F) (q : Keeps (filled _) b F)
    (x y : Links N) (v : Line N) (i : J) :
    (model p j h).P y x v b i = tile β j y x v * (if i = b then 1 else 0) := by
  simp only [model,temporal,step,inv_inv,Matrix.smul_apply,smul_eq_mul,q.row _ (fixed_row v)]
  rfl

lemma compress_m (p : 0 ≤ β) (h : Amplifies (fun z => z^r) F) (q : Keeps (filled _) b F)
    (x : Links N) : (model p j h).M x b b = (area β j x : ℂ) := by
  simp only [model,Matrix.smul_apply,smul_eq_mul,q.sits _ (fixed_layer x),mul_one]

end Plane

end Bridge

end
end YMCS.Torus
