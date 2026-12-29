import CellFloor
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

def folded (β : ℝ) (j : ℕ) (y x : Links N) :=
  ∫ v, alongBond β j y x v ∂upright N

lemma tile_real (β : ℝ) (j : ℕ) (y x : Links N) (v : Line N) :
    tile β j y x v = (alongBond β j y x v : ℂ) := by
  simp only [tile,bond,alongBond,Complex.ofReal_prod]

lemma folded_bounds (p : 0 ≤ β) (j : ℕ) (y x : Links N) :
    bondCost β N ≤ folded β j y x ∧ folded β j y x ≤ 1 := by
  have h : Continuous (fun v => alongBond β j y x v) := by
    apply continuous_finsetProd
    intro e _
    have q : Continuous (fun v : Line N => rotate src dst v⁻¹ x e * (y e)⁻¹) := by
      unfold rotate
      fun_prop
    have u := Complex.continuous_re.comp q.subtype_val.matrix_trace
    exact continuous_const.mul ((continuous_const.add ((continuous_const.mul
      (continuous_const.add (u.div_const _))).div_const _)).pow j)
  have u := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := upright N)
  unfold folded
  constructor
  · simpa using integral_mono (integrable_const _) u (fun v => (limits p j y x v).1)
  simpa using integral_mono u (integrable_const _) (fun v => (limits p j y x v).2)

end Plane

end Bridge

end
end YMCS.Torus
