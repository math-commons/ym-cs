import WindingFaces
/-!
# Equality of the time transfer and a single unmarked lattice integral
The site and field bijections keep the degree, coupling and level fixed.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Winding
open MeasureTheory Matrix Torus.Bridge Torus.Vacuum.Forest.Coupling
open scoped ComplexConjugate
variable {S : Type} [Fintype S] [DecidableEq S] {d : Board.Steps S}
  {q n : ℕ} (w : Board.Drift d q) (m : ℤ)

omit [DecidableEq S] in
theorem all_faces (β : ℝ) (j : ℕ) (U : Field S n) :
    (Lattice.gauge (grid w m n) β j U : ℂ) = ∏ t, Board.tileWeight w m β j (ribbon U) t := by
  rw [Lattice.gauge,Fintype.prod_prod_type,Finset.prod_comm]
  simp only [Lattice.once,Complex.ofReal_mul,Complex.ofReal_prod,Board.tileWeight,
    Board.tile,bond,Fintype.prod_prod_type,area_face w m,← prod_mul_distrib,tile_face]

theorem match_charge (β : ℝ) (j r : ℕ) (U : Field S n) :
    Board.charge w m β j r (ribbon U) = Lattice.weight (grid w m n) signs β j r U := by
  rw [Board.charge,Lattice.weight,determinant,all_faces]

def regrouping (S : Type) [Fintype S] (n : ℕ) : Field S n ≃ᵐ Board.Ribbon S n where
  toFun := ribbon
  invFun := assemble
  left_inv := by
    intro U
    funext e
    rcases e with ⟨⟨x,t⟩,i⟩
    cases i using Fin.lastCases <;>
      simp only [assemble,ribbon,Fin.lastCases_last,Fin.lastCases_castSucc]
    rfl
  right_inv := restore
  measurable_toFun := (law S n).measurable
  measurable_invFun := by
    change Measurable (assemble (S:=S) (n:=n))
    apply Continuous.measurable
    apply continuous_pi
    rintro ⟨⟨x,t⟩,i⟩
    cases i using Fin.lastCases <;> simp only [assemble,Fin.lastCases_last,
      Fin.lastCases_castSucc] <;> fun_prop

theorem value (β : ℝ) (j r t : ℕ) :
    Board.value w m β j r t = Lattice.partition (grid w m (t-1)) β j r := by
  have e : MeasurePreserving (regrouping S (t-1)) (Lattice.law _)
      (Strip.periodic (Board.sides S) (Board.upright S) (t-1)) := law _ _
  rw [Board.value,← e.integral_comp',← (flat w m (t-1)).reading_eq,Lattice.reading]
  exact integral_congr_ae (Eventually.of_forall (match_charge w m β j r))

end Winding

#print axioms Winding.all_faces
#print axioms Winding.match_charge
#print axioms Winding.value

end FiveBox
end YMCS.Marked.FiniteLevel
