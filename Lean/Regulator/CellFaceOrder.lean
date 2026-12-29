import CellSwap
import CellFaces
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Rigid
open WilsonFree
variable {N M : Shape}

open Vacuum.Forest.Coupling
lemma triangle (w : Axis → Axis → ℝ) (h : ∀ i j, w i j = w j i)
    (a b c : Axis) (e : a ≠ b) (f : a ≠ c) (g : b ≠ c) :
    w a b * (w b c * w c a) = w 0 1 * (w 1 2 * w 2 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact (e rfl).elim | exact (f rfl).elim | exact (g rfl).elim |
      (simp only [Fin.reduceFinMk,h] <;> ring)

lemma cycle (w : Axis → Axis → ℝ) (h : ∀ i j, w i j = w j i) (p : Order) :
    (∏ i : Axis, w (p (i+1)) (p (i+2))) = ∏ i : Axis, w (i+1) (i+2) := by
  rw [Fin.prod_univ_succ,Fin.prod_univ_two,Fin.prod_univ_succ,Fin.prod_univ_two]
  change w (p 1) (p 2) * (w (p 2) (p 0) * w (p 0) (p 1)) =
    w 1 2 * (w 2 0 * w 0 1)
  rw [triangle w h _ _ _ (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide))]
  ring

lemma face_map (p : Order) (U : Field N) (x : Site (N ∘ p)) (i j : Axis) :
    face (axisMap p U) x i j = face U (turn p N x) (p i) (p j) := by
  simp only [face,mapped,advance]

lemma polynomial_order (p : Order) (U : Field N) (β : ℝ) (j : ℕ) :
    polynomial β j (axisMap p U) = polynomial β j U := by
  refine Fintype.prod_equiv (turn p N) _ _ fun x => ?_
  simp only [face_map]
  exact cycle (fun a b => plaquette β j (face U (turn p N x) a b))
    (Bridge.Plane.face_reverse β j U _) p

end Rigid

end
end YMCS.Torus
