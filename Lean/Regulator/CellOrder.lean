import CellFaceOrder
import CellQuote
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Rigid
variable {N M : Shape}

open Vacuum.Forest.Coupling Vacuum.Comparison Bridge.Chart
variable {β : ℝ} {K : ℤ} {j : ℕ}

lemma same_raw {V : Field N → Field M}
    (h : MeasurePreserving V (prior N) (prior M))
    (a : ∀ U, regulated β j K (V U) = regulated β j K U)
    (f : Test M) (g : Test N) (q : ∀ U, f.w (V U) = g.w U) :
    raw β K j f = raw β K j g := by
  have c := ((regulated_cont (M := M) β j K).measurable.mul f.meas).aestronglyMeasurable
    (μ := prior M)
  rw [raw,raw,← h.map_eq,integral_map h.measurable.aemeasurable]
  · simp only [a,q]
  rwa [h.map_eq]

lemma controlled (p : Order) (U : Field N) :
    regulated β j K (axisMap p U) = regulated β j K U := by
  unfold regulated determinant
  rw [polynomial_order]
  split <;> simp [det_order]

lemma input_turn (p : Order) (U : Field N) : input (axisMap p U) = rewire p (input U) := by
  funext a
  have t : turn p N (fun i => (a.1 i : ZMod (N (p i)).val)) =
      fun i => (a.1 (p.symm i) : ZMod (N i).val) := by
    funext i
    obtain ⟨j,rfl⟩ := p.surjective i
    rw [look,p.symm_apply_apply]
  exact congrArg (fun u => U (u,p a.2)) t

theorem change_axes (p : Order) (f : Probe) :
    price β K j (N ∘ p) f = price β K j N (relabel p f) := by
  refine same_raw (axis_law p) (controlled p) _ _ ?_
  intro U
  simp only [query,input_turn,relabel,Bridge.Strip.Mask.pull]

end Rigid

end
end YMCS.Torus
