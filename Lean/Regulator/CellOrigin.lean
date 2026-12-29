import CellSlide
import CellOrder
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

open Vacuum.Forest.Coupling Vacuum.Comparison Bridge.Chart
variable {β : ℝ} {K : ℤ} {j : ℕ}

variable (v : Site N)
lemma slide_law : MeasurePreserving (slide v) (prior N) (prior N) := by
  unfold prior
  refine Bridge.preserve (by unfold slide; fun_prop) rfl (fun _ _ => rfl) ?_
  intro U
  refine ⟨fun a => U ((addr v).symm a.1,a.2),?_⟩
  funext a
  simp [slide]

lemma slide_poly (β : ℝ) (j : ℕ) (U : Field N) :
    polynomial β j (slide v U) = polynomial β j U := by
  refine Fintype.prod_equiv (addr v) _ _ fun x => ?_
  simp only [face,slide,addr_step]

theorem slide_raw (f : Test N) (g : Probe)
    (q : ∀ U, g.f (input (slide v U)) = f.w U) :
    Vacuum.Forest.Coupling.raw β K j f = price β K j N g := by
  symm
  apply same_raw (slide_law v) _ _ _ q
  intro U
  rw [regulated,slide_poly,slide_det,regulated]

end Rigid

end
end YMCS.Torus
