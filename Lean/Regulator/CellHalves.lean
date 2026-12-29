import CellSignedLaw
import CellOccupy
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

open Strip
abbrev Interior (N : Shape) (r : ℕ) := Patch (Links N) (Line N) r
variable (e : (N 2).val = r+1+r+1)

def early (U : Field N) : Interior N r :=
  left rfl (openAt (slices e U))

def late (U : Field N) : Interior N r :=
  mirror (right rfl (openAt (slices e U)))

lemma early_meas : Measurable (early e) := by
  have t := (slices_cont e).measurable
  exact (show Measurable (fun a : Ribbon N (r+1+r) => left (m := r) (n := r) rfl (openAt a))
    by unfold left openAt; fun_prop).comp t

lemma late_meas : Measurable (late e) := by
  have t := (slices_cont e).measurable
  exact mirror_meas.comp ((show Measurable (fun a : Ribbon N (r+1+r) =>
    right (m := r) (n := r) rfl (openAt a)) by unfold right openAt; fun_prop).comp t)

variable {a : ℕ} {p : 0 ≤ β} {h : Amplifies (fun z => z^a) F}

theorem mixed (T : Gate (model p j h) I) (f g : Mask (Interior N r)) :
    trace ((T.value (sides N) g)ᴴ * T.value (sides N) f) =
      ∫ U : Field N, charge β j a U * (f.f (early e U) : ℂ) * (g.f (late e U) : ℂ) ∂prior N := by
  have q : MeasurePreserving (grouping e) (prior N) (periodic (sides N) (upright N) (r+1+r)) :=
    split_law e
  rw [← T.reverse_value,← T.join rfl,T.cyclic,← q.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change (f.f (early e U) * g.f (late e U)) • (model p j h).walk (links e U) (line e U) = _
  rw [charged_identity e,Complex.real_smul,Complex.ofReal_mul]
  ring

end Plane

end Bridge

end
end YMCS.Torus
