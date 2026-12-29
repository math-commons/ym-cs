import CellPlanes
import CellMasks
import CellCombine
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
variable (w : Across N r)

theorem polynomial_rp (p : 0 ≤ β) (j a : ℕ) {f : Interior N r → ℂ} {c : ℝ} (u : 0 < c)
    (m : Measurable f) (v : ∀ x, ‖f x‖ ≤ c) :
    0 ≤ ∫ U, charge β j a U * f (w.near U) * conj (f (w.far U)) ∂prior N := by
  obtain ⟨b,z,rfl⟩ := separate u m v
  have g : Integrable (charge β j a) (prior N) :=
    ((Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
      (dirac_continuous.matrix_det.pow a)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  obtain ⟨I,i,A,h⟩ := w.gram p j a
  rw [combined g (w.left) (w.right)]
  have t := gram_sum (fun i => A (b i)) z
  simpa only [h] using t

end Plane

end Bridge

end
end YMCS.Torus
