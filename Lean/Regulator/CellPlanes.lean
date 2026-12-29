import CellHalves
import CellFilled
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

/-- Each polynomial measure gives a Gram form for the two insertions.
No relationship between the matrix spaces at different degrees is used. -/
structure Across (N : Shape) (r : ℕ) where
  near : Field N → Interior N r
  far : Field N → Interior N r
  left : Measurable near
  right : Measurable far
  gram : ∀ {β : ℝ}, 0 ≤ β → ∀ j a : ℕ,
    ∃ (I : Type) (_ : Fintype I) (A : Mask (Interior N r) → Mat I), ∀ f g,
      trace ((A g)ᴴ * A f) =
      ∫ U, charge β j a U * ((f.f (near U)) : ℂ) * ((g.f (far U)) : ℂ) ∂prior N

def cuts (e : (N 2).val = r+1+r+1) : Across N r where
  near := early e
  far := late e
  left := early_meas e
  right := late_meas e
  gram := by
    intro β p j a
    obtain ⟨J,f,d,k,F,h,_⟩ := unpaired (filled (Row N)) a
    obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := N) p j h)
    exact ⟨I,i,T.value (sides N),mixed e T⟩

lemma link_halves (e : (N 2).val = r+1+r+1) (U : Field N) :
    (cuts e).near U = early e U ∧ (cuts e).far U = late e U := ⟨rfl,rfl⟩

end Plane

end Bridge

end
end YMCS.Torus
