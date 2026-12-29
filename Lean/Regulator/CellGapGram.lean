import CellVacant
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

lemma absorb (B : Mat I) (h : B.PosSemidef) :
    ∃ C : Mat I, ∀ A D : Mat I, trace ((C * D * Cᴴ)ᴴ * (C * A * Cᴴ)) =
      trace (B * Dᴴ * (B * A)) := by
  obtain ⟨C,u⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [star_eq_conjTranspose] at u
  refine ⟨C,?_⟩
  intro A D
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,u,
    ← Matrix.mul_assoc _ (C*A) Cᴴ,trace_mul_comm _ Cᴴ]
  simp only [Matrix.mul_assoc]

abbrev gap (r s : ℕ) := panelWidth r s + 1 + panelWidth r s + 1

def withGaps {s : ℕ} (e : (N 2).val = gap r s) : Across N r where
  near U := beforeGap (early (r := panelWidth r s) e U)
  far U := afterGap (right (m := panelWidth r s) rfl (openAt (slices e U)))
  left := before_meas.comp (early_meas e)
  right := by
    have u := (slices_cont e).measurable
    exact after_meas.comp ((show Measurable (fun a : Ribbon N (panelWidth r s+1+panelWidth r s) =>
      right (m := panelWidth r s) (n := panelWidth r s) rfl (openAt a))
        by unfold right openAt; fun_prop).comp u)
  gram := by
    intro β p j a
    obtain ⟨J,f,d,k,F,h,_⟩ := unpaired (filled (Row N)) a
    obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := N) p j h)
    obtain ⟨C,t⟩ := absorb _ ((T.positive (μ := sides N)).pow (s+1))
    exact ⟨I,i,fun f => C * T.value (sides N) f * Cᴴ,fun f g =>
      (t _ _).trans (gap_mixed e T f g)⟩

end Plane

end Bridge

end
end YMCS.Torus
