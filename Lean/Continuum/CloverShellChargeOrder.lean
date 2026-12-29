import CloverShellChargeLimit
/-! Changing the time axis can conjugate the charge. Real probes leave the modulus unchanged. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical MatrixOrder ComplexOrder
open Matrix Torus.Bridge Torus.Bridge.Plane Torus.Bridge.Chart Torus.Bridge.Strip
open Torus.Vacuum Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open YMCS.StripPrice YMCS.StripPrice.Cut
namespace Unpaired
variable {i r j l s m d b : ℕ} {f : Probe}
variable {I J : Type} [Fintype I] [Fintype J]

lemma entry_order (p : Rigid.Order) (f : Probe) :
    entry β l j (N ∘ p) f = entry β l j N (relabel p f) := by
  obtain ⟨b,h⟩ := Rigid.partner_order (N := N) p
  have law := Rigid.axis_law (N := N) p
  rw [entry,entry,signed_order]
  congr 1
  rw [rawZ,rawZ,← law.map_eq, integral_map law.measurable.aemeasurable]
  · cases b
    · simp only [Plane.charge,Rigid.polynomial_order,h,Rigid.partner,Bool.false_eq_true,if_false,
        Rigid.input_turn,relabel,Mask.pull]
    have e : (fun U : Field N => Plane.charge β j l (Rigid.axisMap p U) *
          (f.f (input (Rigid.axisMap p U)) : ℂ)) =
        fun U => conj (Plane.charge β j l U * ((relabel p f).f (input U) : ℂ)) := by
      funext U
      simp [Plane.charge,Rigid.polynomial_order,h,Rigid.partner,Rigid.input_turn,relabel,Mask.pull]
    rw [e,integral_conj,Complex.norm_conj]
  · rw [law.map_eq]
    exact (measurable_raw _ _ _ _ _).aestronglyMeasurable

lemma read_order (h : 0 ≤ β) (k : ℤ) (p : Rigid.Order) (f : Probe) :
    readout β k (N ∘ p) f = readout β k N (relabel p f) :=
  tendsto_nhds_unique (entry_limit h k _ _)
    ((entry_limit h k _ _).congr fun _ => (entry_order p f).symm)

end Unpaired

end YMCS.Marked.Shell
end
