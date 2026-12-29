import TorusMarkFlux
import TorusMarkPositive
import TorusMarkSlope
/-! Separate the diagonal sum and the explicit residual before integration. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
open YMCS.MarkedIntegral

def correction (U : Field N) :=
  ∑ x : Site N, ∑ i : Axis, residual (blades U x i) (blades U x i)

lemma correction_pos (U : Field N) : 0 ≤ correction U :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => residual_nonneg _ _

lemma trace_raw (U : Field N) :
    (∑ x : Site N, ∑ i : Axis, component (blades U x i) (blades U x i)) =
      2 * energy U - correction U := by
  unfold component correction
  simp only [sum_sub_distrib,sum_add_distrib,sum_plaquettes,two_mul]

lemma correction_cont (N : Shape) : Continuous (correction (N:=N)) := by
  have e : (correction (N:=N)) = fun U =>
      2 * energy U - ∑ x, ∑ i, component (blades U x i) (blades U x i) := by
    funext U
    rw [trace_raw,sub_sub_cancel]
  rw [e]
  exact (continuous_const.mul energy_continuous).sub
    (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => component_cont _ _ _)

theorem trace_split (β : ℝ) (U : Field N) :
    (∑ x : Site N, ∑ i : Axis, Y β U x (diag i)) =
      (-2 * (β:ℂ)) * heatSource U - (β:ℂ) * (correction U:ℂ) := by
  simp only [component_eq,← Finset.mul_sum,← Complex.ofReal_sum]
  change (β:ℂ) * ((∑ x, ∑ i, component (blades U x i) (blades U x i) : ℝ) : ℂ) = _
  rw [trace_raw,heatSource]
  push_cast
  ring

end YMCS.Marked.Stencil
end
