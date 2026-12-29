import TorusMarkResponse
/-! The energy insertion gives a continuous slope at every nonnegative real coupling. -/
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

def slope (N : Shape) (k : ℤ) (β : ℝ) :=
  (expectation (N:=N) β k heatSource).re

lemma slope_eq (N : Shape) (k : ℤ) (g : 0 ≤ β) :
    slope N k β = (∫ U, density β k U * heatSource U ∂prior N).re / (Z N β k).re := by
  unfold slope expectation
  conv_lhs => rw [(strict_trace N g k).1,Complex.div_ofReal_re]

theorem logarithmic (N : Shape) (k : ℤ) (g : 0 ≤ β) :
    HasDerivAt (fun t => Real.log (Z N t k).re) (slope N k β) β := by
  rw [slope_eq N k g]
  exact (raw_derivative N k β).log (strict_trace N g k).2.ne'

theorem slope_cont (N : Shape) (k : ℤ) {β : ℝ} (g : 0 < β) :
    ContinuousAt (slope N k) β := by
  have h := (derivative (times (density_integrable 0 k) (source_bounded N))
    (source_bounded N) (β:ℂ)).real_of_complex.continuousAt
  refine (h.div (raw_derivative N k β).continuousAt (strict_trace N g.le k).2.ne').congr ?_
  filter_upwards [lt_mem_nhds g] with t e
  change 0 < t at e
  simp only [Pi.div_apply,inserted_response,slope_eq N k e.le]

end YMCS.Marked.Stencil
end
