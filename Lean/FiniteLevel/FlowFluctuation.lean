import FlowTrial
/-!
# Second derivatives from the signed second moment with the true phase
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}

def second (N : Shape) (k : ℤ) (β : ℝ) :=
    (expectation (N:=N) β k (fun U => (Torus.energy U:ℂ)^2)).re

def fluctuation (N : Shape) (k : ℤ) (β : ℝ) := second N k β - (energySum k N β)^2

theorem second_raw (N : Shape) (k : ℤ) (β : ℝ) :
    HasDerivAt (fun t => (∫ U, density t k U * heatSource U ∂prior N).re)
      (∫ U, density β k U * (Torus.energy U:ℂ)^2 ∂prior N).re β := by
  have h := (MarkedIntegral.derivative (MarkedIntegral.times (density_integrable 0 k)
    (source_bounded N)) (source_bounded N) (β:ℂ)).real_of_complex
  simp only [inserted_response] at h
  have e : MarkedIntegral.response (prior N)
      (fun U => density 0 k U * heatSource U * heatSource U) heatSource β =
      ∫ U, density β k U * (Torus.energy U:ℂ)^2 ∂prior N := by
    unfold MarkedIntegral.response
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only
    rw [mul_assoc (density _ _ _),mul_right_comm,tilt_identity]
    simp [heatSource,sq]
  rw [e] at h
  exact h

theorem slope_derivative (N : Shape) (k : ℤ) (p : 0 < β) :
    HasDerivAt (Stencil.slope N k) (fluctuation N k β) β := by
  have z := (strict_trace N p.le k).2
  have a := (second_raw N k β).div (raw_derivative N k β) z.ne'
  rw [fluctuation,← neg_sq,← negative,slope_eq _ _ p.le,second,expectation]
  conv => enter [2,1]; rw [(strict_trace N p.le k).1,Complex.div_ofReal_re]
  convert a.congr_of_eventuallyEq (f₁:=Stencil.slope N k)
    (by filter_upwards [lt_mem_nhds p] with t u using slope_eq N k (le_of_lt u)) using 1 <;> try rfl
  field_simp

#print axioms second_raw
#print axioms slope_derivative

end YMCS.Marked.FiniteLevel.Flow
