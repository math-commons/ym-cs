import TorusMarkTotal
import TorusMarkDifferential
/-! Exact diagonal identity at a fixed spacing, including both parts of the clover correction. -/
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

def cost (N : Shape) (k : ℤ) (β : ℝ) :=
  β * (expectation β k (fun U : Field N => (correction U:ℂ))).re

theorem trace_balance (N : Shape) (k : ℤ) (β : ℝ) :
    (Fintype.card (Site N):ℝ) * (diagSum N k β).re + cost N k β =
      -2 * β * slope N k β := by
  let C := fun U : Field N => (correction U:ℂ)
  have h := times (density_integrable β k) (source_bounded N)
  have g : Integrable (fun U => density β k U * C U) (prior N) :=
    ((density_continuous _ _).mul
      (Complex.continuous_ofReal.comp (correction_cont N))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have e : (Fintype.card (Site N):ℂ) * diagSum N k β =
      (-2*(β:ℂ))*expectation (N:=N) β k heatSource - (β:ℂ)*expectation β k C := by
    rw [← mean_sum_Y]
    simp only [trace_split,expectation]
    have v (U : Field N) :
        density β k U * (-2*(β:ℂ)*heatSource U - (β:ℂ)*correction U) =
          -2*(β:ℂ)*(density β k U * heatSource U) - (β:ℂ)*(density β k U * C U) := by
      unfold C
      ring
    simp only [v]
    rw [integral_sub (h.const_mul _) (g.const_mul _),integral_const_mul,integral_const_mul]
    ring
  have y := congrArg Complex.re e
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
    Complex.natCast_im,Complex.sub_re,Complex.neg_re,Complex.neg_im,Complex.re_ofNat,
    Complex.im_ofNat,Complex.mul_im,zero_mul,mul_zero,sub_zero,neg_zero,add_zero] at y
  exact (add_eq_of_eq_sub y)

end YMCS.Marked.Stencil
end
