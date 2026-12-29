import TorusMarkTrim
import TorusMarkPrice
/-! Global absolute error at a threshold that may vary with the entire box. -/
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
open Real
variable {A B : ℝ}

theorem flexible (v : Tails k m α A) :
    ∀ᶠ β : ℝ in atTop, ∀ N : Shape, Tall m N → ∀ s : ℝ, 0 ≤ s →
      ∀ (f : Field N → ℂ) (P : ℝ), Continuous f → 0 ≤ P → (∀ U, ‖f U‖ ≤ P) →
        ‖expectation β k f - trim β k s f‖ ≤
          P * Fintype.card (Site N × Axis) * price A α s β * ratio N β k := by
  filter_upwards [v,eventually_ge_atTop 0] with β t b N h s q f P u p w
  have z : 0 ≤ price A α s β := by unfold price; positivity
  have i : absolute β k (outside N s) ≤
      Fintype.card (Site N × Axis) * (price A α s β * majorant N β k) := by
    refine (union_le β k N s).trans ?_
    have r := sum_le_sum (s:=univ) fun e _ =>
      per_face b k e z (t N h s q e).1 (t N h s q e).2
    simpa only [sum_const,card_univ,nsmul_eq_mul] using r
  refine (trim_bound u w β k s).trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left i p) (norm_nonneg _)).trans_eq ?_
  unfold ratio
  ring

end YMCS.Marked.Stencil
end
