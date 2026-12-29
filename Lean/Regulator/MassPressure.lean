import MassGrid
import PhysicalPressure
set_option autoImplicit false
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Torus.Bridge.Chart
open Strip Plane Vacuum.Forest.Coupling Vacuum.Comparison
open YMCS.StripPrice.Cut
noncomputable section
variable {β : ℝ} {r j a b s : ℕ} {N : Shape}

open Vacuum.Forest Real
variable {D H : Shape} {z : Shape → ℝ}

lemma signed_norm (p : 0 ≤ β) (k : ℤ) (M : Shape) :
    ‖(Laws.start M β k).trace‖ = (Z M β k).re := by
  change ‖Z M β k‖ = _
  obtain ⟨u,q⟩ := strict_trace M p k
  conv_lhs => rw [u,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q]

def surplusA (β : ℝ) (k : ℤ) (D H : Shape) :=
  2*log (Z H β k).re - log (Z D β k).re

lemma heat_power (h : HeatLimit z) (f : Full (r+1) D) (d : Half (r+1) H)
    (t : Tall (2*(r+1)) N) : z N ≤ z D ^ (count N/count D) := by
  rw [← log_le_log_iff (h.1 N) (rpow_pos_of_pos (h.1 D) _),log_rpow (h.1 D)]
  exact (heat_sandwich h f d t).2

/-- The three original Wilson integrals give the physical pressure
inequality on any larger integer box, with the exact signed heat cost. -/
theorem wilson_pressure (p : 0 ≤ β) (k : ℤ) (f : Full (r+1) D) (d : Half (r+1) H)
    (t : Tall (2*(r+1)) N) :
    Pressure (Laws.start D β k) (Laws.start N β k) (count N/count D) (surplusA β k D H) := by
  refine ⟨heat_power (empty_heat_limit p k) f d t,
    heat_power (paired_heat_limit p k) f d t,?_⟩
  have h := signed_heat_limit p k
  rw [signed_norm p,signed_norm p,← log_le_log_iff
    (mul_pos (exp_pos _) (rpow_pos_of_pos (h.1 D) _)) (h.1 N),
    log_mul (exp_pos _).ne' (rpow_pos_of_pos (h.1 D) _).ne',log_exp,log_rpow (h.1 D)]
  unfold surplusA
  linarith only [(heat_sandwich h f d t).1]

end
end YMCS.Torus.Bridge.Chart
