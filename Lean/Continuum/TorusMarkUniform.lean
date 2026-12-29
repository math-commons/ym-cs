import TorusMarkComponent
/-! A volume-independent bound for every bare clover and its exact dependence on spacing. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}


theorem component_le (A B : Corners → SU) : |component A B| ≤ 1 := by
  have h (P Q : SU) :
      |halfTrace P * halfTrace Q - halfTrace (P⁻¹ * Q)| ≤ 1 := by
    have u := trace_pair P Q
    obtain ⟨x,y⟩ := abs_le.mp (half_bounds (P*Q))
    obtain ⟨z,w⟩ := abs_le.mp (half_bounds (P⁻¹*Q))
    exact abs_le.mpr ⟨by linarith only [u,x,w],by linarith only [u,y,z]⟩
  have v := Finset.abs_sum_le_sum_abs
    (fun s => ∑ t, (halfTrace (A s) * halfTrace (B t) - halfTrace ((A s)⁻¹*B t))) univ
  have u := v.trans (sum_le_sum fun s _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun t _ => h (A s) (B t)))
  rw [joined,abs_mul] at u
  norm_num [Corners] at u
  linarith

theorem Y_bound (g : 0 ≤ β) (U : Field N) (x : Site N) (p : Label) :
    ‖Y β U x p‖ ≤ β := by
  rw [component_eq,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg g,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_right g (component_le _ _)

theorem scaled_bound (t : 0 < a) (u : 0 < g) (U : Field N) (x : Site N) (p : Label) :
    ‖Y (beta g a) U x p / (a:ℂ)^3‖ ≤ 4/(g*a^4) := by
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg t.le]
  refine (div_le_div_of_nonneg_right (Y_bound (show 0 ≤ beta g a by
    unfold beta; positivity) U x p) (by positivity : 0 ≤ a^3)).trans_eq ?_
  unfold beta
  field_simp

end YMCS.Marked.Stencil
end
