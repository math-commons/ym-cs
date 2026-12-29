import CloverShellChargeVolume
/-! Use the Wilson lower comparison for the signed partition function. Measurable tests can be restricted to rare events before paying the determinant cost. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
open Torus.Vacuum.Forest.WilsonBall
variable {f : Probe} {C s : ℝ}

theorem terminal_bound (g : 0 ≤ β) (k : ℤ) (N : Shape) (f : Probe) :
    readout β k N f ≤ Real.exp (tariff k * Forest.count N) *
      onBoard (N:=N) (Torus.gauge β) f := by
  let K := Real.exp (tariff k * Forest.count N)
  have a := (query N f).weight (gauge_integrable β)
  have b := (query N f).weight (density_integrable β k).norm
  have c := (both_positive g k N).1
  have d : mass N (Torus.gauge β) ≤ ‖Z N β k‖ :=
    (pure_lower N g k).trans (Complex.re_le_norm _)
  rw [readout,expectation,norm_div,onBoard,avg_eq,← mul_div_assoc,← integral_const_mul]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) c d).trans
    (div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans ?_) c.le)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (f.pos _)]
  refine integral_mono b (a.const_mul K) fun U => ?_
  change ‖density β k U‖ * f.f (input U) ≤ K * (Torus.gauge β U * f.f (input U))
  rw [density,norm_mul,Complex.norm_real,Real.norm_of_nonneg (gauge_pos β U).le,mul_left_comm K]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (det_volume k U) (f.pos _)) (gauge_pos β U).le

lemma pure_at_most_one (g : 0 ≤ β) (N : Shape) (f : Probe) :
    onBoard (N:=N) (Torus.gauge β) f ≤ 1 := by
  rw [onBoard,avg_eq,div_le_iff₀ (both_positive g 0 N).1,one_mul]
  exact integral_mono ((query N f).weight (gauge_integrable β)) (gauge_integrable β)
    (fun U => mul_le_of_le_one_right (gauge_pos β U).le (f.hi _))

end Unpaired

end YMCS.Marked.Shell
end
