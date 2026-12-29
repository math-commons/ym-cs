import ShellWaves
/-!
# A single Fourier error bound for every sufficiently close compact comparison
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
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace EnergyShell
open scoped FourierTransform SchwartzMap
variable {i : Axis} {a h : ℝ} {ψ : 𝓢(ℝ, ℂ)}
def mask (n : ℕ) (t : ℝ) := if ‖freq t‖ ≤ n then 1 / ((n:ℝ)+1) else 2

lemma mask_meas (n : ℕ) : Measurable (mask n) := by
  have h : Continuous freq := by unfold freq; fun_prop
  exact Measurable.ite (measurableSet_le h.norm.measurable measurable_const)
    measurable_const measurable_const

lemma mask_le (n : ℕ) (t : ℝ) : ‖mask n t‖ ≤ 2 := by
  rw [mask,Real.norm_eq_abs]
  split
  · rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  norm_num

def errorWeight (ψ : 𝓢(ℝ, ℂ)) (n : ℕ) (t : ℝ) := mask n t * ‖weight ψ t‖

lemma error_bound (ψ : 𝓢(ℝ, ℂ)) (n : ℕ) (t : ℝ) :
    ‖errorWeight ψ n t‖ ≤ 2 * ‖weight ψ t‖ := by
  rw [errorWeight,norm_mul,norm_norm]
  exact mul_le_mul_of_nonneg_right (mask_le n t) (norm_nonneg _)

lemma error_integrable (ψ : 𝓢(ℝ, ℂ)) (n : ℕ) : Integrable (errorWeight ψ n) :=
  (weight ψ).integrable.norm.bdd_mul (mask_meas n).aestronglyMeasurable
    (ae_of_all _ (mask_le n))

theorem tail (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun n => ∫ t, errorWeight ψ n t) atTop (𝓝 0) := by
  have y : ∀ t, Tendsto (fun n => errorWeight ψ n t) atTop (𝓝 (0:ℝ)) := by
    intro t
    have v : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have g : Tendsto (fun n => mask n t) atTop (𝓝 (0:ℝ)) := by
      refine v.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_ge_atTop ‖freq t‖)] with n h
      exact (if_pos h).symm
    simpa only [errorWeight,zero_mul] using g.mul_const ‖weight ψ t‖
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F:=errorWeight ψ) (f:=fun _ => (0:ℝ)) (fun t => 2 * ‖weight ψ t‖)
    (fun n => (error_integrable ψ n).aestronglyMeasurable)
    ((weight ψ).integrable.norm.const_mul 2)
    (fun n => ae_of_all _ (error_bound ψ n)) (ae_of_all _ y)

#print axioms mask_meas
#print axioms mask_le
#print axioms error_bound
#print axioms error_integrable
#print axioms tail
end EnergyShell
end Physical
end YMCS.Marked.FiniteLevel.Flow
