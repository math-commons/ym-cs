import CloverShellSmoothDecay
/-! Every order of longitudinal finite differences of the scaled marked trace has a power gain. -/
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
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {w l h : ℕ} {ρ X Y : ℝ}
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {T A : Mat I}
open Torus.Bridge

def flux (T A : Mat I) (ρ : ℝ) (m : ℕ) := (A*T^m).trace / (ρ:ℂ)^m

lemma flux_variation (F : Cut.Frame T) (A : Mat I) (ρ : ℝ) (m d h : ℕ) :
    variation d (flux T A ρ) h m =
      ∑ j, (F.Uᴴ*A*F.U) j j * (((F.e j/ρ)^m*(1-(F.e j/ρ)^d)^h:ℝ):ℂ) := by
  have e : flux T A ρ =
      fun s => ∑ j, (F.Uᴴ*A*F.U) j j * (((F.e j/ρ)^s:ℝ):ℂ) := funext fun s => heat_sum F A s ρ
  rw [e,variation_sum (fun j s => (F.Uᴴ*A*F.U) j j * (((F.e j/ρ)^s:ℝ):ℂ))]
  refine sum_congr rfl fun j _ => ?_
  rw [variation_mul (fun s => (((F.e j/ρ)^s:ℝ):ℂ)),variation_geometric]

theorem flux_decay (F : Cut.Frame T) (p : 0 < ρ) (u : 0 < w)
    (q : (T^w).trace.re = ρ^w) (a : w+w*h ≤ m) (A : Mat I) (d : ℕ) :
    (w:ℝ)^h * ‖variation d (flux T A ρ) h m‖ ≤ ‖A‖ * (d:ℝ)^h := by
  rw [flux_variation F]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (w:ℝ)^h)).trans ?_
  conv_rhs => rw [← mul_one (‖A‖ * (d:ℝ)^h),← heat_prob F p q]
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have b := entry_op (F.Uᴴ * A * F.U) j j
  rw [CStarRing.norm_mul_mem_unitary _ (frame_unit F),
    CStarRing.norm_mem_unitary_mul _ (frame_star F)] at b
  have v := high_decay (div_nonneg (F.nn j) p.le) (heat_unit F p u q j) a d
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm, mul_assoc ‖A‖]
  exact mul_le_mul b v (by positivity) (norm_nonneg _)

end Unpaired

end YMCS.Marked.Shell
end
