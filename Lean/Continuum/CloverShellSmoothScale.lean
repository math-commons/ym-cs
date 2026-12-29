import CloverShellSmoothTrace
/-! Include the width of the marked transfer interval in the partition normalization. -/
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

lemma variation_local {F G : ℕ → ℂ} (d h m : ℕ) (t : ∀ s ≥ m, F s = G s) :
    variation d F h m = variation d G h m := by
  induction h generalizing m with
  | zero => exact t m le_rfl
  | succ h ih =>
    rw [variation,variation,ih m t,ih (m+d) (fun s b => t s (by omega))]

lemma variation_offset (F : ℕ → ℂ) (d h m l : ℕ) :
    variation d F h (m+l) = variation d (fun s => F (s+l)) h m := by
  induction h generalizing m with
  | zero => rfl
  | succ h ih =>
    rw [variation,variation,ih m,show m+l+d=m+d+l by omega,ih (m+d)]

theorem flux_scale (F : Cut.Frame T) (p : 0 < ρ) (u : 0 < w)
    (q : (T^w).trace.re = ρ^w) (a : w+w*h ≤ m) (A : Mat I) (d l : ℕ) :
    (w:ℝ)^h * ‖variation d (fun s => (A*T^s).trace / (ρ:ℂ)^(s+l)) h m‖ ≤
      (‖A‖/ρ^l) * (d:ℝ)^h := by
  have z : (fun s => (A*T^s).trace / (ρ:ℂ)^(s+l)) =
      fun s => ((ρ:ℂ)^l)⁻¹ * flux T A ρ s := by
    funext s
    rw [flux,pow_add,← div_div,div_eq_inv_mul]
  rw [z,variation_mul (flux T A ρ),norm_mul,norm_inv,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg p.le,mul_left_comm,div_eq_inv_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (flux_decay F p u q a A d) (by positivity)

end Unpaired

end YMCS.Marked.Shell
end
