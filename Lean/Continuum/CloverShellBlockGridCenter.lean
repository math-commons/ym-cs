import CloverShellBlockGridWeight
/-! The denominator comparison cancels the old centered mean exactly before any estimate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
variable {f g : Field M → ℂ}

def value (p : Setup l τ k) (J : Laws M) (f : Field M → ℂ) :=
  charge p J f / reducedZ p J

lemma flat_paid (p : Setup l τ k) (J : Laws M) (c : ℂ) : Paid p J (fun _ => c) :=
  (reduced_integrable p J).mul_const _

lemma flat_charge (p : Setup l τ k) (J : Laws M) (c : ℂ) :
    charge p J (fun _ => c) = reducedZ p J * c :=
  integral_mul_const _ _

theorem Relative.center (v : Relative p J I ε) (a : Paid p J f)
    (b : Paid p I f) (c : Paid p I g) (w : reducedZ p J ≠ 0) (u : reducedZ p I ≠ 0) :
    ‖value p I g - value p J f‖ ≤
      (cost p I (fun U => g U - f U) +
        ε * cost p J (fun U => f U - value p J f)) / ‖reducedZ p I‖ := by
  have t := v.weight (a.sub (flat_paid p J (value p J f))) (b.sub (flat_paid p I _))
  have r : reducedZ p J * value p J f = charge p J f := mul_div_cancel₀ _ w
  rw [charge_sub b (flat_paid _ _ _),charge_sub a (flat_paid _ _ _),
    flat_charge,flat_charge,r,sub_self,sub_zero] at t
  have h := charge_bound p I (fun U => g U - f U)
  rw [charge_sub c b] at h
  rw [le_div_iff₀ (norm_pos_iff.mpr u),← norm_mul,sub_mul,show value p I g * reducedZ p I =
    charge p I g from div_mul_cancel₀ _ u,mul_comm (value p J f)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (charge p I f) _).trans (add_le_add h t)
end MarkFlow

end YMCS.Marked.Shell
end
