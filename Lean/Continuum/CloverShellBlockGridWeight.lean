import CloverShellBlockGridCap
/-! Relative signed control applies directly to integrable blocked insertions, without a supremum bound. -/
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

def Paid (p : Setup l τ k) (J : Laws M) (f : Field M → ℂ) :=
  Integrable (fun U => reducedAt p J U * f U) (prior M)

def charge (p : Setup l τ k) (J : Laws M) (f : Field M → ℂ) :=
  ∫ U, reducedAt p J U * f U ∂prior M

def cost (p : Setup l τ k) (J : Laws M) (f : Field M → ℂ) :=
  ∫ U, ‖reducedAt p J U * f U‖ ∂prior M

lemma Relative.weight (v : Relative p J I ε) (b : Paid p J f) (c : Paid p I f) :
    ‖charge p I f - charge p J f‖ ≤ ε * cost p J f := by
  unfold Paid at b c
  rw [charge,charge,← integral_sub c b,cost,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (c.sub b).norm
    (b.norm.const_mul _) fun U => ?_)
  simp only [← sub_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (v U) (norm_nonneg _)

lemma Paid.sub (a : Paid p J f) (b : Paid p J g) :
    Paid p J (fun U => f U - g U) := by
  unfold Paid
  simp only [mul_sub]
  exact Integrable.sub a b

lemma charge_sub (a : Paid p J f) (b : Paid p J g) :
    charge p J (fun U => f U - g U) = charge p J f - charge p J g := by
  simp only [charge,mul_sub]
  exact integral_sub a b

lemma charge_bound (p : Setup l τ k) (J : Laws M) (f : Field M → ℂ) :
    ‖charge p J f‖ ≤ cost p J f :=
  norm_integral_le_integral_norm _
end MarkFlow

end YMCS.Marked.Shell
end
