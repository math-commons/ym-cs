import CloverShellBlockGridNoDivision
/-! A zero-mean fine insertion has accepted signed integral bounded by its own rejected part. -/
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
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
variable {N₂ : Shape} {A₂ : Channel N₂ M} {β₂ : ℝ} {T₂ : Field N₂ → ℂ}

lemma Active.zero_charge (a : Active p A β J) (h : Continuous T)
    (z : Z N β k ≠ 0) (x : expectation β k T = 0) :
    ‖MarkFlow.charge p J (conditional A β k T)‖ ≤ omitCost A p.r₀ β k T / ‖J.a 1‖ := by
  have b := a.estimate h
  rw [x,zero_sub,norm_neg,norm_mul,norm_div,div_mul_eq_mul_div] at b
  rw [le_div_iff₀ (norm_pos_iff.mpr a.origin),mul_comm]
  exact (div_le_div_iff_of_pos_right (norm_pos_iff.mpr z)).mp b

lemma Relative.charges (a : Active p A β J) (b : Active p A₂ β₂ I)
    (r : Relative p J I ε) (h : Continuous T) (w : Continuous T₂) :
    ‖charge p I (conditional A₂ β₂ k T₂) - charge p J (conditional A β k T)‖ ≤
      cost p I (fun U => conditional A₂ β₂ k T₂ U - conditional A β k T U) +
      ε * cost p J (conditional A β k T) := by
  have u := r.admit_paid (a.paid h) (conditional_meas A β k h)
  have t := charge_bound p I (fun U => conditional A₂ β₂ k T₂ U - conditional A β k T U)
  rw [charge_sub (b.paid w) u] at t
  exact (norm_sub_le_norm_sub_add_norm_sub _ (charge p I (conditional A β k T)) _).trans
    (add_le_add t (r.weight (a.paid h) u))
end MarkFlow

end YMCS.Marked.Shell
end
