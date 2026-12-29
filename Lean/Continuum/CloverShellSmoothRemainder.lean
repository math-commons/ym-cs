import CloverShellSmoothProduct
/-! Isolate the highest-order difference of the normalized function without estimating that term by a triangle inequality. -/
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
variable {U V : ℕ → ℂ} {α K : ℝ}

theorem product_remainder (u : Window d (s+d) h α B U) (v : Window d s (h+1) α C V) :
    ‖variation d (U*V) (h+1) s - variation d U (h+1) s * V s‖ ≤
      ((2:ℝ)^(h+1)-1)*B*C*α^(h+1) := by
  induction h generalizing B U with
  | zero =>
    rw [product_step,variation_step d 0 s U]
    have t := product_bound (v:=v.deriv) (u:=show Window d s 0 α B (shiftBy d U) by
      intro j k a
      obtain rfl : j = 0 := by omega
      obtain rfl : k = 0 := by omega
      simpa [variation,shiftBy] using u.zero)
    simp only [variation,Pi.mul_apply,add_sub_cancel_left]
    simp only [variation,Pi.mul_apply] at t
    exact t.trans_eq (by ring)
  | succ h ih =>
    have w : Window d s (h+1) α B (shiftBy d U) := by
      intro j k b
      unfold shiftBy
      rw [← variation_offset,show s+k*d+d=s+d+k*d by omega]
      exact u j k b
    rw [product_step,variation_step d (h+1) s U,add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add (ih u.deriv v.lower)
      (product_bound w v.deriv)).trans_eq ?_)
    ring

end Unpaired

end YMCS.Marked.Shell
end
