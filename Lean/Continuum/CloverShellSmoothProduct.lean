import CloverShellSmoothWindow
/-! Leibniz estimates for an arbitrary finite difference of a product, before any averaging. -/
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

lemma variation_add (d h s : ℕ) (f g : ℕ → ℂ) :
    variation d (fun s => f s+g s) h s = variation d f h s + variation d g h s := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih => simp only [variation,ih]; ring

lemma variation_step (d h s : ℕ) (U : ℕ → ℂ) :
    variation d U (h+1) s = variation d (diff d U) h s := by
  unfold diff
  rw [variation_sub d h _ U (fun t => U (t+d)),← variation_offset]
  rfl

lemma product_step (d h s : ℕ) (U V : ℕ → ℂ) :
    variation d (U*V) (h+1) s = variation d (diff d U*V) h s +
      variation d (shiftBy d U*diff d V) h s := by
  have q : diff d (U*V) = fun t => (diff d U*V) t + (shiftBy d U*diff d V) t := by
    funext t
    simp only [diff,Pi.mul_apply,shiftBy]
    ring
  rw [variation_step,q,variation_add]

theorem product_bound (u : Window d s h α B U) (v : Window d s h α C V) :
    ‖variation d (U*V) h s‖ ≤ (2:ℝ)^h * B*C*α^h := by
  induction h generalizing U V B C with
  | zero =>
    simp only [variation,pow_zero,one_mul,mul_one,Pi.mul_apply,norm_mul]
    exact mul_le_mul u.zero v.zero (norm_nonneg _) ((norm_nonneg _).trans u.zero)
  | succ h ih =>
    rw [product_step]
    refine (norm_add_le _ _).trans ((add_le_add (ih u.deriv v.lower)
      (ih u.shift v.deriv)).trans_eq ?_)
    ring

end Unpaired

end YMCS.Marked.Shell
end
