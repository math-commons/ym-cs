import SignedFiveJetMul
/-! Constant multipliers, and growth in the number of differentiations. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

lemma BJet.scale (a : BJet s D h K f) (z : ℂ) :
    BJet s D h (‖z‖*K) (fun x => z*f x) := by
  induction h generalizing K f with
  | zero =>
    intro x e
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (a _ e) (norm_nonneg _)
  | succ h ih =>
    obtain ⟨p,u,d,l⟩ := a
    refine ⟨fun x e => ?_,fun x => z*u x,fun x t => (d x t).const_mul z,?_⟩
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (p _ e) (norm_nonneg _)
    rw [mul_assoc]
    exact ih l

def derivBill (K : ℝ) : ℕ → ℝ
  | 0 => K
  | h+1 => K + 6*(2^h * derivBill K h * derivBill K h + derivBill K h)

lemma deriv_pos (u : 0 ≤ K) (h : ℕ) : 0 ≤ derivBill K h := by
  induction h with
  | zero => exact u
  | succ h ih => rw [derivBill]; positivity

lemma deriv_base (u : 0 ≤ K) (h : ℕ) : K ≤ derivBill K h := by
  cases h with
  | zero => exact le_rfl
  | succ h =>
    have a := deriv_pos u h
    rw [derivBill]
    exact le_add_of_nonneg_right (by positivity)

end YMCS.Marked.Shell.LocalPhase
end
