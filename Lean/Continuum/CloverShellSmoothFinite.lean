import CloverShellSmoothDivision
/-! Normalize the longitudinal finite differences of the full signed clover mean, with no mesh-dependent denominator remaining. -/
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

theorem normal_mean (g : 0 ≤ β) (t : 0 < i) (q : stripCap β l i m b B)
    (e : 8+(2*i+2*i*h) ≤ s) (a : 7 ≤ m) (c : 7 ≤ b) (p : Label)
    (y : 0 < D) (u : ∀ j ≤ h, D ≤ ‖pay β l m b (2*i) (s+j*d)‖) :
    Window d s h (d/(2*i:ℕ):ℝ) (quotientCost (amplitude B) 2 D h)
      (meanAt β l m b p) := by
  refine divide_window y (by positivity) u (window_of_power (by omega) ?_)
    (window_of_power (by omega) ?_)
  · intro j v z w
    have := Nat.mul_le_mul_left (2*i) v
    exact high_mean g t q (by omega) a c p d
  intro j v z w
  have := Nat.mul_le_mul_left (2*i) v
  exact high_empty g t l m b d (by omega)

end Unpaired

end YMCS.Marked.Shell
end
