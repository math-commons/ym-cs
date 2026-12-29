import CloverShellLayoutSides
/-! Extract a strict geometric price for one marked time interval from the filled array. -/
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

lemma price_root (a : 1 ≤ (w:ℝ)) (k : 0 ≤ C)
    (g : t ≤ C) (h : u ≤ C) (y : v ≤ C)
    (l : X^(w^2) ≤ Real.exp ((w:ℝ)^3 * Y) * Real.exp (t + (w:ℝ)*u)) :
    X * Real.exp v < Real.exp (Y + (3*C+1)) ^ w := by
  by_contra! e
  have h₀ := (pow_le_pow_left₀ (by positivity) e (w^2))
  rw [mul_pow] at h₀
  have z := h₀.trans (mul_le_mul_of_nonneg_right l (pow_nonneg (Real.exp_pos _).le _))
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp] at z
  push_cast at z
  have a₂ := one_le_mul_of_one_le_of_one_le a a
  have a₃ := one_le_mul_of_one_le_of_one_le a₂ a
  have b₀ : t ≤ (w:ℝ)^3*C := g.trans (le_mul_of_one_le_left k (by simpa [pow_succ] using a₃))
  have b₁ : (w:ℝ)*u ≤ (w:ℝ)^3*C := by
    rw [pow_succ,mul_comm ((w:ℝ)^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans
      (le_mul_of_one_le_left k (by rw [sq]; exact a₂))) (by positivity)
  have b₂ : (w:ℝ)^2*v ≤ (w:ℝ)^3*C := by
    rw [pow_succ _ 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (y.trans (le_mul_of_one_le_left k a)) (by positivity)
  linarith only [z,b₀,b₁,b₂,a₃]

end Unpaired

end YMCS.Marked.Shell
end
