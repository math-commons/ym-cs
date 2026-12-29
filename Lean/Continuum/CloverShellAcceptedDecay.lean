import CloverShellAcceptedExcess
/-! A fixed fraction of the exponential loss remains available to weight each past rejection at its own incoming coupling. -/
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
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}

open Real

lemma weighted_decay (u : Comparison.Budget) (h : u.large B) (g : (1+u.a)*B ≤ F)
    (l : 4*B ≤ F) (f : u.η = u.d/4) :
    log 2 + u.charge B + (u.cap F + u.d/16*F) ≤ u.cap B := by
  have a := u.fee_le h.1 g
  have v := mul_le_mul_of_nonneg_left l u.gap.le
  have y := mul_pos u.gap h.1
  have z := h.2
  unfold Comparison.Budget.cap
  rw [f] at v y z ⊢
  linarith only [a,v,y,z]

lemma weighted_advance (u : Comparison.Budget) {x y v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (h : u.large B) (g : (1+u.a)*B ≤ F) (l : 4*B ≤ F) (f : u.η = u.d/4)
    (inc : |log v - log w| ≤ u.charge B)
    (a : x ≤ v*exp (u.cap F)) (b : y ≤ v*exp (u.cap F)) :
    x + exp (u.d/16*F)*y ≤ w * exp (u.cap B) := by
  have r : 0 < F := (mul_pos (by norm_num) h.1).trans_le l
  have t : v*exp (u.cap F) ≤ exp (u.d/16*F) * (v*exp (u.cap F)) :=
    le_mul_of_one_le_left (mul_pos hv (exp_pos _)).le
      (Real.one_le_exp (mul_nonneg (div_nonneg u.tail (by norm_num)) r.le))
  refine (add_le_add (a.trans t) (mul_le_mul_of_nonneg_left b (exp_pos _).le)).trans ?_
  rw [← two_mul,← exp_log hv,← exp_log hw,← exp_log (by norm_num : (0:ℝ) < 2),
    ← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [(abs_le.mp inc).2,weighted_decay u h g l f]

end MarkFlow

end YMCS.Marked.Shell
end
