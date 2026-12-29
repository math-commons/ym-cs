import CloverShellInteriorGates
/-! Each inward step improves the tail bound by a factor of at least two. -/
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
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}

lemma log_half (hl : 2 ≤ l.val) (a : 0 < F) (b : 1 ≤ P) :
    2*exp (-(P*log (l.val*F))) ≤ exp (-(P*log F)) := by
  have h : (2:ℝ) ≤ l.val := by exact_mod_cast hl
  have i : (0:ℝ) < l.val := by positivity
  have e := log_le_log (by norm_num : (0:ℝ) < 2) h
  have g := le_mul_of_one_le_left (log_nonneg (by linarith only [h] : 1 ≤ (l.val:ℝ))) b
  rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_add,exp_le_exp,log_mul i.ne' a.ne']
  linarith only [e,g]

lemma trade_pair {c f d u x : ℝ} (e : 2*f ≤ c)
    (i : u ≤ 4*(f*d*x)) {z : ℝ} (h : z ≤ c*d*x + (0+c*d*x))
    (a : 0 ≤ d) (b : 0 < x) :
    u + z ≤ 4*(c*d*x) := by
  linarith only [i,h,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e a) b.le]

end MarkFlow

end YMCS.Marked.Shell
end
