import CloverShellAcceptedVolume
/-! Allow a residual amplitude at zeros when converting a conditional second moment to an exponentially discounted tail. -/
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
variable {Y : Field N → ℂ} {f : Comparison.Test N}

lemma tail_quad {x y r w : ℝ} (u : 0 < K) (a : 0 ≤ y) (b : 0 ≤ w)
    (z : (max (x-r) 0)^2 ≤ w*y) (v : 0 ≤ r) :
    max (x-K*y) 0 ≤ r + w/(4*K) := by
  have k : 0 < 4*K := by positivity
  have d := div_nonneg b k.le
  refine max_le ?_ (add_nonneg v d)
  rw [← sub_le_iff_le_add',le_div_iff₀ k]
  by_cases s : y = 0
  · subst y
    rw [mul_zero] at z
    have h : max (x-r) 0 = 0 := by nlinarith [sq_nonneg (max (x-r) 0)]
    apply le_trans _ b
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [le_max_left (x-r) 0]) k.le
  refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne a (Ne.symm s))
  have j := mul_le_mul_of_nonneg_right (le_max_left (x-r) 0) (mul_nonneg k.le a)
  nlinarith only [z,j,sq_nonneg (max (x-r) 0 - 2*K*y)]

end MarkFlow

end YMCS.Marked.Shell
end
