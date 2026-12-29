import CloverShellTailDissipate
/-! A descending exponential price prevents any multiplicity loss over an arbitrary number of steps. -/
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

def Channel.masks (d t : ℝ) (W : Laws N) (A : Channel N M) (F : ℝ) :=
  A.toll d t Gate.before W F + (A.toll d t Gate.reject W F + A.toll d t Gate.after W F)

lemma mask_step {s : ℝ} (c : Cut l M) (hs : 0 ≤ s)
    (A : Channel N (Torus.Cells.fine l M)) (W : Laws N) (d t F : ℝ) :
    A.masks d t W (l.val*F) + Real.exp (d/16*(l.val*F)) *
      eventCost ((maskCut c t).fail hs) (A.send W.a) ≤
      (A.step c hs).masks d t W F := by
  have g := mul_le_mul_of_nonneg_left (mask_cost c hs t (A.send_int W.ia))
    (Real.exp_pos (d/16*(l.val*F))).le
  refine (add_le_add le_rfl g).trans_eq ?_
  simp only [Channel.masks,Channel.toll]
  ring

lemma finish_step {a b c x y u v w z : ℝ} (m : a + b ≤ c + 2*x)
    (g : y + w*x ≤ z) (h : u + w*c ≤ 2*y)
    (k : 0 ≤ a) (j : 0 ≤ w) (f : v ≤ w) :
    u + w*b + v*a ≤ 2*z := by
  linarith only [g,h,mul_le_mul_of_nonneg_left m j,mul_le_mul_of_nonneg_right f k]

end MarkFlow

end YMCS.Marked.Shell
end
