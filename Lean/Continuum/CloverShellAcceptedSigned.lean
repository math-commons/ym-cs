import CloverShellAcceptedUniform
/-! Compute the signed error of replacing the original shifted observable by the integral on the terminal flat set with the full vacuum denominator. -/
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

def retainedRead (p : Setup l τ k) (q : Mesh 1) (A : Channel q.sides M) (T : Field q.sides → ℂ) :=
  capture A p.r₀ (fun U => density (beta 1 q.a) k U * T U) / num q k

lemma retained_bound (p : Setup l τ k) (q : Mesh 1) (A : Channel q.sides M)
    {T : Field q.sides → ℂ} (h : Continuous T) (z : ℂ) :
    ‖(expectation (beta 1 q.a) k T - z) - retainedRead p q A (fun U => T U - z)‖ ≤
      layerPrice A p.r₀ (beta 1 q.a) k (fun U => T U - z) / ‖num q k‖ := by
  rw [← shift_expect h (grid_nz k q) z,expectation,retainedRead,num,← sub_div,norm_div]
  exact div_le_div_of_nonneg_right (layer_bound A _ (inserted_int _ _
    (h.sub continuous_const))) (norm_nonneg _)

lemma retained_zero (p : Setup l τ 0) (q : Mesh 1) (A : Channel q.sides M)
    {T : Field q.sides → ℂ} (h : Continuous T) (z : ℂ) :
    ‖(expectation (beta 1 q.a) 0 T - z) - retainedRead p q A (fun U => T U - z)‖ ≤
      referencePrice p q A (fun U => T U - z) := by
  rw [referencePrice,zero_reference]
  exact retained_bound p q A h z

end MarkFlow

end YMCS.Marked.Shell
end
