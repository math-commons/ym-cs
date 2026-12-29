import CloverShellInteriorFront
/-! Both endpoint tests have a superpolynomial bound at the outgoing coupling, also on the finer grid. -/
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

variable {X₁ Y₁ : Laws (Torus.Cells.fine l M)} {s₁ : ℝ}

lemma Light.before (x : Light p m₀ P F M) (hl : 2 ≤ l.val) (d : 0 ≤ P)
    (v : Forest.ForwardHistory l τ p.r₀ p.r₀ k n (l.val*F) W X₁ Y₁) (h : 0 ≤ s₁) :
    (Gate.before.test (radius F) (Cut.whole l M) h).rare W X₁ (P*log F) := by
  have b := x.start
  have a := (x.back hl).1
  obtain ⟨_,V,size,_,u⟩ := x
  have g := fine_scale l b
  have w : Forest.count (Torus.Cells.fine l M) ≤ V*(l.val*F)^3 := by
    rw [Forest.count_dilation,mul_pow]
    exact (mul_le_mul_of_nonneg_left size (by positivity : (0:ℝ) ≤ (l.val:ℝ)^3)).trans_eq
      (by ring)
  exact smaller_event (u F le_rfl _ g v a w)
    (mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans b) g) d)

lemma Light.after (x : Light p m₀ P F M)
    (v : Forest.ForwardHistory l τ p.r₀ p.r₀ k n (l.val*F) W X₁ Y₁)
    (h : 0 ≤ s₁) (e : s₁ = F/τ) :
    (Gate.after.test (radius F) (Cut.whole l M) h).rare W X₁ (P*log F) := by
  have t := x.end_test (v.next (Cut.whole l M) h e (fun _ _ _ _ => rfl))
  rw [Comparison.Test.rare,Comparison.Test.empty,Comparison.Test.pair] at t
  exact t

end MarkFlow

end YMCS.Marked.Shell
end
