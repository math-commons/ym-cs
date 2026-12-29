import CloverShellTailMass
/-! Normalization is stable for each proposed finite limit, without a global bound on any marked expectation. -/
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

lemma ratio_transfer {u v w : ι → ℂ} {z : ℂ} (a : Tendsto (fun i => u i - v i) G (𝓝 0))
    (b : Tendsto w G (𝓝 1)) :
    Tendsto u G (𝓝 z) ↔ Tendsto (fun i => v i / w i) G (𝓝 z) := by
  rw [agree_limit a]
  constructor
  · intro h
    have m := h.div b one_ne_zero
    rw [div_one] at m
    exact m
  intro h
  have e := h.mul b
  rw [mul_one] at e
  exact e.congr' ((b.eventually_ne one_ne_zero).mono fun i y =>
    div_mul_cancel₀ (v i) y)

lemma vac_limit (l : ℕ+) (v : 0 < ρ) :
    Tendsto (fun F => 2 * allowance l ρ F) atTop (𝓝 0) := by
  have a : 0 < Forest.rejectionRate l ρ / 8 := by unfold Forest.rejectionRate; positivity
  have t : Tendsto (allowance l ρ) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop a))
  simpa only [mul_zero] using t.const_mul 2

def ownRead (p : Setup l τ k) (ρ F : ℝ) (q : Mesh 1) (A : Channel q.sides M)
    (T : Field q.sides → ℂ) :=
  restored p ρ F (initLaw q k) A (fun U => density (beta 1 q.a) k U * T U) /
    capture A p.r₀ (density (beta 1 q.a) k)

lemma own_eq (p : Setup l τ k) (ρ F : ℝ) (q : Mesh 1) (A : Channel q.sides M)
    (T : Field q.sides → ℂ) :
    ownRead p ρ F q A T = correctedRead p ρ F q A T / partitionRatio p q A := by
  unfold ownRead correctedRead partitionRatio
  rw [div_div_div_cancel_right₀ (grid_nz k q)]

end MarkFlow

end YMCS.Marked.Shell
end
