import CloverShellAcceptedOuter
/-! Normalize the remaining positive parts by the original signed trace. The same decomposition works for every continuous insertion. -/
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

def excessPrice (p : Setup l τ k) (ρ F : ℝ) (q : Mesh 1)
    (A : Channel q.sides M) (T : Field q.sides → ℂ) :=
  remnant p ρ F (initLaw q k) A (fun U => density (beta 1 q.a) k U * T U) / ‖num q k‖

def stopLoss (l : ℕ+) (ρ F : ℝ) := allowance l ρ F + gain l ρ F

theorem Guarded.price (b : Guarded p ρ F (initLaw q k) J A₁)
    (a : Active p A₁ (beta 1 q.a) J) (h : Continuous T₁) :
    layerPrice A₁ p.r₀ (beta 1 q.a) k T₁ / ‖num q k‖ ≤
      stopLoss l ρ F + excessPrice p ρ F q A₁ T₁ := by
  have z : 0 < ‖num q k‖ := norm_pos_iff.mpr (grid_nz k q)
  have g := div_le_div_of_nonneg_right (b.split a.carried (inserted_int (beta 1 q.a) k h)) z.le
  rw [add_div,show ‖(initLaw q k).trace‖ = ‖num q k‖ from rfl,
    mul_div_cancel_right₀ _ z.ne'] at g
  exact g

structure Matched (p : Setup l τ k) (m₀ : ℕ+) (ρ : ℝ) (n m : ℕ) (F : ℝ) (q s : Mesh 1)
    (A : Channel q.sides M) (B : Channel s.sides M) (J I : Laws M) (ε : ℝ) : Prop where
  pair : Chosen p m₀ ρ n m F q s A B J I ε
  old : Guarded p ρ F (initLaw q k) J A
  fresh : Guarded p ρ F (initLaw s k) I B

lemma stopLoss_limit (l : ℕ+) (a : 0 < ρ) :
    Tendsto (stopLoss l ρ) atTop (𝓝 0) := by
  have g : 0 < Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
  have v (x : ℝ) (h : 0 < x) : Tendsto (fun F => Real.exp (-(x*F))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop h))
  have u := (v (Forest.rejectionRate l ρ / 8) (by positivity)).add
    (v (Forest.rejectionRate l ρ / 16) (by positivity))
  rw [zero_add] at u
  exact u

end MarkFlow

end YMCS.Marked.Shell
end
