import CloverShellAcceptedSelect
/-! Combine the weighted failures with the exterior of the terminal flat set. The exponential term has no dependence on total depth. -/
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

def remnant (p : Setup l τ k) (ρ F : ℝ) (W : Laws N)
    (A : Channel N M) (T : Field N → ℂ) :=
  A.over (Forest.rejectionRate l ρ) W T F +
    excessCost (Forest.exterior M p.r₀) (terminalFactor l ρ F) (A.send W.a) (A.send T)

def gain (l : ℕ+) (ρ F : ℝ) := Real.exp (-(Forest.rejectionRate l ρ / 16 * F))

lemma combine_prices (l : ℕ+) (ρ F : ℝ) :
    terminalFactor l ρ F * allowance l ρ F = gain l ρ F := by
  rw [terminalFactor,allowance,gain,← Real.exp_add]
  congr 1
  ring

theorem Guarded.split (a : Guarded p ρ F W J A) (e : A.send W.a = J.a)
    (h : Integrable T (prior N)) :
    layerCost A p.r₀ T ≤ (allowance l ρ F + gain l ρ F) * ‖W.trace‖ + remnant p ρ F W A T := by
  have f := A.overflow W (Forest.rejectionRate l ρ) F h
  have g := A.split_step W (Forest.exterior M p.r₀) (terminalFactor l ρ F) h
  have u : eventCost (Forest.exterior M p.r₀) (A.send W.a) ≤ allowance l ρ F * ‖W.trace‖ := by
    rw [e]
    exact a.last
  have b := mul_le_mul_of_nonneg_left u
    (show 0 ≤ terminalFactor l ρ F from (Real.exp_pos _).le)
  rw [← mul_assoc,combine_prices] at b
  rw [layerCost,remnant,add_mul,add_add_add_comm]
  exact add_le_add (f.trans (add_le_add a.layers le_rfl)) (g.trans (add_le_add b le_rfl))

end MarkFlow

end YMCS.Marked.Shell
end
