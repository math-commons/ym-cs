import CloverShellTailBound
/-! The full vacuum partition in the denominator can be replaced by the partition of the restricted integrations. -/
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

lemma Channel.basic (A : Channel N M) (W : Laws N) (h : 0 ≤ d) (v : 0 ≤ F) :
    A.failures W.a ≤ A.charged d W F := by
  induction A generalizing F with
  | stay => exact le_rfl
  | @step l M s A c hs ih =>
    have u : 0 ≤ (l.val:ℝ)*F := by positivity
    rw [Channel.charged,Channel.failures]
    exact add_le_add (ih u) (le_mul_of_one_le_left (event_pos _ _)
      (Real.one_le_exp (mul_nonneg (div_nonneg h (by norm_num)) u)))

lemma Guarded.vacuum (h : Guarded p ρ F W J A) (e : A.send W.a = J.a)
    (a : 0 < ρ) (v : 0 ≤ F) :
    ‖W.trace - capture A p.r₀ W.a‖ ≤ 2 * allowance l ρ F * ‖W.trace‖ := by
  have y := layer_bound A p.r₀ W.ia
  have t : 0 ≤ Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
  refine y.trans ?_
  rw [layerCost,e,two_mul,add_mul]
  exact add_le_add ((A.basic W t v).trans h.layers) h.last

def partitionRatio (p : Setup l τ k) (q : Mesh 1) (A : Channel q.sides M) :=
  capture A p.r₀ (density (beta 1 q.a) k) / num q k

lemma Guarded.ratio (h : Guarded p ρ F (initLaw q k) J A₁)
    (e : A₁.send (density (beta 1 q.a) k) = J.a) (a : 0 < ρ) (v : 0 ≤ F) :
    ‖partitionRatio p q A₁ - 1‖ ≤ 2 * allowance l ρ F := by
  have z := norm_pos_iff.mpr (grid_nz k q)
  rw [norm_sub_rev,partitionRatio,← div_self (grid_nz k q),← sub_div,norm_div]
  exact (div_le_iff₀ z).mpr (h.vacuum e a v)

end MarkFlow

end YMCS.Marked.Shell
end
