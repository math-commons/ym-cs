import SignedFiveIntersections
/-! A fully integrated estimate with a single chosen high threshold among many tests. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}

lemma from_shift {G : Field N → ℂ} {b : Site N} (h : Box r (shiftedTo b G)) :
    Measurable G ∧ ∀ U, ‖G U‖ ≤ 1 := by
  have t : G = fun U => shiftedTo b G (slide (pivot N-b-pivot N) U) :=
    funext (fun U => (shift_back b G U).symm)
  conv => lhs; rw [t]
  refine ⟨h.meas.comp (slide_law _).measurable,fun U => ?_⟩
  rw [t]
  exact h.small _

lemma product_from_shift (a : ∀ j, Box (spanFine l) (shiftedTo (z j) (A j))) :
    Measurable (productAt A) ∧ ∀ U, ‖productAt A U‖ ≤ 1 := by
  refine ⟨Finset.measurable_prod _ fun j _ => (from_shift (a j)).1,fun U => ?_⟩
  rw [productAt,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => (from_shift (a j)).2 U)

theorem batch_bound (q : WideProducts (spanFine l) β k (Cells.fine l M) (n+m) B)
    (a : ∀ j, Box (spanFine l) (shiftedTo (z j) (A j)))
    (d : ∀ j, Facial (y j) (P j)) (i : Fin m)
    (g : 0 ≤ t) (e : Forces (y i) t (P i)) (p : 0 ≤ s) :
    ‖outgoing β k s (testProduct P) (productAt A)‖ ≤ jointPrice (n+m) B β (portion l*t) +
      noiseCost M s (portion l*t) * baseBound (n+m) B := by
  obtain ⟨b,h⟩ := product_from_shift a
  exact common_bound p b h (by unfold jointPrice; positivity) (by unfold baseBound; positivity)
    (bound_joint q a d) (rare_joint q a d i g e)

end YMCS.Marked.Shell.LocalPhase
end
