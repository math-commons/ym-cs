import CloverShellTangentSines
/-! Every clover entry under the rotated field has small price up to its stationary value. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch
variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace E]
    {μ : Measure (ι → E)} {p q : ℝ} {X Y : (ι → E) → Block}

variable {N : Shape} {d : ℝ} {F₀ : (ι → E) → Field N} {U₀ : Field N}
    (links : ∀ e, Motion μ d 1 (fun x => F₀ x e) (U₀ e))
    (small : d ≤ 1)

include links small in
theorem clover_motion (y : Site N) (i : Axis) :
    Entries μ (fun x => clover (F₀ x) y i - clover U₀ y i) (20956*d) := by
  have a := (Entries.pair (f := fun x s => ∑ t,
    (leafSine (leaf (F₀ x) y (i+1) (i+2) s t) - leafSine (leaf U₀ y (i+1) (i+2) s t)))
    (fun s => Entries.pair (f := fun x t =>
      leafSine (leaf (F₀ x) y (i+1) (i+2) s t) - leafSine (leaf U₀ y (i+1) (i+2) s t))
      (leaf_sines links small y _ _ s))).scale (8*Complex.I)⁻¹
  simp only [sum_sub_distrib,smul_sub] at a
  exact a.mono (by simp; apply le_of_eq; ring)

include links small in
theorem clover_full (y : Site N) (i : Axis) (b : ∀ j k, ‖clover U₀ y i j k‖ ≤ p) :
    Entries μ (fun x => clover (F₀ x) y i) (20956*d+p) := by
  have a : Entries μ (fun _ => clover U₀ y i) p := fun j k => Paid.constant _ _ (b j k)
  have h := (clover_motion links small y i).add a
  rw [show (fun x => clover (F₀ x) y i - clover U₀ y i) + (fun _ => clover U₀ y i) =
    (fun x => clover (F₀ x) y i) by funext x; exact sub_add_cancel _ _] at h
  exact h

end
end YMCS.Torus.Vacuum.Comparison
