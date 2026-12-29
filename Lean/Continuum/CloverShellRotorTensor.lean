import CloverShellRotorWord
/-! A common spatial floor controls the two clovers of each tensor. -/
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

variable {w : ι → ℝ} {b : ℝ}

variable {N : Shape} {d : ℝ} {F₀ : (ι → E) → Field N} {U₀ : Field N}
    (links : ∀ e, WordMotion μ w b d 1 (fun x => F₀ x e) (U₀ e))
    (small : d ≤ 1)
lemma LocalEntries.scale (u : LocalEntries μ w b X p) (z : ℂ) :
    LocalEntries μ w b (fun x => z • X x) (‖z‖*p) :=
  fun i j => (LocPrice.constant μ univ w b (le_refl ‖z‖)).mul (u i j)

lemma LocalEntries.pair {f : (ι → E) → Bool → Block}
    (a : ∀ i, LocalEntries μ w b (fun x => f x i) p) :
    LocalEntries μ w b (fun x => ∑ i, f x i) (2*p) := by
  simp only [Fintype.sum_bool,two_mul]
  exact (a true).add (a false)

include links small in
lemma weighted_leaf_sines (y : Site N) (i j : Axis) (s t : Bool) :
    LocalEntries μ w b (fun x => leafSine (leaf (F₀ x) y i j s t) - leafSine (leaf U₀ y i j s t))
      (2*(20956*d)) := by
  have a := weighted_leaf_motion links small y i j s t
  unfold leafSine
  rw [two_mul]
  conv => arg 4; ext x; rw [sub_sub_sub_comm]
  exact LocalEntries.sub a a.inv

include links small in
theorem weighted_clover_motion (y : Site N) (i : Axis) :
    LocalEntries μ w b (fun x => clover (F₀ x) y i - clover U₀ y i) (20956*d) := by
  have a := (LocalEntries.pair (f := fun x s => ∑ t,
    (leafSine (leaf (F₀ x) y (i+1) (i+2) s t) - leafSine (leaf U₀ y (i+1) (i+2) s t)))
    (fun s => LocalEntries.pair (f := fun x t =>
      leafSine (leaf (F₀ x) y (i+1) (i+2) s t) - leafSine (leaf U₀ y (i+1) (i+2) s t))
      (weighted_leaf_sines links small y _ _ s))).scale (8*Complex.I)⁻¹
  simp only [sum_sub_distrib,smul_sub] at a
  exact a.mono (by simp; apply le_of_eq; ring)

include links small in
theorem weighted_clover_full (y : Site N) (i : Axis) (b₀ : ∀ j k, ‖clover U₀ y i j k‖ ≤ p) :
    LocalEntries μ w b (fun x => clover (F₀ x) y i) (20956*d+p) := by
  have a : LocalEntries μ w b (fun _ => clover U₀ y i) p := fun j k => LocPrice.constant _ _ _ _ (b₀ j k)
  have h := (weighted_clover_motion links small y i).add a
  rw [show (fun x => clover (F₀ x) y i - clover U₀ y i) + (fun _ => clover U₀ y i) =
    (fun x => clover (F₀ x) y i) by funext x; exact sub_add_cancel _ _] at h
  exact h

include links small in
theorem weighted_mark_full (β : ℝ) (y : Site N) (a : Label)
    (h : ∀ i j k, ‖clover U₀ y i j k‖ ≤ p) :
    LocPrice μ univ w b (fun x => Torus.Y β (F₀ x) y a) (mark_size β d p) := by
  have t (i) := weighted_clover_full links small y i (h i)
  exact (LocPrice.constant μ univ w b (le_refl ‖(β:ℂ)/2‖)).mul ((t a.val.1).mul (t a.val.2)).trace


end
end YMCS.Torus.Vacuum.Comparison
