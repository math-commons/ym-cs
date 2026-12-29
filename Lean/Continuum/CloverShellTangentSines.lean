import CloverShellTangentLeaves
/-! The anti-Hermitian difference and the four-leaf mean preserve small displacement cost. -/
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

lemma Entries.scale (u : Entries μ X p) (z : ℂ) :
    Entries μ (fun x => z • X x) (‖z‖*p) :=
  fun i j => (Paid.constant μ univ (le_refl ‖z‖)).mul (u i j)

lemma Entries.pair {f : (ι → E) → Bool → Block}
    (a : ∀ i, Entries μ (fun x => f x i) p) :
    Entries μ (fun x => ∑ i, f x i) (2*p) := by
  simp only [Fintype.sum_bool,two_mul]
  exact (a true).add (a false)

include links small in
lemma leaf_sines (y : Site N) (i j : Axis) (s t : Bool) :
    Entries μ (fun x => leafSine (leaf (F₀ x) y i j s t) - leafSine (leaf U₀ y i j s t))
      (2*(20956*d)) := by
  have a := leaf_motion links small y i j s t
  unfold leafSine
  rw [two_mul]
  conv => arg 2; ext x; rw [sub_sub_sub_comm]
  exact Entries.sub a a.inv

end
end YMCS.Torus.Vacuum.Comparison
