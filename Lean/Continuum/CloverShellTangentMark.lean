import CloverShellTangentClover
/-! Price the actual tensor Y and arbitrary subtracted products. -/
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

variable {α : Type*} {u : α → (ι → E) → ℂ} {b : α → ℝ}

lemma products_paid (S : Finset α) (v : ∀ i ∈ S, Paid μ univ (u i) (b i)) :
    Paid μ univ (fun x => ∏ i ∈ S, u i x) (∏ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Paid.constant _ _ norm_one.le
  | @insert i S a h =>
    simp only [prod_insert a]
    exact (v i (mem_insert_self _ _)).mul (h fun j y => v j (mem_insert_of_mem y))

def mark_size (β d p : ℝ) := ‖(β:ℂ)/2‖ * (2*(2*((20956*d+p)*(20956*d+p))))

include links small in
theorem mark_full (β : ℝ) (y : Site N) (a : Label)
    (h : ∀ i j k, ‖clover U₀ y i j k‖ ≤ p) :
    Paid μ univ (fun x => Torus.Y β (F₀ x) y a) (mark_size β d p) := by
  have t (i) := clover_full links small y i (h i)
  exact (Paid.constant μ univ (le_refl ‖(β:ℂ)/2‖)).mul ((t a.val.1).mul (t a.val.2)).trace

include links small in
theorem marks_paid (β : ℝ) (S : Finset α) (y : α → Site N) (a : α → Label)
    (c : α → ℂ) (h : ∀ s ∈ S, ∀ i j k, ‖clover U₀ (y s) i j k‖ ≤ b s) :
    Paid μ univ (fun x => ∏ s ∈ S, (Torus.Y β (F₀ x) (y s) (a s) - c s))
      (∏ s ∈ S, (mark_size β d (b s) + ‖c s‖)) :=
  products_paid (u := fun s x => Torus.Y β (F₀ x) (y s) (a s) - c s)
    S fun s z => (mark_full links small β (y s) (a s) (h s z)).sub
      (Paid.constant _ _ (le_refl _))

end
end YMCS.Torus.Vacuum.Comparison
