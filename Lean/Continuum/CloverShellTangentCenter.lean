import CloverShellTangentMean
/-! Center at the exact signed local means and use the same means in the conditioned reference product. -/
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

open YMCS.Marked.Patch YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
open Slice.Continuation
variable {m H B : ℝ} {k : ℤ} {s : Scale l m H} {P : Parameters}
    {D₀ : RootIndex l M → HighSeries l M} {C : ℝ}
    {Z₀ : Form (Slice.bare l M τ Torus.energy V U)}

open scoped Matrix.Norms.L2Operator
variable {ρ d : ℝ} {hρ : 0 ≤ ρ} {a : Layer t}
    {B₀ E₀ : Branch l M β τ A} {J : Schur.Cov (fine l M)}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open YMCS.Marked.Shell.MarkFlow
variable {α : ℝ}

variable {I : Type*} {D₁ c : ℝ}


def centeredAt (k : ℤ) (B ε : ℝ) (S : Finset I) (y : I → Site (fine l M)) (a : I → Label) :=
  insertionAt W B S y a (fun i => localMean W k B ε (y i) (a i))

theorem centered_price (p : 0 < B) (r : LinkControl W k B ε c D₁)
    (S : Finset I) (y : I → Site (fine l M)) (a : I → Label)
    (b : I → ℝ) (h : ∀ s ∈ S, ∀ i j k, ‖clover U (y s) i j k‖ ≤ b s) :
    let f := centeredAt W k B ε S y a
    let C := ∏ s ∈ S, (2*mark_size (l.val*B) (16*sizeAt D₁ ε B) (b s))
    ‖response W k B ε f‖ ≤ C ∧
      ‖response W k B ε f - ∫ x, f x ∂balls l M (B^ε)‖ ≤ 8*perturbation ε c B * C := by
  let z := fun i => localMean W k B ε (y i) (a i)
  have v := signed_marks W p r S y a z b h
  have u : bill l B ε D₁ S b z ≤
      ∏ s ∈ S, (2*mark_size (l.val*B) (16*sizeAt D₁ ε B) (b s)) := by
    unfold bill
    refine prod_le_prod ?_ ?_
    · intro i a₀
      exact add_nonneg ((norm_nonneg _).trans (mean_price W p r (y i) (a i) (b i) (h i a₀)).1)
        (norm_nonneg _)
    · intro i a₀
      rw [two_mul]
      exact add_le_add le_rfl (mean_price W p r (y i) (a i) (b i) (h i a₀)).1
  exact ⟨v.1.trans u,v.2.trans (mul_le_mul_of_nonneg_left u
    (mul_nonneg (by norm_num) r.2.1))⟩

end
end YMCS.Torus.Vacuum.Comparison
