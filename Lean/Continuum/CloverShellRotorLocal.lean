import CloverShellRotorShrink
/-! Quantitative bounds at the physical window width for the mean and for centered products. -/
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


open Forest (Tall flat pay_log)
variable {δ : ℝ} {n : ℕ}

structure CenteredControl (k : ℤ) (B ε c D : ℝ) : Prop where
  law : LinkControl W k B ε c D
  small : Shrinks U ε B
  pos : 0 < B

def measureError (l : ℕ+) (D ε c B : ℝ) :=
  8*perturbation ε c B * (factor l D 1 * (B^ε)^2)

def centeredError (l : ℕ+) (D ε c : ℝ) (n : ℕ) (B : ℝ) :=
  8*perturbation ε c B * (2*factor l D 1 * (B^ε)^2)^n

lemma mark_one (l : ℕ+) (a : 0 < B) (D ε : ℝ) :
    mark_size (l.val*B) (16*sizeAt D ε B) ((√B)⁻¹*B^ε) = factor l D 1 * (B^ε)^2 := by
  simpa only [one_mul] using mark_scale l a D 1 ε

variable {W}

theorem CenteredControl.mean (h : CenteredControl W k B ε c D₁)
    (x : Site (fine l M)) (a : Label) :
    ‖localMean W k B ε x a‖ ≤ factor l D₁ 1 * (B^ε)^2 ∧
      ‖localMean W k B ε x a - ∫ y, observable W B x a y ∂balls l M (B^ε)‖ ≤
        measureError l D₁ ε c B := by
  simpa only [measureError,mark_one l h.pos] using mean_price W h.pos h.law x a _ (h.small x)

theorem CenteredControl.product (h : CenteredControl W k B ε c D₁)
    (S : Finset I) (x : I → Site (fine l M)) (a : I → Label) :
    let f := centeredAt W k B ε S x a
    ‖response W k B ε f‖ ≤ (2*factor l D₁ 1*(B^ε)^2)^S.card ∧
    ‖response W k B ε f - ∫ y, f y ∂balls l M (B^ε)‖ ≤ centeredError l D₁ ε c S.card B := by
  simpa only [centeredError,mark_one l h.pos,prod_const,← mul_assoc (2:ℝ)] using
    centered_price W h.pos h.law S x a (fun _ => (√B)⁻¹*B^ε) (fun s _ => h.small (x s))

end
end YMCS.Torus.Vacuum.Comparison
