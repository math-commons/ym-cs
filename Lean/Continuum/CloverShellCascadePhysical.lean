import CloverShellCascadePower
import CloverShellCascadeSingle
/-! Reference and intrinsic rescalings commute with the normalized high integration. -/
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

open YMCS.Ward.Path
variable {K : ℝ} {v : Site (fine l M) → ℝ} {y : Site (fine l M)} {b : ℝ}

variable (S : Finset I) (x : I → Site (fine l M)) (a : I → Torus.Label) (z : I → ℂ)

open YMCS.Marked
def resWord (β t : ℝ) (U : Field (fine l M)) :=
  ∏ i ∈ S, ((Torus.Y β U (x i) (a i) - z i)/(t:ℂ)^3)

theorem rescaled_word (D : Window l M) (τ B t : ℝ) (k : ℤ) (V : Field M) :
    windowMean D τ B k V (resWord S x a z (l.val*B) t) -
      (∏ i ∈ S, shifts x a z D τ B k V i / (t:ℂ)^3) =
      remainderWord S x a z D τ B k V / ((t:ℂ)^3)^S.card := by
  rw [remainderWord,sub_div]
  simp only [resWord,windowMean,shiftedWord,Cut.applyK,Finset.prod_div_distrib,
    prod_const,← mul_div_assoc,Complex.real_smul,integral_div]
  rw [div_right_comm]

theorem rescaled_one (p : 0 ≤ B/τ) (w : windowMass D τ B k V ≠ 0)
    (y : Site (fine l M)) (a : Torus.Label) (m : ℕ+) (t : ℝ) :
    windowMean D τ B k V (Q t (l.val*B) k m a y) =
      (muAt D τ B k V y a - Torus.center (l.val*B) k m a)/(t:ℂ)^3 := by
  rw [← window_single p w y a]
  simp only [Q,windowMean,Cut.applyK,Complex.real_smul,← mul_div_assoc,integral_div]
  rw [div_right_comm]

end
end YMCS.Torus.Vacuum.Comparison
