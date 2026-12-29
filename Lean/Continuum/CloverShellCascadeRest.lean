import CloverShellCascadeExpansion
/-! The empty subset gives the entire product of shifts. -/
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

def remainderWord (D : Window l M) (τ B : ℝ) (k : ℤ) (V : Field M) :=
  windowMean D τ B k V (shiftedWord S x a z (l.val*B)) - ∏ i ∈ S, shifts x a z D τ B k V i

lemma moment_empty (h : windowMass D τ B k V ≠ 0) :
    momentAt D τ B k V (∅ : Finset I) x a = 1 := by
  simp only [momentAt,windowMean,prod_empty,mul_one]
  exact div_self h

theorem remainder_eq (p : 0 ≤ B/τ) (h : windowMass D τ B k V ≠ 0) :
    remainderWord S x a z D τ B k V =
      ∑ T ∈ S.powerset.erase ∅, momentAt D τ B k V T x a *
        ∏ i ∈ S \ T, shifts x a z D τ B k V i := by
  rw [remainderWord,window_expand S x a z p,sub_eq_iff_eq_add]
  have t : (∅ : Finset I) ∈ S.powerset := mem_powerset.mpr (empty_subset _)
  rw [← sum_erase_add _ _ t,moment_empty x a h,sdiff_empty,one_mul]

end
end YMCS.Torus.Vacuum.Comparison
