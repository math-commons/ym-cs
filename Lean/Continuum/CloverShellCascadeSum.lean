import CloverShellCascadeTerm
/-! Uniform sign-sensitive replacement by the product of the conditional means. -/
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

theorem remainder_bound (h : Located D τ B ε k c K r) (g : 0 < K) (f : flat (radius B) V)
    (p : 0 ≤ B/τ) {R L : ℝ} (j : 2*(factor l K 1*(B^ε)^2) ≤ R)
    (d : ∀ i ∈ S, ‖shifts x a z D τ B k V i‖ ≤ R)
    (s : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → L ≤ dist (locate (x i)) (locate (x j))) :
    ‖remainderWord S x a z D τ B k V‖ ≤
      (2*R)^S.card * Real.exp (r*6) * Real.exp (-(r*L)) := by
  obtain ⟨u,U,Z,m,_⟩ := h V f
  have t : 0 ≤ R := le_trans (by unfold factor; positivity) j
  rw [remainder_eq S x a z p m.1]
  refine (norm_sum_le _ _).trans ((sum_le_sum (term_bound S x a z h g f j d s)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have b : ((S.powerset.erase ∅).card : ℝ) ≤ (2:ℝ)^S.card := by
    exact_mod_cast (card_le_card (erase_subset (∅ : Finset I) S.powerset)).trans_eq
      (card_powerset S)
  refine (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

end
end YMCS.Torus.Vacuum.Comparison
