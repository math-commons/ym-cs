import CloverShellRotorRate
/-! Select one continuation for every level and every fixed order, with the rate and shrinking center bound included. -/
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

theorem first_centered (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ (ρ m t : ℝ) (g : 0 < ρ) (u : Sequence l τ g.le m t) (D : ℝ),
      0 < D ∧ ∀ k : ℤ, ∀ ε : ℝ, 0 < ε → ε < 1/10 → Expands u ε ∧
        ∃ q c, 0 < q ∧ 0 < c ∧ q ≤ (u.step 0).next.q/2 ∧ Rates l D ε c ∧
          ∀ δ : ℝ, 0 < δ → ∀ᶠ B : ℝ in atTop, AtFirst g u k D ε q c δ B := by
  obtain ⟨ρ,m,t,g,u,D,p,z⟩ := first_links hl ht
  refine ⟨ρ,m,t,g,u,D,p,fun k ε h b => ?_⟩
  obtain ⟨e,q,c,y,v,w,r⟩ := z k ε h (by linarith)
  refine ⟨e,q,c,y,v,w,rates l D c b,fun δ d => ?_⟩
  filter_upwards [r,shrink l g (u.step 0) d h,eventually_gt_atTop 0]
    with B k₀ s a M n B₁ E V j x f d₁ h₁ v₁ Z
  exact ⟨k₀ d₁ h₁ Z,s j x f d₁
    (small_mono h₁ (w.trans (half_le_self (u.step 0).next.real.le))) v₁,a⟩

end
end YMCS.Torus.Vacuum.Comparison
