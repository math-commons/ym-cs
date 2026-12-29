import CloverShellTangentArithmetic
/-! Select one continuation for expanding windows and the uniform signed first comparison. -/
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

open YMCS.Marked.Shell.MarkFlow

theorem choose_comparison (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ (ρ m t : ℝ) (g : 0 < ρ) (u : Sequence l τ g.le m t),
      ∀ k : ℤ, ∀ ε : ℝ, 0 < ε → ε < 1/6 → Expands u ε ∧
        ∃ q c, 0 < q ∧ 0 < c ∧ q ≤ (u.step 0).next.q/2 ∧
      ∀ᶠ B : ℝ in atTop, ∀ {M : Shape}
        {B₁ E : Branch l M (l.val*B) τ (fun U => (l.val*B) * Torus.energy U)} {V : Field M},
        Continuation.Carries g.le t (u.step 0) (Schur.wilson _) B₁ E → Small q V →
        ∀ Z : Form (Slice.bare l M τ
          (normalizedAction (l.val*B) (fun U => (l.val*B) * Torus.energy U)) V (E.center V)),
          Stable Z k B ε c := by
  obtain ⟨ρ,m,H,t,g,hm,hH,h,a,co,⟨u⟩⟩ := sequence_exists l hl ht
  refine ⟨ρ,m,t,g,u,fun k ε p b => ⟨?_,first_estimate g h a ht hm hH co u k p b⟩⟩
  exact fun _ d₀ => prefix_control g h a ht hm hH co u d₀ p (by linarith)

end
end YMCS.Torus.Vacuum.Comparison
