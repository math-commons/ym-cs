import CloverShellRotorLocal
/-! The same window works for both tests and has vanishing comparison error on each fixed order. -/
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

def Rates (l : ℕ+) (D ε c : ℝ) :=
  Tendsto (measureError l D ε c) atTop (𝓝 0) ∧
  ∀ n : ℕ, (3+2*(n:ℝ))*ε < 1/2 → Tendsto (centeredError l D ε c n) atTop (𝓝 0)

lemma rates (l : ℕ+) (D c : ℝ) (h : ε < 1/10) : Rates l D ε c := by
  refine ⟨?_,fun n e => cost_zero n e c (2*factor l D 1)⟩
  have t := cost_zero 1 (ε := ε) (by norm_num; linarith) c (factor l D 1)
  unfold measureError
  simpa only [pow_one] using t

def AtFirst (g : 0 < ρ) (u : Sequence l τ g.le m t) (k : ℤ)
    (D ε q c δ B : ℝ) :=
  ∀ {M : Shape} {n : ℕ} {B₁ E : Branch l M (l.val*B) τ (fun U => (l.val*B) * Torus.energy U)}
      {V : Field M}, 0 < n → Tall n M → δ*B ≤ n →
    Continuation.Carries g.le t (u.step 0) (Schur.wilson _) B₁ E →
    Small q V → flat (radius B) V →
    ∀ Z : Form (Slice.bare l M τ
      (normalizedAction (l.val*B) (fun U => (l.val*B) * Torus.energy U)) V (E.center V)),
      CenteredControl Z k B ε c D

end
end YMCS.Torus.Vacuum.Comparison
