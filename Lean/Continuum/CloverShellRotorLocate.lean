import CloverShellRotorSupply
/-! Realize both weighted mixing and uniform centered bounds on the same actual window. -/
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

variable {R : Field (fine l M) → ℝ} {E : Branch l M β τ R}
    {w : Allowance} {V₀ : Field M}
def Located (D : Window l M) (τ B ε : ℝ) (k : ℤ) (c K r : ℝ) :=
  ∀ V : Field M, flat (radius B) V →
    ∃ (g : Frames M) (U : Field (fine l M)) (W : Form
      (Slice.bare l M τ (normalizedAction (l.val*B) (wilsonAction l M B)) (rotate g V) U)),
        MatchedWindow W D B ε k V ∧ SourceControl W k B ε c K r

variable {g : 0 < ρ} {u : Sequence l τ g.le m t} {q K : ℝ}

theorem locate_source (ht : 0 < τ) (e : SourceAt g u k K r ε q c δ B)
    (w : q ≤ (u.step 0).next.q/2)
    (gauge : ∀ V : Field M, flat (radius B) V → ∃ f, Small q (rotate f V))
    (pos : 0 < n) (tall : Tall n M) (sides : δ*B ≤ n)
    {B₁ E : Branch l M (l.val*B) τ (wilsonAction l M B)}
    (j : Continuation.Carries g.le t (u.step 0) (Schur.wilson _) B₁ E)
    (a : WindowStep (u.book 0) (u.step 0).next E D (√B)⁻¹ (widthAt ε B)) :
    Located D τ B ε k c K r := by
  intro V hV
  obtain ⟨f,p⟩ := gauge V hV
  have v := fits_region (w := (u.step 0).next) (small_mono p w)
  have z := e pos tall sides j p ((Forest.flat_frame f V _).mpr hV)
  let W := Classical.choice (a.forms _ v)
  exact ⟨f,_,W,match_rotate W ht (z W).center.pos f
    (match_at (z W).center.pos a v k c K (fun Y => (z Y).center)),z W⟩


end
end YMCS.Torus.Vacuum.Comparison
