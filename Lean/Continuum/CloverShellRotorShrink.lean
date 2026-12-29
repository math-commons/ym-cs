import CloverShellRotorChord
/-! All the shrinking center estimates follow from a flat outgoing field at the tracked threshold. -/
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

def Shrinks {N : Shape} (Y : Field N) (ε B : ℝ) :=
  ∀ x i j k, ‖clover Y x i j k‖ ≤ (√B)⁻¹*B^ε

lemma layer_pos (a : Layer t) : 0 < t := by
  have h := a.next.analytic.trans_le a.radius
  have w : 0 < a.σ * (a.b/4) := mul_pos a.factor (by have := a.input; positivity)
  exact pos_of_mul_pos_right h w.le

theorem shrink (l : ℕ+) (g : 0 < ρ) (a : Layer t) (p : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ {M : Shape} {n : ℕ} {β τ : ℝ} {A : Field (fine l M) → ℝ}
      {B₀ E : Branch l M β τ A} {J : Schur.Cov (fine l M)} {V : Field M},
        0 < n → Tall n M → δ*B ≤ n → Continuation.Carries g.le t a J B₀ E →
        Small a.next.q V → flat (radius B) V → Shrinks (E.center V) ε B := by
  filter_upwards [localized_center g (layer_pos a) a.next.real p,
    pay_log (cloverConstant l (centerPrice ρ t)) ep,eventually_gt_atTop 1]
    with B z v b M n β τ A B₀ E J V h y f u w r x i j k
  obtain ⟨X,Q⟩ := u.2.1
  have e := z h y f Q (mul_pos a.factor (by have := a.input; positivity)) w r
  exact (clover_log b r e x i j k).trans ((mul_le_mul_of_nonneg_right v
    (by positivity : 0 ≤ (√B)⁻¹)).trans_eq (mul_comm _ _))

end
end YMCS.Torus.Vacuum.Comparison
