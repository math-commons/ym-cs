import CloverShellCascadeTransport
/-! Integrability of conditional insertions against the high mass on the core. -/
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

def kept (D : Window l M) (τ B : ℝ) (k : ℤ) (u : Field M → ℂ) :=
  (Laws.flatSet M (radius B)).indicator (fun V => windowMass D τ B k V * u V)

lemma mass_int (D : Window l M) (p : 0 ≤ B/τ) (k : ℤ) :
    Integrable (windowMass D τ B k) (prior M) :=
  D.cut.int_apply p (density_integrable _ _)

lemma mass_meas (D : Window l M) (τ B : ℝ) (k : ℤ) :
    Measurable (windowMass D τ B k) :=
  D.cut.meas_apply _ (density_continuous _ _).measurable

lemma mu_meas (D : Window l M) (τ B : ℝ) (k : ℤ) (x : Site (fine l M)) (a : Torus.Label) :
    Measurable (fun V => muAt D τ B k V x a) :=
  (D.cut.meas_apply _ ((density_continuous _ _).mul (Y_continuous _ _ _)).measurable).div
    (mass_meas D τ B k)

lemma kept_int (p : 0 ≤ B/τ) {u : Field M → ℂ} (m : Measurable u)
    (q : ∀ V, flat (radius B) V → ‖u V‖ ≤ H) :
    Integrable (kept D τ B k u) (prior M) := by
  rw [kept,integrable_indicator_iff (Laws.visible M _)]
  apply ((mass_int D p k).norm.mul_const H).integrableOn.mono'
    (((mass_meas D τ B k).mul m).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (Laws.visible M (radius B))] with V v
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (q _ v) (norm_nonneg _)

def outRatio (D : Window l M) (τ B : ℝ) (k : ℤ) :=
  (∫ V in Laws.flatSet M (radius B), ‖windowMass D τ B k V‖ ∂prior M) /
    ‖Z (fine l M) (l.val*B) k‖

end
end YMCS.Torus.Vacuum.Comparison
