import SignedFiveLoss
/-! Normalize the retained local integral by its own signed mass. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {v B : ℝ}

def retained (β : ℝ) (k : ℤ) (m : ℕ) (v : ℝ) (F : Field N → ℂ) :=
  ∫ U in (alarm N m v)ᶜ, density β k U * F U ∂prior N

def afterCut (β : ℝ) (k : ℤ) (m : ℕ) (v : ℝ) (F : Field N → ℂ) :=
  retained β k m v F / retained β k m v (fun _ : Field N => 1)

lemma split_alarm (h : Box r F) (m : ℕ) (v β : ℝ) (k : ℤ) :
    retained β k m v F / Z N β k = expectation β k F - expectation β k (cutTest m v F) := by
  have u := integral_add_compl (alarm_meas N m v) (integ β k h.meas h.small)
  have t : (fun U => density β k U * cutTest m v F U) =
      (alarm N m v).indicator (fun U => density β k U * F U) := by
    funext U
    by_cases b : U ∈ alarm N m v <;> simp [cutTest,b]
  rw [expectation,expectation,t,integral_indicator (alarm_meas _ _ _),← sub_div,
    ← u,add_sub_cancel_left]
  rfl

lemma retained_fraction (p : 0 ≤ β) (k : ℤ) (N : Shape) (m : ℕ) (v : ℝ) :
    retained β k m v (fun _ : Field N => 1) / Z N β k = 1 - removed β k N m v := by
  have h : Box 0 (fun _ : Field N => (1:ℂ)) :=
    ⟨measurable_const,fun _ => (norm_one).le,fun _ _ _ => rfl⟩
  rw [split_alarm h,removed]
  congr 1
  simp only [expectation,mul_one]
  exact div_self (norm_pos_iff.mp (zpos p k N))

theorem normalize_cut (p : 0 ≤ β) (k : ℤ) (m : ℕ) (v : ℝ) (h : Box r F) :
    afterCut β k m v F =
    (expectation β k F - expectation β k (cutTest m v F)) / (1 - removed β k N m v) := by
  rw [afterCut,← split_alarm h,← retained_fraction p k N m v]
  exact (div_div_div_cancel_right₀ (norm_pos_iff.mp (zpos p k N)) _ _).symm

end YMCS.Marked.Shell.LocalPhase
end
