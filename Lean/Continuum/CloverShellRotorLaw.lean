import CloverShellRotorLayer
/-! The physical stationary branch supplies the Hessian hypotheses for the mixing estimate. -/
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

theorem first_mixing (g : 0 < ρ) (y : 0 < t) (j : t ≤ 1/2) (ht : 0 < τ)
    (hm : 0 < m) (hH : 0 < H) (co : Coercive l τ m H) (u : Sequence l τ g.le m t)
    (k : ℤ) (p : 0 < ε) (b : ε < 1/6) :
    ∃ q c, 0 < q ∧ 0 < c ∧ q ≤ (u.step 0).next.q/2 ∧
      ∀ᶠ B : ℝ in atTop, ∀ {M : Shape}
        {B₁ E : Branch l M (l.val*B) τ (fun U => (l.val*B) * Torus.energy U)} {V : Field M},
        Continuation.Carries g.le t (u.step 0) (Schur.wilson _) B₁ E → Small q V →
        ∀ Z : Form (Slice.bare l M τ
          (normalizedAction (l.val*B) (fun U => (l.val*B) * Torus.energy U)) V (E.center V)),
          Mixing Z k B ε c := by
  obtain ⟨s⟩ := choose_scale l (half_pos hm) (add_pos hH (half_pos hm))
  obtain ⟨q,z,a₀⟩ := layer_mixing g.le y (u.step 0) s τ k p b
  let d := (u.step 0).next.q/2
  refine ⟨min q d,rateOut s,lt_min z (half_pos (u.step 0).next.real),
    rate_pos s,min_le_right _ _,?_⟩
  obtain ⟨r,⟨R⟩,fit⟩ := u.request 0
  filter_upwards [a₀,eventually_gt_atTop 0] with B h a M B₁ E V d₁ v
  have e : 0 < (l.val:ℝ)*B := by positivity
  have kin := working_hessian (.start _ e) ht g y j hm co R fit d₁
  refine h ?_ d₁ kin (small_mono v (min_le_left _ _))
  funext W
  exact mul_div_cancel_left₀ _ e.ne'

end
end YMCS.Torus.Vacuum.Comparison
