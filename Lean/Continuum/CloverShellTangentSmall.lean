import CloverShellTangentWilsonLaw
/-! A single neighborhood works for the chosen stationary center, independently of the grid and coupling. -/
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

lemma center_near (y : 0 < t) (z : 0 < d) (h : Carries hρ t a J B₀ E₀)
    (v : Small a.next.q V) (b : Small 1 V) (c : Small d V) (i) :
    op.d (E₀.center V i) 1 ≤ 3 * (Real.exp (3*ρ) / t * d) := by
  obtain ⟨X,x⟩ := h.2.1
  apply localized_link x (mul_pos a.factor (by have := a.input; positivity)) y v b z.le
  intro u j
  exact (c _).le.trans (le_mul_of_one_le_right z.le
    (Real.one_le_exp (mul_nonneg hρ dist_nonneg)))

theorem center_radius (hρ : 0 ≤ ρ) (y : 0 < t) (z : 0 < d) (a : Layer t) :
    ∃ q : ℝ, 0 < q ∧ ∀ {l : ℕ+} {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ}
      {B E : Branch l M β τ A} {C : Schur.Cov (fine l M)} {V : Field M},
      Carries hρ t a C B E → Small q V → Small a.next.q V ∧ Small d (E.center V) := by
  let k := 3 * (Real.exp (3*ρ) / t)
  have p : 0 < k := by unfold k; positivity
  let q := min 1 (min a.next.q (d/(2*k)))
  have u : 0 < q := lt_min one_pos (lt_min a.next.real (by positivity))
  refine ⟨q,u,?_⟩
  intro l M β τ A B E C V h v
  have b₀ := small_mono v ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨b₀,fun i => (center_near y u h b₀ (small_mono v (min_le_left _ _)) v i).trans_lt ?_⟩
  have w : q*(2*k) ≤ d := (le_div_iff₀ (by positivity : 0 < 2*k)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  unfold k at w
  linarith

end
end YMCS.Torus.Vacuum.Comparison
