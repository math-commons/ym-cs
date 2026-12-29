import CloverShellRotorDecay
/-! Weighted mixing on the first physical Wilson layer, uniform in all periods. -/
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
theorem wilson_mixing (s : Scale l m H) (τ : ℝ) (k : ℤ) (a : 0 < ε) (b : ε < 1/6) :
    ∃ q, 0 < q ∧ ∀ᶠ B : ℝ in atTop, ∀ {M : Shape} {U : Field (fine l M)} {V : Field M}
      {Z : Form (Slice.bare l M τ Torus.energy V U)}, Controls m H Z → Small s.η U →
      Small q V → Mixing Z k B ε (rateOut s) := by
  obtain ⟨q,g⟩ := chart_size s.recipe.pos
  refine ⟨q,g.e,?_⟩
  filter_upwards [mixing_expansion s τ k a b] with B h M U V Z c u v
  obtain ⟨G,t⟩ := high_interaction s Z (l.val*B) k c u g v (allowed_pos s).le le_rfl
  exact h t

theorem layer_mixing (hρ : 0 ≤ ρ) (y : 0 < t) (a : Layer t) (s : Scale l m H) (τ : ℝ)
    (k : ℤ) (p : 0 < ε) (b : ε < 1/6) :
    ∃ q, 0 < q ∧ ∀ᶠ B : ℝ in atTop, ∀ {M : Shape}
      {A : Field (fine l M) → ℝ} {B₁ E : Branch l M (l.val*B) τ A}
      {C : Schur.Cov (fine l M)} {V : Field M} {D α : ℝ},
      normalizedAction (l.val*B) A = Torus.energy → Carries hρ t a C B₁ E →
      Kinetic E m H a.next.q α D → Small q V →
      ∀ Z : Form (Slice.bare l M τ (normalizedAction (l.val*B) A) V (E.center V)),
        Mixing Z k B ε (rateOut s) := by
  obtain ⟨q,z,f⟩ := wilson_mixing s τ k p b
  obtain ⟨c,j,r⟩ := center_radius hρ y s.window.e a
  refine ⟨min q c,lt_min z j,?_⟩
  filter_upwards [f] with B h M A B₁ E C V D α e d kin v
  obtain ⟨o,u⟩ := r d (small_mono v (min_le_right _ _))
  obtain ⟨W,w⟩ := (kin.matched.2.2.1 V o).2
  have b₀ : ∀ Z : Form (Slice.bare l M τ (normalizedAction (l.val*B) A) V (E.center V)),
      Controls m H Z := by
    intro Z
    rwa [form_unique Z W]
  revert b₀
  rw [e]
  exact fun g Z => h (g Z) u (small_mono v (min_le_left _ _))

end
end YMCS.Torus.Vacuum.Comparison
