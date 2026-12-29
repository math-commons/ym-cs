import CloverShellTangentSmall
/-! Transfer the complex integral estimate to all physical forms of the first Wilson layer of the selected sequence. -/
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

theorem layer_stable (hρ : 0 ≤ ρ) (y : 0 < t) (a : Layer t) (s : Scale l m H) (τ : ℝ)
    (k : ℤ) (p : 0 < ε) (b : ε < 1/6) :
    ∃ q, 0 < q ∧ ∀ᶠ B : ℝ in atTop, ∀ {M : Shape}
      {A : Field (fine l M) → ℝ} {B₁ E : Branch l M (l.val*B) τ A}
      {C : Schur.Cov (fine l M)} {V : Field M} {D α : ℝ},
      normalizedAction (l.val*B) A = Torus.energy → Carries hρ t a C B₁ E →
      Kinetic E m H a.next.q α D → Small q V →
      ∀ Z : Form (Slice.bare l M τ (normalizedAction (l.val*B) A) V (E.center V)),
        Stable Z k B ε (windowHigh s τ k) := by
  obtain ⟨q,z,f⟩ := wilson_law s τ k p b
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
