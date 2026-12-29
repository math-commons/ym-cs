import CloverShellTangentTuning
/-! Uniform signed bound for the first interaction on the physical Wilson Hessian, over arbitrary torus shapes. -/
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

theorem stable_expansion (s : Scale l m H) (τ : ℝ) (k : ℤ) (a : 0 < ε) (b : ε < 1/6) :
    ∀ᶠ B : ℝ in atTop, ∀ {M : Shape} {U : Field (fine l M)} {V : Field M}
      {Z : Form (Slice.bare l M τ Torus.energy V U)} {G : RootIndex l M → HighSeries l M},
      Represents s Z (l.val*B) k (allowed s) G → Stable Z k B ε (windowHigh s τ k) := by
  filter_upwards [tuned s τ k a b,eventually_gt_atTop 0] with B u p M U V Z G h
  obtain ⟨P,v,t,d,r,m₀⟩ := u
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have unit : OutputUnits (l.val*B) l P.t := by rw [OutputUnits,t,units_at l p]
  have x := display_close (display s Z h le_rfl unit) v m₀
  rw [d,t,r] at x
  exact x

theorem wilson_law (s : Scale l m H) (τ : ℝ) (k : ℤ) (a : 0 < ε) (b : ε < 1/6) :
    ∃ q, 0 < q ∧ ∀ᶠ B : ℝ in atTop, ∀ {M : Shape} {U : Field (fine l M)} {V : Field M}
      {Z : Form (Slice.bare l M τ Torus.energy V U)}, Controls m H Z → Small s.η U →
      Small q V → Stable Z k B ε (windowHigh s τ k) := by
  obtain ⟨q,g⟩ := chart_size s.recipe.pos
  refine ⟨q,g.e,?_⟩
  filter_upwards [stable_expansion s τ k a b] with B h M U V Z c u v
  obtain ⟨G,t⟩ := high_interaction s Z (l.val*B) k c u g v (allowed_pos s).le le_rfl
  exact h t

end
end YMCS.Torus.Vacuum.Comparison
