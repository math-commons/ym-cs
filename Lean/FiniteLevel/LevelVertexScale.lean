import LevelVertexBudget
/-!
# The physical inverse coupling supplies the full angular gain
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Vertex
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {W : Form (Slice.bare l M τ energy V U)} {k : ℤ}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
theorem gain (s : Scale l m H) (hd : 0 < δ) (hn : 1 ≤ n)
    (ht : 0 < t) (hb : 0 < β) (units : OutputUnits β l t) :
    price s t δ 0 * supportPrice s (lightPrice s n) ≤
      coeff s δ*n/β*(δ/t)^2 := by
  have p := highRadius_pos s
  refine (mul_le_mul_of_nonneg_left (light_le s hn) (price_nn s ht hd 0)).trans_eq ?_
  rw [price,pow_zero,mul_one,coeff,← (show β*t^2 = l.val from units)]
  field_simp

theorem start_at (s : Scale l m H) (he : 0 < ε) (n : ℕ) :
    ∀ᶠ β : ℝ in atTop, 0 < β ∧ coeff s δ * n / β ≤ ε/4 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (4*coeff s δ*n/ε)] with β hb b
  refine ⟨hb,(div_le_iff₀ hb).mpr ?_⟩
  linarith [(div_le_iff₀ he).mp b]

#print axioms gain
#print axioms start_at

end Vertex

end YMCS.Level.PureGuard
