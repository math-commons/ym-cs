import LevelWeightedMismatch
import LevelWeightedHaar
import LevelWeightedScale
/-!
# Displaced fields have an angular parametrization with bounded series
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Weighted
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {F : Space2 l M → ℝ} {W : Form F}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open YMCS.HighForm.Series YMCS.MeanSeries YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open Slice.Continuation
variable {α B z r ρ : ℝ}
open ScoreRows ScoreRows.Propagation Assembly YMCS.SeriesGradient YMCS.ClassicalTail
variable {η y h : ℝ} {R : Dens (fine l M)} {hr : 0 ≤ r}
structure Raw (s : Scale l m H) (W : Form F) (U : Field (fine l M)) where
  map : AngleSlot (fine l M) → HighSeries l M
  coords : (Slot l M → ℝ) → Space (fine l M)
  bound : ∀ i, cost (w (markAt l M) s.disk.data.pos.le {fineMark (fine l M) i}) (map i) ≤ 1
  small : ∀ u, (∀ j, |u j| ≤ 1) → ‖coords u‖ ≤ s.ρ
  eval : ∀ u, ∀ f : ∀ j, |u j| ≤ 1, ∀ i, evaluate (unitPoint u f) (map i) =
    ↑(divide s.ρ (coords u) i)
  trueAt : ∀ u, (∀ j, |u j| ≤ 1) → linksOf (coords u) = shifted W U (scaleHigh s) u

theorem raw (b : Bound s W) (c : Small s.η U) : Nonempty (Raw s W U) := by
  obtain ⟨y,g⟩ := chart_size s.recipe.pos
  have e : Small y (1 : Field M) := by
    intro i
    simpa [op.zero] using g.e
  have p := (allowed_pos s).le
  have a : allowed s ≤ s.limit := min_le_left _ _
  let v := values W s U 1 (allowed s)
  refine ⟨⟨fun i => dataBoth W s U 1 (allowed s) (.inl i),
    fun u => angles (innerSite l M) s.ρ (v u),fun i => fit_pair b c g e p a (.inl i),?_,?_,?_⟩⟩
  · intro u f
    apply (pi_norm_le_iff_of_nonneg s.recipe.pos.le).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg s.recipe.pos.le).mpr
    intro j
    change ‖s.ρ * v u (.inl (i,j))‖ ≤ s.ρ
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos s.recipe.pos]
    exact mul_le_of_le_one_right s.recipe.pos.le ((values_pair b c g e p a u f).1 _)
  · intro u f i
    rw [(values_pair b c g e p a u f).2.1]
    change ↑(v u (.inl i)) = Complex.ofReal (s.ρ⁻¹ * (s.ρ * v u (.inl i)))
    rw [inv_mul_cancel_left₀ s.recipe.pos.ne']
  · exact fun u f => (values_pair b c g e p a u f).2.2.1

#print axioms raw

end Weighted

end YMCS.Level.PureGuard
