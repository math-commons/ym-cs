import RectPush
import DeckPath
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover
variable {N : Shape} {t b c β ε δ : ℝ}
  {P : Field (fine l M) → ℝ} {E : Branch l M β τ P}
  {u : AngleSlot M → ℝ} {W₀ : Comparison.Window l M}
open YMCS.HighForm
variable {A : Field (fine l M) → ℝ} {B : Branch l M β τ A} {J : Laws (fine l M)}
variable {η γ cost : ℝ} {hs : 0 ≤ heat τ ε}
  {P' A' : Field (fine l N) → ℝ} {E' : Branch l N β τ P'} {B' : Branch l N β τ A'}
  {W₁ : Comparison.Window l N} {J' : Laws (fine l N)}
  (a₀ : Rect M N)
  (one : LayerCut t c b ε δ η γ D B E J W₀ hs)
  (two : LayerCut t c b ε δ η γ D B' E' J' W₁ hs)
  (ht : 0 < τ) (pc : 0 < c) (cb : c < b)

include two in
lemma next_germ (g : (a₀.finer l).periodic A') :
    (a₀.finer l).periodic P' := by
  intro w
  filter_upwards [g w,two.action,w.roll_limit.eventually two.action] with V v e d
  exact d.trans (v.trans e.symm)

include ht two in
lemma next_turn (g : (a₀.finer l).periodic A') (z : Translation a₀) :
    (∀ᶠ V in 𝓝 (1 : Field N), E'.center (z.roll V) = (z.finer l).roll (E'.center V)) ∧
      z.invariant B'.output := by
  have w := z.stationary_turn B' g two.solved.choose_spec ht
  refine ⟨?_,w.mono fun _ r => r.2⟩
  filter_upwards [w,two.centers,z.roll_limit.eventually two.centers] with V v e d
  rw [e,d,v.1]

include ht one two in
lemma next_copy (f : (a₀.finer l).restricts A A') (g : (a₀.finer l).periodic A') :
    (a₀.finer l).restricts P P' ∧
      (∀ᶠ V in 𝓝 (1 : Field M), E'.center (a₀.copy V) = (a₀.finer l).copy (E.center V)) ∧
      a₀.restricts B.output B'.output := by
  have w := a₀.stationary_copy B B' f g one.solved.choose_spec two.solved.choose_spec ht
  refine ⟨?_,?_,w.mono fun _ r => r.2⟩
  · filter_upwards [f,one.action,(a₀.finer l).copy_limit.eventually two.action] with V v e d
    rw [e,d,v]
  filter_upwards [w,one.centers,a₀.copy_limit.eventually two.centers] with V v e d
  rw [e,d,v.1]


structure CoupledLaw (a : Rect M N) (t c cost : ℝ) (A : Field M → ℝ)
    (D : Field N → ℝ) (X : Laws M) (Y : Laws N) : Prop where
  copy : a.restricts A D
  periodic : a.periodic D
  turns : ∀ z : Translation a, Turns z t c Y
  law : GoodLaw a t c cost X Y

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
