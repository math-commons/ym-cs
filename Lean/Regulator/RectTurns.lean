import RectOperators
import RectWilson
import DeckPatchLaw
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
variable {N : Shape} {p₀ : Rect M N} {t b c β ε δ : ℝ}

def Turns (a : Translation p₀) (t c : ℝ) (J : Laws N) :=
  ∀ j : LawIndex, ∀ U, Reenters t c U → component J j (a.roll U) = component J j U

lemma turns_bare (a : Translation p₀) (k : ℤ) (β t c : ℝ) :
    Turns a t c (Laws.start N β k) := by
  intro j U _
  cases j
  · change density β k _ = density β k _
    rw [density,density,a.roll_det,gauge,gauge,a.roll_energy]
  · change (gauge β _:ℂ) = (gauge β _:ℂ)
    rw [gauge,gauge,a.roll_energy]
  exact congrArg Complex.ofReal (a.roll_paired β k U)

lemma turns_extend (a : Translation p₀) {J : Laws N} (reg : J.Regular) (bc : c < b)
    (pc : 0 < c) (live : ∀ j, PatchLive (component J j) t b)
    (h : ∀ᶠ u in 𝓝 (0 : AngleSlot N → ℝ), ∀ j,
      component J j (a.roll (expPoint t u)) = component J j (expPoint t u)) :
    Turns a t c J := by
  rintro j U ⟨_,⟨u,z,rfl⟩,g,e⟩
  have hu : ‖u‖ ≤ c := by simpa using z
  let F := component J j
  have y := (live j).1
  have k : F (a.roll (expPoint t u)) = F (expPoint t u) := by
    refine continue_real (u := fun w => F (expPoint t (exchanged a w)))
      (v := fun w => F (expPoint t w)) (pc.trans bc) ?_ y ?_ (hu.trans_lt bc)
    · intro w hw
      exact (y _ ((exchange_norm a w).trans_lt hw)).comp w
        (exchanged a).contDiff.contDiffAt
    filter_upwards [h] with w hw
    simp only [F,exchange_exp,hw]
  have w : a.roll (rotate g U) = rotate (g ∘ a.turn) (a.roll U) := by
    funext i
    simp only [Translation.roll,rotate,a.roll_step,Function.comp_apply]
  unfold F at k
  have r := Forest.component_admitted reg j
  rw [e,w,r.inv,r.inv] at k
  exact k

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
