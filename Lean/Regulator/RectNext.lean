import RectTurns
import RectLaw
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

variable (a₀ : Translation p₀) {P' : Field (fine l N) → ℝ} {E' : Branch l N β τ P'}
  {W₁ : Comparison.Window l N} {J' : Laws (fine l N)}
  (hs : 0 ≤ heat τ ε)

theorem turns_step (cb : c < b) (pc : 0 < c) (he : 0 < ε) (hd : 0 < δ)
    (win : Returns E' W₁ t c ε δ)
    (reg : J'.Regular) (y : Turns (a₀.finer l) t c J')
    (live : ∀ j, PatchLive (component (J'.out W₁.cut hs) j) t b)
    (germ : (a₀.finer l).invariant P')
    (ce : ∀ᶠ V in 𝓝 (1:Field N),
      E'.center (a₀.roll V) = (a₀.finer l).roll (E'.center V)) :
    Turns a₀ t c (J'.out W₁.cut hs) := by
  refine turns_extend a₀ (reg.step W₁ hs) cb pc live ?_
  have r : ∀ᶠ u in 𝓝 (0 : AngleSlot N → ℝ), ‖u‖ ≤ c :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (by simpa using pc))
  have f : ∀ᶠ U in 𝓝 (1:Field (fine l N)),
      normalizedAction β P' ((a₀.finer l).roll U) = normalizedAction β P' U := by
    filter_upwards [germ] with U h
    rw [normalizedAction,h,normalizedAction]
  have g := exp_tends N t
  filter_upwards [r,g.eventually ce,((Slice.center_tends E').comp g).eventually
    f.eventually_nhds] with u hu eq k j
  obtain ⟨F⟩ := win.forms _ hu
  have z := win.cut _ hu F
  have e := (exchange_norm a₀ u).trans hu
  have a : ∃ Q : Form (Slice.bare l N τ (normalizedAction β P')
      (expPoint t (exchanged a₀ u)) (E'.center (expPoint t (exchanged a₀ u)))),
      Comparison.Identifies W₁ Q ε (δ/ε) := by
    obtain ⟨Q⟩ := win.forms _ e
    exact ⟨Q,(win.cut _ e Q).1⟩
  rw [exchange_exp,eq] at a
  obtain ⟨Q,w⟩ := a
  have adm := Forest.component_admitted reg j
  have h := a₀.exchange_window F Q k _ z.1 w he (div_pos hd he) adm
    (fun x hx => y j _ (z.2 x ((box_balls x).mp hx)))
  rw [Forest.component_out,Forest.component_out]
  exact h

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
