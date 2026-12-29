import DeckPatchLaw
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

variable {m' : ℕ+} {S₀ : Setup l τ k}
open Forest (count Reference Tall)

open Forest.Repeated


variable (a₀ : Double M N) {P' : Field (fine l N) → ℝ} {E' : Branch l N β τ P'}
  {W₁ : Comparison.Window l N} {J' : Laws (fine l N)}
  (hs : 0 ≤ heat τ ε)

theorem turns_step (cb : c < b) (pc : 0 < c) (he : 0 < ε) (hd : 0 < δ)
    (win : Returns E' W₁ t c ε δ)
    (reg : J'.Regular) (y : Turns (a₀.finer l) t c J')
    (live : ∀ j, PatchLive (component (J'.out W₁.cut hs) (lawOf j)) t b)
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
  have adm := positive_regular reg j
  rw [positive_component] at adm
  have h := a₀.exchange_window F Q k _ z.1 w he (div_pos hd he) adm
    (fun x hx => y j _ (z.2 x ((box_balls x).mp hx)))
  cases j <;> exact h

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
