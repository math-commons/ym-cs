import DeckAlign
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


variable (a₀ : Double M N)
  {P' : Field (fine l N) → ℝ} {E' : Branch l N β τ P'}
  (baseReg : SmoothBranch E t c) (fullReg : SmoothBranch E' t c)
  (modes₀ : Free l N ≃ Free l M × Bool)
  (hp : ∀ i, (modes₀ i).1 = a₀.slot i)


variable {W₁ : Comparison.Window l N}
  (win : Returns E W₀ t c ε δ) (wide : Returns E' W₁ t c ε δ)
  (pc : 0 < c)
  (ce : ∀ᶠ V in 𝓝 (1 : Field M), E'.center (a₀.copy V) = (a₀.finer l).copy (E.center V))
  (dc : (a₀.finer l).restricts P P') (dr : (a₀.finer l).invariant P')

include baseReg fullReg hp win wide pc ce dc dr in
lemma align_germ :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ),
      Aligned a₀ modes₀ (localOp E t u) (localOp E' t (pulled a₀ u)) := by
  have g := exp_tends M t
  have v := (Slice.center_tends E).comp g
  have f : ∀ᶠ U in 𝓝 (1:Field (fine l M)),
      normalizedAction β P' ((a₀.finer l).copy U) = 2*normalizedAction β P U := by
    filter_upwards [dc] with U h
    rw [normalizedAction,h,normalizedAction,mul_div_assoc]
  have y : ∀ᶠ U in 𝓝 (1:Field (fine l N)),
      normalizedAction β P' ((a₀.finer l).roll U) = normalizedAction β P' U := by
    filter_upwards [dr] with U h
    rw [normalizedAction,h,normalizedAction]
  have m : ∀ᶠ u in 𝓝 (0:AngleSlot M → ℝ), ‖u‖ ≤ c :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (by simpa using pc))
  filter_upwards [m,g.eventually ce,v.eventually f.eventually_nhds,
    ((a₀.finer l).copy_limit.comp v).eventually y.eventually_nhds] with w h k b j
  have z := actual_op fullReg wide ((pull_norm a₀ w).trans h)
  rw [pull_exp,k] at z
  exact aligns a₀ modes₀ hp (actual_op baseReg win h) z b j

include baseReg fullReg hp win wide pc ce dc dr in
/-- The restriction and the exchange identities on the whole closed
window are consequences of germ identities for the actions. -/
theorem align_window (b : ‖u‖ ≤ c) :
    E'.center (a₀.copy (expPoint t u)) = (a₀.finer l).copy (E.center (expPoint t u)) ∧
      Aligned a₀ modes₀ (localOp E t u) (localOp E' t (pulled a₀ u)) := by
  have h := align_germ a₀ baseReg fullReg modes₀ hp win wide pc ce dc dr
  exact ⟨centers_extend a₀ baseReg fullReg ((exp_tends M t).eventually ce) b,
    diagonal_extend a₀ baseReg fullReg (h.mono fun _ w => w.1) b,
    perm_extend a₀ fullReg modes₀ (h.mono fun _ w => w.2) b⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
