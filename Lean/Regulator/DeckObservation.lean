import DeckWindow
import DoubleLocalTest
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

open YMCS.HighForm
variable {η γ cost : ℝ} {J' : Laws (fine l N)}
  (one : ChartFor τ t c ε δ η (normalizedAction β P) E.center J W₀)
  (two : ChartFor τ t c ε δ η (normalizedAction β P') E'.center J' W₁)
  (rows : Prices E' t c γ K)
  (even : ∀ j : Bool, ∀ U, Reenters t c U →
    weightOf j J' ((a₀.finer l).roll U) = weightOf j J' U)

def PhysicalTests (a₀ : Double M N) (height : Tall m₀ M) (τ ε R η E₀ : ℝ)
    (p : 0 ≤ η) (W : Comparison.Window l M) (W' : Comparison.Window l N)
    (F : Field (fine l M) → ℝ) (G : Field (fine l N) → ℝ)
    (A : Field (fine l M) → ℝ) (A' : Field (fine l N) → ℝ)
    (U : Field M) (U' : Field (fine l M)) :=
  ∃ (L : Form (Slice.bare l M τ A U U'))
    (H : Form (Slice.bare l N τ A' (a₀.copy U) ((a₀.finer l).copy U'))),
    Comparison.Identifies W L ε R ∧ Comparison.Identifies W' H ε R ∧
    LocalTests (l := l) a₀ height η R E₀ p (physicalPacket L F ε R) (physicalPacket H G ε R)

include baseReg fullReg win wide pc ce dc dr one two rows even in
theorem physical_tests (height : Tall m₀ M) (he : 0 < ε) (rad : ε ≤ δ)
    (e₀ : 0 ≤ η) (j : Bool) (hu : ‖u‖ ≤ c) {E₀ : ℝ}
    (prior : ∀ U V, Angles (a₀.finer l) t c U V →
      |Real.log (weightOf j J U)-Real.log (weightOf j J' V)/2| ≤ E₀) :
    PhysicalTests (l := l) a₀ height τ ε (δ/ε) η E₀ e₀ W₀ W₁ (weightOf j J) (weightOf j J')
      (normalizedAction β P) (normalizedAction β P') (expPoint t u)
      (E.center (expPoint t u)) := by
  obtain ⟨p,k⟩ := a₀.modes l
  obtain ⟨e,w⟩ := align_window a₀ baseReg fullReg p k win wide pc ce dc dr hu
  obtain ⟨F,u₀,ad,inc⟩ := one.reads u hu
  have z := at_point fullReg two rows j ((pull_norm a₀ u).trans hu)
    (a₀.geometry l height) (fun _ _ => rfl)
  rw [pull_exp,e] at z
  obtain ⟨G,r,u₁,ad',inc',y'⟩ := z
  obtain ⟨_,_,d,h'⟩ := baseReg
  rw [← (h' _ (hu.trans_lt d)).2.2 F,← r] at w
  have h := a₀.test p k F G w.1 w.2 (weightOf j J) (weightOf j J') height he ((one_le_div he).mpr rad)
    ad (positive_nn one.good j) (positive_nn two.good j)
    (inc j (selfCover l M) (fun _ _ => rfl)) inc' e₀
    (fun x hx => even j _ (ad' _ hx)) prior
  exact ⟨F,G,u₀,u₁,h⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
