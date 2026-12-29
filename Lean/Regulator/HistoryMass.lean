import HistoryTails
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

def MassAt (s₁ s₂ : Scale l 1 1) (R K t a b c r d τ L T C₂ C₃ : ℝ) (k : ℤ)
    (n : ℕ) (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))) (cuts : ℕ → ℝ)
    (H C₀ t₀ D : ℝ) :=
  ∃ (u : Ledger z) (I J : Laws (z n).grid) (T' : Profile (z n).grid)
    (plan : Schedule (Recorded t c b k u) s₁ s₂ R K t c τ cuts
      (z 0).grid (z 0).coupling k n (z n) I J T'),
    u.W = W ∧ u.Balanced s₂ t L T n ∧
    Priced u s₂.disk.data.pos t C₂ C₃ n ∧ Sharp l u C₂ C₃ n ∧
    Schedule.every (Localized t a b d k u) plan ∧
    Schedule.every (Energy C₃ r t s₂.r) plan ∧
    (∀ i ≤ n, ∃ X Y, OnLedger (z i) u k i X Y ∧ Energy C₃ r t s₂.r i (z i) Y) ∧
    CapReturn l C₂ C₃ H u k n J ∧
      ∀ j < n, ∃ X Y, OnLedger (z j) u k j X Y ∧ Energy C₃ r t s₂.r j (z j) Y ∧
        Y.mass / ‖(original z k).trace‖ ≤
          Real.exp (compactPrice l C₂ C₃ H z n j + (fixedPart (Forest.Fold.responseCost C₃ r (t/2) s₂.r) (1/8) t₀ +
              gradient (Forest.Fold.responseCost C₃ r (t/2) s₂.r) t₀ (Forest.slope C₀ 0 D) *
                boxSize (z n) * (z j).coupling))

theorem remove_tests {s₁ s₂ : Scale l 1 1} {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
    {r₀ C₀ c₀ t₀ : ℝ}
    (f : FacesAt s₁ s₂ R K t a b c r d τ L₀ T₀ C₂ C₃ k n z₀ W (fun _ => ε)
      H r₀ r₀ C₀ c₀ t₀ D)
    (tall : Tall m₀ (z₀ n).grid)
    (tests : HistoryTests s₁ s₂ R K t a b c d ε τ L₀ T₀ k n z₀ m₀ r₀ C₀ c₀ t₀) :
    MassAt s₁ s₂ R K t a b c r d τ L₀ T₀ C₂ C₃ k n z₀ W (fun _ => ε) H C₀ t₀ D := by
  obtain ⟨u,I,J,T,w,link,bal,price,sharp,loc,e,h,get⟩ := f
  obtain ⟨pass,ball⟩ := tests tall u I J T w bal loc
  exact ⟨u,I,J,T,w,link,bal,price,sharp,loc,e,h,get pass (ball _ le_rfl)⟩

def FixedMass (p : Setup l τ k) (M : Shape) :=
  ∃ H D, 0 < H ∧ Forest.Prices p.c₀ D ∧
    ∀ᶠ β : ℝ in atTop, 0 < β ∧
      ∀ n : ℕ, ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
        (z n).grid = M ∧ (z n).coupling = β ∧
        (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
        MassAt p.s₁ p.s₂ p.R p.K p.t p.a p.b p.c p.r p.d τ p.L p.T p.C₂ p.C₃ k
          n z W (fun _ => p.ε) H p.C p.t₀ D

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
