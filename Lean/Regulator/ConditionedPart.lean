import LogAllocation
import StationaryContrast
import RevisitZero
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

def HighPart (hs : 0 < r) (t R b : ℝ) (det : YMCS.AnalyticHistory.Family M)
    (g : YMCS.AnalyticHistory.Family N → Addition M) :=
  ∀ x, YMCS.AnalyticHistory.fits hs x R → ∀ D, Invariant D (t/2) x →
    ∃ H, YMCS.AnalyticHistory.fits hs H b ∧
      (∃ E, Invariant E (t/2) (trimRows H)) ∧
      ∀ u, Propagation.Box u →
        (g x).removed + sumAt (g x).rows u = sumAt det u + sumAt H u

variable {i : LawIndex} {H₀ H₂ : YMCS.AnalyticHistory.Family M}
  {G₀ G₁ G₂ : JointSource l M} (p₀ : 0 < t) (ht : 0 < τ)
  (old : Solved τ (fine l M) β C A)
  (o₁ : TestedRows s₁ B S V t (scaleHigh s₂) k R K G₁ L)
  (o₂ : TestedRows s₁ B S V t (scaleHigh s₂) j R K G₂ L)
  (o₀ : TestedRows s₁ B S V t (scaleHigh s₂) 0 R K G₀ L)
  (lifted : LiftGerm B t (scaleHigh s₂) V L)

include p₀ ht old o₁ lifted in
lemma access : Accessible S t := by
  intro D
  obtain ⟨E,w⟩ := align_centers old p₀ lifted o₁ D ht
  exact ⟨E,w.1⟩

include p₀ ht old o₁ o₂ o₀ lifted in
theorem high_part [LinearOrder (Free l M)] (hl : 2 ≤ l.val)
    (eq : s₂.r = s₁.r) (p : 0 ≤ T₀)
    (le : fixed s₁ k j R K ≤ C₁)
    (ready : TwoFields.Coarse.Ready s₂ (C₁+T₀) T₁)
    (det : YMCS.AnalyticHistory.Family M) :
    HighPart s₂.disk.data.pos t T₀ (highPrice l T₁.u * T₁.t^2) det
      (addIncoming volume det (joined G₁ G₂ G₀) L ready) := by
  intro x fit D h
  have r := joint_cost eq o₁ o₂ o₀ p fit
  have a : TwoFields.Anchors s₂ (TwoFields.corners l M) (C₁+T₀)
      (joined G₁ G₂ G₀ + TwoFields.inserted x L) :=
    ⟨fun i => (r.price i).trans (add_le_add_left le _),r.starts⟩
  have b := a
  rw [join_once] at b
  obtain ⟨H,_,_,g⟩ := joint_rotation p₀ ht old h o₁ lifted
    (o₁.feed x D lifted h) (o₂.feed x D lifted h) (o₀.feed x D lifted h) b ⟨_,Filter.univ_mem⟩
  have e := g T₁ ready.toTuning
  rw [← join_once] at e
  have y := TwoFields.unit_coordinates (l := l) s₂.disk.data.pos M
  refine ⟨_,TwoFields.Coarse.fresh_price s₂ _ _ volume TwoFields.coordinates
    s₂.disk.data.pos a ready y hl le_rfl,
    ⟨H,TwoFields.Coarse.trim_invariant s₂ _ _ volume TwoFields.coordinates
      s₂.disk.data.pos H a ready y e⟩,?_⟩
  exact fun u hu => TwoFields.Coarse.read_fresh s₂ _ _ volume TwoFields.coordinates det _ u hu

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
