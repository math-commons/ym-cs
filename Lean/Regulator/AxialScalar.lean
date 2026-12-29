import AxialAccount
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

open YMCS.RootCount YMCS.PhysicalRows

variable {U₁ U₂ : Array l M} {R₁ R₂ R₃ : JointSource l M}
  {T₂ : Parameters}

variable {R₄ : JointSource l M} {F : LawIndex → JointSource l M}

variable {O : Op l M} {N₁ N₂ : YMCS.AnalyticHistory.Family (fine l M)}
  {D' : Domain (fine l M)} {Y₁ : Rows (fine l M)}

variable {H₀ H₂ : YMCS.AnalyticHistory.Family M}
    {g : Update (fine l M) M} {C₂ C₃ : ℝ}
    [LinearOrder (Free l M)]

variable {Y₂ : Rows M} {i : LawIndex}

theorem joint_bound (p : 0 < t) (old : Solved τ (fine l M) β C A)
    (e : ReadsPoint S 0 0) (lifted : LiftGerm B t (scaleHigh s₂) V L)
    (o : TestedRows s₁ B S V t (scaleHigh s₂) j R K R₁ L) (eq : s₂.r = s₁.r)
    (f : ∀ i, Check s₂ B V S T₁ D t L₀ T₀ (leftLevel k i) (rightLevel k i) (H₀ + Y₂ i) (g i))
    (pay : ∀ i, Payment B t (leftLevel k i) (rightLevel k i) (Y₂ i))
    (r : TwoFields.Coarse.Ready s₂ D T₁) (p₀ : 0 ≤ D)
    (c : YMCS.PhysicalRows.Setup T₁ T₂ q)
    (u : ∀ i, RealStored s₂.disk.data.pos (t/2) T₀ (Y₁ i))
    {Y₃ : Rows M} (acc : ∀ i, Accounts s₂.disk.data.pos (t/2) L₀ S (Y₁ i) (g i (Y₁ i)) (Y₃ i))
    (w : RealStored s₂.disk.data.pos (t/2) C₁ N₁) (b : |q| * C₁ ≤ D)
    (d : ∀ u, ‖u‖ < 1 → discrepancy Y₁ u = (sumAt N₁ u).re)
    (ha : 0 < α) (hb : 0 < β₀) (scale : q = α*β₀) :
    SourceRows.Step (-delta (fun i => increment S (g i) (Y₁ i)))
      β₀ (Fintype.card (Site M)/β₀^3) (oneStepCost l α) := by
  obtain ⟨D',inv⟩ := w.2
  obtain ⟨O,a⟩ := view (o.feed N₁ D' lifted inv)
  choose F g₀ using fun i => f i a e (u i) (acc i)
  have h : models B O t (scaleHigh s₂) k Y₁ F := fun i => (g₀ i).2.1
  have g₁ (i) : even (F i) := by
    obtain ⟨_,v⟩ := (u i).2
    exact reverse old a (h i) v
  obtain ⟨G',g',y,m⟩ := insert p old a e lifted o eq h w b d
  have j := four r p₀ c (fun i => (g₀ i).1) g' (fun i =>
    match_weight (h .signed) (h i) _) g₁ y m ha hb scale
  have v := (stationary_contrast (H₀ := H₀) p k Y₂ pay).self_of_nhds
  change delta (fun i => sumAt (H₀ + Y₂ i) 0) = 0 at v
  have eq₀ : delta (fun i => increment S (g i) (Y₁ i)) =
      delta (fun i => sumAt (H₀+Y₂ i) 0) + (Real.log ‖wholeMix s₂ (F .signed) T₁ 0‖ -
      (Real.log ‖wholeMix s₂ (F .empty) T₁ 0‖ + Real.log ‖wholeMix s₂ (F .paired) T₁ 0‖)/2) := by
    simp only [delta,(g₀ _).2.2]
    ring
  rw [eq₀,v,zero_add]
  exact j

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
