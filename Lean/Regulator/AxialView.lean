import AxialIntegral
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

def face (_B : Branch l M β τ A) :=
  Slice.bare l M τ (normalizedAction β A) 1 1

def frameAt (B : Branch l M β τ A) (t : ℝ) (V : SeriesMat l M) (O : Op l M) :=
  (∃ W : Form (face B), HighForm.root W.symm = O) ∧
    ∀ z x, readHigh V t z 0 x = injection O z x

lemma fixed (B : Branch l M β τ A) (t : ℝ) :
    lift (atField t (enter t (0 : AngleSlot M → ℝ))) = 1 ∧
      leftAction B (atField t (enter t 0)) = face B := by
  have e : lift (atField t (enter t (0 : AngleSlot M → ℝ))) = 1 := by
    simp [gate_zero,atField,lift_zero]
  exact ⟨e,by rw [leftAction,e,center_one]; rfl⟩

lemma recast {D E : Space2 l M → ℝ} (h : D = E) (W : Form D) :
    ∃ W' : Form E, HighForm.root W'.symm = HighForm.root W.symm := by
  subst E
  exact ⟨W,rfl⟩

lemma view (f : RepresentsFeed B t z k V S R₁ N₁) :
    ∃ O, frameAt B t V O := by
  obtain ⟨hw,W,d,_⟩ := f.self_of_nhds zero_box
  refine ⟨HighForm.root W.symm,?_,fun _ _ => high_agrees hw _ d⟩
  exact recast (fixed B t).2 W

lemma at_origin (p : ReadsPoint S 0 0) (h : ∀ i, Scalar.value (N₁ i) 0 = 0) :
    oldAt S N₁ (unitPoint 0 zero_box) = 0 := by
  apply sum_eq_zero
  intro i _
  rw [unit_reading,follow S _ p.1 p.2.1 p.2.2,h]

def shiftedField (O : Op l M) (z : ℝ) (x : Slot l M → ℝ) :=
  displace l M 1 (injection O z x).ofLp

def angle (O : Op l M) (t z : ℝ) (x : Slot l M → ℝ) :=
  Link.angular (t/2) (shiftedField O z x)

lemma close (O : Op l M) (z : ℝ) :
    Tendsto (shiftedField O z) (𝓝 0) (𝓝 1) :=
  (at_displaced _).comp (injection_small O z)

lemma small_angle (O : Op l M) (z : ℝ) (p : 0 < t) :
    Tendsto (angle O t z) (𝓝 0) (𝓝 0) :=
  (angle_tends (half_pos p)).comp (close O z)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
