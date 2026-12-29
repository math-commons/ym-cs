import LoopMarkedScheduledPair
import RadiusScheme
/-!
# Keep the actual selected disk before choosing the high scale

As in CentreDisk and DepthInput, but keeping the room and the selected disk
at the common size needed for marked retuning.
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Selection
open YMCS.Descent YMCS.Torus.Vacuum
open Slice Slice.Continuation Combined Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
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


variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)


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


open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {α₀ : ℝ} {ha : 0 < α₀} {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
  {m₂ : ℕ} {r₀ c₀ t₀ η ρ₁ y₁ B₀ C₀ R₀ L₁ r₁ : ℝ}

theorem open_disks (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      (∃ B, Powers.Room l B ∧ SelectedDisk l τ B) ∧ SmallResponse l τ := by
  obtain ⟨L₁,k⟩ := uniform_iteration ht
  obtain ⟨μ,D,u,w,a⟩ := four_G ht
  obtain ⟨γ,Z,p,z,g⟩ := Assembly.Smoothing.MatrixData.Axial.uniform_links ht w.le
  obtain ⟨L₂,h⟩ := Criterion.unbounded Z z
  let B := max 1 (max Z D)
  refine ⟨max (max L₁ L₂) (max (B^4) (8*Z)),?_⟩
  intro l o hl large
  have hl' : 2 ≤ l.val := by omega
  obtain ⟨s,v⟩ := max_lt_iff.mp large
  obtain ⟨b,r⟩ := max_lt_iff.mp v
  obtain ⟨x,y⟩ := max_lt_iff.mp s
  obtain ⟨_,_,c,q,_⟩ := k l o (by omega) x
  have e := lt_min p u
  have f : FaceTest l τ (min γ μ) D := face_cut (min_le_right _ _) (a l o (by omega))
  have j : Smooth l τ (min γ μ) (Z/l.val) := g hl' e (min_le_left _ _) f
  have m : Z/l.val ≤ B * YMCS.Ward.Path.ratio l := by
    rw [div_eq_mul_inv,YMCS.Ward.Path.ratio]
    exact mul_le_mul_of_nonneg_right ((le_max_left Z D).trans (le_max_right _ _)) (by positivity)
  have d : Z/l.val ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have disk := selected_disk hl' ht e (h l y) j
    (Moving.Sequence.face_grow f ((le_max_right Z D).trans (le_max_right _ _))) m c q
  exact ⟨⟨B,⟨le_max_left _ _,b⟩,disk⟩,_,_,e.le,by positivity,d,j⟩

#print axioms open_disks
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
