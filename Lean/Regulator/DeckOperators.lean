import DeckChart
import DeckDescentGerm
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


def localOp (E : Branch l M β τ P) (t : ℝ) (u : AngleSlot M → ℝ) :=
  hessAt E (angleInput t u)

def SmoothBranch (E : Branch l M β τ P) (t c : ℝ) :=
  ∃ d, 0 < d ∧ c < d ∧
    ∀ u, ‖u‖ < d →
      FieldAt (fun w => E.center (expPoint t w)) u ∧
      (∀ i j, ContDiffAt ℝ ω (fun w => mat (localOp E t w) i j) u) ∧
      ∀ P : CoreForm E t u, P.op = localOp E t u

lemma smooth_move (v : Move s₁ s₂ R K t c ε δ B E W₀) : SmoothBranch E t c := by
  obtain ⟨_,d,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,core,g,y,m,_⟩ := v.data
  refine ⟨d,y.1,m,fun _ h => ⟨actual_at g y core h,hess_at g y core h,?_⟩⟩
  intro F
  rw [Comparison.unique_form E (core.kinetic.localAt _ (y.2.2 h)) F,
    angle_coord g y h,localOp,hessAt]

lemma smooth_value {X : (AngleSlot M → ℝ) → Op l M}
    (h : ∀ i j, ContDiffAt ℝ ω (fun w => mat (X w) i j) u)
    (z : Space2 l M) (i : Free l M) (k : Axis) :
    ContDiffAt ℝ ω (fun w => X w z i k) u := by
  have e : (fun w => X w z i k) =
      (fun w => ∑ a : Slot l M, (mat (X w) (i,k) a).re * z a.1 a.2) := by
    funext w
    rw [apply_op (i,k)]
    rfl
  rw [e]
  exact ContDiffAt.sum fun j _ => (Germ.real (h (i,k) j)).mul contDiffAt_const

variable (a₀ : Double M N)

def pulled (a₀ : Double M N) : (AngleSlot M → ℝ) →L[ℝ] (AngleSlot N → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v i => v ((a₀.project i.1.1,i.1.2),i.2)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

lemma pull_exp (t : ℝ) (u : AngleSlot M → ℝ) :
    expPoint t (pulled a₀ u) = a₀.copy (expPoint t u) := rfl

lemma pull_norm (u : AngleSlot M → ℝ) : ‖pulled a₀ u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => norm_le_pi_norm u ((a₀.project i.1.1,i.1.2),i.2)

def exchanged (a₀ : Double M N) : (AngleSlot N → ℝ) →L[ℝ] (AngleSlot N → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v i => v ((a₀.turn i.1.1,i.1.2),i.2)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

lemma exchange_exp (t : ℝ) (u : AngleSlot N → ℝ) :
    expPoint t (exchanged a₀ u) = a₀.roll (expPoint t u) := rfl

lemma exchange_norm (u : AngleSlot N → ℝ) : ‖exchanged a₀ u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => norm_le_pi_norm u ((a₀.turn i.1.1,i.1.2),i.2)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
