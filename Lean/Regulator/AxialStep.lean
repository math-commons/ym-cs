import AxialScalar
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

def rateCost (l : ℕ+) (C₂ C₃ : ℝ) := oneStepCost l (speed C₂ C₃)

lemma cost_pos (l : ℕ+) (p : 0 ≤ C₂) (d : 0 ≤ C₃) : 0 < rateCost l C₂ C₃ :=
  oneStepCost_pos (speed_pos p d)

/-- The error allowed per coarse site uses the output coupling. -/
def Rate (l : ℕ+) (h : 0 < r) (t L₀ T₀ D δ u β β' : ℝ)
    (S : YMCS.AnalyticHistory.Map N M) (g : Update N M) :=
  ∀ C₃, 0 ≤ C₃ → 1 ≤ D → δ ≤ u → 1 ≤ speed (highPrice l u) C₃ * β' →
    ∀ {x : Rows N} {x' : Rows M} {X}, (∀ i, RealStored h (t/2) T₀ (x i)) →
    (∀ i, Accounts h (t/2) L₀ S (x i) (g i (x i)) (x' i)) →
    RealStored h (t/2) (C₃/β) X →
    (∀ v, ‖v‖ < 1 → discrepancy x v = (sumAt X v).re) →
    SourceRows.Step (-delta (fun i => increment S (g i) (x i)))
      β' (Fintype.card (Site M)/β'^3) (rateCost l (highPrice l u) C₃)

lemma inherited_price (d : 0 ≤ C₃) (u : 0 ≤ C₂) (p : 0 < β) (l : ℕ+) (h : 1 ≤ D) :
    |speed C₂ C₃ * (β/l.val)| * (C₃/β) ≤ D := by
  have s := speed_pos u d
  have g : (1:ℝ) ≤ l.val := by exact_mod_cast l.property
  rw [abs_of_pos (by positivity),show speed C₂ C₃ * (β/l.val) * (C₃/β) =
    (speed C₂ C₃ * C₃)/l.val by field_simp]
  exact (div_le_self (mul_nonneg s.le d) g).trans ((speed_cost u d).trans h)

theorem rate (p : 0 < t) (old : Solved τ (fine l M) β C A)
    (e : Accessible S t) (lifted : LiftGerm B t (scaleHigh s₂) V L)
    (o : TestedRows s₁ B S V t (scaleHigh s₂) j R K R₁ L) (eq : s₂.r = s₁.r)
    (f : ∀ i, ∃ Y, Payment B t (leftLevel k i) (rightLevel k i) Y ∧
      Check s₂ B V S T₁ D t L₀ T₀ (leftLevel k i) (rightLevel k i) (H₀ + Y) (g i))
    (temp : T₁.t = (Real.sqrt (β/l.val))⁻¹)
    (r : TwoFields.Coarse.Ready s₂ D T₁) :
    Rate l s₂.disk.data.pos t L₀ T₀ D T₁.δ T₁.u β (β/l.val) S g := by
  intro C₃ d h width small x x' X paid acc y w
  have hb := (Schur.history (tower_properties (Slice.data old).2.1).1).1
  have u : 0 ≤ highPrice l T₁.u := by unfold highPrice; positivity
  have a : β/l.val * T₁.t^2 = 1 := by
    rw [temp,inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]
  obtain ⟨Q,c⟩ := tune l d width a (by positivity) small
  choose Y v using f
  exact joint_bound p old (e.fixes p) lifted o eq (fun i => (v i).2)
    (fun i => (v i).1) r (zero_le_one.trans h) c paid acc y (inherited_price d u hb l h) w
    (speed_pos u d) (by positivity) rfl

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
