import HistoryFolds
import DoubleSource
import OneComponent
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


lemma paid_record (tag : Recorded t c b k book i v J₁)
    (bal : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n) :
    ∃ x, Expanded t c b k i v x (book.scalar i) J₁ ∧
      ∀ p, RealStored s₂.disk.data.pos (t/2) T₀ (x p) := by
  obtain ⟨x,e,r⟩ := tag
  refine ⟨x,r,?_⟩
  have v₀ := congrArg Sigma.fst e
  change v = z₀ i at v₀
  subst v
  have eq := eq_of_heq (Sigma.mk.inj e).2
  rw [eq]
  exact fun p => bal.1 i hi p

lemma positive_regular {X : Laws M} (reg : X.Regular) (j : Bool) :
    Slice.Admitted (component X (lawOf j)) := by
  cases j
  · exact reg.e
  · exact reg.p

lemma positive_component (X : Laws M) (j : Bool) :
    component X (lawOf j) = (fun U => (weightOf j X U:ℂ)) := by
  cases j <;> rfl

lemma positive_nn {X : Laws M} (g : X.good) (j : Bool) (U : Field M) :
    0 ≤ weightOf j X U := (read_norm g U j) ▸ norm_nonneg _

lemma expanded_germ (gate : Gate t) (p : 0 < c)
    {F : Rows v.grid} {d₁ : LawIndex → ℂ}
    (e : Expanded t c b k i v F d₁ J₁)
    (pr : candidate i t v.coupling v.action v.rows =ᶠ[𝓝 1] v.action) :
    HasRows t b k v F d₁ J₁ := by
  intro u
  refine ⟨(e u).1,(e u).2.1,?_⟩
  have d : ∀ᶠ v in 𝓝 (0 : AngleSlot v.grid → ℝ), ‖v‖ < c :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using p))
  filter_upwards [pr,(angle_tends (half_pos gate.pos)).eventually d,exp_recovers gate]
    with X w z a
  have h := (e u).2.2 _ z.le
  rw [a,w] at h
  exact h

def Incoming (s : Scale l m H) (t b T₀ : ℝ) (k : ℤ) (A : Field M → ℝ) (J : Laws M) :=
  ∀ p : Bool, let i := lawOf p
              PatchLive (component J i) t b ∧ ∃ F c, RealStored s.disk.data.pos (t/2) T₀ F ∧
                GermPair A (component J i) (leftLevel k i) (rightLevel k i) c t F

theorem incoming (tag : Recorded t c b k book i v J₁)
    (bal : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n) (gate : Gate t) (p : 0 < c)
    (pr : candidate i t v.coupling v.action v.rows =ᶠ[𝓝 1] v.action) :
    Incoming s₂ t b T₀ k v.action J₁ := by
  obtain ⟨F,e,y⟩ := paid_record tag bal hi
  intro u
  have z := expanded_germ gate p e pr (lawOf u)
  exact ⟨z.1,_,_,y _,z.2.2⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
