import AxialSmaller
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

variable {c : ℝ} {J₂ : Laws v.grid}

lemma agree_loss {Y Z : Laws M} (e : Agrees t b Y Z) {V : Field M}
    (h : V ∈ patch M t b) : Y.loss V = Z.loss V := by
  have ha : Y.a V = Z.a V := e V h .signed
  have hl : Y.e V = Z.e V := Complex.ofReal_injective (e V h .empty)
  have hr : Y.p V = Z.p V := Complex.ofReal_injective (e V h .paired)
  rw [Laws.loss,Laws.loss,ha,hl,hr]

lemma adapt_tag (w : Recorded t a d k book i v J₁) (e : Agrees t b J₂ J₁)
    (cb : c ≤ b) (ba : b ≤ a) (ad : a < d) : Recorded t c b k book i v J₂ := by
  obtain ⟨x,p,r⟩ := w
  refine ⟨x,p,fun j => ⟨⟨?_,?_⟩,(r j).2.1,?_⟩⟩
  · intro u hu
    apply ((r j).1.1 u (hu.trans_le (ba.trans ad.le))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hu)] with w hw
    exact e _ ⟨w,by simpa using hw.le,rfl⟩ j
  · intro u hu
    rw [e _ ⟨u,by simpa using hu.le,rfl⟩]
    exact (r j).1.2 _ (hu.trans_le (ba.trans ad.le))
  intro u hu
  rw [e _ ⟨u,by simpa using hu.trans cb,rfl⟩]
  exact (r j).2.2 _ ((hu.trans cb).trans ba)

/-- At zero the uncut bare law is kept. At later stages the law
has a representative in the indicated patch whenever it is live. -/
def Localized (t a b d : ℝ) (k : ℤ) (book : Ledger z₀) : RecordTest :=
  fun i v J => (i = 0 ∧ J = Laws.start v.grid v.coupling k) ∨
    ((∀ U, J.a U ≠ 0 ∨ J.e U ≠ 0 → Reenters t b U) ∧
    ∃ Y, Agrees t b J Y ∧ Y.good ∧ Recorded t a d k book i v Y)

variable {test : RecordTest}

def Schedule.every (P : RecordTest)
    (plan : Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T') : Prop := by
  clear U U' J₂
  induction plan with
  | start v _ _ _ => exact P 0 v (Laws.start v.grid v.coupling k)
  | @next i M β C A G F B I J T E W ε _ _ _ _ h _ _ ih =>
    exact ih ∧ P (i+1) ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩ (J.out W.cut h)

lemma absent_empty {W : Comparison.Window l M} {s : ℝ} (h : 0 ≤ s)
    (y : J.Regular) (V : Field M) (m : ¬Reenters t b V) :
    (J.out (restrictTo W t b).cut h).e V = 0 := by
  have x : (restrictTo W t b).fiber V = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ w => m w.2
  rw [(Laws.Regular.actual _ h y V).2.1,x]
  simp
end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
