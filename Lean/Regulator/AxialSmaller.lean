import AxialScreen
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

variable {a c : ℝ} {D' : Comparison.Window l M}

lemma smaller_move (w : Move s₁ s₂ R K t a ε δ B E D') (p : 0 < ε) (y : 0 < c)
    (u : c ≤ a) (v : δ ≤ c * scaleHigh s₂) : Move s₁ s₂ R K t c ε δ B E D' := by
  obtain ⟨q,d,m,H,r,D,Q,r₁,h,Y,Z,V,L,S,μ,Λ,ν,θ,pr,core,gate,cover,hb,_,rep,spec,
    pos,feed,k⟩ := w.data
  have hc := u.trans_lt hb
  refine ⟨⟨fun _ j => w.returns.forms _ (j.trans u),
    fun _ j => stays_low gate cover core hc j rep k,?_⟩,
    q,d,m,H,r,D,Q,r₁,h,Y,Z,V,L,S,μ,Λ,ν,θ,pr,core,gate,cover,hc,v,rep,spec,pos,feed,k⟩
  intro x j W
  refine ⟨(w.returns.cut _ (j.trans u) W).1,fun _ m₀ => ?_⟩
  exact stays_high gate cover core pr spec hc j rep k pos W (positive_high s₂) p y v m₀

lemma narrowed (w : Move s₁ s₂ R K t c ε δ B E D') (y : c ≤ b) :
    Move s₁ s₂ R K t c ε δ B E (restrictTo D' t b) := by
  refine ⟨⟨w.returns.forms,w.returns.low,?_⟩,w.data⟩
  intro x j W
  obtain ⟨q,f⟩ := w.returns.cut x j W
  exact ⟨⟨q.tree,q.small,(same_fiber ⟨x,by simpa using j.trans y,rfl⟩).trans q.same⟩,f⟩

/-- Same actual value on the smaller patch, for all three laws. -/
def Agrees (t b : ℝ) (Y Z : Laws M) :=
  ∀ V ∈ patch M t b, ∀ i, component Y i V = component Z i V

lemma Agrees.on_orbit {Y Z : Laws M} (e : Agrees t b Y Z) (y : Y.Regular)
    (z : Z.Regular) {V : Field M} (m : Reenters t b V) (i : LawIndex) :
    component Y i V = component Z i V := by
  obtain ⟨g,h⟩ := enter_iff.mp m
  rw [← (Forest.component_admitted y i).inv g V,e _ h i,(Forest.component_admitted z i).inv]

lemma agreed_output {J' : Laws (fine l M)}
    (w : Returns E D' t b ε δ) (e : Agrees t b J' J)
    (y : J'.Regular) (z : J.Regular) {s : ℝ} (f : 0 ≤ s) :
    Agrees t b (J'.out (restrictTo D' t b).cut f) (J.out D'.cut f) := by
  intro V a i
  rw [Forest.component_out,Forest.component_out,
    Window.section_eq _ (Forest.component_admitted y i),
    Window.section_eq _ (Forest.component_admitted z i),same_fiber a]
  apply setIntegral_congr_fun (D'.measurable_fiber _)
  intro u hu
  obtain ⟨x,c,rfl⟩ := a
  have m : ‖x‖ ≤ b := by simpa using c
  obtain ⟨W⟩ := w.forms x m
  have d := w.cut x m W
  rw [d.1.same] at hu
  obtain ⟨_,⟨X,v₀,rfl⟩,rfl⟩ := hu
  dsimp only
  rw [d.1.restore_eq,e.on_orbit y z (d.2 X v₀)]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
