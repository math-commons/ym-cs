import RealMarkRow

/-!
# A single analytic lift on every physical box
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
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

open YMCS.Marked.Analytic YMCS.Ward

structure ReadsLift (s : Scale l m₁ H₁) (E : Branch l M β τ P) (t b ε δ : ℝ)
    (L : JointLift l M) : Prop where
  room : b < 1
  accepts : TwoFields.accepts s (TwoFields.corners l M) L
  motion : ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ b → ∀ W : CoreForm E t u,
    ∀ X ∈ Gibbs.box (Free l M) (δ/ε),
    let x := highArgument (scaleHigh s) ε X
    ‖x‖ ≤ b ∧ ∃ v : AngleSlot (fine l M) → ℝ, ‖v‖ ≤ b ∧
      Equivalent (Comparison.displaced W ε X) (expPoint t v) ∧
      ∀ h : ∀ i, |Sum.elim x u i| ≤ 1, ∀ i,
        evaluate (unitPoint _ h) (L i) = (v i:ℂ)

theorem Move.coordinates (m : Move s₁ s₂ R K t b ε δ B E W₀)
    (he : 0 < ε) (hb : 0 < b) (same : s₂.r = s₁.r) :
    ∃ L, ReadsLift s₂ E t b ε δ L := by
  obtain ⟨_,_,_,_,_,_,_,_,_,Y,Z,V,L,_,_,_,_,_,pr,core,gate,cover,margin,cap,
     rep,spec,pos,feed,st⟩ := m.data
  obtain ⟨G,a,_⟩ := feed.2 0
  have h := margin.trans cover.2.1
  refine ⟨fun i => realRow (L i),h,?_,?_⟩
  · intro i
    refine (real_cost _ _).trans ?_
    have z := a.lift i
    simp only [cost,RowSubstitution.w] at z ⊢
    rwa [same]
  intro u hu W X hx
  let x := highArgument (scaleHigh s₂) ε X
  have s : ‖x‖ ≤ b := high_ball (positive_high s₂) he hb cap ((box_balls _).mp hx)
  have z := st u x (hu.trans_lt h) (s.trans_lt h)
  refine ⟨s,realRead L (Sum.elim x u),z.1.trans (max_le hu s),?_,?_⟩
  · rw [physical_motion gate cover core (hu.trans_lt margin) rep pr spec pos W
      (positive_high s₂)]
    exact z.2
  intro _ i
  exact real_value _ _ _

#print axioms Move.coordinates

end YMCS.Torus.Vacuum.Slice.Continuation
