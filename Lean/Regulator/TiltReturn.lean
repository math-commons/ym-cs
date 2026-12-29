import TiltFactors
import PhysicalMove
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
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

/-- Joint continuity of the return to the angular chart. The gauge
transformation identifying the fields need not depend continuously on them. -/
def ChartReturn (τ t b ε δ : ℝ) (P : Field (fine l M) → ℝ)
    (cen : Field M → Field (fine l M)) :=
  ∃ f : AngleBox M b × ↥(Gibbs.box (E := Colour.Triple) (Free l M) (δ/ε)) →
        AngleBox (fine l M) b, Continuous f ∧
    ∀ u X, ∀ W : Form (Slice.bare l M τ P (expPoint t u.val) (cen (expPoint t u.val))),
      Equivalent (displaced W ε X.val) (expPoint t (f (u,X)).val)

lemma highArgument_cont (z ε : ℝ) :
    Continuous (highArgument (l := l) (M := M) z ε) := by
  unfold highArgument
  refine Continuous.smul (f := fun _ : Modes l M => ε/z)
    (g := fun X : Modes l M => fun i : Slot l M => X i.1 i.2) continuous_const ?_
  refine continuous_pi fun i => ?_
  exact (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) _).comp (continuous_apply _)

lemma Move.chartReturn (move₀ : Move s₁ s₂ R K t b ε δ B E W₀)
    (he : 0 < ε) (hb : 0 < b) :
    ChartReturn τ t b ε δ (normalizedAction β P) E.center := by
  obtain ⟨_,_,_,_,_,_,_,_,_,Y,Z,V,L,_,_,_,_,_,pr,core,gate,cover,margin,cap,
     rep,spec,pos,_,st⟩ := move₀.data
  let S := ↥(Gibbs.box (E := Colour.Triple) (Free l M) (δ/ε))
  let z := scaleHigh s₂
  let arg (X : S) := highArgument z ε X.val
  have ha : Continuous arg := (highArgument_cont _ _).comp continuous_subtype_val
  have ax (X : S) : ‖arg X‖ ≤ b :=
    high_ball (positive_high s₂) he hb cap ((box_balls _).mp X.property)
  let f (w : AngleBox M b × S) := Sum.elim (arg w.2) w.1.val
  have cf : Continuous f := by
    apply continuous_pi
    rintro (i|j)
    · exact (continuous_apply i).comp (ha.comp continuous_snd)
    exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
  have h := margin.trans cover.2.1
  have e (w : AngleBox M b × S) := st w.1.val (arg w.2)
    (w.1.property.trans_lt h) ((ax w.2).trans_lt h)
  refine ⟨fun w => ⟨realRead L (f w),(e w).1.trans (max_le w.1.property (ax w.2))⟩,?_,?_⟩
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun w => ?_) _
    have y : ‖f w‖ < 1 :=
      ((joint_norm ..).trans (max_le w.1.property (ax w.2))).trans_lt h
    exact (realRead_at L y).continuousAt.comp cf.continuousAt
  intro u X W
  rw [physical_motion gate cover core (u.property.trans_lt margin) rep pr spec pos W
    (positive_high s₂)]
  exact (e (u,X)).2

end
end YMCS.Torus.Vacuum.Slice.Continuation
