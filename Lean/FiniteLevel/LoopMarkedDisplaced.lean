import LoopMarkedAverage
import TiltReturn

/-!
# The representative of the displaced orbit in coefficients and its measurability
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))
open YMCS.Evaluation YMCS.Occurrence
variable {I : Type} (A : I → Set J) (B : I → Set K)
    (z : ∀ i j, e j ∉ A i)

open YMCS.MeanSeries
open ScoreRows.Propagation.Assembly.Moving Comparison
open scoped YMCS.AbsoluteSeries
variable {U : Type} (L : JointLift l M)
    (R₁ : Series (AngleSlot (fine l M) ⊕ U)) (Z : Series (AngleSlot M ⊕ U))
    (v : AngleSlot M → ℝ) (T₁ : CoreForm E t v)

def angleAt (s : Scale l m H) (ε : ℝ) (X : Modes l M) :=
  rowAt L (highArgument (scaleHigh s) ε X) (rc v)

def cubeLaw (l : ℕ+) (M : Shape) (ε δ : ℝ) : Measure (Modes l M) :=
  Conditioned.product volume (δ/ε)

def chartLaw (G : Field (fine l M) → ℂ) (ε δ : ℝ) :=
  TiltProduct.law (cubeLaw l M ε δ) (signedPacket T₁ G ε (δ/ε))

lemma angular_tag (X : Modes l M) (y : U → ℂ) :
    rowAt (tagged L U) (highArgument (scaleHigh s) ε X) (Sum.elim (rc v) y) =
      Sum.elim (angleAt L v s ε X) y := by
  funext j
  cases j with
  | inl i => exact tagged_low _ _ _ _
  | inr i => exact tagged_ext _ _ _ _

variable (r : ReadsLift s E t b ε δ L) (hv : ‖v‖ ≤ b)
include r hv T₁

theorem angular_orbit (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    ∃ y : AngleSlot (fine l M) → ℝ, ‖y‖ ≤ b ∧ Equivalent (displaced T₁ ε X) (expPoint t y) ∧
      angleAt L v s ε X = rc y := by
  obtain ⟨k,u,hu,g,z⟩ := r.motion v hv T₁ X hX
  refine ⟨u,hu,g,?_⟩
  let f := highArgument (scaleHigh s) ε X
  have h : ∀ i, |Sum.elim f v i| ≤ 1 := by
    rintro (i|i)
    · exact unit_box (k.trans r.room.le) i
    exact unit_box (hv.trans r.room.le) i
  have e : TwoFields.combined f (rc v) = rc (Sum.elim f v) := by
    funext j; cases j <;> rfl
  funext i
  change ev (TwoFields.combined f (rc v)) (L i) = _
  rw [e]
  exact z h i

lemma angular_unit (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    disk (angleAt L v s ε X) := by
  obtain ⟨u,hu,_,e⟩ := angular_orbit L v T₁ r hv X hX
  rw [e]
  exact rc_unit (unit_box (hu.trans r.room.le))

lemma angular_cont : ContinuousOn (angleAt L v s ε) (Gibbs.box (Free l M) (δ/ε)) := by
  let g := fun X : Modes l M => TwoFields.combined (highArgument (scaleHigh s) ε X) (rc v)
  have c : Continuous g := by
    apply continuous_pi
    rintro (i|i)
    · exact Complex.continuous_ofReal.comp ((continuous_apply i).comp (highArgument_cont _ _))
    exact continuous_const
  apply continuousOn_pi.mpr
  intro j
  refine (ev_cont (L j)).comp c.continuousOn ?_
  intro X hX
  exact TwoFields.joint_unit (unit_box (((r.motion v hv T₁ X hX).1).trans r.room.le))
    (rc_unit (unit_box (hv.trans r.room.le)))

lemma angular_meas (a : 0 < δ/ε) :
    AEStronglyMeasurable (fun X => seriesAt R₁ (angleAt L v s ε X)) (cubeLaw l M ε δ) := by
  have k := Gibbs.cube (I:=Free l M) (volume : Measure Colour.Triple) a
  have j := (series_cont R₁).comp (angular_cont L v T₁ r hv)
    (fun X hX => angular_unit L v T₁ r hv X hX)
  have p := j.aestronglyMeasurable (μ:=cubeLaw l M ε δ) k.compact.measurableSet
  rw [cubeLaw,Measure.restrict_eq_self_of_ae_mem k.full] at p
  exact p

#print axioms angular_tag
#print axioms angular_orbit
#print axioms angular_unit
#print axioms angular_cont
#print axioms angular_meas
end YMCS.Torus.WilsonLoop.Marked
