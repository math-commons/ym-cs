import ParityMovingRays
import ParityJointDensity
/-!
# Identifying the three quadratic fields and their means at the origin
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk


open YMCS.Degrees YMCS.MeanSeries
namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet YMCS.Curvature.Scales
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)

open YMCS.Marked.Rows YMCS.Occurrence

open Carry.Retained Torus.ParityClover.Bare
variable (u : AngleSlot s.M → ℝ)

open Response Carry ScoreRows
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
variable (c : v.Shared) (hu : Propagation.Box u)
    (realMarks : ∀ i U V, (s.φ i U).im = (s.φ i V).im)

open Torus.ParityClover Torus.ParityClover.Flow
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.WilsonLoop.Marked.Ray
variable {C : Schur.Cov (Cells.fine s.l s.M)} (old : Solved s.τ _ s.β C s.A)
    (ht : 0 < s.τ) (T : CoreForm s.E s.p.t 0) {α : ℝ}
    {f g h : Fields (Cells.fine s.l s.M) → ℝ}
    (e : Phase.MeasuresPhase s.laws.a h)
    (b₀ : ReferenceLead (s.φ 0) f α) (b₁ : ReferenceLead (s.φ 1) g α)

open YMCS.Curvature.Jet.Sparse

theorem origin_factors :
    hereFactors s ((0:ℝ) • u) = factors s := by
  simp only [zero_smul,hereFactors,factors,BoundMarks.originFactors,Pi.zero_apply,Complex.ofReal_zero]

theorem mark_origin (i : Fin 2) :
    v.markRay u i 0 = fun X => evenPart s T (s.φ i) (BoundMarks.highClip v.P X) := by
  unfold markRay fromPart
  rw [origin_factors]
  refine Eq.trans ?_ (lead_pair T v i)
  funext X
  unfold Response.lead
  rw [← Response.Y_two]
  rfl

theorem mean_origin (i : Fin 2) :
    v.meanRay u i 0 = ∫ X, v.markRay u i 0 X ∂v.highLaw := by
  letI : IsProbabilityMeasure v.highLaw := gaussian_prob _ _
  have r := v.marked_limit u i
  obtain ⟨C,b⟩ := r.bounded
  have a₀ : Integrable (v.withMark u i 0) v.highLaw :=
    (integrable_const C).mono' r.measurable.self_of_nhds b.self_of_nhds
  rw [meanRay,re_avg a₀,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  have p := congrFun (load_linear v u i 0) (BoundMarks.highClip v.P X)
  simp only [Complex.ofReal_zero,zero_mul] at p
  have d := (mul_eq_zero.mp p).resolve_left (Complex.ofReal_ne_zero.mpr (s.wp i).ne')
  simp only [withMark,meanTwo,high_eq,d,mul_zero,add_zero]
  rfl

set_option maxHeartbeats 1000000 in
include c in
theorem weight_origin :
    v.weightRay u 0 = fun X => law_colourForm s T (BoundMarks.highClip v.P X) := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let p := TwoFields.corners s.l s.M
  let t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ p v.G v.anchor t
  have row := attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P p v.D s.q t.radius v.pair.1)
  have disk := BoundMarks.origin_disk s.p.s₂ p s.q
  refine Eq.trans ?_ (pair_phase v T)
  funext X
  have y := remove_quadratic v.probes v.P BoundMarks.tag (factors s) v.spare row disk X
  unfold Shared at c
  have f : (fourth v.probes v.P BoundMarks.tag (factors s) v.spare X).im = 0 :=
    c.fourth_zero v.D s.q v.spare X v.anchor v.ok.toTuning
  have d : (Response.U v.probes v.P BoundMarks.tag (factors s) v.spare 1 X).im = 0 :=
    c.drift_zero v.D s.q v.spare X v.anchor v.ok.toTuning
  simp only [Response.curvature,Response.drift,f,d,mul_zero,add_zero,sub_eq_zero] at y
  rw [weightRay,withWeight,origin_factors,termTwo,Complex.add_im,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_im]
  simp only [Complex.mul_im,pow_two,d,mul_zero,zero_mul,
    zero_div,add_zero]
  exact y

#print axioms mark_origin
#print axioms mean_origin
#print axioms weight_origin
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
