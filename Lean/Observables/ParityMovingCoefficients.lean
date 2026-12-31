import ParityMovingClip
import ParityFourthPhase
import ParityDriftFactor
/-!
# Limits for the clovers and normalizations along every low angular ray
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

open Response

def highLaw := gaussian (Free s.l s.M ⊕ Fin 2) v.P

def fromPart (k : Option (Fin 2)) (d : ℕ) (t : ℝ) :=
  Response.part v.probes v.P BoundMarks.tag (hereFactors s (t • u)) v.spare k d

def withWeight (t : ℝ) :=
  termTwo v.probes v.P BoundMarks.tag (hereFactors s (t • u)) v.spare

def withMark (i : Fin 2) (t : ℝ) :=
  meanTwo v.probes v.P BoundMarks.tag (hereFactors s (t • u)) v.spare i

set_option maxHeartbeats 1000000 in
theorem moving_part (k : Option (Fin 2)) (d : ℕ) :
    MarkLimit v.highLaw (v.fromPart u k d) (v.fromPart u k d 0) := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let p := TwoFields.corners s.l s.M
  let t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ p v.G v.anchor t
  have row := attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P p v.D s.q t.radius v.pair.1)
  apply Response.part_limit v.probes v.P BoundMarks.tag (hereFactors s ((0:ℝ) • u))
    v.spare row (fun x => hereFactors s (x • u)) _ _ k d
  · have z : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
      simpa using (ray_linear u).continuousAt.tendsto
    filter_upwards [z.eventually (Metric.closedBall_mem_nhds 0 s.p.room.live)] with x y i
    have b : ‖x • u‖ ≤ s.p.c := by simpa using y
    have disk : ∀ j, ‖((x • u) j:ℂ)‖ ≤ 1 := by
      intro j
      simpa using unit_box (b.trans (chart_small s.p).le) j
    have h := BoundMarks.allowance s.p.s₂ p s.q i
    have le := one_le_exp_iff.mpr (mul_nonneg (rate_pos s.p.s₂).le (BoundMarks.nn p s.q i))
    have r := (le_mul_of_one_le_right (norm_nonneg _) le).trans h
    exact (norm_mul_le _ _).trans (mul_le_one₀
      ((character (fun j => ((x • u) j:ℂ)) disk).le _) (norm_nonneg _) r)
  · intro i
    apply Continuous.tendsto (f:=fun x : ℝ => hereFactors s (x • u) i)
    simp only [hereFactors,TaylorLog.decorate,YMCS.Occurrence.power,Finsupp.prod]
    apply Continuous.mul _ continuous_const
    apply continuous_finsetProd
    intro j _
    apply Continuous.pow
    simp only [Pi.smul_apply,smul_eq_mul]
    fun_prop

theorem weight_limit : MarkLimit v.highLaw (v.withWeight u) (v.withWeight u 0) := by
  have a₀ := v.moving_part u none 1
  have b := v.moving_part u none 2
  have y := b.add ((a₀.product a₀).product (MarkLimit.const _ (2⁻¹)))
  unfold withWeight Response.termTwo
  simp only [_root_.pow_two,div_eq_mul_inv]
  exact y

theorem marked_limit (i : Fin 2) :
    MarkLimit v.highLaw (v.withMark u i) (v.withMark u i 0) := by
  exact (v.moving_part u (some i) 2).add
    ((v.moving_part u none 1).product (v.moving_part u (some i) 1))

#print axioms moving_part
#print axioms weight_limit
#print axioms marked_limit
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
