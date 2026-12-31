import ParityDriftTurn
import ParityDriftAccount
import ParityPhaseRotation
/-!
# The physical relative phase and its source on the real chart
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


namespace PairStep.Inherited.Resolution
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving TwoFields.Coarse
open YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence YMCS.MeanSeries
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    (u : AngleSlot s.M → ℝ) (b : ‖u‖ ≤ s.p.c) (T : CoreForm s.E s.p.t u)
open YMCS.Torus.ParityClover.Bare
local notation "phaseOf" => YMCS.Torus.ParityClover.Bare.turn
local notation "physicalSource" => YMCS.Torus.Vacuum.Slice.Continuation.response
variable (Y : Modes s.l s.M) (y : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))

include y in
lemma at_box : Propagation.Box (atSource s.p.s₂ v.P Y) := by
  apply atSource_small s.p.s₂ v.P Y _ v.ok.toTuning
  rw [v.temp,v.width]
  exact (box_balls _).mp y

include b y in
theorem relative_source :
    physicalSource v.G v.P.t u (atSource s.p.s₂ v.P Y) =
      Slice.varying T s.laws.a s.ε Y := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have hx : ∀ i, ‖Y i‖ ≤ v.P.δ/v.P.t := by rw [v.temp,v.width]; exact (box_balls _).mp y
  have hu := unit_box (b.trans (chart_small s.p).le)
  obtain ⟨h,k⟩ := v.density u b T
  rw [response_eq hu (v.at_box Y y)]
  refine Eq.trans ?_ (relative_packet T _ _ _ h Y (k Y y))
  apply congrArg Complex.exp
  have c : (fun i => (u i:ℂ)) = Conversion.coord (unitPoint u hu) := by
    funext i
    rw [Conversion.coord,unitPoint,Occurrence.point]
  have r := TwoFields.full_exponent s.p.s₂ _ v.G v.anchor v.ok.toTuning
    (Conversion.coord (unitPoint u hu)) (fun _ => (unitPoint u hu).le _) Y hx
  simp only [YMCS.PatchLaw.exponent,Finset.subset_univ,if_true] at r
  rw [c]
  exact r.symm

include b y in
theorem relative_phase :
    phaseOf (physicalSource v.G v.P.t u (atSource s.p.s₂ v.P Y)) =
      phaseOf (s.laws.a (Comparison.displaced T s.ε Y)) /
        phaseOf (s.laws.a (s.E.center (expPoint s.p.t u))) := by
  have h := v.relative_source u b T Y y
  have n : Slice.varying T s.laws.a s.ε Y ≠ 0 := h.symm ▸ Complex.exp_ne_zero _
  rw [h,← Carry.Phase.turn_div]
  unfold Slice.varying Comparison.displaced at *
  dsimp only at *
  rw [mul_comm _ (↑(restoreGaussian Y):ℂ)] at n ⊢
  rw [turn_real _ _ n]
  have m := right_ne_zero_of_mul n
  rw [mul_comm _ (↑(haarSin _):ℂ)] at m ⊢
  rw [turn_real _ _ m]
  have q := right_ne_zero_of_mul m
  rw [mul_comm] at q ⊢
  exact turn_real _ _ q

#print axioms relative_source
#print axioms relative_phase
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
