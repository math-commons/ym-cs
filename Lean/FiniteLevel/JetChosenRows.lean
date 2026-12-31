import JetChartFormula
/-!
# Uniform estimates in the choice of the joint Taylor rows

The estimates hold for the very resolution used to compute the response,
even when rows are chosen for additional algebraic properties.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep.Inherited
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s}

namespace Resolution
variable (v : Resolution a)


def pairPrefix (N : ℕ) := (s.weight:ℂ) *
  BoundMarks.pairBelow s.p.s₂ v.P (TwoFields.corners s.l s.M) v.D s.q v.G v.spare N (fun _ => 0)

def meanPrefix (N : ℕ) := (a.w 0:ℂ) *
  BoundMarks.meanBelow s.p.s₂ v.P (TwoFields.corners s.l s.M) v.H a.q v.G v.spare 0 N (fun _ => 0)

lemma common : a.Common v.pairPrefix v.meanPrefix :=
  ⟨v.D,v.P,v.C,v.G,v.ok,v.pair,v.temp,v.width,v.anchor,v.density,fun _ => rfl,
    v.H,v.carry,fun _ => rfl⟩

set_option maxHeartbeats 1500000 in
theorem pair_price (N : ℕ) :
    ‖s.value - v.pairPrefix N‖ ≤ s.weight * exp (-s.separation) *
      (YMCS.Curvature.Jet.coefficient N / s.p.ε * s.ε)^N := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have r₀ : 0 ≤ rateOut s.p.s₂ - s.p.s₂.r := by
    have e : (2:ℝ) ≤ s.l.val := by exact_mod_cast s.hl
    rw [rateOut]
    nlinarith [s.p.s₂.disk.data.pos]
  have b : ‖(0 : AngleSlot s.M → ℝ)‖ ≤ s.p.c := by simpa using s.p.room.live.le
  have z : ∀ i, |(0 : AngleSlot s.M → ℝ) i| ≤ 1 := by simp
  obtain ⟨T,c,field⟩ := v.pair.2 0 b
  obtain ⟨org,scale⟩ := v.density 0 b T
  obtain ⟨X,price,y⟩ := BoundMarks.joint_tail s.p.s₂ v.P (TwoFields.corners s.l s.M)
    v.D s.q v.G N v.spare v.anchor v.ok.toTuning v.pair.1 s.p.s₂.disk.data.pos.le r₀ (by ring)
  have e := read_pair s.cut s.pos b T v.temp v.width v.ok v.anchor v.pair.1 s.valid z org scale field
  have u := y (fun j => ((0 : AngleSlot s.M → ℝ) j : ℂ)) (fun j => by simp)
  rw [u] at e
  simp only [Pi.zero_apply,Complex.ofReal_zero] at e
  rw [PairStep.value,pairPrefix,e,← Complex.ofReal_mul,← weight,mul_add,add_sub_cancel_left,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.wp',mul_assoc]
  rw [v.temp,v.width] at price
  exact mul_le_mul_of_nonneg_left
    ((Evaluation.contract _ _).trans ((SpatialCost.boundNorm _ _).trans price)) s.wp'.le

set_option maxHeartbeats 1500000 in
theorem mean_price (N : ℕ) :
    ‖a.change - v.meanPrefix N‖ ≤ a.w 0 * (YMCS.Curvature.Jet.coefficient N / s.p.ε * s.ε)^N := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have b : ‖(0 : AngleSlot s.M → ℝ)‖ ≤ s.p.c := by simpa using s.p.room.live.le
  have z : ∀ i, |(0 : AngleSlot s.M → ℝ) i| ≤ 1 := by simp
  obtain ⟨T,c,field⟩ := v.carry.2 0 b
  obtain ⟨org,scale⟩ := v.density 0 b T
  obtain ⟨X,price,y⟩ := BoundMarks.mean_below s.p.s₂ v.P (TwoFields.corners s.l s.M)
    v.H a.q v.G N v.spare v.anchor v.ok.toTuning v.carry.1 0
  have e := read_correction s.cut s.pos b T v.temp v.width v.ok v.anchor v.carry.1
    a.valid z org scale field 0
  have u := y (fun j => ((0 : AngleSlot s.M → ℝ) j : ℂ)) (fun j => by simp)
  rw [u] at e
  simp only [Pi.zero_apply,Complex.ofReal_zero] at e
  rw [change,mean,rest,meanPrefix,center_word v.P T v.temp v.width a.q field 0,e,mul_add,
    add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (a.wp 0)]
  rw [v.temp,v.width] at price
  exact mul_le_mul_of_nonneg_left
    ((Evaluation.contract _ _).trans ((SpatialCost.boundNorm _ _).trans price)) (a.wp 0).le

#print axioms pair_price
#print axioms mean_price
end Resolution
end PairStep.Inherited
end YMCS.Marked.XJ.Match.Compatible
end
