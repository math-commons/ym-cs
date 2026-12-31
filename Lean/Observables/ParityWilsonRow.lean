import JetPinSums
import ParityWilsonColour
/-!
# Exponential spatial bounds on the measured phase kernel

The distance is between the anchors of the free variables, in
output lattice units. The cost is independent of the box volume.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


def matrixWeight (s : PairStep 1) (i j : Free s.l s.M) :=
  Real.exp (rateOut s.p.s₂ * dist (Slice.anchor s.l s.M i) (Slice.anchor s.l s.M j))

lemma weight_nn (i j : Free s.l s.M) : 0 ≤ matrixWeight s i j := (Real.exp_pos _).le

def vacuumInput := TwoFields.input s.p.s₂ (TwoFields.corners s.l s.M) v.G

def vacuumBase (s : PairStep 1) := BoundMarks.vacuumFactor s.p.s₂ (TwoFields.corners s.l s.M)

lemma spatial (z : TwoFields.Letter s.l s.M (AngleSlot s.M))
    (i : Free s.l s.M) (hi : i ∈ (vacuumInput v).S z)
    (j : Free s.l s.M) (hj : j ∈ (vacuumInput v).S z) :
    ‖vacuumBase s z‖ * matrixWeight s i j ≤ 1 := by
  let b := TwoFields.corners s.l s.M
  have k := TwoFields.fits b z _ (TwoFields.keeps_high b z i hi)
    _ (TwoFields.keeps_high b z j hj)
  have p : matrixWeight s i j ≤ TwoFields.pay s.p.s₂ b z :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left k (Slice.rate_pos _).le)
  have t : ‖vacuumBase s z‖ ≤ ‖TwoFields.rebate s.p.s₂ b z‖ := by
    rw [vacuumBase,BoundMarks.vacuumFactor,TwoFields.factors,YMCS.TaylorLog.decorate,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((YMCS.Occurrence.character _ (fun _ => by simp)).le _)
  exact (mul_le_mul t p (weight_nn i j) (norm_nonneg _)).trans
    (TwoFields.allowance s.p.s₂ b z)

variable (i : Free s.l s.M)

theorem kernel_row (bare : s.laws = Laws.start _ s.β 1) :
    (∑ j, |scalarEntry s T i j| * matrixWeight s i j) ≤ 2*v.P.C*(v.P.t/v.P.r)^2 := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have row := TwoFields.joint_row s.p.s₂ b v.G v.anchor v.ok.toTuning
  have m := pin_row (vacuumInput v) v.P (vacuumBase s)
    (fun a => (vacuumInput v).p a = 2 ∧ (vacuumInput v).d a = 2)
    (D:=2) (fun _ h => h.1.ge) (matrixWeight s) weight_nn (spatial v)
    i 0 0 (by norm_num : |(1:ℝ)| ≤ 1) row
    (fun j => second_sum _ v.P _ (BoundMarks.vacuum_bound s.p.s₂ b) row (i,0) (j,0))
  simp only [scalarEntry,responseEntry,probe_eq v T _ _ bare (by norm_num : |(1:ℝ)| ≤ 1),
    probe_eq v T _ _ bare (by norm_num : |(-1:ℝ)| ≤ 1)]
  simp only [Complex.sub_im] at m
  exact m

def noise (i j : Free s.l s.M) (r : ℝ) :=
  evenDefect (vacuumInput v) v.P (vacuumBase s) (r • probeAt (i,0) (j,0) 1) -
    evenDefect (vacuumInput v) v.P (vacuumBase s) (r • probeAt (i,0) (j,0) (-1))

theorem noise_row {r : ℝ} (hr : |r| ≤ 1) :
    (∑ j, |(noise v i j r).im| * matrixWeight s i j) ≤ 2*v.P.C*(v.P.t/v.P.r)^4 := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have row := TwoFields.joint_row s.p.s₂ b v.G v.anchor v.ok.toTuning
  exact pin_row (vacuumInput v) v.P (vacuumBase s)
    (fun a => 4 ≤ (vacuumInput v).p a) (D:=4) (fun _ h => h) (matrixWeight s)
    weight_nn (spatial v) i 0 0 hr row
    (fun j => fourth_sum _ v.P _ (BoundMarks.vacuum_bound s.p.s₂ b) row (i,0) (j,0) hr)

#print axioms kernel_row
#print axioms noise_row
end YMCS.Torus.ParityClover.Bare
end
