import ParityFlowRead
/-!
# The measured effective phase on the full high-field box
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited Bare
open Filter
open scoped Topology
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


theorem angle_eq (h : pulse S X)
    (small : S.card ≤ 1048576) :
    angle s T X = (exponent v X).im := by
  rw [angle,(relative_eq v T X (within v X h)).2]
  apply read_arg
  refine (pulse_size v X h).trans ?_
  have t := v.P.rp
  have c := v.P.hc
  have a : v.P.C * (v.P.t / v.P.r) ≤ 1/1048576 := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left v.P.tu (by linarith)) t.le
      ).trans v.P.tiny
  have z : (S.card:ℝ) ≤ 1048576 := by exact_mod_cast small
  rw [Sparse.remainder,pow_one,mul_assoc]
  exact (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)).trans (by linarith)

def kernel (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  limUnder (𝓝[≠] 0) (Sparse.trial (angle s T) X)

theorem box_variation
    (h : X ∈ Gibbs.box (Free s.l s.M) (v.P.δ/v.P.t)) :
    Tendsto (Sparse.trial (angle s T) X) (𝓝[≠] 0) (𝓝 (sourceQuad v X).im) := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have row := TwoFields.joint_row s.p.s₂ b v.G v.anchor v.ok.toTuning
  refine Sparse.full_box (TwoFields.input s.p.s₂ b v.G) v.P (BoundMarks.vacuumFactor s.p.s₂ b)
    X (BoundMarks.vacuum_bound s.p.s₂ b) row ?_ ?_ (angle s T) ?_
  · intro a j r x
    rfl
  · intro i
    simpa using h i
  intro Y hy e
  rw [angle,(relative_eq v T Y (within v Y hy)).2]
  exact read_arg (z:=exponent v Y) e

theorem kernel_eq
    (h : X ∈ Gibbs.box (Free s.l s.M) (v.P.δ/v.P.t)) :
    kernel s T X = (sourceQuad v X).im :=
  (box_variation v T X h).limUnder_eq


lemma kernel_start (b : s.laws = Laws.start _ s.β 1) :
    kernel s T X = wilsonKernel s T X := by
  have h : angle s T = observed s T := funext fun Y => start_angle T Y b
  rw [kernel,h]
  rfl

#print axioms angle_eq
#print axioms kernel_eq
#print axioms kernel_start
end YMCS.Torus.ParityClover.Flow
end
