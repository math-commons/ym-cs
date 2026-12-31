import JetLagTests
/-!
# The leading Gaussian coefficient of the shortened response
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

namespace PairStep.Split
open Carry Inherited YMCS.Curvature.Scales Torus.ParityClover.Flow
variable {s : PairStep 1} {a : Inherited s} (p : Split a) (q : Terms p)

namespace Partial
variable {p} (d : Partial p) (u : d.Views)

theorem error : |p.response d.f d.g - d.base u| ≤ 2*(p.meanError+p.pairError) := by
  have h := u.mean.incoming_mean
  rw [s.shift_eq d.valid] at h
  have w : |(s.shiftAt d.f).im - u.mean.carryBase.im| ≤
      Carry.weight (2*p.smallBond) * (powerPrice s.p.ε 4 / s.output^2) := h
  have x := s.one_odd (p.ref.fixed 0) (d.single 1) u.right
  have y := s.one_odd (d.single 0) (p.ref.fixed 1) u.left
  rw [response,base,add_sub_add_comm,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add w x)) y).trans ?_)
  have g := weight_pos p.carry.pos
  have b := weight_pos (p.ref.fixed 0).pos
  have c := weight_pos (p.ref.small 1).pos
  have e := weight_pos p.inherited.pos
  have t := powerPrice_pos s.p.room.scale 4
  have z := powerPrice_pos s.p.room.scale 6
  have k := powerPrice_pos s.p.room.scale 8
  have f := output_pos s
  unfold meanError pairError PairStep.pairError
  have dbl (a : ℝ) : Carry.weight (2*a) = 2*Carry.weight a := by unfold Carry.weight; ring
  simp only [dbl]
  apply le_of_sub_nonneg
  simp only [show (2:ℕ)*2 = 4 by decide,show (2:ℕ)*3 = 6 by decide,
    show (2:ℕ)*4 = 8 by decide]
  ring_nf
  positivity


#print axioms error
end Partial
end PairStep.Split
end YMCS.Marked.XJ.Match.Compatible
end
