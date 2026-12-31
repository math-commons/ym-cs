import JetLagTrack
/-!
# The three incoming terms as signed conditional responses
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

def response (f : s.InputField) (g : Fin 2 → s.InputField) : ℝ :=
  (s.shiftAt f).im + (s.cross (p.ref.g 0) (g 1) 1).im + (s.cross (g 0) (p.ref.g 1) 1).im

def deviation (U : Field (Cells.fine s.l s.M)) := a.field 0 U - p.prior U

def full := p.response p.deviation p.ref.δ

theorem raw_error : |p.full - q.incoming| ≤ p.meanError + p.pairError := by
  have h := q.differenceMean.incoming_mean
  rw [s.shift_eq p.inherited] at h
  have w : |(s.shiftAt p.deviation).im - q.differenceMean.carryBase.im| ≤
      Carry.weight p.smallBond * (powerPrice s.p.ε 4 / s.output^2) := h
  have x := s.one_odd (p.ref.fixed 0) (p.ref.small 1) q.right
  have y := s.one_odd (p.ref.small 0) (p.ref.fixed 1) q.left
  rw [full,response,Terms.incoming,add_sub_add_comm,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add w x)) y).trans ?_)
  have g := weight_pos p.carry.pos
  have b := weight_pos (p.ref.fixed 0).pos
  have c := weight_pos (p.ref.small 1).pos
  have t := powerPrice_pos s.p.room.scale 4
  have z := powerPrice_pos s.p.room.scale 6
  have k := powerPrice_pos s.p.room.scale 8
  have f := output_pos s
  unfold meanError pairError PairStep.pairError
  apply le_of_sub_nonneg
  simp only [show (2:ℕ)*2 = 4 by decide,show (2:ℕ)*3 = 6 by decide,
    show (2:ℕ)*4 = 8 by decide]
  ring_nf
  positivity

#print axioms raw_error
end PairStep.Split
end YMCS.Marked.XJ.Match.Compatible
end
