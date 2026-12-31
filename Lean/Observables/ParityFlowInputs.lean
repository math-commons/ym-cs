import ParityFlowBudget
/-!
# Separate prices for the three propagated odd insertions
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


open Carry YMCS.Curvature.Scales
variable {p : PairStep.Split a} (q : p.Terms)


def testsPrice (p : PairStep.Split a) :=
  s.passedCost p.bond p.smallBond + s.directCost p.leaf p.smallLeaf

def testInputs :=
  |q.differenceMean.carryBase.im| + |q.right.directBase.im| + |q.left.directBase.im|

lemma at_most {x y b d : ℝ} (h : |x-y| ≤ b) (e : |x| ≤ d) : |y| ≤ d+b := by
  rw [← sub_sub_cancel x y]
  exact (abs_sub _ _).trans (add_le_add e h)

lemma test_size : testInputs q ≤ testsPrice p + (p.meanError+p.pairError) := by
  have m := q.differenceMean.incoming_mean
  rw [s.shift_eq p.inherited] at m
  have a := at_most m ((Complex.abs_im_le_norm _).trans (s.shift_bill p.inherited).1)
  have d := at_most (s.one_odd (p.ref.fixed 0) (p.ref.small 1) q.right)
    ((Complex.abs_im_le_norm _).trans (s.cross_bill (p.ref.fixed 0) (p.ref.small 1)).2)
  have e := at_most (s.one_odd (p.ref.small 0) (p.ref.fixed 1) q.left)
    ((Complex.abs_im_le_norm _).trans (s.cross_bill (p.ref.small 0) (p.ref.fixed 1)).2)
  refine (add_le_add (add_le_add a d) e).trans ?_
  have g := weight_pos p.carry.pos
  have b := weight_pos (p.ref.fixed 0).pos
  have c := weight_pos (p.ref.small 1).pos
  have y := powerPrice_pos s.p.room.scale 4
  have z := powerPrice_pos s.p.room.scale 6
  have k := powerPrice_pos s.p.room.scale 8
  have f := output_pos s
  change Carry.weight p.smallBond * (powerPrice s.p.ε 2 / s.output) +
    Carry.weight p.smallBond * (powerPrice s.p.ε 4 / s.output^2) +
    (_ + _) + (_ + _) ≤ _
  unfold testsPrice PairStep.passedCost PairStep.directCost
    PairStep.Split.meanError PairStep.Split.pairError PairStep.pairError
  apply le_of_sub_nonneg
  simp only [show (2:ℕ)*2 = 4 by decide,show (2:ℕ)*3 = 6 by decide,
    show (2:ℕ)*4 = 8 by decide]
  ring_nf
  positivity

#print axioms test_size
end YMCS.Torus.ParityClover.Flow
end
