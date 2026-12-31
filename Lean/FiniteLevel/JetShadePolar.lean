import JetShadeSplit
/-!
# Off-axis covariance cost and scalar odd bounds for arbitrary complex marks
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

namespace PairStep
open Carry
variable {k : ℤ} (s : PairStep k)

open YMCS.Curvature.Scales
variable {f g : Field (Cells.fine s.l s.M) → ℂ} {b c : ℝ}

def shadowCost (b c : ℝ) :=
  Carry.weight b ^ 2 * (exp (3*s.p.s₂.r) * (exp (-s.separation) *
    (powerPrice s.p.ε 4 / s.output^2))) +
    2 * (Carry.weight b * Carry.weight c * (4*exp (-s.separation)*(correctionPrice s.p/s.output)))

def directCost (b c : ℝ) :=
  Carry.weight b ^ 2 * exp (-s.separation) * (powerPrice s.p.ε 6 / s.output^3) +
    2 * (Carry.weight b * Carry.weight c * exp (-s.separation) * (powerPrice s.p.ε 4 / s.output^2))

def passedCost (b c : ℝ) :=
  Carry.weight b * (powerPrice s.p.ε 4 / s.output^2) +
    Carry.weight c * (powerPrice s.p.ε 2 / s.output)

lemma shift_odd (u : s.TestField 0 f b) (p : s.TestField 0 (oddPart f) c) :
    |(s.shiftAt f).im| ≤ s.passedCost b c := by
  have h := (s.shift_bill u.even).2 (s.even_real _)
  have k := (Complex.abs_im_le_norm _).trans (s.shift_bill p).1
  rw [s.split_shift u.valid,Complex.add_im]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem complex_bill (u : s.TestField 0 f b) (v : s.TestField 1 g b)
    (p : s.TestField 0 (oddPart f) c) (q : s.TestField 1 (oddPart g) c) :
    Rated s.p s.home (oddPart (s.cross f g)) (s.shadowCost b c) ∧
    |(s.cross f g 1).im| ≤ s.directCost b c := by
  have a := s.real_bill u.even v.even (s.even_real _) (s.even_real _)
  have x := s.cross_bill u.even q
  have y := s.cross_bill p v
  constructor
  · rw [s.odd_split u.valid v.valid]
    exact ((a.1.add (odd_price x.1)).add (odd_price y.1)).relax
      (by unfold shadowCost; exact le_of_eq (by ring))
  have h₁ := (Complex.abs_im_le_norm _).trans x.2
  have h₂ := (Complex.abs_im_le_norm _).trans y.2
  rw [s.split_cross u.valid v.valid,Complex.add_im,Complex.add_im]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add a.2 h₁)) h₂).trans_eq ?_)
  unfold directCost
  ring

#print axioms shift_odd
#print axioms complex_bill
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
