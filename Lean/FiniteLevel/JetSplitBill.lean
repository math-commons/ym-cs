import JetSplitTerms
/-!
# Prices for the five separate Gaussian tests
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

open YMCS.Curvature.Scales Inherited
variable {s} {a : Inherited s}


variable {f g : Field (Cells.fine s.l s.M) → ℂ} {b c : ℝ}

lemma pair_at_one (s : PairStep k) : s.value = s.cross (s.φ 0) (s.φ 1) 1 := by
  rw [value,Continuation.exp_zero,← s.cross_eq]
  rfl

def pairError (s : PairStep k) (b c : ℝ) (n : ℕ) :=
  Carry.weight b * Carry.weight c * exp (-s.separation) *
    (powerPrice s.p.ε (2*n) / s.output^n)

lemma one_odd (u : s.TestField 0 f b) (w : s.TestField 1 g c)
    (y : Resolution (s.otherCarry u w)) :
    |(s.cross f g 1).im - y.directBase.im| ≤ s.pairError b c 3 := by
  have h := y.incoming_pair
  rw [(s.other u w).pair_at_one] at h
  exact h

lemma no_odd (u : s.TestField 0 f b) (w : s.TestField 1 g c)
    (a : s.noPhase f) (d : s.noPhase g) (y : Resolution (s.otherCarry u w)) :
    |(s.cross f g 1).im - y.densityResponse| ≤ s.pairError b c 4 := by
  have x : ∀ i U V, ((s.other u w).φ i U).im = ((s.other u w).φ i V).im := by
    intro i
    fin_cases i
    · exact a
    exact d
  have h := y.current_pair x
  rw [(s.other u w).pair_at_one] at h
  exact h

namespace Split
variable (p : Split a) (v : Terms p)
def meanError :=
  Carry.weight p.bond * (powerPrice s.p.ε 6 / s.output^3) +
    Carry.weight p.smallBond * (powerPrice s.p.ε 4 / s.output^2)

def pairError :=
  s.pairError p.leaf p.leaf 4 + s.pairError p.leaf p.smallLeaf 3 +
    s.pairError p.smallLeaf p.leaf 3 + s.pairError p.smallLeaf p.smallLeaf 2

lemma mean :
    |a.change.im - (v.realMean.densityMean + v.differenceMean.carryBase.im)| ≤ p.meanError := by
  have u := v.realMean.current_mean (fun _ => p.real)
  have w := v.differenceMean.incoming_mean
  rw [s.shift_eq p.carry] at u
  rw [s.shift_eq p.inherited] at w
  have e : (fun U => p.prior U + (a.field 0 U - p.prior U)) = a.field 0 :=
    funext fun _ => add_sub_cancel _ _
  have q := s.shift_add p.carry.valid.1 p.inherited.valid.1
  rw [e] at q
  rw [a.change_eq,q,Complex.add_im,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add u w)

#print axioms one_odd
#print axioms no_odd
#print axioms mean
end Split
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
