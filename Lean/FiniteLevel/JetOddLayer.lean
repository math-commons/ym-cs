import JetChosenBands
import JetProjectedError
/-!
# A resolution of the four low shells into real data and phase insertions

The price R is uniform over steps. R times the square of the expansion
parameter is R divided by the inverse coupling of the output grid.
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

open YMCS.Curvature.Jet.Leading

structure Projection (v : Resolution a) (R : ℝ) where
  carry : Leading (Free s.l s.M ⊕ Fin 1) 1 v.spare
  pair : Leading (Free s.l s.M ⊕ Fin 2) 2 v.spare
  carry_jets : SameJets v.mixed BoundMarks.tag (jointFactors a) v.spare carry
  pair_jets : SameJets v.probes BoundMarks.tag (factors s) v.spare pair
  carried : carry.weak v.spare (R*s.ε^2)
  separated : pair.Separated v.spare (R*s.ε^2) s.separation

namespace Projection
variable {v} {R : ℝ} (b : Projection v R)

def scalar := a.w 0 * b.carry.singleton v.spare + s.weight * b.pair.connected v.spare

lemma carried_error :
    |(v.carryBase + v.carryResponse).im - a.w 0 * b.carry.singleton v.spare| ≤
      a.w 0 * (R*s.ε^2 * loadFactor s.ε s.p.ε 4) := by
  have p := Leading.inherited v.mixed (jointFactors a) v.spare BoundMarks.tag b.carry b.carry_jets
    b.carried
  rw [v.temp,v.width] at p
  rw [carryBase,carryResponse,← mul_add,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero,← mul_sub,abs_mul,abs_of_pos (a.wp 0)]
  exact mul_le_mul_of_nonneg_left p (a.wp 0).le

lemma pair_error :
    |(v.directBase + v.directResponse).im - s.weight * b.pair.connected v.spare| ≤
      s.weight * exp (-s.separation) * pairLoad s.ε s.p.ε (R*s.ε^2) := by
  have p := Leading.direct v.probes (factors s) v.spare BoundMarks.tag b.pair b.pair_jets
    b.separated
  rw [v.temp,v.width] at p
  rw [directBase,directResponse,← mul_add,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero,← mul_sub,abs_mul,abs_of_pos s.wp',mul_assoc]
  exact mul_le_mul_of_nonneg_left p s.wp'.le

theorem bound :
    |(v.gaussianTerm + v.interactionTerm).im - b.scalar| ≤
      a.w 0 * (R*s.ε^2 * loadFactor s.ε s.p.ε 4) +
        s.weight * exp (-s.separation) * pairLoad s.ε s.p.ε (R*s.ε^2) := by
  rw [gaussianTerm,interactionTerm,add_add_add_comm,Complex.add_im,scalar,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add b.carried_error b.pair_error)

#print axioms bound
end Projection
end Resolution
end PairStep.Inherited
end YMCS.Marked.XJ.Match.Compatible
end
