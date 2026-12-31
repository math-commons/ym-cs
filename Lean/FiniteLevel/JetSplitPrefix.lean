import JetSplitMean
/-!
# Costs for the four prefixes used by the odd decomposition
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
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s} (v : Resolution a)

open YMCS.Curvature.Scales

theorem incoming_mean :
    |a.change.im - v.carryBase.im| ≤ a.w 0 * (powerPrice s.p.ε 4 / s.output^2) := by
  have e : v.meanPrefix 4 = v.carryBase := v.prefixes.2.2.1.trans v.previous_pair.1
  have t := (Complex.abs_im_le_norm _).trans (v.mean_price 4)
  rw [e,Complex.sub_im,show (4:ℕ) = 2*2 by decide,s.order_cost 2] at t
  exact t

theorem incoming_pair :
    |s.value.im - v.directBase.im| ≤
      s.weight * exp (-s.separation) * (powerPrice s.p.ε 6 / s.output^3) := by
  have e : v.pairPrefix 6 = v.directBase := v.prefixes.1.2.1.trans v.new_pair.1
  have t := (Complex.abs_im_le_norm _).trans (v.pair_price 6)
  rw [e,Complex.sub_im,show (6:ℕ) = 2*3 by decide,s.order_cost 3] at t
  exact t

theorem current_mean (r : ∀ i U V, (a.field i U).im = (a.field i V).im) :
    |a.change.im - v.densityMean| ≤ a.w 0 * (powerPrice s.p.ε 6 / s.output^3) := by
  have e : v.meanPrefix 6 = v.carryBase + v.carryResponse :=
    v.prefixes.2.2.2.1.trans (congrArg₂ (· + ·) v.previous_pair.1 v.previous_pair.2)
  have t := (Complex.abs_im_le_norm _).trans (v.mean_price 6)
  rw [e,Complex.sub_im,Complex.add_im,v.real_carry r,zero_add,v.mean_response r,
    show (6:ℕ) = 2*3 by decide,s.order_cost 3] at t
  exact t

theorem current_pair (r : ∀ i U V, (s.φ i U).im = (s.φ i V).im) :
    |s.value.im - v.densityResponse| ≤
      s.weight * exp (-s.separation) * (powerPrice s.p.ε 8 / s.output^4) := by
  have e : v.pairPrefix 8 = v.directBase + v.directResponse :=
    v.prefixes.1.2.2.1.trans (congrArg₂ (· + ·) v.new_pair.1 v.new_pair.2)
  have t := (Complex.abs_im_le_norm _).trans (v.pair_price 8)
  rw [e,Complex.sub_im,Complex.add_im,v.real_base s r,zero_add,v.phase_response r,
    show (8:ℕ) = 2*4 by decide,s.order_cost 4] at t
  exact t

#print axioms incoming_mean
#print axioms incoming_pair
#print axioms current_mean
#print axioms current_pair
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
