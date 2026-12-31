import ParityFlowAmounts
/-!
# Absolute sums for the three contributions without cross-cancellation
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

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

open Torus.ParityClover Torus.ParityClover.Flow
variable (q : t.Readings) (v : t.Expansions)

def variationAt (i : Fin (h.n+1)) :=
  |t.main q i| + |t.residual q i| + |t.transport q v i|

/-- On an arbitrary subset of steps the three absolute contributions
can be bounded separately. Only the second- and third-order tails are
charged over the complete history. -/
theorem separate (e : t.RealStart) (empty : t.Empty) (small : z ≤ 1)
    (S : Finset (Fin (h.n+1))) :
    ∑ i ∈ S, t.variationAt q v i ≤
      3 * (∑ i ∈ S, bill (r:=r) (h:=h) i) + splitCost r*z^2 + 2*probeCost r*z^3 := by
  have n (i : Fin (h.n+1)) : 0 ≤ excess (r:=r) (h:=h) i := by
    have := r.meanPrice_pos
    have := r.pairPrice_pos
    have := t.xpos i
    unfold excess
    positivity
  have x := (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => n i)).trans (excess_sum (r:=r) (h:=h))
  have y := (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => abs_nonneg _)).trans (t.transport_error q v e empty small)
  refine le_trans ?_ (add_le_add (add_le_add le_rfl x) y)
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have d := abs_sub ((q i).incoming) ((q i).incoming - t.transport q v i)
  rw [sub_sub_cancel] at d
  unfold variationAt
  linarith only [d,t.input_charge q i,t.main_charge q i,t.residual_charge q i]

theorem absolute_components (e : t.RealStart) (empty : t.Empty) (small : z ≤ 1) :
    ∑ i, t.variationAt q v i ≤
      3*(allCost r*z) + splitCost r*z^2 + 2*probeCost r*z^3 :=
  (t.separate q v e empty small univ).trans (by gcongr; exact t.bill_sum)

theorem tail_components (e : t.RealStart) (empty : t.Empty) (small : z ≤ 1) (ha : 0 ≤ a) :
    ∑ i ∈ (h.window a)ᶜ, t.variationAt q v i ≤
      3*(outsideCost r*a*z) + splitCost r*z^2 + 2*probeCost r*z^3 :=
  (t.separate q v e empty small _).trans (by gcongr; exact t.bill_tail ha)

#print axioms separate
#print axioms absolute_components
#print axioms tail_components
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
