import JetRefineClean
import JetRefineRealQuad
/-!
# The signed response with all three incoming probes supplied by preceding levels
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
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History k P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

variable (q : t.Readings) (c : t.Expansions)

/-- The three probes now take their values directly from the
microscopic marks and preceding centered and uncentered prefixes.
The other two terms retain the density response at this level. -/
def propagated (i : Fin (h.n+1)) :=
  (q i).density + ((q i).differenceMean.estimatedMean (t.sourceBond i c) 4 +
    (q i).right.estimatedPair 0 (t.sourceMark i c 1) 4 +
    (q i).left.estimatedPair 1 (t.sourceMark i c 0) 4)

theorem clean (i : Fin (h.n+1)) : t.forecast q c i = t.propagated q c i := by
  rw [forecast,propagated,t.clean_bond]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) (congrArg (_ + ·) ?_) ?_)
  · refine Probe.cross_congr _ ((q i).right.mark_integrable 0)
      ((q i).right.real_component 0 ((t.tests i).ref.real 0)) ?_
    intro Y
    apply Probe.same_second
    exact fun _ => t.source_mark i c 1 _
  refine Probe.cross_congr _ ((q i).left.mark_integrable 1)
    ((q i).left.real_component 1 ((t.tests i).ref.real 1)) ?_
  intro Y
  apply Probe.same_second
  exact fun _ => t.source_mark i c 0 _

theorem propagated_error (empty : t.Empty) (small : z ≤ 1) :
    ∑ i, |(q i).total - t.propagated q c i| ≤ 2*probeCost r*z^3 := by
  simp_rw [← t.clean q c]
  exact t.summable_price q c empty small

theorem full_error (empty : t.Empty) (small : z ≤ 1) :
    ∑ i, |(h.increment i).im - t.propagated q c i| ≤ splitCost r*z^2 + 2*probeCost r*z^3 := by
  have k := add_le_add (t.cost q) (t.propagated_error q c empty small)
  rw [← sum_add_distrib] at k
  exact (sum_le_sum (fun _ _ => abs_sub_le _ _ _)).trans k

theorem integral_error (empty : t.Empty) (small : z ≤ 1) :
    |s.read.im - ∑ i, t.propagated q c i| ≤ splitCost r*z^2 + (P.rough + 2*probeCost r)*z^3 := by
  have a := t.approximation q t.positive
  have b := (abs_sum_le_sum_abs _ _).trans (t.propagated_error q c empty small)
  rw [sum_sub_distrib] at b
  exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans_eq (by ring))

theorem window_error (empty : t.Empty) (small : z ≤ 1) (ha : 0 ≤ a) :
    |s.read.im - ∑ i ∈ h.window a, t.propagated q c i| ≤
      splitCost r*z^2 + (P.rough + 2*probeCost r)*z^3 + outsideCost r*a*z := by
  exact (t.localize t.positive ha _ ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => abs_nonneg _)).trans (t.full_error q c empty small))).trans_eq (by ring)

#print axioms clean
#print axioms propagated_error
#print axioms integral_error
#print axioms window_error
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
