import ParityHighGrowth
/-!
# Removing the high cutoff from the interacting Wilson coefficient

The loss uses the actual resolution radius. Its prefactor depends
on the two initial row weights and the number of high triples only.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1}
open Response Matching Conditioned
variable {r : PairStep.Inherited s} (v : Resolution r)

def escape (s : PairStep 1) :=
  radiusLoss Colour.Triple (Fintype.card (Free s.l s.M)) (s.p.ε / s.ε)

def cutCost (s : PairStep 1) :=
  24 * escape s * (owners s * s.weight * (owners s + 2)^2) *
    (owners s * Conditioned.base Colour.Triple)^3

def fullCumulant (v : Resolution r) (q : Fin 2 → Site (fine s.l s.M))
    (e : Fin 2 → Label) :=
  unrestricted v (Wilson.quadratic _)
    (fun A => Clover.leading A (q 0) (e 0))
    (fun A => Clover.leading A (q 1) (e 1))

theorem remove_cut {a β d : ℝ} {m : ℕ+} {q : Fin 2 → Site (fine s.l s.M)}
    {e : Fin 2 → Label} (bare : s.laws = Laws.start _ s.β 1)
    (f : ∀ i, s.φ i = field a β 1 m d (e i) (q i)) (small : escape s ≤ 1) :
    |multiplier a β d ^ 2 * highCumulant v q e -
      multiplier a β d ^ 2 * fullCumulant v q e| ≤ cutCost s := by
  have hr := div_pos (v.P.tp.trans_le v.P.td) v.P.tp
  have r := (phase_growth v bare).truncate (mark_growth v 0 (f 0)) (mark_growth v 1 (f 1))
    hr (by rw [v.temp,v.width]; exact small)
  unfold markAt phaseAt at r
  rw [third_scale,third_scale] at r
  rw [sq]
  refine r.trans_eq ?_
  rw [v.temp,v.width]
  unfold cutCost escape owners PairStep.weight
  ring

#print axioms remove_cut
end YMCS.Torus.ParityClover.Bare
end
