import LogAllocation
/-!
# Uniform analytic radius for the high partition function

The auxiliary radius can be enlarged independently of the physical
integration parameter and the box width.
-/
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
variable {l : ℕ+} {M : Shape} {J : Type}
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} {s : Scale l m H} {P : Parameters}
namespace Coarse

def enlarge (P : Parameters) : Parameters where
  t := P.t
  r := P.r
  u := max P.u (P.δ/1048576)
  δ := P.δ
  C := P.C
  tp := P.tp
  rp := P.rp
  tu := P.tu.trans (le_max_left _ _)
  td := P.td
  hc := P.hc
  tiny := by
    rcases le_total P.u (P.δ/1048576) with a|a
    · rw [max_eq_right a]
      have t := P.ball
      rw [div_le_iff₀ P.rp] at t ⊢
      linarith [P.rp]
    rw [max_eq_left a]
    exact P.tiny
  ball := P.ball

theorem Ready.enlarge (h : Ready s C P) : Ready s C (Coarse.enlarge P) where
  radius := h.radius
  price := h.price
  slack := h.slack.trans_le (le_max_left _ _)
  space := h.space
  grouped := h.grouped.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  tilt := h.tilt.trans_le (le_max_left _ _)
  room := h.room

def phaseCost (l : ℕ+) (δ : ℝ) := highPrice l (δ/1048576)

theorem phaseCost_bound (l : ℕ+) (P : Parameters) :
    highPrice l (enlarge P).u ≤ phaseCost l P.δ := by
  have e := P.tp.trans_le P.td
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)

#print axioms Ready.enlarge
#print axioms phaseCost_bound
end Coarse
end YMCS.Torus.Vacuum.Slice.TwoFields
end
