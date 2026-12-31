import ParityScalarLoss
/-!
# A path-independent formula for the step price at fixed relative scale
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
open Flow Retained Passage Scalar
open YMCS.Curvature.Block YMCS.Degrees
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature YMCS.Curvature.Scales
variable (γ D K : ℝ) (p n : ℕ)

def majorant (r : Rule S.setup) (B γ D K : ℝ) (p n : ℕ) (x z : ℝ) :=
  let mark := r.K * x^3
  let impulse := markFactor S.setup D K * mark
  let bond := r.budget * x^3
  let odd := (r.oddD + r.oddH) * ((l.val:ℝ)*x)^3
  let prior := pairBudget r p / x^p
  let incoming := phaseFactor S.setup D K * bond + 2 * (K+impulse)^2 * odd
  let three := projectedCost r γ D K impulse mark +
    2 * projectedCost r γ D impulse K mark
  let two := phaseFactor S.setup D K * prior + projectedCost r γ D K K (bond + prior)
  scalarCharge r * z +
    ((fourth S.setup B mark * (z/((l.val:ℝ)*x)) + radialCost S.setup * (z/x) * incoming +
      (three + two) * (z/x)) +
    2 * ((K+impulse)^2 * (recentCost r γ D K n * (z*x^2) + odd / (l.val:ℝ)^n)))

variable (j : Fin (A.h.n+1))

theorem input_product :
    running (L:=L) (separationIndex v l u) g * (t.edge j).w.β = (l.val:ℝ) * A.h.x j := by
  rw [t.ratio_eq,Layer.x,Layer.F]
  field_simp

lemma pay {x z F : ℝ} (t : ℝ) (a : x = z*F) (b : 0 < z) (c : 0 < F) :
    t/F = t * (z/x) := by
  rw [a]
  field_simp

set_option maxHeartbeats 1200000 in
theorem step_price (hg : 0 < g) (hn : n ≤ j.val) :
    scalarCharge r * running (L:=L) (separationIndex v l u) g +
      A.balanceCost t (A.earlier j n) j D K γ p n ≤
    majorant r (L*g/4) γ D K p n (A.h.x j) (running (L:=L) (separationIndex v l u) g) := by
  let V := t.edge j
  let z := running (L:=L) (separationIndex v l u) g
  have m := removal V (by positivity : 0 ≤ L*g/4) (t.volume_edge j (A.physical_size t hg))
    (root_count t (A.physical_size t hg) j)
  have a : A.h.x j = z * V.w.F := t.ratio_eq j
  have e : (l.val:ℝ) * A.h.x j = z * V.w.β := (A.input_product t j).symm
  have k : j.val - (A.earlier j n).val = n := by simp only [earlier]; omega
  unfold balanceCost
  dsimp only
  unfold fieldPrice variancePrice
  refine (add_le_add_right (add_le_add_left (add_le_add_left (add_le_add_left m _) _) _) _).trans_eq ?_
  simp only [pay _ a V.w.hz V.w.fp,pay _ e V.w.hz V.w.prev.pos,majorant,
    priorPrice,cloverPrice,thirdPrice,secondPrice,incomingPrice,couplingFactor,impulse,markSize,
    bondSize,oddSize,k,V,z,← t.ratio_eq j,A.input_product t j]

#print axioms input_product
#print axioms step_price
end Aligned
end YMCS.Torus.ParityClover.Grid
end
