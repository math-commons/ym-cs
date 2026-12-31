import ParityFieldPast
/-!
# Uniform estimates for the retained fields after subtracting the older Gaussian response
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
variable (ht : 0 < τ) (q : t.Readings)
open Flow
open YMCS.Curvature.Block YMCS.Degrees YMCS.SeriesGradient Retained
open Torus.WilsonLoop.Marked YMCS.AbsoluteComposition
variable (i j : Fin (A.h.n+1))
variable (k : Option (Fin 2))
open YMCS.Curvature.Jet
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature YMCS.Curvature.Scales
variable (wide : 2 * radialCost S.setup ≤ stop L g v)
variable {K : ℝ} (k₀ : 0 ≤ K) (m : BoundedLift l τ K)
    {γ D : ℝ} (s : Phase.Spatial S.setup γ D)
    (shared : t.SharedReadings q) (a : Fin 2)
variable (d : i ≤ j)
open YMCS.Curvature.Jet.Response
variable {p : ℕ} (kp : 2 * K^2 ≤ (2:ℝ)^p)


def cloverPrice (γ D K : ℝ) (n : ℕ) :=
  recentCost r γ D K n * (running (L:=L) (separationIndex v l u) g * A.h.x j^2) +
    (t.edge j).oddSize / (l.val:ℝ)^(j.val-i.val)

def priorPrice (p : ℕ) := pairBudget r p / A.h.x j^p

include wide k₀ m kp in
theorem pair_retained :
    (t.edge j).SmallGap (pairGap (t.priorBond j) (A.gaussState t ht q j)
      (A.markScale t)) (A.priorPrice j p) := by
  have z := pow_pos (t.xpos j) p
  refine ⟨(div_pos (pairBudget_pos r p) z).le,fun B => ?_⟩
  have h := A.pair_bound t ht q j wide k₀ m kp B
  change |A.pairAt t ht q j B| ≤ _
  rw [priorPrice,← mul_div_assoc,le_div_iff₀ z,mul_comm _ (A.h.x j ^ p),mul_comm _ (pairBudget r p)]
  exact h

include ht in
theorem old_retained (B : (t.edge j).first.Tangent) :
    |t.oldSigned i j (some a) d B| ≤ ‖Retained.direction S.setup.t B‖^2 *
      ((t.edge j).oddSize / (l.val:ℝ)^(j.val-i.val)) := by
  obtain ⟨φ,g₀,R,y⟩ := t.old_transport ht i j (some a) d
  have h := R.here (r.threshold_floor.trans (t.edge j).w.start)
  rw [← y]
  exact (Complex.abs_im_le_norm _).trans
    (jet_bound (p:=S.setup) (has_gate (t.system j).move).pos g₀ h B)

include wide k₀ m s shared in
theorem corrected_bound (n : ℕ) (lag : j.val ≤ i.val+n) :
    AngularBound S.setup.t (A.corrected t ht q i j d a) 1 (A.cloverPrice t i j γ D K n) := by
  have z := (t.edge j).w.hz
  have c := recent_nn r γ D K n
  have g₀ := t.xpos j
  have b : 0 ≤ (t.edge j).oddSize := ((t.edge j).signed_odd a).2.1
  refine ⟨A.corrected_quad t ht q i j a d,by unfold cloverPrice; positivity,fun B => ?_⟩
  rw [A.corrected_zero t ht q i j a d,sub_zero,one_mul,
    A.corrected_split t ht q i j a d,cloverPrice,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ (A.old_retained t ht i j a d B))
  exact (A.recent_bound t ht q i j wide k₀ m s shared a d n lag B).trans_eq (mul_comm _ _)

#print axioms pair_retained
#print axioms old_retained
#print axioms corrected_bound
end Aligned
end YMCS.Torus.ParityClover.Grid
end
