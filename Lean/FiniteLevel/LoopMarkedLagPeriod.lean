import LoopMarkedLagWindow
/-!
# Lattice periods and the forward and reverse time displacements
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace PairSum
open Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

include π₁ in
theorem steps (z : Axis) : (N z).val = (M z).val * l.val ^ i := by
  induction π₁ with
  | start => simp
  | @next j M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rw [ih,pow_succ]
    change l.val * (M z).val * l.val^j = _
    ring

include π₁ in
lemma large_side (z : Axis) : (l.val:ℝ)^i ≤ (N z).val := by
  rw [steps π₁ z,Nat.cast_mul,Nat.cast_pow]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (M z).pos)

def lagSite (x : Site N) (z : Axis) (rev : Bool) (j : ℕ) :=
  if rev then x - j • Pi.single z 1 else tick x z j

lemma lagSite_dist (x : Site N) (z : Axis) (rev : Bool) (j : ℕ) (h : 2*j ≤ (N z).val) :
    ((lagSite x z rev j z - x z).valMinAbs.natAbs) = j := by
  have p := (N z).pos
  have a : j < (N z).val := by omega
  have w : (j:ZMod (N z).val).valMinAbs.natAbs = j := by
    have k := span_eq a p
    rw [Nat.cast_zero,sub_zero,span] at k
    rw [k]
    omega
  cases rev
  · rw [lagSite,if_neg (by decide),tick_at,add_sub_cancel_left,w]
  rw [lagSite,if_pos rfl,Pi.sub_apply,Pi.smul_apply,Pi.single_eq_same,
    nsmul_eq_mul,mul_one,sub_right_comm,sub_self,zero_sub,ZMod.natAbs_valMinAbs_neg,w]

#print axioms steps
#print axioms large_side
#print axioms lagSite_dist
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

