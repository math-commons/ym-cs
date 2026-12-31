import WickMemory
/-!
# Passing the sum of the reinserted pairs through the last integration
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical Matrix
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
open YMCS.Curvature.Block.Matching Cluster
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.CloverTail
open YMCS.CloverTail.Wick (finished)
open YMCS.CloverTail.Gaussian (tri tree trilinear)
open YMCS.AnalyticHistory.Powers (Face)

variable {l : ℕ+} {τ : ℝ} {g L : ℝ}
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b n k : ℕ}

open YMCS.Curvature.Block
open PairStep PairStep.Inherited Transport
open ProbabilityTheory
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path) (ht : 0 < τ) (q : t.Readings)


variable (K X Y : A.CurlMat t)
local notation "α₀" => A.markScale t

def reinsertion (k i : ℕ) :=
  let U := A.past t ht q (i-k)
  let D := A.piece t ht q i
  α₀^2 • (Gaussian.pair X (Gaussian.pair K Y U) D +
           Gaussian.pair Y (Gaussian.pair K X U) D)

theorem close_reinsertion (k i j : ℕ) :
    (A.reinsertion t ht q K X Y k i * A.piece t ht q j).trace =
      α₀^2 * addedMoment K X Y (A.past t ht q (i-k)) (A.piece t ht q j) (A.piece t ht q i) := by
  simp only [reinsertion,Matrix.smul_mul,Matrix.add_mul,Matrix.trace_add,Matrix.trace_smul,
    smul_eq_mul,addedMoment]

variable {K X Y} (d : A.InitialForms t K X Y)
variable (j : Fin (A.h.n+1)) (k n : ℕ)
include d

theorem reinsert :
    Moments.Form (A.outcoord t j) (A.reinsertion t ht q K X Y k j.val)
      (A.extraPair t ht q j k) := by
  have a := A.at_input t ht q d j
  obtain ⟨p,r⟩ := A.prior_forms t ht q (A.earlier j k) j (A.earlier_le j k) d
  have c := A.high_step t ht q j
  have x := (((c.cov a.left r).recenter).add (c.cov a.right p).recenter).scale α₀
  refine Eq.mp (congrArg (fun M => Moments.Form (A.outcoord t j) M (A.extraPair t ht q j k))
    (show α₀ • (Gaussian.pair X (α₀ • Gaussian.pair K Y (A.past t ht q (j.val-k))) (A.piece t ht q j.val) +
        Gaussian.pair Y (α₀ • Gaussian.pair K X (A.past t ht q (j.val-k))) (A.piece t ht q j.val))
       = A.reinsertion t ht q K X Y k j.val from ?_)) x
  simp only [reinsertion,Gaussian.pair,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem rolled (h : n ≤ j.val) :
    Moments.Form (A.coord t j)
        (∑ i ∈ Ico (j.val-n) j.val, A.reinsertion t ht q K X Y k i)
        (A.through t ht q k n j) ∧ A.through t ht q k n j 0 = 0 := by
  induction n generalizing j with
  | zero =>
    rw [Nat.sub_zero,Ico_self,sum_empty]
    exact ⟨⟨by simp,fun z => by simp [through,Moments.quad]⟩,rfl⟩
  | succ n ih =>
    let i := A.earlier j 1
    have e : i.val+1 = j.val := by dsimp [i,earlier]; omega
    obtain ⟨a,z⟩ := ih i (by omega)
    have u := a.pull (t.retreat i j e) (map_zero _) (A.coord_retreat t i j e)
    have v := (A.reinsert t ht q d i k).pull (Frame.pullLinear (t.join i j e))
      (map_zero _) (A.coord_retreat t i j e)
    have b (x) := (A.through_next t ht q i j k n e x).trans (congrArg
      (fun y => A.through t ht q k n i (t.retreat i j e x) + A.extraPair t ht q i k y)
      (Frame.pullLinear_apply (t.join i j e) x).symm)
    rw [funext b]
    constructor
    · have s : Ico (j.val-(n+1)) j.val = Ico (i.val-n) (i.val+1) := by
        rw [← e,Nat.add_sub_add_right]
      rw [s,sum_Ico_succ_top (Nat.sub_le _ _)]
      exact u.add v
    · simp [z,extraPair,Passage.oldPair,Passage.atPair]

theorem extra_integral (h : n ≤ j.val) :
    A.extraValue t ht q j k n = ∑ i ∈ Ico (j.val-n) j.val,
      A.physicalScale t *
        addedMoment K X Y (A.past t ht q (i-k)) (A.piece t ht q j.val) (A.piece t ht q i) := by
  obtain ⟨a,z⟩ := A.rolled t ht q d j k n h
  have c := A.high_step t ht q j
  have m := c.law 0
  rw [c.origin] at m
  have e : (∫ Y, A.extraMark t ht q j k n Y ∂t.standard j) =
      ((t.kernel ht q j).law 0).eval (A.through t ht q k n j) :=
    ((t.edge j).eval_origin (t.pairCores q j) ht _).symm
  rw [extraValue,e,m.mean a,z,Moments.quad_zero,zero_add,zero_add,Matrix.sum_mul,
    Matrix.trace_sum,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [close_reinsertion,mul_div_right_comm]
  rfl

#print axioms reinsert
#print axioms rolled
#print axioms extra_integral

end Aligned
end YMCS.Torus.ParityClover.Grid
end
