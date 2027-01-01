import WickPartition
import WickMatrices
import CommonCurl
import FixedCubeMatching
/-!
# From integrated Gaussian moments on the actual path to the continuum pair

The following modules supply the hypotheses in this reduction.
BareHistory handles the moments, WilsonRegularity and WilsonSpatial
bound the triangles, and CenteredValue evaluates the centered model.
See ContinuumSignature for the result.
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

namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path) (ht : 0 < τ) (q : t.Readings)

abbrev CurlMat (t : A.Path) :=
  Matrix (Face (t.edge 0).first.grid) (Face (t.edge 0).first.grid) ℝ

def curls (i : ℕ) : A.CurlMat t :=
  if d : i < A.h.n+1 then
    Matrix.of (t.highCov ⟨i,d⟩ (t.pairCores q ⟨i,d⟩))
  else Matrix.of (t.endCov ht (t.pairCores q))

theorem curls_symm (i : ℕ) : (A.curls t ht q i)ᵀ = A.curls t ht q i := by
  ext a c
  simp only [Matrix.transpose_apply,curls]
  split
  · exact t.high_symm _ _ c a
  · simp only [Matrix.of_apply,Linked.endCov]
    exact congrArg (fun x => (t.frame 0).scale * x) (sum_congr rfl fun _ _ => mul_comm _ _)

theorem prior_symm (i : ℕ) :
    (YMCS.CloverTail.Wick.prior (A.curls t ht q) i)ᵀ = YMCS.CloverTail.Wick.prior (A.curls t ht q) i := by
  induction i with
  | zero => simp [YMCS.CloverTail.Wick.prior]
  | succ i ih =>
    unfold YMCS.CloverTail.Wick.prior at *
    rw [sum_range_succ,Matrix.transpose_add,ih,A.curls_symm]

def factor (g : ℝ) (l : ℕ+) (w : ℕ) := g * (gap (meshIndex l w) : ℝ)^5 / 4

section
variable {ι : Type} [Fintype ι] (K X Y U D V : Matrix ι ι ℝ)
open Matrix

def rawMoment :=
  tri K X Y D D D + 2 * trace (K * D * Gaussian.pair X Y U * D) +
  2 * trace (X * D * Gaussian.pair K Y U * D) + 2 * trace (Y * D * Gaussian.pair K X U * D) +
  trace (tree K X Y U * D)

def oldMoment :=
  trace (tree K X Y U * D) + 2 * trace (X * D * Gaussian.pair K Y U * D) +
  2 * trace (Y * D * Gaussian.pair K X U * D)

def addedMoment :=
  trace (Gaussian.pair X (Gaussian.pair K Y U) V * D) +
  trace (Gaussian.pair Y (Gaussian.pair K X U) V * D)
end

variable (K X Y : A.CurlMat t)

local notation "C₀" => A.curls t ht q
local notation "T₀" => trilinear K X Y (factor g l w)

structure Integrated (b n k : ℕ) : Prop where
  phase : Kᵀ = K
  left : Xᵀ = X
  right : Yᵀ = Y
  stage : ∀ j ∈ (middle A.h.n w b)ᶜ, A.physicalFree t ht q j =
    factor g l w * rawMoment K X Y (YMCS.CloverTail.Wick.prior C₀ j.val) (C₀ j.val)
  last : A.terminalCoeff t ht q =
    factor g l w * rawMoment K X Y (YMCS.CloverTail.Wick.prior C₀ (w+u)) (C₀ (w+u))
  old : ∀ j ∈ middle A.h.n w b, A.memoryValue t ht q j n =
    factor g l w * oldMoment K X Y (YMCS.CloverTail.Wick.prior C₀ (j.val-n)) (C₀ j.val)
  added : ∀ j ∈ middle A.h.n w b, A.extraValue t ht q j k n =
    ∑ i ∈ Ico (j.val-n) j.val,
      factor g l w * addedMoment K X Y (YMCS.CloverTail.Wick.prior C₀ (i-k)) (C₀ j.val) (C₀ i)

theorem identities (h : A.Integrated t ht q K X Y b n k) :
    WickIdentities T₀ C₀ A t ht q b n k := by
  have h₁ (j : ℕ) : factor g l w * rawMoment K X Y (YMCS.CloverTail.Wick.prior C₀ j) (C₀ j) =
      finished T₀ C₀ (j+1) - finished T₀ C₀ j := by
    rw [rawMoment,Gaussian.increment h.phase h.left h.right
      (A.prior_symm t ht q j) (A.curls_symm t ht q j),mul_sub]
    unfold finished YMCS.CloverTail.Wick.prior
    rw [sum_range_succ]
    rfl
  refine ⟨fun j hj => (h.stage j hj).trans (h₁ j.val),h.last.trans (h₁ _),?_,?_⟩
  · intro j hj
    rw [h.old j hj,oldMoment,Gaussian.memory h.phase h.left h.right
      (A.prior_symm t ht q (j.val-n)) (A.curls_symm t ht q j.val)]
    simp only [mul_add]
    rfl
  · intro j hj
    rw [h.added j hj]
    refine sum_congr rfl fun i _ => ?_
    rw [addedMoment,Gaussian.correction h.phase h.left h.right
      (A.prior_symm t ht q (i-k)) (A.curls_symm t ht q j.val) (A.curls_symm t ht q i)]
    simp only [mul_add]
    rfl

#print axioms curls_symm
#print axioms prior_symm
#print axioms identities

def pointwise (ρ D F : ℝ) :=
  let J := range (w+u+1)
  let W := YMCS.CloverTail.Wick.weight T₀ C₀
  ∀ a ∈ J, ∀ c ∈ J, ∀ e ∈ J,
    |W a c e| ≤ if max a (max c e) = w+u then
      F * ρ^u * ρ^endExponent w u a c e else D * ρ^exponent w a c e

theorem single_history {ρ D F : ℝ} (hu : b ≤ u)
    (h : A.Integrated t ht q K X Y b n k) (e : A.pointwise t ht q K X Y ρ D F) :
    triangles w b n k u ρ D F (A.freeRemainder t ht q b n k) := by
  have d := wick_remainder T₀ C₀ A t ht q hu (A.identities t ht q K X Y h)
  refine YMCS.CloverTail.Wick.to_triangles w b n k T₀ C₀ u d ?_ ?_
  · intro a ha c hc i hi ne
    change max a (max c i) ≠ w+u at ne
    simpa only [if_neg ne] using e a ha c hc i hi
  · intro a ha c hc i hi eq
    change max a (max c i) = w+u at eq
    simpa only [if_pos eq] using e a ha c hc i hi

#print axioms single_history
end Aligned

/-- The paper proof supplies these inputs in Sections 2 to 6.
    Constants may depend on the fixed cube and terminal grid.
    No bound on the summed remainder is a hypothesis. -/
def pathEstimates (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L) (g : ℝ)
    (ht : 0 < τ) (v : ℕ+) (P : Controls) :=
  ∃ ρ D F : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ D ∧ 0 ≤ F ∧
    ∀ b n k u w : ℕ, b ≤ u → b+n+k ≤ w →
    ∀ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings), t.SharedReadings q →
      ∃ K X Y : A.CurlMat t,
        A.Integrated t ht q K X Y b n k ∧ A.pointwise t ht q K X Y ρ D F

variable {hg : 0 < g} {ht : 0 < τ}

theorem pathEstimates.sufficient (c : gaussianComparison S r hL hg ht v P)
    (p : pathEstimates S r hL g ht v P) : triangleTest S r hL g ht v P := by
  obtain ⟨ρ,D,F,x,y,z,o,h⟩ := p
  refine ⟨ρ,D,F,x,y,z,o,?_⟩
  refine (c 1 one_pos).frequently.mono fun b s => ?_
  refine s.frequently.mono fun n d => ?_
  refine d.frequently.mono fun k e => ?_
  filter_upwards [e,eventually_ge_atTop b] with u f hu
  filter_upwards [f,eventually_ge_atTop (b+n+k)] with w h₀ hw
  obtain ⟨R,A,t,q,ok,rfl⟩ := h₀.1
  obtain ⟨K,X,Y,integrals,estimates⟩ := h b n k u w hu hw A t q ok
  exact ⟨_,⟨A,t,q,ok,rfl⟩,A.single_history t ht q K X Y hu integrals estimates⟩

theorem pathEstimates.detected (c : gaussianComparison S r hL hg ht v P)
    (p : pathEstimates S r hL g ht v P) :
    ∀ᶠ u in atTop, Grid.detected hL hg v l u (reserve g) :=
  (c.match_iff.mpr (p.sufficient c).small).signal

#print axioms pathEstimates.sufficient
#print axioms pathEstimates.detected

/-- A single implication at one fixed cube. It does not assume
    a limit, sign or expansion for the interacting observable. -/
theorem fixed_cube_signature (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧
      (∃ A c C : ℝ, 0 < A ∧ 0 < c ∧ 0 < C ∧ CurlBounds S ht g A c C) ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧
        (pathEstimates S r hL g ht v P →
          (∀ᶠ u in atTop, Signal hg (geom (separationIndex v l u) hL)) ∧
          ((∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ᶠ w in atTop,
             |model (separationIndex v l u) g (meshIndex l w) - predictedOdd g| < ε) →
            Tendsto (fun u => continuumOdd hL (separationIndex v l u) hg) atTop
              (𝓝 (predictedOdd g)) ∧
            Tendsto (fun u =>
              let m := separationIndex v l u
              distance L (fraction m)^5 * (mixed hg (geom m hL) (-1)).im) atTop
              (𝓝 (-predictedOdd g)))) := by
  obtain ⟨l,S,r,odd,size,bounds,c⟩ := fixed_cube_gaussian ht hg
  refine ⟨l,S,r,odd,size,bounds,?_⟩
  filter_upwards [c] with L f hL
  filter_upwards [f hL] with v d
  obtain ⟨P,full,comparison⟩ := d
  refine ⟨P,full,fun p => ⟨(p.detected comparison).mono (fun _ h => h.2),?_⟩⟩
  intro z
  exact (opposite_limits comparison (p.sufficient comparison).small z).2

#print axioms fixed_cube_signature

end YMCS.Torus.ParityClover.Grid
end
