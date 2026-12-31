import ParityMomentWilson
/-!
# A dimension-independent bound for the mixed phase variation on sparse noise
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
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open ScoreRows.Propagation
namespace Retained
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    {C : Schur.Cov (Cells.fine s.l s.M)} (old : Solved s.τ _ s.β C s.A)
    (ht : 0 < s.τ) (T : CoreForm s.E s.p.t 0)
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M) (i : Fin 2)

open YMCS.Curvature.Jet Torus.ParityClover.Flow
variable (hu : disk (atLow u)) (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
    {b : ℝ} (a₀ : s.TestField i (s.φ i) b)

open YMCS.Degrees PairStep.Inherited.Resolution
variable (d : Propagation.Box u)

open Phase
variable {p₀ : PairStep.Split a} (q : p₀.Terms) (shared : q.Shared)
    {f g h : Fields (Cells.fine s.l s.M) → ℝ} (e : MeasuresPhase s.laws.a h)
    (m : ReferenceLead (p₀.ref.g 0) f α) (n : ReferenceLead (p₀.ref.g 1) g α)

open YMCS.Conditioned Drift
variable (unit : ∀ j, ‖Y j‖ ≤ 1)

open YMCS.Curvature.Jet.Sparse YMCS.Occurrence
variable {S : Finset (Free s.l s.M)} (sparse : pulse S Y)


include d in
lemma factor_norm (j : Drift.Index s.l s.M) :
    ‖TwoFields.factors s.p.s₂ (TwoFields.corners s.l s.M) (Drift.atAngle u) j‖ ≤ 1 := by
  let p := TwoFields.corners s.l s.M
  let a : BoundMarks.Letters s.l s.M (AngleSlot s.M) 1 := .inl j
  let q := fun _ : Fin 1 => (0:Site (Cells.fine s.l s.M))
  have w := BoundMarks.allowance s.p.s₂ p q a
  have le := one_le_exp_iff.mpr
    (mul_nonneg (rate_pos s.p.s₂).le (BoundMarks.nn p q a))
  have t := (le_mul_of_one_le_right (norm_nonneg _) le).trans w
  exact (norm_mul_le _ _).trans (mul_le_one₀
    ((character (Drift.atAngle u) (fun i => by simpa [Drift.atAngle] using d i)).le
      (TwoFields.low j.val.2)) (norm_nonneg _) t)

set_option maxHeartbeats 1200000 in
include d sparse in
theorem slope_sparse :
    ‖mixedSlope v u Y 0‖ ≤ remainder v.P S 1 := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let p := TwoFields.corners s.l s.M
  let V := TwoFields.input s.p.s₂ p v.G
  let w := fun j : Drift.Index s.l s.M =>
    if Drift.hi j = 1 ∧ Drift.lo j = 1 then TwoFields.factors s.p.s₂ p (Drift.atAngle u) j else 0
  have c (j) : ‖w j‖ ≤ 1 := by
    unfold w
    split
    · exact factor_norm u d j
    simp
  have hx : ∀ i, ‖Y i‖ ≤ v.P.δ/v.P.t := by
    rw [v.temp,v.width]
    exact (box_balls _).mp (unit_mem v Y sparse.1)
  have row := TwoFields.joint_row s.p.s₂ p v.G v.anchor v.ok.toTuning
  refine le_trans (le_of_eq (congrArg norm ?_)) (Sparse.absolute V v.P w Y sparse c row 1).2
  apply tsum_congr
  intro j
  rw [if_pos (V.pos j),Drift.graded,Sparse.letter]
  have z : Drift.term v.G v.P.t (atSource s.p.s₂ v.P Y) u j =
      TwoFields.factors s.p.s₂ p (Drift.atAngle u) j * V.term v.P Y j := by
    unfold Drift.term V
    rw [TwoFields.actual_term _ _ _ _ _ hx]
  rw [z]
  by_cases k : Drift.lo j = 1
  · by_cases r : Drift.hi j = 1 <;> simp [w,k,r]
  by_cases r : 0 < Drift.lo j
  · simp [w,k,r,show Drift.lo j - 1 ≠ 0 by omega]
  simp [w,k,r]

#print axioms factor_norm
#print axioms slope_sparse
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
