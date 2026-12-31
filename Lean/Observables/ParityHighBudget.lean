import ParityPulseBudget
import ParityHighSchur
/-!
# Physical unit box estimates uniform in the chosen source and whitening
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
open Sparse
variable {a β d : ℝ} {m : ℕ+} {x : Site (fine s.l s.M)} {e : Label}

def owners (s : PairStep 1) : ℝ := Fintype.card (Free s.l s.M)
def phaseAt (v : Resolution r) (X : Modes s.l s.M) :=
  Wilson.quadratic _ (highField (pairCore v) X)
def markAt (v : Resolution r) (a β d : ℝ) (x : Site (fine s.l s.M))
    (e : Label) (X : Modes s.l s.M) :=
  multiplier a β d * Clover.leading (highField (pairCore v) X) x e

variable (X : Modes s.l s.M)

lemma pulse_radius (h : pulse univ X) : X ∈ Gibbs.box (Free s.l s.M) (v.P.δ/v.P.t) := by
  intro i
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (h.1 i).trans ((le_div_iff₀ v.P.tp).mpr (by simpa using v.P.td))

theorem phase_unit (bare : s.laws = Laws.start _ s.β 1)
    (h : pulse univ X) : |phaseAt v X| ≤ owners s := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have old := TwoFields.joint_row s.p.s₂ b v.G v.anchor v.ok.toTuning
  rw [phaseAt,← source_quadratic _ X v bare (pulse_radius v X h)]
  exact (Complex.abs_im_le_norm _).trans
    (quadratic_unit _ _ _ X h (BoundMarks.vacuum_bound s.p.s₂ b) old)

theorem clover_unit (i : Fin 2) (f : s.φ i = field a β 1 m d e x)
    (h : pulse univ X) :
    |markAt v a β d x e X| ≤ s.w i * (owners s + 2) := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ b v.G v.anchor t
  have row := YMCS.Marked.Rows.attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P b v.D s.q t.radius v.pair.1)
  let Z : Tagged s.l s.M := Sum.elim X (fun _ => 0)
  have hz : pulse univ Z := by
    refine ⟨?_,fun j h => (h (mem_univ j)).elim⟩
    rintro (j|j)
    · exact h.1 j
    simp [Z]
  have w : highInput v Z = highField (pairCore v) X :=
    congrArg (highField (pairCore v)) (funext fun j => Sparse.clip_eq v.P X h j)
  have k := mark_unit v.probes v.P (Resolution.factors s) Z BoundMarks.tag v.spare i hz
    (BoundMarks.origin_disk s.p.s₂ b s.q) row
  have p := congrArg norm (mark_physical v i f Z)
  rw [w,Complex.norm_real,Real.norm_eq_abs,Resolution.markQuad,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (s.wp i)] at p
  rw [markAt,← p]
  apply mul_le_mul_of_nonneg_left _ (s.wp i).le
  simpa only [owners,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] using k

#print axioms phase_unit
#print axioms clover_unit
end YMCS.Torus.ParityClover.Bare
end
