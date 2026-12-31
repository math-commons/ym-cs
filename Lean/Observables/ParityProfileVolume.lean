import ParityProfileCumulant
/-!
# An explicit bound on each susceptibility independent of the number of free modes
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited Bare
open Filter
open scoped Topology
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


open YMCS.Curvature.Jet.Response

def extent (P : YMCS.Vertices.Parameters) := P.δ/P.t*(P.δ/P.t)

lemma coordinate (P : YMCS.Vertices.Parameters) (n : ℕ) (e : Entry s) (Y : Resolution.Draw s n) :
    ‖monomial s P n e Y‖ ≤ extent P := by
  have t (i : Free s.l s.M) : ‖BoundMarks.highClip P Y i e.2.1‖ ≤ P.δ/P.t :=
    (PiLp.norm_apply_le _ _).trans (by simpa using BoundMarks.highClip_mem P Y i)
  simp only [monomial,norm_mul]
  exact mul_le_mul (t _) (t _) (norm_nonneg _) ((norm_nonneg _).trans (t e.1))

lemma mark_norm (j : Fin 2) (X : Resolution.Draw s 2) : ‖mark v j X‖ ≤ 1 := by
  rw [mark_read,norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (s.wp _))]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (v.mark_bound _ _))
    (inv_pos.mpr (s.wp j)).le).trans_eq ?_
  exact inv_mul_cancel₀ (s.wp j).ne'

lemma prior_norm (X : Resolution.Draw s 1) : ‖prior v X‖ ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [← Y_two,Resolution.mixed,Resolution.jointFactors,BoundMarks.marked_piece,v.temp]
  exact s.piece_size v.carry 0 _
    (by simpa only [v.width,v.temp] using BoundMarks.highClip_mem v.P X)

theorem price_bond (e : Entry s) : |bondWeight v e| ≤ 2*extent v.P := by
  letI := v.prob 1
  exact Contraction.cross _ (coordinate _ _ e) (prior_norm v)

theorem price_pair (e : Entry s) : |pairWeight v e| ≤ 6*extent v.P := by
  letI := v.prob 2
  exact Contraction.triple _ (coordinate _ _ e) (mark_norm v 0) (mark_norm v 1)

#print axioms price_bond
#print axioms price_pair
end YMCS.Torus.ParityClover.Flow
end
