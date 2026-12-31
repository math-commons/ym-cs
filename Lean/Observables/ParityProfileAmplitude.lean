import ParityProfileContract
/-!
# Accuracy of sparse phase samples at arbitrary nonzero amplitude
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

variable {h : ℝ}

lemma ray_error (e : pulse S X) (small : S.card ≤ 2) (b : |h| ≤ 1) :
    |evenAngle s T (h • X) - h^2 * (sourceQuad v X).im| ≤ h^4 * 2 := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let z := TwoFields.corners s.l s.M
  have row := TwoFields.joint_row s.p.s₂ z v.G v.anchor v.ok.toTuning
  have r : reads (TwoFields.input s.p.s₂ z v.G) v.P (BoundMarks.vacuumFactor s.p.s₂ z)
      X (fun t => evenAngle s T (t • X)) := by
    intro t ht
    dsimp only
    rw [evenAngle,← neg_smul,angle_eq v T _ (small_pulse X e ht) (by omega),
      angle_eq v T _ (small_pulse X e (by simpa using ht : |-t| ≤ 1)) (by omega)]
    rfl
  have u := read_error _ _ _ _ e (BoundMarks.vacuum_bound s.p.s₂ z) row
    (fun _ _ _ _ => rfl) _ r h b
  refine u.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have p := v.P.rp
  have m : v.P.C * (v.P.t / v.P.r) ≤ 1/1048576 := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left v.P.tu
      (zero_le_one.trans v.P.hc)) p.le).trans v.P.tiny
  have d : (S.card:ℝ) ≤ 2 := by exact_mod_cast small
  rw [Sparse.remainder,pow_one,mul_assoc]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (m.trans (by norm_num))).trans d

theorem angle_sample (e : pulse S X) (small : S.card ≤ 2) (b : |h| ≤ 1) (n : h ≠ 0) :
    |trial (angle s T) X h - (sourceQuad v X).im| ≤ 2 * h^2 := by
  change |evenAngle s T (h • X) / h^2 - _| ≤ _
  rw [div_sub' (pow_ne_zero 2 n),abs_div,abs_of_pos (sq_pos_of_ne_zero n),
    div_le_iff₀ (sq_pos_of_ne_zero n)]
  refine (ray_error v T X e small b).trans_eq ?_
  ring

#print axioms ray_error
#print axioms angle_sample
end YMCS.Torus.ParityClover.Flow
end
