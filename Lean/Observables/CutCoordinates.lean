import CutJoin

/-!
# Basis-free trial effects on the unpriced calibrated panel
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace


open Matrix Strip.Cutoff
open scoped ComplexOrder MatrixOrder
variable {H : Strip.Cutoff.Panel} {P : Matrix H.J H.J ℂ}
    {r m : ℕ} {δ ε : ℝ}

def trialCoordinates (H : Strip.Cutoff.Panel) (P : Matrix H.J H.J ℂ) :=
  ((basis H).Uᴴ * P * (basis H).U).submatrix (listing H) (listing H)

lemma coordinate_trace (H : Strip.Cutoff.Panel) (P : Matrix H.J H.J ℂ) :
    (trialCoordinates H P).trace = P.trace := by
  have s : ((basis H).Uᴴ * P * (basis H).U).trace = P.trace := by
    rw [trace_mul_cycle,(basis H).right,Matrix.one_mul]
  refine Eq.trans ?_ s
  simp only [trialCoordinates,Matrix.trace,diag_apply,submatrix_apply]
  exact Equiv.sum_comp (listing H) (fun i => ((basis H).Uᴴ * P * (basis H).U) i i)

lemma coordinate_budget (a : P.PosSemidef) (b : (1-P).PosSemidef) (j : P.trace.re ≤ r) :
    TrialWeights (entries (trialCoordinates H P)) r := by
  refine diagonal_budget ((a.conjTranspose_mul_mul_same _).submatrix _) ?_
    (by rwa [coordinate_trace])
  have k := (b.conjTranspose_mul_mul_same (basis H).U).submatrix (listing H)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,(basis H).left] at k
  simpa only [submatrix_sub,Pi.sub_apply,submatrix_one_equiv,trialCoordinates] using k

lemma coordinate_sum (H : Strip.Cutoff.Panel) (P : Matrix H.J H.J ℂ) (m : ℕ) :
    (P * H.T ^ m).trace.re = ∑ i ∈ range (Fintype.card H.J),
      entries (trialCoordinates H P) i * Strip.Cutoff.raw H i ^ m := by
  rw [trace_mul_comm,YMCS.Marked.XJ.Match.Cross.Gram.Board.trace_basis (basis H),
    ← Fin.sum_univ_eq_sum_range (fun i => entries (trialCoordinates H P) i * Strip.Cutoff.raw H i ^ m),
    ← Equiv.sum_comp (listing H) (fun i => (basis H).e i ^ m *
      (((basis H).Uᴴ * P * (basis H).U) i i).re)]
  refine sum_congr rfl fun i _ => ?_
  simp only [entries_fin,trialCoordinates,submatrix_apply,Strip.Cutoff.raw,pad,dif_pos i.isLt]
  ring

theorem unpriced_trial (a : P.PosSemidef) (b : (1-P).PosSemidef) (j : P.trace.re ≤ r)
    (u : 0 < δ) (c : ℝ) (v : 0 < m)
    (k : (1-ε)*(H.T^m).trace.re ≤ (P*H.T^m).trace.re) :
    TrialLoss (Strip.Cutoff.power (weights H c δ) (δ*m)) r ε := by
  have h := coordinate_budget a b j
  refine ⟨_,max r (Fintype.card H.J),h,le_max_left _ _,?_⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right _ _))
    (fun i _ _ => mul_nonneg (h.unit i).1 (rpow_nonneg (weights_nn ..) _)))
  rw [(power_sum u H c v).tsum_eq,mul_left_comm]
  have d := mul_le_mul_of_nonneg_left k (exp_pos (-(m:ℝ)*c)).le
  rw [coordinate_sum,mul_sum] at d
  refine d.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [power_tick u,mul_left_comm]

#print axioms coordinate_trace
#print axioms coordinate_budget
#print axioms coordinate_sum
#print axioms unpriced_trial

end YMCS.Five.Exterior.Slab.Integrated
