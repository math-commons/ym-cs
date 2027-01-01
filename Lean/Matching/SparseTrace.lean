import LeafDistance
/-!
# Estimating the two clover insertions without a volume factor
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical Matrix ContDiff RealInnerProductSpace
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Curvature.Block
open YMCS.AnalyticHistory.Powers (Face)
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.CloverTail.Moments
open Vacuum Vacuum.Slice ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Variation YMCS.Ward
open YMCS.Marked.XJ.Match.Compatible.Carry
variable {m : ℕ+}

open YMCS.CloverTail.Moments (Mat)

theorem sum_abs_bound {ι : Type} [Fintype ι] {f : ι → ℝ} {a : ℝ}
    (h : ∀ i, |f i| ≤ a) :
    |∑ i, f i| ≤ (Fintype.card ι:ℝ) * a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (s:=univ) fun i _ => h i).trans_eq (by simp)

theorem one_mark (x : Point m) (h : Bool) (L : Mat (Ix m) →ₗ[ℝ] ℝ) {a : ℝ}
    (b : ∀ i j, Near x i → Near x j → |L (Matrix.single i j 1)| ≤ a) :
    |L (markMatrix x h)| ≤ 3 * a := by
  have pair (c : Axis) (s t : Corner) :
      |L (atom (leaf x c false s) (leaf x c h t))| ≤ 2*a := by
    rw [atom,map_add,two_mul]
    exact (abs_add_le _ _).trans (add_le_add
      (b _ _ (near_leaf _ _ _ _) (near_leaf _ _ _ _))
      (b _ _ (near_leaf _ _ _ _) (near_leaf _ _ _ _)))
  have u := sum_abs_bound fun c => sum_abs_bound fun s => sum_abs_bound (pair c s)
  simp only [markMatrix,map_smul,map_sum,smul_eq_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left u (abs_nonneg _)).trans_eq ?_
  have o : |orientation h| = 1 := by cases h <;> norm_num [orientation]
  rw [abs_div,o]
  norm_num [Axis,Corner]
  ring

def weightedTrace {ι : Type} [Fintype ι] (z : ℝ) (M : Mat ι) : Mat ι →ₗ[ℝ] ℝ where
  toFun X := z * (X*M).trace
  map_add' _ _ := by rw [Matrix.add_mul,Matrix.trace_add,mul_add]
  map_smul' _ _ := by
    simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,RingHom.id_apply]
    ring

theorem entries {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Mat ι) (a b c d : ι) :
    (Matrix.single a b 1 * (A * (Matrix.single c d 1 * B))).trace = A b c * B d a := by
  rw [Matrix.trace_single_mul,one_smul]
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and]

theorem two_marks (x y : Point m) (A B : Mat (Ix m)) (z U : ℝ)
    (f : ∀ i j k l, Near x i → Near x j → Near y k → Near y l →
      |z * (A j k * B l i)| ≤ U) :
    |z * (markMatrix x false * (A * (markMatrix y true * B))).trace| ≤ 9 * U := by
  rw [show 9 * U = 3 * (3 * U) by ring]
  apply one_mark x false (weightedTrace z (A * (markMatrix y true * B)))
  intro i j a b
  have r (Y : Mat (Ix m)) :
      (Matrix.single i j 1 * (A * (Y * B))).trace =
        (Y * (B * (Matrix.single i j 1 * A))).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  change |z * (Matrix.single i j 1 * (A * (markMatrix y true * B))).trace| ≤ _
  rw [r]
  apply one_mark y true (weightedTrace z (B * (Matrix.single i j 1 * A)))
  intro k l c d
  change |z * (Matrix.single k l 1 * (B * (Matrix.single i j 1 * A))).trace| ≤ _
  rw [← r,entries]
  exact f _ _ _ _ a b c d

#print axioms one_mark
#print axioms two_marks

end YMCS.Torus.ParityClover.Grid.Cube
end
