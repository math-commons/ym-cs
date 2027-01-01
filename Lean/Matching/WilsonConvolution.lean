import WilsonColumns
/-!
# Each phase entry is a sum of four scalar convolutions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical ComplexConjugate Matrix ContDiff RealInnerProductSpace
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
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Vacuum.Slice.ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal
open YMCS.CloverTail
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep

def doubleGreen (p q : Axis) (v : Point m) :=
  ∑ x : Point m, Fourier.potential v p x * Fourier.potential 0 q x

def combine (H J : Point m → ℝ) (r : Point m) := ∑ z : Point m, H z * J (r-z)

lemma expansion (a c b d : Axis) (f g : Point m → ℝ) :
    bil (along a c f) (along b d g) =
      ∑ y, ∑ x, hess a c b d (x-y) * (f x * g y) := by
  simp only [along,bil,map_sum,map_smul,_root_.sum_apply,smul_apply,
    smul_eq_mul,Finset.sum_div,Finset.mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [← hess_diff,bil]
  ring

theorem potential_shift (x y z v : Point m) (p : Axis) :
    Fourier.potential x p (z+(v+y)) = Fourier.potential (x-y-z) p v := by
  unfold Fourier.potential
  rw [show z+(v+y)-x = v-(x-y-z) by abel,
    show z+(v+y)-(x+stepVec m p) = v-(x-y-z+stepVec m p) by abel]

theorem green_bil (a c b d p q : Axis) (x y : Point m) :
    bil (along a c (Fourier.potential x p)) (along b d (Fourier.potential y q)) =
      combine (hess a c b d) (doubleGreen p q) (x-y) := by
  rw [expansion]
  have r (v : Point m) :
      ∑ u, hess a c b d (u-v) * (Fourier.potential x p u * Fourier.potential y q v) =
      ∑ z, hess a c b d z * (Fourier.potential x p (z+v) * Fourier.potential y q v) := by
    rw [← Equiv.sum_comp (Equiv.addRight v) (fun u =>
      hess a c b d (u-v) * (Fourier.potential x p u * Fourier.potential y q v))]
    simp
  simp_rw [r]
  rw [sum_comm,combine]
  refine sum_congr rfl fun z _ => ?_
  rw [doubleGreen,mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.addRight y) _ _ ?_
  intro v
  change _ = hess a c b d z * (Fourier.potential x p (z+(v+y)) * Fourier.potential y q (v+y))
  rw [potential_shift]
  simp only [Fourier.potential,sub_zero,zero_add,add_sub_cancel_right,
    show v+y-(y+stepVec m q) = v-stepVec m q by abel]

theorem phase_four (x y : Point m) (i j c a b d : Axis) (h : i < j) (k : a < b) :
    phaseMatrix (recover m) (((x,i),c),j) (((y,a),d),b) =
      combine (hess i c a d) (doubleGreen j b) (x-y) -
      combine (hess i c b d) (doubleGreen j a) (x-y) -
        (combine (hess j c a d) (doubleGreen i b) (x-y) -
        combine (hess j c b d) (doubleGreen i a) (x-y)) := by
  simp only [phaseMatrix,Matrix.of_apply,lift_column x i j c h,lift_column y a b d k,
    ← green_bil,bil,map_sub,_root_.sub_apply,sub_div]
  ring

#print axioms green_bil
#print axioms phase_four

end YMCS.Torus.ParityClover.Grid.Cube
end
