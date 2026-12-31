import WilsonSpatial
import CurlEnergy
/-!
# A concrete section of the curl by the periodic Green function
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

def recover (m : ℕ+) : Lift m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun J c x a => ∑ z : Point m, ∑ b : Axis, Fourier.potential z b x * J c z a b
    map_add' := by
      intro u v
      funext c x a
      simp only [Pi.add_apply,mul_add,sum_add_distrib]
    map_smul' := by
      intro r u
      funext c x a
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact sum_congr rfl fun z _ => sum_congr rfl fun b _ => mul_left_comm _ _ _ }

lemma recover_action (A : Fourier.Config m) (c : Axis) (x : Point m) (a : Axis) :
    recover m (curvature m A) c x a = Fourier.action (A c) (Fourier.column x a) := by
  have h : Fourier.action (A c) (Fourier.column x a) = Fourier.action (Fourier.column x a) (A c) := by
    rw [← energy_eq,← energy_eq]
    unfold Fourier.energy
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  rw [h,act_current]
  change (∑ z : Point m, ∑ b : Axis, Fourier.potential z b x * Fourier.face (A c) z a b) = _
  refine sum_congr rfl fun z _ => ?_
  symm
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp [Fourier.current,Fourier.column,Fourier.potential]
  · intro i _ k
    simp [Fourier.current,Fourier.column,Ne.symm k]

lemma recover_delta (A : Fourier.Config m) (c : Axis) (x : Point m) (a : Axis) :
    recover m (curvature m A) c x a - A c x a =
      ∑ y, ∑ b, A c y b * Fourier.residual y b x a := by
  rw [recover_action,Fourier.action]
  have d : ∑ y, ∑ b, A c y b * Fourier.pole y b x a = A c x a := by
    simp [Fourier.pole,ite_and]
  have h (y b) : Fourier.maxwell (Fourier.column x a) y b = Fourier.pole y b x a + Fourier.residual y b x a := by
    rw [column_image,Fourier.residual,Pi.sub_apply,Pi.sub_apply]
    ring
  simp only [h,mul_add,sum_add_distrib,d,add_sub_cancel_left]

theorem section_recover (m : ℕ+) : Section (recover m) := by
  intro A
  have v : Fourier.flat (recover m (curvature m A) - A) := by
    intro c z i j
    simp only [Fourier.face,Pi.sub_apply,recover_delta,← sum_add_distrib,
      ← sum_sub_distrib,← mul_add,← mul_sub]
    have r (y b) := Fourier.residual_null z y i b j
    simp only [Fourier.face] at r
    simp only [r,mul_zero,sum_const_zero]
  apply sub_eq_zero.mp
  rw [← map_sub]
  funext c x a b
  exact v c x a b

#print axioms recover_delta
#print axioms section_recover

end YMCS.Torus.ParityClover.Grid.Cube
end
