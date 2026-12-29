import SignedFiveTwoCuts
import SignedFiveRebuild
/-! Append one empty time slice with no loss, with a projection still available in the estimate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
variable {T A B : Mat I} {D : Cut.Frame T} {h : ℝ}

def charge (D : Cut.Frame T) (m : ℕ) (t : ℝ) (f : I → ℝ) :=
  ∑ i, D.e i ^ m * upperMask D.e t i * f i

lemma charge_lin (D : Cut.Frame T) (m : ℕ) (t a : ℝ) (f g : I → ℝ) :
    charge D m t (a • f + g) = a * charge D m t f + charge D m t g := by
  simp only [charge,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma charged (D : Cut.Frame T) (m : ℕ) (t : ℝ) :
    charge D m t D.e = sectionWeight D (m+1) t := by
  refine sum_congr rfl fun i _ => ?_
  ring

lemma Reserved.tick (p : Reserved D A h m) : Reserved D (A*T) h (m+1) := by
  refine ⟨p.1,fun U V t => ?_⟩
  let H (f : I → ℝ) := (A * spectral D f * U * level D t * V).trace
  let C (f : I → ℝ) := h * ‖U‖ * ‖V‖ * charge D m t f
  rw [← charged]
  have y : A*T = A * spectral D D.e := by rw [spectral_heat]
  rw [y]
  refine levels_price D.e D.nn H C ?_ ?_ ?_
  · simp [H,C,spectral_zero,charge]
  · intro f g a b v w
    have e : H (a • f + g) = (a:ℂ) * H f + H g := by
      simp only [H,spectral_linear,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
        Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
    have c : C (a • f + g) = a * C f + C g := by
      unfold C
      rw [charge_lin]
      ring
    rw [e,c]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg b]
    exact add_le_add (mul_le_mul_of_nonneg_left v b) w
  intro s
  have z := p.both U V s t
  rw [section_max] at z
  exact z

lemma Reserved.waiting (p : Reserved D A h m) (j : ℕ) :
    Reserved D (A * T^j) h (m+j) := by
  induction j with
  | zero => simpa using p
  | succ j ih => rw [pow_succ,← Matrix.mul_assoc]; exact ih.tick

end YMCS.Marked.Shell.LocalPhase
end
