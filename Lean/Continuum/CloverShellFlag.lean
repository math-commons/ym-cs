import CloverShellPeriodic
/-! One-cell probe of an actual plaquette exceedance with support on internal links of a two-site block. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open YMCS.StripPrice YMCS.StripPrice.Cut
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open Torus.Bridge.Chart
variable {i r j : ℕ} {f : Probe}
open Torus.Vacuum Torus.Vacuum.Forest
variable {w : Field N → ℝ} {s T : ℝ} {d : Axis}

def unitAt (d : Axis) : Index := Pi.single d 1

def plate (U : Input) (a b : Axis) :=
  U (0,a) * U (unitAt a,b) * (U (unitAt b,a))⁻¹ * (U (0,b))⁻¹

lemma plate_cont (a b : Axis) : Continuous (fun U => plate U a b) := by
  unfold plate
  fun_prop

def flag (d : Axis) (s : ℝ) : Probe where
  f U := if s < Vacuum.defect (plate U (d+1) (d+2)) then 1 else 0
  meas := Measurable.ite (measurableSet_lt measurable_const
    (defect_continuous.comp (plate_cont _ _)).measurable) measurable_const measurable_const
  pos _ := by split <;> norm_num
  hi _ := by split <;> norm_num

lemma flag_block (d : Axis) (s : ℝ) (l : Axis) :
    block 1 l (flag d s) := by
  intro U V e
  have q (a b : Axis) (g : a ≠ b) : U (unitAt a,b) = V (unitAt a,b) := by
    apply e
    · by_cases t : l = a
      · subst l; simp [unitAt]
      simp [unitAt,Pi.single_eq_of_ne t]
    intro t
    subst l
    simp [unitAt,Pi.single_eq_of_ne (Ne.symm g)]
  have a (j : Axis) : U (0,j) = V (0,j) := e _ _ (by simp) (by simp)
  have t : d+1 ≠ d+2 := by fin_cases d <;> decide
  simp only [flag,plate,q _ _ t,q _ _ (Ne.symm t),a]
  rfl

lemma plate_input (U : Field N) (a b : Axis) : plate (input U) a b = face U 0 a b := by
  have h (a : Axis) : (fun i => (unitAt a i : ZMod (N i).val)) = step (0 : Site N) a := by
    funext i
    by_cases t : i = a
    · subst i; simp [unitAt,step]
    simp [unitAt,step,Pi.single_eq_of_ne t]
  simp only [plate,face,input,h,Pi.zero_apply,Nat.cast_zero]
  rfl

theorem flag_probability (w : Field N → ℝ) (d : Axis) (s : ℝ) :
    onBoard w (flag d s) = probability w (0,d) s := by
  rw [onBoard,avg_eq,probability,← at_face]
  have u : (fun U : Field N => (flag d s).f (input U)) = (badFace s (0,d)).w := by
    funext U
    simp only [flag,plate_input,badFace,Test.restrict,Test.sure]
    split <;> simp_all
  have h (U : Field N) : (flag d s).f (input U) = (badFace s (0,d)).w U := congrFun u U
  simp only [h,mass]

end YMCS.Marked.Shell
end
