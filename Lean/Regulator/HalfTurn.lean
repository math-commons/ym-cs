import AngleGerm
import LowTerms

open Matrix Filter
open scoped Topology
namespace YMCS.Ward.Link
open Torus Torus.Prediction Torus.Vacuum
noncomputable section



open Scalar
open scoped ComplexConjugate
variable {M : Shape}
def half (i : Axis) : Block :=
  if i = 0 then !![0,1; -1,0] else !![Complex.I,0; 0,-Complex.I]

lemma half_mem (i : Axis) : half i ∈ SU := by
  have h : QuaternionForm (half i) := by
    unfold half
    split <;> constructor <;> simp
  have e : (half i).det = 1 := by
    unfold half
    split <;> simp [det_fin_two]
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,e⟩
  rw [star_eq_conjTranspose,quaternion_adjugate h,Matrix.mul_adjugate,e,one_smul]

def flip (i : Axis) : SU := ⟨half i, half_mem i⟩

lemma anti (i : Axis) :
    half i * algebra (Scalar.basis i) = -(algebra (Scalar.basis i) * half i) := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [half,Scalar.basis,algebra,Matrix.mul_apply,Fin.sum_univ_two]

lemma neg_curve (a : Vec) (s : ℝ) : Vacuum.line (-a) s = Vacuum.line a (-s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Vacuum.line,algebra] <;> ring

lemma opposite (a : Vec) (s : ℝ) : curve (-a) s = (curve a s)⁻¹ := by
  apply Subtype.ext
  rw [normalized,reversed]
  congr 2
  unfold weight Prediction.size
  rw [quaternion_det (quaternion_line ..),quaternion_det (quaternion_line ..)]
  simp [Vacuum.line,algebra,Complex.normSq_apply,one_apply]

lemma conjugate (i : Axis) (s : ℝ) :
    flip i * curve (Scalar.basis i) s * (flip i)⁻¹ = curve (-Scalar.basis i) s := by
  rw [mul_inv_eq_iff_eq_mul,opposite]
  apply Subtype.ext
  change half i * (curve _ _).val = ((curve _ _)⁻¹).val * half i
  rw [normalized,reversed,Matrix.smul_mul,Matrix.mul_smul,neg_curve,Vacuum.line,
    Vacuum.line,mul_add,add_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,
    anti,Complex.ofReal_neg,neg_smul,smul_neg]

lemma unit_curve (s : ℝ) : curve 0 s = 1 := by
  apply Subtype.ext
  rw [normalized]
  have e : Vacuum.line 0 s = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Vacuum.line,algebra]
  simp [weight,Prediction.size,e]

theorem rotate_field (j : Letter M) (s : ℝ) :
    rotate (fun _ => flip j.2) (field (Scalar.basis j) s) = field (-Scalar.basis j) s := by
  funext e
  let v : Vec := fun i => Scalar.basis j (e,i)
  change flip j.2 * curve v s * (flip j.2)⁻¹ = curve (-v) s
  by_cases h : j.1 = e
  · have a : v = Scalar.basis j.2 := by
      funext i
      have iff : j = (e,i) ↔ j.2 = i := ⟨fun k => congrArg Prod.snd k,fun k => Prod.ext h k⟩
      by_cases p : j.2 = i
      · simp [v,Scalar.basis,iff.mpr p]
      · simp [v,Scalar.basis,p,mt iff.mp p]
    rw [a,conjugate]
  · have a : v = 0 := by
      funext i
      rw [show v i = Scalar.basis j (e,i) from rfl,Scalar.basis,
        if_neg (fun h' => h (congrArg Prod.fst h'))]; rfl
    rw [a,neg_zero,unit_curve,mul_one,mul_inv_cancel]

end
end YMCS.Ward.Link
