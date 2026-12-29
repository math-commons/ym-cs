import TangentChart
open Matrix
namespace YMCS.Torus.Vacuum.RawFrame
noncomputable section
def dot (x y : Axis → ℝ) := x 0*y 0 + x 1*y 1 + x 2*y 2
def cross (x y : Axis → ℝ) : Axis → ℝ :=
  ![x 1*y 2 - x 2*y 1,x 2*y 0 - x 0*y 2,x 0*y 1 - x 1*y 0]

theorem product (x b : Axis → ℝ) :
    line x 1 * line b 1 =
      ((1-dot x b : ℝ) : ℂ) • (1 : Block) + algebra (b+x+cross x b) := by
  apply Matrix.ext
  intro i j
  apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,algebra,line,one_apply,cross,dot,Complex.mul_re,
      Complex.mul_im] <;> ring

def B (b : Axis → ℝ) : Matrix Axis Axis ℝ :=
  !![1+b 0*b 0, b 2+b 0*b 1, -b 1+b 0*b 2;
     -b 2+b 1*b 0, 1+b 1*b 1, b 0+b 1*b 2;
     b 1+b 2*b 0, -b 0+b 2*b 1, 1+b 2*b 2]

theorem det (b : Axis → ℝ) : (B b).det = (1+dot b b)^2 := by
  simp [B,Matrix.det_fin_three,dot]
  ring

theorem derivative (b v : Axis → ℝ) (i : Axis) :
    HasDerivAt (fun t : ℝ => (b i + t*(v i+cross v b i))/(1-t*dot v b))
      ((B b).mulVec v i) 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  refine (((d.mul_const (v i+cross v b i)).const_add (b i)).div
    ((d.mul_const (dot v b)).const_sub 1) (by simp)).congr_deriv ?_
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,B,cross,dot] <;> ring

end
end YMCS.Torus.Vacuum.RawFrame
