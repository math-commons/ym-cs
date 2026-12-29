import WilsonUpper
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal
def smallSet (w : ℝ) := {g : SU | defect g ≤ w}

lemma small_meas (w : ℝ) : MeasurableSet (smallSet w) :=
  measurableSet_le defect_continuous.measurable measurable_const

def smallMass (w : ℝ) := haar.real (smallSet w)

theorem ball_test (w : ℝ) :
    (∫ z, ball w z ∂haar) = smallMass w := by
  have e : ball w = (smallSet w).indicator (fun _ => 1) := by
    ext z
    simp [ball,Set.indicator,smallSet]
  rw [e,integral_indicator (small_meas w),setIntegral_const,smul_eq_mul,mul_one]
  rfl

lemma vector_part (g : SU) :
    ‖(Angular.coords g.val).2‖^2 ≤ 2*defect g := by
  change ‖unpack g.val‖^2 ≤ _
  rw [EuclideanSpace.norm_sq_eq,three,Vacuum.square]
  simp only [Real.norm_eq_abs,sq_abs,unpack,WithLp.ofLp_toLp,color,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im ]
  norm_num [show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]
  nlinarith only [sq_nonneg ((g.val 0 0).re - 1)]

lemma scalar_part (g : SU) : |(Angular.coords g.val).1| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (entry_le g.property 0 0)

theorem tube {t : ℝ} (h : 0 < t) :
    Angular.strip (smallSet (t^2)) ⊆
      Set.Icc (-2:ℝ) 2 ×ˢ Metric.closedBall (0:Triple) (t*3) := by
  rintro _ ⟨⟨r,g⟩,⟨a,b⟩,rfl⟩
  change 1 ≤ r ∧ r ≤ 2 at a
  change defect g ≤ _ at b
  change r * (Angular.coords g.val).1 ∈ Set.Icc (-2:ℝ) 2 ∧
    r • (Angular.coords g.val).2 ∈ Metric.closedBall (0:Triple) (t*3)
  have p : 0 ≤ r := by linarith
  constructor
  · apply abs_le.mp
    rw [abs_mul,abs_of_nonneg p]
    exact (mul_le_of_le_one_right p (scalar_part g)).trans a.2
  · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg p]
    refine (mul_le_mul_of_nonneg_right a.2 (norm_nonneg _)).trans ?_
    nlinarith only [h,vector_part g,b,norm_nonneg (Angular.coords g.val).2]

end
end YMCS.Torus.Vacuum.Forest
