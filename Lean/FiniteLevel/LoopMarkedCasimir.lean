import LoopMarkedResponse

/-!
# Exact pair and trace tensors with their common variance factor
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]

def casimir (i j k l : Color) :=
  ∑ a, generator a i j * generator a k l

include hr

theorem field_covariance (W V : Rows ι) (i j k l : Color) :
    (∫ X, field W X i j * field V X k l ∂product ι r) =
      ∑ a, ∑ b, ((factor r * gram W V a b : ℝ) : ℂ) *
        (generator a i j * generator b k l) := by
  simp_rw [read_field,sum_mul,mul_sum]
  have p (a : Axis) := continuous_form (W a)
  have q (b : Axis) := continuous_form (V b)
  rw [integral_finsetSum _ (fun _ _ => integrable_product hr (by fun_prop))]
  refine sum_congr rfl ?_
  intro a _
  rw [integral_finsetSum _ (fun _ _ => integrable_product hr (by fun_prop))]
  refine sum_congr rfl ?_
  intro b _
  simp_rw [mul_mul_mul_comm _ (generator a i j),integral_mul_const,angle_covariance hr]

theorem isotropic_pair {W V : Rows ι} {c : ℝ} (e : Isotropic W V c)
    (i j k l : Color) :
    (∫ X, field W X i j * field V X k l ∂product ι r) =
      ((factor r * c : ℝ) : ℂ) * casimir i j k l := by
  rw [field_covariance hr,casimir,mul_sum]
  refine sum_congr rfl ?_
  intro a _
  rw [sum_eq_single a]
  · simp [e a a]
  · intro b _ h
    simp [e a b,Ne.symm h]
  · simp

theorem det_average (W : Rows ι) :
    (∫ X, (field W X).det ∂product ι r) =
      ((factor r * ∑ a, gram W W a a : ℝ) : ℂ) := by
  have d (X : ι → T) : (field W X).det =
      ((∑ a, form (W a) X * form (W a) X : ℝ) : ℂ) := by
    rw [field,Colour.measure,EuclideanSpace.norm_sq_eq]
    simp [angle,pow_two]
  have p (a : Axis) := continuous_form (W a)
  simp_rw [d]
  rw [integral_complex_ofReal,integral_finsetSum _ (fun _ _ =>
    integrable_product hr (by fun_prop))]
  simp_rw [covariance hr]
  rw [mul_sum]
  rfl

theorem isotropic_det {W : Rows ι} {c : ℝ} (e : Isotropic W W c) :
    (∫ X, (field W X).det ∂product ι r) = ((factor r * (3*c) : ℝ) : ℂ) := by
  rw [det_average hr]
  have p (a : Axis) : gram W W a a = c := by simp [e a a]
  simp [p]

#print axioms field_covariance
#print axioms isotropic_pair
#print axioms det_average
#print axioms isotropic_det
end YMCS.Torus.WilsonLoop.Marked.Ball

