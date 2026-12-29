import LoopMarkedLinear

/-!
# Matrix-valued linear response in an arbitrary color frame
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]

abbrev Rows (ι : Type) := Axis → ι × Axis → ℝ

def angle (W : Rows ι) (X : ι → T) : T :=
  WithLp.toLp 2 (fun a => form (W a) X)

def field (W : Rows ι) (X : ι → T) := Colour.lie (angle W X)

def gram (W V : Rows ι) (a b : Axis) := ∑ i, W a i * V b i

def Isotropic (W V : Rows ι) (c : ℝ) : Prop :=
  ∀ a b, gram W V a b = if a=b then c else 0

def unit (a : Axis) : T := WithLp.toLp 2 (fun b => if a=b then 1 else 0)

def generator (a : Axis) := Colour.lie (unit a)

theorem read_lie (x : T) (i j : Color) :
    Colour.lie x i j = ∑ a, (x a : ℂ) * generator a i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Colour.lie,algebra,generator,unit,Fin.sum_univ_three,
      show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide,
      show (0:Axis) ≠ 2 by decide,show (1:Axis) ≠ 2 by decide] <;> ring

theorem read_field (W : Rows ι) (X : ι → T) (i j : Color) :
    field W X i j = ∑ a, ((form (W a) X : ℝ) : ℂ)*generator a i j :=
  read_lie _ _ _

theorem continuous_field (W : Rows ι) (i j : Color) :
    Continuous (fun X => field W X i j) := by
  simp_rw [read_field]
  have a (i : Axis) := continuous_form (W i)
  fun_prop

include hr

lemma angle_covariance (W V : Rows ι) (a b : Axis) :
    (∫ X, ((form (W a) X : ℝ) : ℂ)*(form (V b) X : ℝ) ∂product ι r) =
      ((factor r * gram W V a b : ℝ) : ℂ) := by
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal, covariance hr]
  rfl

lemma field_mean (W : Rows ι) (i j : Color) :
    (∫ X, field W X i j ∂product ι r) = 0 := by
  simp_rw [read_field]
  have a (i : Axis) := continuous_form (W i)
  rw [integral_finsetSum _ (fun _ _ => integrable_product hr (by fun_prop))]
  simp only [integral_mul_const,integral_complex_ofReal,mean_zero hr,Complex.ofReal_zero,
    zero_mul,sum_const_zero]

#print axioms read_lie
#print axioms read_field
#print axioms continuous_field
#print axioms angle_covariance
#print axioms field_mean
end YMCS.Torus.WilsonLoop.Marked.Ball

