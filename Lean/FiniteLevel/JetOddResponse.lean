import JetEvenRows
/-!
# The odd piece of the normalized correction

The inherited mean uses a covariance. A new connected pair uses
the third joint cumulant. All products here are real.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin n ↪ ι) (hit : Support V j tag)


section
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

def cov (a f : Ω → ℝ) :=
  (∫ X, a X * f X ∂μ) - (∫ X, a X ∂μ) * (∫ X, f X ∂μ)

def third (a f g : Ω → ℝ) :=
  cov μ a (fun X => f X * g X) - (∫ X, f X ∂μ) * cov μ a g - cov μ a f * (∫ X, g X ∂μ)
variable {μ} {f : Ω → ℂ}
lemma im_avg (h : Integrable f μ) : (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ :=
  (integral_im h).symm

lemma re_avg (h : Integrable f μ) : (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (integral_re h).symm
end

variable {V P tag v s} (r : RealPart V P tag v s)
include row hv r

theorem RealPart.vacuum :
    (vacuumTwo V P tag v s).im = ∫ X, phase V P tag v s X ∂gaussian ι P := by
  rw [vacuumTwo,im_avg (term_int V P tag v s row hv)]
  simp only [r.action]

variable (q : Quiet V tag v)
include q

lemma RealPart.base_zero (i : Fin n) : (base V P tag v s i).im = 0 := by
  rw [base,im_avg (quad_int V P tag v s row hv q i)]
  simp [r.quadratic]

lemma RealPart.product_zero (i k : Fin n) :
    (∫ X, quadField V P tag v s i X * quadField V P tag v s k X ∂gaussian ι P).im = 0 := by
  rw [im_avg (square_int V P tag v s row hv q i k)]
  simp [Complex.mul_im,r.quadratic]

theorem RealPart.inherited (i : Fin n) :
    (meanResponse V P tag v s i).im =
      cov (gaussian ι P) (phase V P tag v s) (lead V P tag v s i) := by
  rw [meanResponse,Complex.sub_im,Complex.mul_im,r.base_zero row hv q,
    mul_zero,zero_add,r.vacuum row hv,im_avg (one_int V P tag v s row hv q i)]
  simp_rw [r.one]
  rw [cov,base,re_avg (quad_int V P tag v s row hv q i)]
  rfl

theorem RealPart.direct (i k : Fin n) :
    (pairResponse V P tag v s i k).im =
      third (gaussian ι P) (phase V P tag v s) (lead V P tag v s i) (lead V P tag v s k) := by
  have a (l) : (base V P tag v s l).re = ∫ X, lead V P tag v s l X ∂gaussian ι P :=
    (integral_re (quad_int V P tag v s row hv q l)).symm
  have b : (∫ X, quadField V P tag v s i X * quadField V P tag v s k X ∂gaussian ι P).re =
      ∫ X, lead V P tag v s i X * lead V P tag v s k X ∂gaussian ι P := by
    rw [re_avg (square_int V P tag v s row hv q i k)]
    simp only [Complex.mul_re,r.quadratic,zero_mul,sub_zero,lead]
  simp only [pairResponse,Complex.sub_im,Complex.mul_im,
    r.base_zero row hv q,r.product_zero row hv q,mul_zero,zero_mul,zero_add,add_zero,
    r.vacuum row hv,r.inherited row hv q,a,b]
  rw [im_avg (two_int V P tag v s row hv q i k)]
  simp_rw [r.both]
  rfl

#print axioms RealPart.inherited
#print axioms RealPart.direct
end YMCS.Curvature.Jet.Response
end
