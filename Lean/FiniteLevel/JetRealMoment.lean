import JetRealInsertion
/-!
# Both phase contributions with no reality restriction on the action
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

variable {V P tag v s} (r : RealMarks V P tag v s)
include row hv

theorem RealMarks.vacuum :
    (vacuumTwo V P tag v s).im = ∫ X, curvature V P tag v s X ∂gaussian ι P := by
  rw [vacuumTwo,im_avg (term_int V P tag v s row hv)]
  simp only [curvature_eq]

include r
variable (q : Quiet V tag v)
include q

lemma RealMarks.base_zero (i : Fin n) : (base V P tag v s i).im = 0 := by
  rw [base,im_avg (quad_int V P tag v s row hv q i)]
  simp [r.zero]

lemma RealMarks.product_zero (i k : Fin n) :
    (∫ X, quadField V P tag v s i X * quadField V P tag v s k X ∂gaussian ι P).im = 0 := by
  rw [im_avg (square_int V P tag v s row hv q i k)]
  simp [Complex.mul_im,r.zero]

theorem RealMarks.inherited (i : Fin n) :
    (meanResponse V P tag v s i).im =
      oddMean (gaussian ι P) (curvature V P tag v s) (drift V P tag v s)
        (lead V P tag v s i) (cubic V P tag v s i) := by
  rw [meanResponse,Complex.sub_im,Complex.mul_im,r.base_zero row hv q,
    mul_zero,zero_add,RealMarks.vacuum row hv,im_avg (one_int V P tag v s row hv q i)]
  simp_rw [r.one]
  rw [oddMean,base,re_avg (quad_int V P tag v s row hv q i)]
  rfl

theorem RealMarks.direct (i k : Fin n) :
    (pairResponse V P tag v s i k).im =
      oddPair (gaussian ι P) (curvature V P tag v s) (drift V P tag v s)
        (lead V P tag v s i) (cubic V P tag v s i) (lead V P tag v s k) (cubic V P tag v s k) := by
  have a (l) : (base V P tag v s l).re = ∫ X, lead V P tag v s l X ∂gaussian ι P :=
    (integral_re (quad_int V P tag v s row hv q l)).symm
  have b : (∫ X, quadField V P tag v s i X * quadField V P tag v s k X ∂gaussian ι P).re =
      ∫ X, lead V P tag v s i X * lead V P tag v s k X ∂gaussian ι P := by
    rw [re_avg (square_int V P tag v s row hv q i k)]
    simp only [Complex.mul_re,r.zero,zero_mul,sub_zero,lead]
  simp only [pairResponse,Complex.sub_im,Complex.mul_im,
    r.base_zero row hv q,r.product_zero row hv q,mul_zero,zero_mul,zero_add,add_zero,
    RealMarks.vacuum row hv,r.inherited row hv q,a,b]
  rw [im_avg (two_int V P tag v s row hv q i k)]
  simp_rw [r.both]
  rfl

#print axioms RealMarks.direct
end YMCS.Curvature.Jet.Response
end
