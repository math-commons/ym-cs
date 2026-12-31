import ParityFourthReal
/-!
# The odd connected correction with its three normalizing subtractions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
open Torus.WilsonLoop.Marked
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (tag : α → Option (Fin 2)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin 2 ↪ ι) (hit : Support V j tag)


def referenceFour :=
  let μ := gaussian ι P
  let a := realHigh V P tag v s 0
  let b := realHigh V P tag v s 1
  let m := fun i => (∫ X, meanTwo V P tag v s i X ∂μ).re
  (∫ X, oddFour V P tag v s X ∂μ) -
    (∫ X, oddTwo V P tag v s X ∂μ) * (∫ X, a 1 X * b 1 X ∂μ) -
    (m 0 * (∫ X, oddOne V P tag v s X * b 1 X ∂μ) +
      (∫ X, oddOne V P tag v s X * a 1 X ∂μ) * m 1)

variable (f : realUpToThree V P tag v s)
include row hv f

lemma mean_im (i : Fin 2) :
    (∫ X, meanTwo V P tag v s i X ∂gaussian ι P).im =
      ∫ X, oddOne V P tag v s X * realHigh V P tag v s i 1 X ∂gaussian ι P := by
  have h := (sample (highOrder V) (character v hv) 2).integrable_comp
    (first_int V P tag s row i)
  have c := h.congr (Eventually.of_forall (order_first V P tag v s row hv i))
  rw [im_avg c]
  simp only [odd_mean_two V P tag v s f]

theorem odd_background :
    (backgroundTwo V P tag v s + backgroundFour V P tag v s).im =
      referenceFour V P tag v s := by
  have u := both_int V P tag s row 0 1
  have b := ((sample (highOrder V) (character v hv) 2).integrable_comp u).congr
    (Eventually.of_forall (order_two_raw V P tag v s row hv))
  have d := ((sample (highOrder V) (character v hv) 4).integrable_comp u).congr
    (Eventually.of_forall (order_four_raw V P tag v s row hv))
  have g : (backgroundTwo V P tag v s).im = 0 := by
    rw [backgroundTwo,im_avg b]
    simp only [fun X => (two_real V P tag v s f X).1,integral_zero]
  rw [Complex.add_im,g,zero_add,backgroundFour,Complex.sub_im,Complex.sub_im,
    Complex.mul_im,Complex.mul_im,g,mul_zero,zero_add,im_avg d,backgroundTwo,re_avg b,
    vacuumTwo,im_avg (term_int V P tag v s row hv),mean_im V P tag v s row hv f,
    mean_im V P tag v s row hv f]
  simp only [joint_im V P tag v s f,fun X => (two_real V P tag v s f X).2]
  rfl

#print axioms mean_im
#print axioms odd_background
end YMCS.Curvature.Jet.Response
end
