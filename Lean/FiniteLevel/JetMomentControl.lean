import JetSixth
/-!
# Integrability of all the coefficients in the normalized expansion

Project the already integrable absolute series. This requires no
unconditioned moment bounds and no interchange of a formal asymptotic
expansion with the measure.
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


include row hv

lemma term_int : Integrable (termTwo V P tag v s) (gaussian ι P) := by
  have h := (sample (grade V tag) (character v hv) 2).integrable_comp
    (weight_int V P tag s row)
  exact h.congr (Eventually.of_forall fun X => (weight_sample V P tag v s row hv X).2.2)

lemma one_int (q : Quiet V tag v) (i : Fin n) :
    Integrable (firstTwo V P tag v s i) (gaussian ι P) := by
  have h := (sample (grade V tag) (character v hv) 2).integrable_comp
    (first_int V P tag s row i)
  exact h.congr (Eventually.of_forall (first_sample V P tag v s row hv q i))

lemma two_int (q : Quiet V tag v) (i k : Fin n) :
    Integrable (bothTwo V P tag v s i k) (gaussian ι P) := by
  have h := (sample (grade V tag) (character v hv) 2).integrable_comp
    (both_int V P tag s row i k)
  exact h.congr (Eventually.of_forall (both_sample V P tag v s row hv q i k))

lemma quad_int (q : Quiet V tag v) (i : Fin n) :
    Integrable (quadField V P tag v s i) (gaussian ι P) := by
  have h := (sample (grade V tag) (character v hv) 0).integrable_comp
    (first_int V P tag s row i)
  refine h.congr (Eventually.of_forall fun X => ?_)
  change sample _ _ 0 (_ * _) = _
  have t := (weight_sample V P tag v s row hv X).1
  dsimp only at t
  rw [mul0 _ _ (grade_add V tag),t,one_mul,
      sample_mark V P tag v s row hv q]
  exact congrFun (Y_two V P tag v s i) X

lemma square_int (q : Quiet V tag v) (i k : Fin n) :
    Integrable (fun X => quadField V P tag v s i X * quadField V P tag v s k X)
      (gaussian ι P) := by
  have h := (sample (grade V tag) (character v hv) 0).integrable_comp
    (both_int V P tag s row i k)
  refine h.congr (Eventually.of_forall fun X => ?_)
  change sample _ _ 0 (_ * (_ * _)) = _
  have t := (weight_sample V P tag v s row hv X).1
  dsimp only at t
  rw [mul0 _ _ (grade_add V tag),t,one_mul,
    mul0 _ _ (grade_add V tag),sample_mark V P tag v s row hv q,sample_mark V P tag v s row hv q]
  exact congrArg₂ (· * ·) (congrFun (Y_two V P tag v s i) X) (congrFun (Y_two V P tag v s k) X)

#print axioms two_int
#print axioms square_int
end YMCS.Curvature.Jet.Response
end
