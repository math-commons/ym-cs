import JetReadout
/-!
# The partition function and unnormalized moments in the occurrence algebra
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

def weight (X : ι → Colour.Triple) := NormedSpace.exp (field V (twice P s) tag none X)

def mark (i : Fin n) := field V (twice P s) tag (some i)

def Z := ∫ X, weight V P tag s X ∂gaussian ι P

def first (i : Fin n) := ∫ X, weight V P tag s X * mark V P tag s i X ∂gaussian ι P

def both (i k : Fin n) := ∫ X, weight V P tag s X *
  (mark V P tag s i X * mark V P tag s k X) ∂gaussian ι P

include row

lemma weight_int : Integrable (weight V P tag s) (gaussian ι P) := by
  letI := gaussian_prob ι P
  exact (limited V (twice P s) tag row none).exp.integrable _

lemma first_int (i : Fin n) :
    Integrable (fun X => weight V P tag s X * mark V P tag s i X) (gaussian ι P) := by
  letI := gaussian_prob ι P
  have b := limited V (twice P s) tag row
  exact ((b none).exp.mul (b (some i))).integrable _

lemma both_int (i k : Fin n) :
    Integrable (fun X => weight V P tag s X * (mark V P tag s i X * mark V P tag s k X))
      (gaussian ι P) := by
  letI := gaussian_prob ι P
  have b := limited V (twice P s) tag row
  exact ((b none).exp.mul ((b (some i)).mul (b (some k)))).integrable _

include hv

lemma test_weight (X : ι → Colour.Triple) :
    test (character v hv) (weight V P tag s X) = TagMoment.density V (twice P s) tag v X := by
  rw [weight,Evaluation.exponential,read V _ tag v row hv]
  rfl

lemma test_mark (i : Fin n) (X : ι → Colour.Triple) :
    test (character v hv) (mark V P tag s i X) = TagMoment.F V (twice P s) tag v i X :=
  read V _ tag v row hv _ _

lemma test_Z : test (character v hv) (Z V P tag s) =
    ∫ X, TagMoment.density V (twice P s) tag v X ∂gaussian ι P := by
  rw [Z,← ContinuousLinearMap.integral_comp_comm _ (weight_int V P tag s row)]
  simp only [test_weight V P tag v s row hv]

lemma test_first (i : Fin n) : test (character v hv) (first V P tag s i) =
    ∫ X, TagMoment.density V (twice P s) tag v X * TagMoment.F V (twice P s) tag v i X
      ∂gaussian ι P := by
  rw [first,← ContinuousLinearMap.integral_comp_comm _ (first_int V P tag s row i)]
  simp only [Evaluation.multiply,test_weight V P tag v s row hv,test_mark V P tag v s row hv]

lemma test_both (i k : Fin n) : test (character v hv) (both V P tag s i k) =
    ∫ X, TagMoment.density V (twice P s) tag v X * (TagMoment.F V (twice P s) tag v i X *
      TagMoment.F V (twice P s) tag v k X) ∂gaussian ι P := by
  rw [both,← ContinuousLinearMap.integral_comp_comm _ (both_int V P tag s row i k)]
  simp only [Evaluation.multiply,test_weight V P tag v s row hv,test_mark V P tag v s row hv]

include hit in
lemma live (i : Fin n) :
    (∫ X, TagMoment.density V (twice P s) tag v X ∂gaussian ι P) ≠ 0 := by
  have hi := (at_tag j {i} i).mpr (mem_singleton_self _)
  have er : (active j {i}).erase (j i) = active j ∅ := erase j ∅ (notMem_empty i)
  have a := (realized V P s volume Slice.triple_dim row hi
    (marked tag v (fun _ => 0)) (by intro u; unfold marked; split <;> simp [hv])).2.1
  rw [er] at a
  have t := congrFun (generate V (twice P s) j tag v row hv volume hit fun _ => 0) ∅
  apply ne_of_eq_of_ne _ a
  simp only [TagStep.Z,TiltProduct.gen,MarkedIntegral.tilt,prod_empty,mul_one] at t
  exact t.symm

#print axioms test_both
#print axioms live
end YMCS.Curvature.Jet.Response
end
