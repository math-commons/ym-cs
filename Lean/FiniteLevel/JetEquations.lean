import JetIntegral
/-!
# Exact normalized moment equations in the occurrence algebra

Keep the common partition function on the left. The coefficient
calculation below needs no bound on its inverse in the series norm.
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

def single (i : Fin n) :=
  pack (LocalTag.series V (twice P s) j tag volume i (fun _ => 1))

variable (e : Fin 2 ↪ ι) (t : α → Option (Fin 2)) (sup : Support V e t)

def pair := pack (selection V P e t (fun _ => 1) s volume)

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma all_one (m : α →₀ ℕ) : power (fun _ => (1:ℂ)) m = 1 := by
  simp [Occurrence.power,Finsupp.prod]

omit [Countable α] in
lemma single_coeff (i : Fin n) (m : α →₀ ℕ) :
    power v m * LocalTag.series V (twice P s) j tag volume i (fun _ => 1) m =
      LocalTag.series V (twice P s) j tag volume i v m := by
  simp only [LocalTag.series,LinearTag.one,LinearTag.value,all_one,one_mul,mul_ite,mul_zero]

omit [Countable α] in
lemma pair_coeff (m : α →₀ ℕ) :
    power v m * selection V P e t (fun _ => 1) s volume m =
      selection V P e t v s volume m := by
  simp only [selection,two,panel,all_one,one_mul,mul_ite,mul_zero]

include row
include hit in
theorem single_abs (i : Fin n) :
    Summable (fun m => ‖LocalTag.series V (twice P s) j tag volume i (fun _ => 1) m‖) :=
  (LinearTag.first V (twice P s) j tag (fun _ => 1) volume Slice.triple_dim row
    (still_open _ s) hit (by simp) i).summable.norm

include sup in
theorem pair_abs :
    Summable (fun m => ‖selection V P e t (fun _ => 1) s volume m‖) :=
  (actual_pair V P e t (fun _ => 1) s volume Slice.triple_dim row (by simp) sup).summable.norm

include hv hit in
lemma test_single (i : Fin n) : test (character v hv) (single V P tag s j i) =
    test (character v hv) (first V P tag s i) / test (character v hv) (Z V P tag s) := by
  rw [test_Z V P tag v s row hv,test_first V P tag v s row hv]
  have a := read_pack _ (single_abs V P tag s row j hit i) v hv
  rw [← tilt_eq]
  exact a.unique ((LinearTag.first V (twice P s) j tag v volume Slice.triple_dim row
    (still_open _ s) hit hv i).congr_fun (single_coeff V P tag v s j i))

include hv sup in
lemma test_pair : test (character v hv) (pair V P s e t) =
    test (character v hv) (both V P t s 0 1) / test (character v hv) (Z V P t s) -
      test (character v hv) (single V P t s e 0) * test (character v hv) (single V P t s e 1) := by
  have h := read_pack _ (pair_abs V P s row e t sup) v hv
  have r := h.unique ((actual_pair V P e t v s volume Slice.triple_dim row hv sup).congr_fun
    (pair_coeff V P v s e t))
  unfold pair
  rw [r,test_single V P t v s row hv e sup,test_single V P t v s row hv e sup,
    test_Z V P t v s row hv,test_both V P t v s row hv,test_first V P t v s row hv,
    test_first V P t v s row hv,connected,tilt_eq,tilt_eq,tilt_eq]
  rfl

include hit in
theorem first_eq (i : Fin n) : first V P tag s i = Z V P tag s * single V P tag s j i := by
  apply separate
  intro u hu
  rw [Evaluation.multiply,test_single V P tag u s row hu j hit]
  have b := live V P tag u s row hu j hit i
  rw [test_Z V P tag u s row hu,mul_div_cancel₀ _ b]

include sup in
theorem both_eq : both V P t s 0 1 = Z V P t s *
    (pair V P s e t + single V P t s e 0 * single V P t s e 1) := by
  apply separate
  intro u hu
  rw [Evaluation.multiply,map_add,Evaluation.multiply,test_pair V P u s row hu e t sup,
    sub_add_cancel,test_Z V P t u s row hu,mul_div_cancel₀ _ (live V P t u s row hu e sup 0)]

#print axioms first_eq
#print axioms both_eq
end YMCS.Curvature.Jet.Response
end
