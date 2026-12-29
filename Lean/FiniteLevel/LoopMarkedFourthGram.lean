import LoopMarkedWick
import LoopMarkedColumn

/-!
# Physical linear responses and the exact clipped fourth Gram formula
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)

variable {ι : Type} [Fintype ι]
open scoped RealInnerProductSpace

variable (P Q : Map ι)

def coincident := diagonal (scalar (rows P)) (scalar (rows Q)) univ

lemma draw_of_natural (h : natural P) (X : ι → T) :
    P X = draw (scalar (rows P)) univ X := by
  conv_lhs => rw [split X,map_sum,Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => ?_)
  conv_rhs => rw [decompose (X i),smul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [map_smul,← row_value P,h.equivariant.diagonal]
  simp only [h.equivariant.identity,if_true]
  exact smul_comm (X i a) (scalar (rows P) i) (unit a)

lemma square_pair : pairing P Q ^ 2 ≤ pairing P P * pairing Q Q := by
  unfold pairing
  simpa only [pow_two] using
    sum_mul_sq_le_sq_mul_sq univ (scalar (rows P)) (scalar (rows Q))

lemma coincident_nn : 0 ≤ coincident P Q := by
  unfold coincident diagonal
  exact sum_nonneg fun _ _ => by positivity

lemma coincident_le : coincident P Q ≤ pairing P P * pairing Q Q := by
  unfold coincident diagonal pairing
  rw [sum_mul]
  refine sum_le_sum (fun i hi => ?_)
  simp_rw [← pow_two]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (fun j _ => sq_nonneg (scalar (rows Q) j)) hi) (sq_nonneg _)

def quarticGram (P Q : Map ι) (r : ℝ) :=
  (factor r)^2 * (9 * pairing P P * pairing Q Q + 6 * (pairing P Q)^2) +
    kurtosis r * coincident P Q

include hr in
theorem fourth_gram (h : natural P) (g : natural Q) :
    (∫ X, ‖P X‖^2 * ‖Q X‖^2 ∂product ι r) = quarticGram P Q r := by
  simp_rw [draw_of_natural P h,draw_of_natural Q g]
  exact wick hr _ _ _

#print axioms draw_of_natural
#print axioms square_pair
#print axioms coincident_nn
#print axioms coincident_le
#print axioms fourth_gram
end YMCS.Torus.WilsonLoop.Marked.Ball
