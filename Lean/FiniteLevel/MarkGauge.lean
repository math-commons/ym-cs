import MarkCopy
/-!
# The Wilson weight factors on both halves with a common nonnegative boundary
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

def boltzmann (β r : ℝ) := exp (-(β*r))

lemma bcont (β : ℝ) : Continuous (boltzmann β) := by unfold boltzmann; fun_prop

lemma sum_mark (U : Field N) : ∑ e, mark true e U = energy U := by
  rw [Fintype.sum_prod_type]
  rfl

lemma gauge_product (β : ℝ) (U : Field N) :
    gauge β U = product true (boltzmann β) (fun _ => true) U := by
  simp only [product,atMark,↓reduceIte,boltzmann,Torus.gauge,← Real.exp_sum,
    sum_neg_distrib,← mul_sum,sum_mark]

def weighted (β : ℝ) (p : Bool) (a : ℝ → ℝ) (s : Pattern N) (U : Field N) :=
  gauge β U * product p a s U

lemma w_cont (β : ℝ) (p : Bool) {a : ℝ → ℝ} (ha : Continuous a) (s : Pattern N) :
    Continuous (weighted β p a s) :=
  (gauge_continuous β).mul (product_cont p ha s)

def score (β : ℝ) (k : ℤ) (p : Bool) (a : ℝ → ℝ) (s : Pattern N) :=
  ‖amplitude k (weighted β p a s)‖

lemma empty_score (β : ℝ) (k : ℤ) (p : Bool) (a : ℝ → ℝ) :
    score β k p a (fun _ : Place N => false) = ‖Z N β k‖ := by
  unfold score amplitude Z
  congr 1
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp [weighted,product,atMark,density,mul_comm]

namespace Cut
variable (c : Cut N)

def seamWeight (β : ℝ) := c.boundary true (boltzmann β) (fun _ => true)
def tile (β : ℝ) (p : Bool) (a : ℝ → ℝ) (s : Pattern N) (B U : Field N) :=
  c.halfWeight true (boltzmann β) (fun _ => true) B U * c.halfWeight p a s B U

lemma tile_cont (β : ℝ) (p : Bool) {a : ℝ → ℝ} (ha : Continuous a)
    (s : Pattern N) (B : Field N) : Continuous (c.tile β p a s B) :=
  (c.half_cont true (bcont β) _ B).mul (c.half_cont p ha s B)

lemma split_full (β : ℝ) (p : Bool) (a : ℝ → ℝ) (s : Pattern N) (B U V : Field N) :
    weighted β p a s (c.paste B U V) = (c.seamWeight β B * c.boundary p a s B) *
      (c.tile β p a s B U * c.tile β p a (s ∘ c.reflectMark p) B V) := by
  rw [weighted,gauge_product,c.split_weight,c.split_weight]
  unfold tile seamWeight
  change (_ * (_ * c.halfWeight true (boltzmann β) (fun _ => true) B V)) * _ = _
  ring
end Cut

end SiteCut

#print axioms SiteCut.bcont
#print axioms SiteCut.sum_mark
#print axioms SiteCut.gauge_product
#print axioms SiteCut.w_cont
#print axioms SiteCut.empty_score
#print axioms SiteCut.Cut.tile_cont
#print axioms SiteCut.Cut.split_full

end FiveBox
end YMCS.Marked.FiniteLevel
