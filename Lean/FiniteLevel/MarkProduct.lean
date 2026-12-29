import MarkPartition
/-!
# Weights for a pattern and its two closed halves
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

abbrev Pattern (N : Shape) := Place N → Bool
def atMark (p : Bool) (a : ℝ → ℝ) (s : Pattern N) (U : Field N) (e : Place N) :=
  if s e then a (mark p e U) else 1

def product (p : Bool) (a : ℝ → ℝ) (s : Pattern N) (U : Field N) :=
  ∏ e, atMark p a s U e

lemma at_cont (p : Bool) {a : ℝ → ℝ} (t : Continuous a) (s : Pattern N) (e : Place N) :
    Continuous (fun U => atMark p a s U e) := by
  unfold atMark
  split
  · exact t.comp (mark_cont p e)
  · exact continuous_const

lemma product_cont (p : Bool) {a : ℝ → ℝ} (t : Continuous a) (s : Pattern N) :
    Continuous (product p a s) := continuous_finsetProd _ fun e _ => at_cont p t s e

namespace Cut
variable (c : Cut N)
def boundary (p : Bool) (a : ℝ → ℝ) (s : Pattern N) (B : Field N) :=
  c.shared p (atMark p a s B)

def halfWeight (p : Bool) (a : ℝ → ℝ) (s : Pattern N) (B U : Field N) :=
  c.interior p (atMark p a s (c.paste B U U))

lemma half_cont (p : Bool) {a : ℝ → ℝ} (t : Continuous a) (s : Pattern N) (B : Field N) :
    Continuous (c.halfWeight p a s B) := by
  unfold halfWeight interior
  apply continuous_finsetProd
  intro e _
  split
  · exact (at_cont p t s e).comp (c.paste_cont continuous_const continuous_id continuous_id)
  · exact continuous_const

lemma boundary_nn (p : Bool) {a : ℝ → ℝ} (t : ∀ r, 0 ≤ a r) (s : Pattern N) (B : Field N) :
    0 ≤ c.boundary p a s B := by
  unfold boundary shared atMark
  exact prod_nonneg fun _ _ => by split_ifs <;> first | exact t _ | exact zero_le_one

lemma split_weight (p : Bool) (a : ℝ → ℝ) (s : Pattern N) (B U V : Field N) :
    product p a s (c.paste B U V) = c.boundary p a s B *
      (c.halfWeight p a s B U * c.halfWeight p a (s ∘ c.reflectMark p) B V) := by
  rw [product,c.split_prod p]
  unfold boundary halfWeight shared interior
  refine congrArg₂ (· * ·) ?_ ?_
  · refine prod_congr rfl fun e _ => ?_
    by_cases h : c.zone true p e
    · simp only [h,↓reduceIte,atMark,c.on_wall p B U V h]
    · simp only [h,↓reduceIte]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine prod_congr rfl fun e _ => ?_
    by_cases h : c.inner p e
    · simp only [h,↓reduceIte,atMark,c.on_side p B U V h]
    · simp only [h,↓reduceIte]
  · refine prod_congr rfl fun e _ => ?_
    by_cases h : c.inner p e
    · simp only [h,↓reduceIte,Function.comp_apply,atMark,← c.mark_mirror p e,
        c.paste_swap B U V,c.on_side p B V U h]
      rfl
    · simp only [h,↓reduceIte]
end Cut

end SiteCut

#print axioms SiteCut.at_cont
#print axioms SiteCut.product_cont
#print axioms SiteCut.Cut.half_cont
#print axioms SiteCut.Cut.boundary_nn
#print axioms SiteCut.Cut.split_weight

end FiveBox
end YMCS.Marked.FiniteLevel
