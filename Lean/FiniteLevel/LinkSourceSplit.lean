import LinkProduct
/-!
# Combine the signed action, a real plaquette pattern and a complex product of link sources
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

def observed (β : ℝ) (a : ℝ → ℝ) (F : Sources N) (s : Pattern N)
    (l : Labels N) (U : Field N) :=
  (weighted β true a s U:ℂ) * ∏ e, F.useAt (l e) (U e)

def markScore (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (F : Sources N)
    (s : Pattern N) (l : Labels N) := ‖integralC k (observed β a F s l)‖

variable (β : ℝ) {a : ℝ → ℝ} (F : Sources N)

lemma observed_cont (h : Continuous a) (s : Pattern N) (l : Labels N) :
    Continuous (observed β a F s l) :=
  (Complex.continuous_ofReal.comp (w_cont β true h s)).mul
    (continuous_finsetProd _ fun e _ => (F.cont_at _).comp (continuous_apply e))

namespace Cut
variable (c : Cut N)

def state (a : ℝ → ℝ) (s : Pattern N) (l : Labels N) (B U : Field N) :=
  (c.tile β true a s B U:ℂ) * c.openFactor F l U

lemma state_cont (h : Continuous a) (s : Pattern N) (l : Labels N) (B : Field N) :
    Continuous (c.state β F a s l B) :=
  (Complex.continuous_ofReal.comp (c.tile_cont β true h s B)).mul (c.open_cont F l)

lemma open_dup (l : Labels N) (U : Field N) :
    c.openFactor F (c.duplicate l) U = c.openFactor F l U ∧
    c.openFactor F (c.flipLabels (c.duplicate l)) U = c.openFactor F l U := by
  unfold openFactor interiorC
  constructor <;> refine prod_congr rfl fun e _ => ?_
  · by_cases h : c.inner false e
    · simp [h,c.dup_inner l h]
    simp [h]
  · by_cases h : c.inner false e
    · simp [h,c.dup_back l h]
    simp [h]

lemma wall_dup (l : Labels N) (B : Field N) :
    c.wallFactor F (c.duplicate l) B = 1 := by
  unfold wallFactor sharedC
  refine prod_eq_one fun e _ => ?_
  by_cases h : c.zone true false e
  · simp [h,c.dup_wall l h,Sources.useAt]
  simp [h]

lemma split_observed (s : Pattern N) (l : Labels N) (B U V : Field N) :
    observed β a F s l (c.paste B U V) =
      (↑(c.seamWeight β B * c.boundary true a s B) * c.wallFactor F l B) *
      (c.state β F a s l B U *
        conj (c.state β F a (s ∘ c.reflectMark true) (c.flipLabels l) B V)) := by
  rw [observed,c.split_full,c.split_link]
  simp only [state,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  ring

lemma duplicate_observed (s : Pattern N) (l : Labels N) (B U V : Field N) :
    observed β a F (c.copy true false s) (c.duplicate l) (c.paste B U V) =
      ↑(c.seamWeight β B * c.boundary true a s B) *
      (c.state β F a s l B U * conj (c.state β F a s l B V)) := by
  rw [observed,c.copied,c.split_link,c.wall_dup,(c.open_dup F l U).1,(c.open_dup F l V).2]
  simp only [state,Complex.ofReal_mul,map_mul,Complex.conj_ofReal,Bool.false_eq_true,↓reduceIte]
  ring
end Cut

end SiteCut

#print axioms SiteCut.observed_cont
#print axioms SiteCut.Cut.state_cont
#print axioms SiteCut.Cut.open_dup
#print axioms SiteCut.Cut.wall_dup
#print axioms SiteCut.Cut.split_observed
#print axioms SiteCut.Cut.duplicate_observed

end FiveBox
end YMCS.Marked.FiniteLevel
