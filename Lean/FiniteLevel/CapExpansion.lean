import SignedPattern
/-!
# Exact inclusion and exclusion in the complex partition integral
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

def capped (N : Shape) (β : ℝ) (k : ℤ) (a : ℝ → ℝ) :=
  inserted β k (fun x => 1 - a x) (univ : Finset (Place N))

def patterns (N : Shape) := (univ : Finset (Place N)).powerset.erase ∅

variable {a : ℝ → ℝ}

lemma inserted_empty (N : Shape) (β : ℝ) (k : ℤ) (a : ℝ → ℝ) :
    inserted β k a (∅ : Finset (Place N)) = Z N β k := by simp [inserted,Z]

lemma expand_product (a : ℝ → ℝ) (U : Field N) :
    (↑(∏ e, (1 - a (mark true e U))) : ℂ) =
      ∑ s ∈ (univ : Finset (Place N)).powerset,
        (-1:ℂ)^s.card * ↑(∏ e ∈ s, a (mark true e U)) := by
  rw [prod_sub (fun _ => (1:ℝ)) (fun e => a (mark true e U))]
  simp

lemma expansion (N : Shape) (β : ℝ) (k : ℤ) (h : Continuous a) :
    capped N β k a = ∑ s ∈ (univ : Finset (Place N)).powerset,
      (-1:ℂ)^s.card * inserted β k a s := by
  unfold capped inserted
  simp_rw [expand_product,mul_sum]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun s _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U => ?_)
    dsimp only
    ring
  · intro s _
    have z : Continuous (fun U : Field N => ∏ e ∈ s, a (mark true e U)) :=
      continuous_finsetProd _ fun e _ => h.comp (mark_cont _ _)
    exact ((density_continuous β k).mul (continuous_const.mul
      (Complex.continuous_ofReal.comp z))).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma erase_empty {M : Type} [AddCommGroup M] (f : Finset (Place N) → M) :
    ∑ s ∈ patterns N, f s = ∑ s ∈ (univ : Finset (Place N)).powerset, f s - f ∅ :=
  sum_erase_eq_sub (by simp)

theorem compare_cap (N : Shape) (β : ℝ) (k : ℤ) (h : Continuous a) :
    ‖capped N β k a - Z N β k‖ ≤ ∑ s ∈ patterns N, ‖inserted β k a s‖ := by
  have e := erase_empty (N:=N) fun s => (-1:ℂ)^s.card * inserted β k a s
  rw [← expansion N β k h,inserted_empty,card_empty,pow_zero,one_mul] at e
  rw [← e]
  refine (norm_sum_le _ _).trans ?_
  simp

end SiteCut

#print axioms SiteCut.inserted_empty
#print axioms SiteCut.expand_product
#print axioms SiteCut.expansion
#print axioms SiteCut.erase_empty
#print axioms SiteCut.compare_cap

end FiveBox
end YMCS.Marked.FiniteLevel
