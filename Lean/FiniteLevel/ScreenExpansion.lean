import ScreenTail
/-!
# Uniform signed replacement for a finite product on parallel slices
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer
open LocalDet Near Vacuum.Forest
lemma expand (β : ℝ) (k : ℤ) {a : ℝ → ℝ} (h : Continuous a) (L : List (Layer N i)) (F : Sources N) :
    filtered β k a (fun U => Layer.eval L U * F.eval U) - test β k (fun U => Layer.eval L U * F.eval U) =
      ∑ s ∈ patterns N, (-1:ℂ)^s.card * term β k a L F s := by
  rw [erase_empty,card_empty,pow_zero,one_mul]
  have t : term β k a L F ∅ = test β k (fun U => Layer.eval L U * F.eval U) := by simp [test,term]
  rw [t]
  apply congrArg (· - test β k (fun U => Layer.eval L U * F.eval U))
  unfold filtered term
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
    exact (((density_continuous β k).mul ((continuous L).mul F.continuous)).mul (continuous_const.mul
      (Complex.continuous_ofReal.comp z))).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem replace (d : EvenBox N) {D β r q : ℝ} {k : ℤ} {a : ℝ → ℝ}
    (p : Prices 1 D) (b : 1 ≤ β) (w : 0 ≤ margin β k)
    (h : q + need N β k D ≤ margin β k * r) (f : Bad a r) (L : List (Layer N i)) (F : Sources N) :
    ‖filtered β k a (fun U => Layer.eval L U * F.eval U) - test β k (fun U => Layer.eval L U * F.eval U)‖ ≤ residue q * ‖Z N β k‖ := by
  let t := q + log (BulkFree.volume N)
  have v : t + tax k D (scale N β k) ≤ margin β k * r := by
    rw [tax_eq N b]
    unfold t
    unfold need at h
    linarith only [h]
  rw [expand β k f.cont,← budget_eq N]
  refine (norm_sum_le _ _).trans ?_
  have e (s : Finset (Place N)) :
      ‖(-1:ℂ)^s.card * term β k a L F s‖ ≤ exp (-(t * s.card)) * ‖Z N β k‖ := by
    simpa using suppression d p (radius N b k) (zero_le_one.trans b) w v f L F s
  refine (sum_le_sum (s:=patterns N) fun s _ => e s).trans ?_
  rw [← sum_mul,pattern_sum]
  exact mul_le_mul_of_nonneg_right (budget_bound N t) (norm_nonneg _)

#print axioms expand
#print axioms replace
end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
