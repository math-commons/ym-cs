import ScreenRemove
/-!
# A contraction estimate for any product of bounded spatial insertions
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer

def term (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (L : List (Layer N i)) (F : Sources N)
    (S : Finset (Place N)) :=
  ∫ U, (density β k U * (Layer.eval L U * F.eval U)) *
    ↑(∏ e ∈ S, a (mark true e U)) ∂prior N

lemma term_read (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (L : List (Layer N i)) (F : Sources N)
    (S : Finset (Place N)) :
    reading β k a F (indicator S) (initial N) L = ‖term β k a L F S‖ := by
  unfold reading integralC term
  apply congrArg norm
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp [observed,initial,Sources.eval,Sources.useAt,weighted,product,atMark,
    indicator,density,mul_assoc,mul_left_comm,mul_comm]

theorem probes (d : EvenBox N) (β : ℝ) (k : ℤ) (L : List (Layer N i)) :
    Probes (fun U => density β k U * Layer.eval L U) ‖Z N β k‖ := by
  refine ⟨(density_continuous β k).mul (continuous L),norm_nonneg _,fun F => ?_⟩
  have h := strip (F:=F) d (a:=fun _ => 1) continuous_const (fun _ => zero_le_one)
    (fun t => (source_trivial β k t).le) (indicator ∅) (initial N) L
  rw [term_read] at h
  simpa [term,mul_assoc] using h

theorem expectation_bound (d : EvenBox N) (β : ℝ) (k : ℤ) (L : List (Layer N i)) :
    ‖expectation β k (Layer.eval L)‖ ≤ 1 := by
  rw [expectation,norm_div]
  by_cases e : Z N β k = 0
  · simp [e]
  rw [div_le_iff₀ (norm_pos_iff.mpr e),one_mul]
  exact (probes d β k L).read

#print axioms term_read
#print axioms probes
#print axioms expectation_bound
end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
