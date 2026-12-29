import SignedFiveAlarm
/-! All outcome weights discarded by a sharp patch rejection, simultaneously. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {ι : Type} [Fintype ι] {f : ι → Field N → ℂ} {v B : ℝ}

lemma cut_linear (h : Measurement r f) (a : m+1 ≤ r) (c : ι → ℂ) (v β : ℝ) (k : ℤ) :
    expectation β k (cutTest m v (combine c f)) =
      ∑ j, c j * expectation β k (cutTest m v (f j)) := by
  have t : (fun U => density β k U * cutTest m v (combine c f) U) = fun U =>
      ∑ j, c j * (density β k U * cutTest m v (f j) U) := by
    funext U
    by_cases d : U ∈ alarm N m v
    · simp only [cutTest,Set.indicator_of_mem d,combine,mul_sum]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    simp [cutTest,d]
  rw [expectation,t,integral_finsetSum _ (fun j _ =>
    (integ β k ((h.labs j).cut a v).meas ((h.labs j).cut a v).small).const_mul (c j)),
    Finset.sum_div]
  simp only [expectation,integral_const_mul,mul_div_assoc]

theorem ActionTail.lost (z : ActionTail k β B N r) (a : m+1 ≤ r) (v : ℝ)
    (h : Measurement r f) :
    ∑ j, ‖expectation β k (cutTest m v (f j))‖ ≤
      Real.exp (B*((r:ℝ)+1)^3 - β*v/16) := by
  let c := fun j => align (expectation β k (cutTest m v (f j)))
  have u := z m (by omega) _ ((h.combine_box (c:=c) (fun _ => align_bound _)).cut a v)
    v (cut_rare _ _ _)
  rw [cut_linear h a] at u
  simp only [c,align_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg
    (sum_nonneg (fun j _ => norm_nonneg (expectation β k (cutTest m v (f j)))))] at u
  exact u

def removed (β : ℝ) (k : ℤ) (N : Shape) (m : ℕ) (v : ℝ) :=
  expectation β k (cutTest m v (fun _ : Field N => 1))

lemma ActionTail.loss (z : ActionTail k β B N r) (a : m+1 ≤ r) (v : ℝ) :
    ‖removed β k N m v‖ ≤ Real.exp (B*((r:ℝ)+1)^3 - β*v/16) := by
  have h : Box r (fun _ : Field N => (1:ℂ)) :=
    ⟨measurable_const,fun _ => (norm_one).le,fun _ _ _ => rfl⟩
  exact z m (by omega) _ (h.cut a v) v (cut_rare _ _ _)

end YMCS.Marked.Shell.LocalPhase
end
