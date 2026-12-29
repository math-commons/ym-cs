import CloverShellRotorLimit
/-! Products of spatially weighted observables can be computed with one common floor on the window. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

variable {w : ι → ℝ} {d b : ℝ}

variable {I : Type*} {u : I → (ι → E) → ℂ} {c : I → ℝ}

lemma LocPrice.product (S : Finset I) (v : ∀ i ∈ S, LocPrice μ A w d (u i) (c i)) :
    LocPrice μ A w d (fun x => ∏ i ∈ S, u i x) (∏ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact LocPrice.constant _ _ _ _ norm_one.le
  | @insert i S a h =>
    simp only [prod_insert a]
    exact (v i (mem_insert_self _ _)).mul (h fun j y => v j (mem_insert_of_mem y))

end YMCS.Marked.Patch
end
