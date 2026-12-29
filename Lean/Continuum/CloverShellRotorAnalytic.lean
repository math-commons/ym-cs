import CloverShellRotorFinite
/-! Composition with analytic functions of normalized observables preserves the weighted bound. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

variable {w : ι → ℝ} {d b : ℝ}
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.MeanSeries

variable {Γ : Type*} [Countable Γ] (u : (ι → E) → Γ → ℝ)
    (h : ∀ x j, |u x j| ≤ 1)

omit [Countable Γ] in
lemma weighted_monomial (v : ∀ j, Weighted μ A w d (fun x => ↑(u x j)) 1) (m : Γ →₀ ℕ) :
    Weighted μ A w d (fun x => (unitPoint (u x) (h x)).atM m) 1 := by
  change Weighted μ A w d (fun x => ∏ j ∈ m.support, (u x j : ℂ) ^ m j) 1
  simpa only [one_pow,prod_const_one] using Weighted.prods
    (u := fun j x => (u x j : ℂ) ^ m j) (b := fun j => (1:ℝ)^m j)
    m.support (fun j _ => (v j).power (m j))

lemma weighted_price (v : ∀ j, Weighted μ A w d (fun x => ↑(u x j)) 1)
    (G : AbsoluteSeries.A (Γ →₀ ℕ)) :
    Weighted μ A w d (fun x => evaluate (unitPoint (u x) (h x)) G) ‖G‖ := by
  refine Weighted.mono (Weighted.sum (u := fun m x => (unitPoint (u x) (h x)).atM m * entry m G)
    (absolute G).1.hasSum ?_) (absolute G).2
  intro m
  exact ((weighted_monomial u h v m).mul (Weighted.const μ A w d (entry m G))).mono (one_mul _).le


end YMCS.Marked.Patch
end
