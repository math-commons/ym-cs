import CloverShellRotorAnalytic
/-! A monomial only needs the largest weight of any one of its letters. Larger powers do not increase that spatial cost. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

variable {w : ι → ℝ} {d b : ℝ}

lemma Weighted.stretch (a : Weighted μ A w (r*d) f p) (h : 1 ≤ r) :
    Weighted μ A w d f (p*r) := by
  refine ⟨a.price.mono (le_mul_of_one_le_right a.price.nn h),?_⟩
  intro W M u v t S q g k b y z e
  have x : 0 ≤ r := zero_le_one.trans h
  have o := le_mul_of_one_le_left y h
  have n : Tracks μ A w (r*d) W M := by
    intro T K F l c i j
    apply t l c i
    rcases le_total d 0 with a|a
    · exact a.trans i
    · exact (le_mul_of_one_le_left a h).trans j
  exact (a.shift u v n k (r*b) (y.trans o) (mul_le_mul_of_nonneg_left z x)
    (fun j f => (e j f).trans o)).trans_eq (by ring)

open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.MeanSeries YMCS.SpatialCost

variable {Γ : Type*} [Countable Γ] (u : (ι → E) → Γ → ℝ)
    (h : ∀ x j, |u x j| ≤ 1)

lemma weighted_cost (R : Weight (Γ →₀ ℕ))
    (v : ∀ m : Γ →₀ ℕ, ∀ j ∈ m.support, Weighted μ A w (R.val m*d) (fun x => ↑(u x j)) 1)
    (G : AbsoluteSeries.A (Γ →₀ ℕ)) :
    Weighted μ A w d (fun x => evaluate (unitPoint (u x) (h x)) G) (cost R G) := by
  refine Weighted.sum (u := fun m x => (unitPoint (u x) (h x)).atM m * entry m G)
    (SpatialCost.converges R G).hasSum ?_
  intro m
  have y : Weighted μ A w (R.val m*d) (fun x => (unitPoint (u x) (h x)).atM m) 1 := by
    change Weighted μ A w (R.val m*d) (fun x => ∏ j ∈ m.support, (u x j : ℂ) ^ m j) 1
    simpa only [one_pow,prod_const_one] using Weighted.prods
      (u := fun j x => (u x j : ℂ) ^ m j) (b := fun j => (1:ℝ)^m j)
      m.support (fun j k => (v m j k).power (m j))
  exact ((y.stretch (R.unit m)).mul (Weighted.const μ A w d (entry m G))).mono
    (by rw [one_mul])

end YMCS.Marked.Patch
end
