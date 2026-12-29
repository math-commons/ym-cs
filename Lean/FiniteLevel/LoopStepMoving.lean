import LoopStepCompare
/-!
# Moving test square and sublinear rates in the denominator
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

variable {ι : Type*} {lmt : Filter ι} {W : ι → Shape} {β : ι → ℝ}
    {i j : Axis} {l : ℕ}

variable {m n r : ι → ℕ} {u cost : ι → ℝ}

theorem moving_floor (p : i ≠ j)
    (g : ∀ᶠ x in lmt, Guard (W x) (β x) l)
    (v : ∀ᶠ x in lmt, 0 < r x ∧ r x ≤ m x ∧ r x ≤ n x ∧
      2*m x ≤ (W x i).val ∧ 2*n x ≤ (W x j).val)
    (q : ∀ᶠ x in lmt, 0 ≤ cost x ∧ 2 * cost x ≤ β x ∧
      β x * (1-series W β l i j x (r x)) ≤ cost x)
    (a : ∀ᶠ x in lmt, 0 < u x)
    (h : Tendsto (fun x => 2*(cost x / ((r x:ℝ)^2)) * m x * n x /
      (β x * u x)) lmt (𝓝 0)) : Floor lmt u (sample W β l i j m n) := by
  intro ε e
  filter_upwards [g,v,q,a,h.eventually (ge_mem_nhds e)] with x gx vx qx ax hx
  obtain ⟨r₀,r₁,r₂,t,w⟩ := vx
  obtain ⟨c,d,z⟩ := qx
  have f : 0 < (r x:ℝ)^2 := by positivity
  have b₁ := zero_lt_one.trans_le gx.weak
  have k := propagate gx p r₀ r₁ r₂ t w
    (div_nonneg c f.le) (by rwa [mul_assoc,div_mul_cancel₀ _ f.ne'])
    (by rwa [div_mul_cancel₀ _ f.ne'])
  have y := (div_le_iff₀ (mul_pos b₁ ax)).mp hx
  apply (Real.le_log_iff_exp_le (gx.positive p t w)).mp
  apply le_of_mul_le_mul_left _ b₁
  linarith only [k,y]

end Step

#print axioms Step.moving_floor

end YMCS.Torus.WilsonLoop.Time
