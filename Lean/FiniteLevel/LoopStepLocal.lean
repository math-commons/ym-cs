import LoopStepArea
/-!
# A test using only the coefficients of fixed squares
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

/-- Fixed squares used to test subexponential decay, with half-side r. -/
def series (W : ι → Shape) (β : ι → ℝ) (l : ℕ) (i j : Axis)
    (x : ι) (r : ℕ) := R (W x) (β x) l i j (2*r) (2*r)

def LocalTest (lmt : Filter ι) (W : ι → Shape) (β : ι → ℝ)
    (l : ℕ) (i j : Axis) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, 0 < r ∧
    ∀ᶠ x in lmt, β x * (1-series W β l i j x r) ≤ ε * (r:ℝ)^2

lemma of_coefficients {c : ℕ → ℝ}
    (h : ∀ r : ℕ, 0 < r → Tendsto (fun x => β x * (1-series W β l i j x r))
       lmt (𝓝 (c r)))
    (s : Tendsto (fun r : ℕ => c r / (r:ℝ)^2) atTop (𝓝 0)) :
    LocalTest lmt W β l i j := by
  intro ε p
  obtain ⟨r,d,q⟩ := ((eventually_gt_atTop 0).and (s.eventually (gt_mem_nhds p))).exists
  have y : c r < ε * (r:ℝ)^2 := (div_lt_iff₀ (by positivity)).mp q
  exact ⟨r,d,(h r d).eventually (ge_mem_nhds y)⟩

lemma log_lower {x t : ℝ} (a : 0 ≤ t) (b : t ≤ 1/2) (p : 1-x ≤ t) :
    -2*t ≤ Real.log x := by
  have u : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr u)
  rw [Real.log_inv] at h
  have q : x⁻¹ ≤ 1+2*t := by
    rw [inv_eq_one_div,div_le_iff₀ u]
    nlinarith [mul_le_mul_of_nonneg_left (show 1-t≤x by linarith)
      (show 0≤1+2*t by positivity)]
  linarith

end Step

#print axioms Step.of_coefficients
#print axioms Step.log_lower

end YMCS.Torus.WilsonLoop.Time
