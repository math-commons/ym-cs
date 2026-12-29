import LoopStepPropagate
/-!
# Subexponential rectangle lower bound from fixed square tests alone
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

variable {m n : ι → ℕ} {M : ℝ}

def Floor (lmt : Filter ι) (β U : ι → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in lmt, Real.exp (-ε * β x) ≤ U x

def sample (W : ι → Shape) (β : ι → ℝ) (l : ℕ) (i j : Axis)
    (m n : ι → ℕ) (x : ι) :=
  R (W x) (β x) l i j (2*m x) (2*n x)

theorem physical_floor (p : i ≠ j) (h : LocalTest lmt W β l i j)
    (g : ∀ᶠ x in lmt, Guard (W x) (β x) l)
    (b : Tendsto β lmt atTop) (u : Tendsto m lmt atTop) (v : Tendsto n lmt atTop)
    (a : 0 < M) (q : ∀ᶠ x in lmt, 2*m x ≤ (W x i).val ∧ 2*n x ≤ (W x j).val ∧
      (m x:ℝ)*n x ≤ M*(β x)^2) :
    Floor lmt β (sample W β l i j m n) := by
  intro ε e
  let δ := ε / (2*M)
  have d : 0 < δ := by unfold δ; positivity
  have y : 2*δ*M = ε := by unfold δ; field_simp
  obtain ⟨r,f,t⟩ := h δ d
  filter_upwards [g,q,t,b.eventually (eventually_ge_atTop (2*δ*(r:ℝ)^2)),
    u.eventually (eventually_ge_atTop r),v.eventually (eventually_ge_atTop r)]
    with x gx qx tx dx ux vx
  obtain ⟨g₁,g₂,g₃⟩ := qx
  have k := propagate gx p f ux vx g₁ g₂ d.le dx tx
  have r₁ := mul_le_mul_of_nonneg_left g₃ (show 0 ≤ 2*δ by positivity)
  have t₁ : -ε * β x ≤ Real.log (sample W β l i j m n x) := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le gx.weak)
    unfold sample
    rw [← y]
    linarith only [k,r₁]
  exact (Real.le_log_iff_exp_le (gx.positive p g₁ g₂)).mp t₁

end Step

#print axioms Step.physical_floor

end YMCS.Torus.WilsonLoop.Time
