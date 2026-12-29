import LoopStepHoldMixed
/-!
# Log-convex propagation retaining the equal-date weight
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

namespace Wind

variable {f : ℕ → ℝ} {a : ℝ} {m t : ℕ}

lemma delay (r : 0 < f 0) (h : ∀ j, j+2 ≤ t → f (j+1)^2 ≤ f j*f (j+2))
    (q : 0 ≤ a) (u : 1/2 ≤ a) (v : a*f 0 ≤ f 1) :
    f 0*a^t ≤ f t := by
  have g (j) (d : j < t) : 0 < f j ∧ a*f j ≤ f (j+1) := by
    induction j with
    | zero => exact ⟨r,v⟩
    | succ j ih =>
      have b := ih (by omega)
      have p := (mul_pos (show 0 < a by linarith) b.1).trans_le b.2
      refine ⟨p,?_⟩
      have e : j+2 ≤ t := by omega
      refine le_of_mul_le_mul_left ?_ b.1
      calc
          f j*(a*f (j+1)) = a*f j*f (j+1) := by ring
          _ ≤ f (j+1)*f (j+1) := mul_le_mul_of_nonneg_right b.2 p.le
          _ ≤ _ := by simpa [sq] using h j e
  have k (j) (d : j ≤ t) : f 0*a^j ≤ f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',← mul_assoc,mul_comm (f 0),mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) q).trans (g j d).2
  exact k t le_rfl

end Wind
end Step

#print axioms Step.Wind.delay

end YMCS.Torus.WilsonLoop.Time
