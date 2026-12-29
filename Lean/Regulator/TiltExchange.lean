import SheetCapped
import TiltIntegral
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

open MeasureTheory Gibbs Conditioned Function
variable {ι J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R b N : ℝ} {A : Conditioning.Cover ι J N} {G : (ι → E) → ℂ}
    {proj : ι → J} {m : ℕ}

variable [DecidableEq ι]
/-- Raw symmetry for single-site displacements of repeated fields. -/
def EqualCopies (proj : ι → J) (R : ℝ) (G : (ι → E) → ℂ) :=
  ∀ i j, proj i = proj j → ∀ y ∈ box J R, ∀ z ∈ closedBall (0:E) R,
    exp (G (update (pull proj y) i z)) = exp (G (update (pull proj y) j z))

lemma EqualCopies.exchange (q : EqualCopies proj R G) (s : Continuous G) (w : ℝ) :
    Sheets.Exchange proj R (along w G) := by
  intro i j e y hy z hz
  let x := pull proj y
  let f (k : ι) (v : E) := G (update x k v)
  have c (k) : Continuous (f k) := s.comp (by fun_prop)
  have h : x i = x j := congrArg y e
  have o : f i (x i) - f j (x i) = 0 := by
    change G (update x i (x i)) - G (update x j (x i)) = _
    rw [update_eq_self,h,update_eq_self,sub_self]
  have d (v) (hv : v ∈ closedBall (0:E) R) :
      ∃ u : ℂ, ‖u‖ ≤ 0 ∧ exp (f i v - f j v) = exp u := by
    refine ⟨0,norm_zero.le,?_⟩
    rw [exp_sub,exp_zero]
    exact div_eq_one_iff_eq (exp_ne_zero _ ) |>.mpr (q i j e y hy v hv)
  have t := lift_small (P := fun v => f i v - f j v) (convex_closedBall _ _).isPreconnected
    ((c i).sub (c j)).continuousOn (pull_in hy proj i) o zero_lt_one d z hz
  exact congrArg (tilt w) (sub_eq_zero.mp (norm_le_zero_iff.mp t))

end TiltDisk
end YMCS.SignedCover
end
