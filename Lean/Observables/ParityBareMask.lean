import ParityBareSupport
/-!
# Keeping only the angles of links in the neighbourhood

The support restriction costs a single diameter factor regardless
of the order of a monomial.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.Ward.Path YMCS.SpatialCost YMCS.RowSubstitution
variable {N : Shape} {β a r t b d : ℝ}

open Real Metric
variable (x : Site N) (F : Series (AngleSlot N))


def localTerm (m : AngleSlot N →₀ ℕ) : Series (AngleSlot N) :=
  if ∀ j ∈ m.support, Near x (AnalyticHistory.tail j) then atom m (entry m F) else 0

def restrictSeries := ∑' m, localTerm x F m

lemma local_sum : HasSum (localTerm x F) (restrictSeries x F) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded (absolute F).1 fun m => ?_
  rw [localTerm]
  split <;> simp [norm_atom]

theorem restrict_price (hr : 0 ≤ r) :
    cost (siteCost r hr x) (restrictSeries x F) ≤ exp (r*6) * ‖F‖ := by
  refine le_trans (sumLimit _ (local_sum x F) ((absolute F).1.hasSum.mul_left (exp (r*6)))
    (fun m => mul_nonneg (exp_pos _).le (norm_nonneg _)) ?_)
    (mul_le_mul_of_nonneg_left (absolute F).2 (exp_pos _).le)
  intro m
  rw [localTerm]
  split
  next h =>
    rw [atomCost]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hr))
      (norm_nonneg _)
    apply diam_le_of_forall_dist_le (by norm_num)
    have t : ∀ y ∈ ({locate x} ∪ (locate ∘ AnalyticHistory.tail) '' (m.support : Set (AngleSlot N))),
        dist (locate x) y ≤ 3 := by
      rintro _ (rfl|⟨j,hj,rfl⟩)
      · simp
      exact h j hj
    intro y hy z hz
    refine (dist_triangle _ (locate x) _).trans ?_
    rw [dist_comm y]
    exact (add_le_add (t y hy) (t z hz)).trans (by norm_num)
  rw [zeroCost]
  positivity

def restrictPoint (u : AngleSlot N → ℝ) (j : AngleSlot N) :=
  if Near x (AnalyticHistory.tail j) then u j else 0

variable {u : AngleSlot N → ℝ}

lemma restrict_le (hu : ∀ j, |u j| ≤ 1) (j : AngleSlot N) : |restrictPoint x u j| ≤ 1 := by
  rw [restrictPoint]
  split <;> simp [hu]

lemma restrict_norm : ‖restrictPoint x u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j => ?_
  rw [restrictPoint]
  split
  · exact norm_le_pi_norm u j
  rw [norm_zero]
  exact norm_nonneg _

#print axioms restrict_price
end YMCS.Torus.ParityClover.Bare
end
