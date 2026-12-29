import GibbsMode
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

section
variable {E : Type} [NormedAddCommGroup E] {R : ℝ}

def box (I : Type) (R : ℝ) : Set (I → E) := {x | ∀ i, x i ∈ closedBall (0:E) R}

omit [Fintype I] [DecidableEq I] in
lemma grow {x : I → E} (h : x ∈ box I R) {s : ℝ} (p : R ≤ s) :
    x ∈ box I s := fun i => closedBall_subset_closedBall p (h i)

omit [Fintype I] in
lemma inside {x : I → E} (h : x ∈ box I R) (i : I)
    {z : E} (p : z ∈ closedBall (0:E) R) : update x i z ∈ box I R := by
  intro j
  by_cases e : j = i
  · subst j; simpa using p
  rw [update_of_ne e]
  exact h j

omit [Fintype I] [DecidableEq I] in
lemma origin (I : Type) (h : 0 ≤ R) : (0:I → E) ∈ box I R :=
  fun _ => mem_closedBall_self h

lemma diam {x y : E} (a : x ∈ closedBall (0:E) R) (b : y ∈ closedBall (0:E) R) :
    dist x y ≤ 2*R := by
  rw [mem_closedBall] at a b
  linarith only [dist_triangle x 0 y,dist_comm (0:E) y,a,b]
end

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}

omit [DecidableEq I] in
theorem cube (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R) :
    Window (product (ι := I) μ R) (box I R) := by
  letI := prob μ r
  refine ⟨isCompact_pi_infinite fun _ => (single μ R).compact,?_⟩
  change ∀ᵐ x ∂product μ R, ∀ i : I, x i ∈ closedBall (0:E) R
  rw [ae_all_iff]
  exact fun i => (measurePreserving_eval (fun _ : I => law μ R) i).quasiMeasurePreserving.ae
    (single μ R).full

omit [DecidableEq I] in
theorem prob_cube (I : Type) [Fintype I] (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R) :
    IsProbabilityMeasure (product (ι := I) μ R) := by
  letI := prob μ r
  unfold product
  infer_instance

end YMCS.Gibbs
end
